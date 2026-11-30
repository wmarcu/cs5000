"""
Re-routing of the anchoring mesh towards three Pakistani anchors around the SMW5 fault.

Reads the traceroute measurements of the anchoring-mesh groups, turns every trace
into an AS path, and compares each probe-anchor pair with its own pre-fault routes.
Writes three tables and three figures:

    mesh_reroute_pairs.csv     one row per probe-anchor pair
    mesh_route_timeline.csv    one row per trace
    mesh_transit_shift.csv     transit ASes gained and lost, per AS
    mesh_route_timeline.png    route state per pair, share off baseline over time
    mesh_path_changes.png      pre- and post-fault AS paths of displaced pairs
    mesh_transit_shift.png     transit ASes that gained and lost pairs

RIPE Atlas traceroute results only carry hop addresses, RTTs and TTLs, so the AS
of a hop is not part of the measurement. Therefore, hop addresses are resolved to
origin ASes with Team Cymru's bulk whois. Cymru answers a whole batch of addresses
over one connection, which keeps a run to a single query; RIPEstat's prefix-overview
would need one HTTP request per hop.
"""

import argparse
import collections
import csv
import datetime as dt
import ipaddress
import json
import re
import socket
import statistics
from datetime import timezone
from pathlib import Path

import matplotlib
import requests

matplotlib.use("Agg")
import itertools

import matplotlib.dates as md
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch, Rectangle

# Define the incident time range
U: timezone = dt.UTC
ts = lambda *a: int(dt.datetime(*a, tzinfo=U).timestamp())  # Convert to Unix timestamp
START, STOP = ts(2026, 11, 14), ts(2026, 11, 23)
EVENT = ts(2026, 11, 18, 13)

# Traceroute measurements of the anchoring mesh, one per Pakistani anchor
TRACE = [130058239, 179602007, 214303895]

# Probe groups of the mesh, one group per vantage-point country
PROBES = [
    [6970, 6726, 6506],
    [6320, 6333, 6363, 7450],
]

# Route-change detection parameters. A pair counts as re-routed when its
# post-fault AS path leaves every route variant that was observed before the
# fault for at least MIN_SUSTAIN consecutive traces, and when those off-baseline
# traces make up at least MIN_EFFECT of the post-fault window.
REF_SUPPORT = 0.10  # Minimum pre-fault share for a route variant to be baseline
MIN_SUSTAIN = 4  # Consecutive traces
MIN_EFFECT = 0.20  # Minimum post-fault share of off-baseline traces

# Cache configuration
CACHE_DIR = Path("ripe_atlas_cache")
CACHE_DIR.mkdir(exist_ok=True)
ASN_CACHE = CACHE_DIR / "asn_map.json"
META_CACHE = CACHE_DIR / "atlas_meta.json"

# Populated by GetAsnMap(): asn -> {"name": str, "cc": str}
ASN_INFO = {}


def LoadMeta():
    """Measurement labels and probe metadata cached from the RIPE Atlas API."""

    if META_CACHE.exists():
        with META_CACHE.open("r") as f:
            return json.load(f)

    return {"measurements": {}, "probes": {}}


def SaveMeta(meta):
    with META_CACHE.open("w") as f:
        json.dump(meta, f, indent=0, sort_keys=True)


def AnchorLabel(measurement):
    """
    Generates `7613 LHE AS152605` style labels for anchors.
    Helper function for GetAnchorLabels.
    """

    parts = measurement.get("target", "").split(".")[0].split("-")
    anchor = next((tag for tag in measurement.get("tags", []) if tag.isdigit()), "")

    label = [anchor] if anchor else []
    if len(parts) >= 3:
        label += [parts[1].upper(), parts[2].upper()]

    return " ".join(label) or str(measurement.get("id", ""))


def GetAnchorLabels(refresh=False):
    """Anchor label per traceroute measurement, from the measurement metadata."""

    meta = LoadMeta()
    known = meta["measurements"]

    for msm in TRACE:
        if refresh or str(msm) not in known:
            response = requests.get(
                f"https://atlas.ripe.net/api/v2/measurements/{msm}/", timeout=60
            )
            response.raise_for_status()
            known[str(msm)] = AnchorLabel(response.json())

    SaveMeta(meta)
    return {msm: known[str(msm)] for msm in TRACE}


def GetProbeInfo(probes, refresh=False):
    """Country code and AS of each probe, from the RIPE Atlas probe API."""

    meta = LoadMeta()
    known = meta["probes"]

    missing = [p for p in probes if refresh or str(p) not in known]
    if missing:
        response = requests.get(
            "https://atlas.ripe.net/api/v2/probes/",
            params={"id__in": ",".join(map(str, missing))},
            timeout=60,
        )
        response.raise_for_status()

        for probe in response.json().get("results", []):
            known[str(probe["id"])] = {
                "cc": probe.get("country_code", ""),
                "asn": probe.get("asn_v4"),
            }

        SaveMeta(meta)

    return {probe: known.get(str(probe), {}) for probe in probes}


def OriginCode(group, info):
    """Country code shared by the probes of one group (`SG`, `FR`)."""

    codes = collections.Counter(info.get(probe, {}).get("cc", "") for probe in group)
    codes.pop("", None)

    return codes.most_common(1)[0][0] if codes else "??"


def GetResults(msm, prbs, refresh=False):
    """Get RIPE Atlas results, using local cache when available."""

    cache_file = CACHE_DIR / f"{msm}_{'-'.join(map(str, prbs))}_{START}_{STOP}.json"

    # Use cached results if available
    if cache_file.exists() and not refresh:
        print(f"Loading cache: {cache_file}")
        with cache_file.open("r") as f:
            return json.load(f)

    # Otherwise fetch from RIPE Atlas
    print(f"Downloading measurement {msm}, probes {prbs}...")

    response = requests.get(
        f"https://atlas.ripe.net/api/v2/measurements/{msm}/results/",
        params={
            "start": START,
            "stop": STOP,
            "probe_ids": ",".join(map(str, prbs)),
        },
        timeout=300,
    )
    response.raise_for_status()
    results = response.json()

    # Save results to cache
    with cache_file.open("w") as f:
        json.dump(results, f)

    print(f"Cached: {cache_file}")
    return results


def IsPublic(ip):
    """True for globally routable unicast addresses (skip LAN hops in traces)."""

    try:
        address = ipaddress.ip_address(ip)
    except ValueError:
        return False

    return not (
        address.is_private
        or address.is_loopback
        or address.is_link_local
        or address.is_reserved
        or address.is_multicast
        or address.is_unspecified
    )


def GetAsnMap(ips, refresh=False):
    """
    Resolve IP addresses to origin ASes with Team Cymru's bulk whois service.

    The service accepts a batch of addresses between `begin` and `end` markers
    and returns AS number, prefix, country and AS name per address, which keeps
    the whole run to a single query instead of one RIPEstat call per hop.

    Returns:
        ip -> {"asn": str|None, "cc": str, "name": str}
    """

    cache = {}
    if ASN_CACHE.exists() and not refresh:
        with ASN_CACHE.open("r") as f:
            cache = json.load(f)

    todo = sorted(ip for ip in set(ips) if IsPublic(ip) and ip not in cache)

    # Query in batches to keep each response well below the service limit
    for i in range(0, len(todo), 500):
        batch = todo[i : i + 500]
        query = "begin\nverbose\n" + "\n".join(batch) + "\nend\n"

        with socket.create_connection(("whois.cymru.com", 43), timeout=120) as sock:
            sock.sendall(query.encode())

            chunks = []
            while True:
                data = sock.recv(65536)
                if not data:
                    break
                chunks.append(data)

        for line in b"".join(chunks).decode(errors="replace").splitlines():
            fields = [field.strip() for field in line.split("|")]

            # Skip the banner and the column header
            if len(fields) < 7 or fields[0] == "AS":
                continue

            ip = fields[1]
            if ip not in batch:
                continue

            asn = None if fields[0] in ("NA", "") else fields[0]
            name = "" if fields[6] == "NA" else fields[6]

            cache[ip] = {"asn": asn, "cc": fields[3], "name": name}

        print(f"Resolved {len(batch)} addresses via Team Cymru")

    with ASN_CACHE.open("w") as f:
        json.dump(cache, f, indent=0, sort_keys=True)

    # Rebuild the AS -> metadata index
    ASN_INFO.clear()
    for entry in cache.values():
        if entry["asn"]:
            ASN_INFO.setdefault(
                entry["asn"], {"name": entry["name"], "cc": entry["cc"]}
            )

    return cache


def AsnFor(ip, asn_map):
    """Look up the origin AS of a hop address."""

    entry = asn_map.get(ip) if ip else None
    return entry["asn"] if entry else None


# Words in a registry name that only add noise to a label: the legal form
# ("LLC", "S.p.A."), the corporate wrapper ("Group", "Holdings") and the
# generic part of an operator name ("Communications", "Telecommunications").
GENERIC_WORDS = {
    "ab",
    "ag",
    "as",
    "association",
    "b",
    "bv",
    "co",
    "communications",
    "company",
    "corporation",
    "gmbh",
    "group",
    "holdings",
    "inc",
    "international",
    "limited",
    "llc",
    "ltd",
    "net",
    "network",
    "nv",
    "parent",
    "pjsc",
    "pty",
    "sa",
    "sas",
    "services",
    "spa",
    "telecommunications",
    "v",
}

# Registry handles that mark the end of an AS name ("ACL-AS-AP" -> "ACL")
HANDLE_SUFFIX = re.compile(r"-(AS-AP|AS-INT|INT-AS|ASN|AS)$")


def AsName(asn):
    """Operator name of an AS, cleaned up for a table cell or an axis label."""

    full = ASN_INFO.get(str(asn), {}).get("name", "")
    if not full:
        return ""

    # "SEABONE-NET - TELECOM ITALIA SPARKLE S.p.A., IT" -> "TELECOM ITALIA SPARKLE"
    name = full.split(" - ", 1)[-1].split(",")[0]
    if name.strip().upper() in ("N/A", "NA"):
        name = ""
    name = re.sub(r"\(.*?\)", "", name).replace("_", " ")

    tokens = [
        token
        for token in name.split()
        if re.sub(r"[^a-z]", "", token.lower()) not in GENERIC_WORDS
    ]
    name = " ".join(tokens).strip(" ,.-")

    # Some entries only carry "N/A"; fall back to the registry handle
    if not name:
        name = HANDLE_SUFFIX.sub("", full.split(" - ")[0]).replace("-", " ")

    if name.isupper() and (len(name) > 4 or " " in name):
        name = name.title()

    return name


def Shorten(text, limit=26):
    """Cut a label at a word boundary so figure axes stay readable."""

    if len(text) <= limit:
        return text

    cut = text[:limit]
    if " " in cut:
        cut = cut.rsplit(" ", 1)[0]

    return cut.rstrip(" ,.-") + "…"


def AsLabel(asn, limit=None):
    """`6762 Telecom Italia Sparkle` style label, or the bare AS number."""

    name = AsName(asn)
    if name and limit:
        name = Shorten(name, limit)

    return f"{asn} {name}".strip()


def TraceHops(result, asn_map):
    """
    Turn one RIPE Atlas traceroute result into hops, an AS path and a reach flag.

    Returns:
        hops: [{"hop": int, "ip": str, "asn": str|None, "rtt": float|None}]
        path: tuple of AS numbers, consecutive duplicates collapsed
        reached: whether the destination address answered
    """

    hops = []
    reached = False
    destination = result.get("dst_addr")

    for entry in result.get("result", []):
        responses = entry.get("result", [])
        ips = [r["from"] for r in responses if r.get("from")]

        if destination and destination in ips:
            reached = True

        # Prefer the first globally routable address of the hop; fall back to
        # the first address when the hop only shows LAN or unknown space
        ip = next((candidate for candidate in ips if IsPublic(candidate)), None)
        if ip is None and ips:
            ip = ips[0]

        rtts = [r["rtt"] for r in responses if "rtt" in r]

        hops.append(
            {
                "hop": entry.get("hop"),
                "ip": ip,
                "asn": AsnFor(ip, asn_map),
                "rtt": min(rtts) if rtts else None,
            }
        )

    path = []
    for hop in hops:
        if hop["asn"] and (not path or path[-1] != hop["asn"]):
            path.append(hop["asn"])

    return hops, tuple(path), reached


def IsShortcut(edge, baseline):
    """
    True when an edge skips over one or more baseline ASes.

    A traceroute that loses one hop (ICMP rate limiting, a router that stops
    answering) turns `a -> b -> c` into `a -> c`. That shortcut is a visibility
    artefact, not a routing change, so it must not count as a new adjacency.
    """

    source, target = edge

    try:
        start = baseline.index(source)
        end = baseline.index(target, start + 1)
    except ValueError:
        return False

    return end > start + 1


def SameRoute(observed, baseline):
    """
    True when two AS paths describe the same route.

    The observed path may hide hops (shortcuts along the baseline path) or show
    fewer repetitions of an AS, but it must not introduce an AS or an adjacency
    that the baseline route does not contain.
    """

    if not observed or not baseline:
        return False

    if set(observed) - set(baseline):
        return False

    baseline_edges = set(itertools.pairwise(baseline))

    for edge in itertools.pairwise(observed):
        if edge in baseline_edges:
            continue
        if not IsShortcut(edge, baseline):
            return False

    return True


def CommonPrefix(left, right):
    """Length of the shared leading segment of two AS paths."""

    length = 0
    for a, b in zip(left, right):
        if a != b:
            break
        length += 1
    return length


def TraceSamples(results, asn_map):
    """Normalise raw traceroute results into one record per trace."""

    samples = []

    for x in sorted(results, key=lambda y: y["timestamp"]):
        hops, path, reached = TraceHops(x, asn_map)

        samples.append(
            {
                "timestamp": x["timestamp"],
                "path": path,
                "reached": reached,
                "hops": sum(1 for hop in hops if hop["ip"]),
                "rtt": hops[-1]["rtt"] if reached and hops else None,
            }
        )

    return samples


def AnalysePaths(results, asn_map, anchor, probe, origin):
    """
    Compare the AS path of one (anchor, probe) pair before and after the fault.

    The pre-fault window is reduced to a set of baseline route variants (every
    path seen for at least REF_SUPPORT of the traces), so that ordinary
    multipath and load-balancer churn is not mistaken for a re-route. A trace
    is off-baseline when its AS path matches none of those variants.

    Returns:
        dict with the pair's baseline, post-fault route, change timing,
        change magnitude and a per-trace timeline.
    """

    samples = TraceSamples(results, asn_map)
    if not samples:
        return None

    pre = [s for s in samples if s["timestamp"] < EVENT and s["path"] and s["reached"]]
    post = [s for s in samples if s["timestamp"] >= EVENT]

    if not pre or not post:
        print(f"Warning: incomplete window for {anchor} / probe {probe}")
        return None

    # Baseline route variants and the dominant one
    counts = collections.Counter(s["path"] for s in pre)
    variants = {path for path, n in counts.items() if n / len(pre) >= REF_SUPPORT}
    baseline_path, baseline_n = counts.most_common(1)[0]

    if not variants:
        variants = {baseline_path}

    variant_list = sorted(variants)

    def State(sample):
        if not sample["path"]:
            return "no-data"
        if not sample["reached"]:
            return "incomplete"
        on_baseline = any(
            SameRoute(sample["path"], variant) for variant in variant_list
        )
        return "baseline" if on_baseline else "off"

    timeline = [(s["timestamp"], State(s), s["path"]) for s in samples]

    # Only traces that produced a usable path can break or continue a run
    valid = [(t, state) for t, state, _ in timeline if state in ("baseline", "off")]

    first_change = None
    for i in range(len(valid)):
        timestamp, state = valid[i]
        if timestamp < EVENT or state != "off":
            continue
        window = valid[i : i + MIN_SUSTAIN]
        if len(window) == MIN_SUSTAIN and all(s == "off" for _, s in window):
            first_change = timestamp
            break

    first_return = None
    if first_change:
        for i in range(len(valid)):
            timestamp, state = valid[i]
            if timestamp <= first_change or state != "baseline":
                continue
            window = valid[i : i + MIN_SUSTAIN]
            if len(window) == MIN_SUSTAIN and all(s == "baseline" for _, s in window):
                first_return = timestamp
                break

    post_valid = [
        (t, state)
        for t, state, _ in timeline
        if t >= EVENT and state in ("baseline", "off")
    ]
    frac_off = (
        sum(1 for _, state in post_valid if state == "off") / len(post_valid)
        if post_valid
        else 0.0
    )

    displaced = first_change is not None and frac_off >= MIN_EFFECT
    transient = first_change is not None and not displaced

    # Where the pair settled: the dominant off-baseline route when displaced,
    # otherwise the dominant post-fault route
    post_paths = collections.Counter(
        s["path"] for s in post if s["path"] and s["reached"]
    )
    if displaced:
        off_paths = collections.Counter(
            path for t, state, path in timeline if t >= EVENT and state == "off"
        )
        settled_path = (
            off_paths.most_common(1)[0][0]
            if off_paths
            else post_paths.most_common(1)[0][0]
        )
    else:
        settled_path = post_paths.most_common(1)[0][0] if post_paths else baseline_path

    shared = CommonPrefix(baseline_path, settled_path)

    # The AS that hands traffic to the anchor's own network, before and after
    landing_before = baseline_path[-2] if len(baseline_path) > 1 else None
    landing_after = settled_path[-2] if len(settled_path) > 1 else None

    added = [asn for asn in settled_path if asn not in baseline_path]
    removed = [asn for asn in baseline_path if asn not in settled_path]

    pre_rtts = [s["rtt"] for s in pre if s["rtt"]]
    post_rtts = [s["rtt"] for s in post if s["rtt"]]

    return {
        "anchor": anchor,
        "probe": probe,
        "origin": origin,
        "n_traces": len(samples),
        "coverage": len(samples) / ((STOP - START) / 900),
        "n_variants": len(variants),
        "baseline_share": baseline_n / len(pre),
        "baseline_path": baseline_path,
        "settled_path": settled_path,
        "displaced": displaced,
        "transient": transient,
        "frac_off": frac_off,
        "first_change": first_change,
        "first_return": first_return,
        "delay_h": (first_change - EVENT) / 3600 if first_change is not None else None,
        "shared_prefix": shared,
        "divergence_asn": baseline_path[shared - 1] if shared else None,
        "landing_before": landing_before,
        "landing_after": landing_after,
        "added": added,
        "removed": removed,
        "hops_pre": statistics.median([s["hops"] for s in pre]),
        "hops_post": statistics.median([s["hops"] for s in post]),
        "rtt_pre": statistics.median(pre_rtts) if pre_rtts else None,
        "rtt_post": statistics.median(post_rtts) if post_rtts else None,
        "timeline": timeline,
    }


def TransitShift(pairs):
    """
    Count, per transit AS, the displaced pairs whose path gained or lost it.

    This cross-pair aggregation is used by the transit table and the transit figure.
    """

    gained = collections.Counter()
    lost = collections.Counter()

    for pair in pairs:
        if not pair["displaced"]:
            continue
        gained.update(set(pair["added"]))
        lost.update(set(pair["removed"]))

    return gained, lost


def WritePairTable(pairs, path):
    """One row per pair: baseline route, post-fault route and what changed."""

    columns = [
        ("anchor", "anchor"),
        ("probe", "probe"),
        ("origin", "origin"),
        ("displaced", "rerouted"),
        ("transient", "transient"),
        ("n_traces", "traces"),
        ("coverage", "trace_coverage"),
        ("n_variants", "baseline_variants"),
        ("baseline_share", "baseline_share"),
        ("baseline_path", "baseline_as_path"),
        ("settled_path", "post_as_path"),
        ("divergence_asn", "last_common_asn"),
        ("landing_before", "landing_asn_before"),
        ("landing_after", "landing_asn_after"),
        ("added", "asns_added"),
        ("removed", "asns_removed"),
        ("first_change", "first_change_utc"),
        ("delay_h", "delay_h"),
        ("first_return", "first_return_utc"),
        ("frac_off", "share_off_baseline"),
        ("hops_pre", "hops_pre"),
        ("hops_post", "hops_post"),
        ("rtt_pre", "trace_rtt_pre_ms"),
        ("rtt_post", "trace_rtt_post_ms"),
    ]

    with path.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow([header for _, header in columns])

        for pair in sorted(pairs, key=lambda p: (p["anchor"], p["origin"], p["probe"])):
            row = []
            for key, _ in columns:
                value = pair.get(key, "")
                if key in ("first_change", "first_return"):
                    value = (
                        dt.datetime.fromtimestamp(value, U).strftime("%Y-%m-%d %H:%M")
                        if value
                        else ""
                    )
                elif key in ("baseline_path", "settled_path", "added", "removed"):
                    value = " ".join(value)
                elif isinstance(value, float):
                    value = f"{value:.3f}"
                row.append(value)
            writer.writerow(row)


def WriteTimelineTable(pairs, path):
    """One row per trace: the AS path and whether it was on the baseline."""

    with path.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            ["anchor", "probe", "origin", "timestamp_utc", "state", "as_path"]
        )

        for pair in pairs:
            for timestamp, state, as_path in pair["timeline"]:
                writer.writerow(
                    [
                        pair["anchor"],
                        pair["probe"],
                        pair["origin"],
                        dt.datetime.fromtimestamp(timestamp, U).strftime(
                            "%Y-%m-%d %H:%M"
                        ),
                        state,
                        " ".join(as_path),
                    ]
                )


def WriteTransitTable(gained, lost, path):
    """Which transit ASes gained and lost pairs after the fault."""

    asns = set(gained) | set(lost)

    with path.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["asn", "as_name", "registry_cc", "pairs_gained", "pairs_lost"])

        for asn in sorted(asns, key=lambda a: (-gained[a], -lost[a], int(a))):
            writer.writerow(
                [
                    asn,
                    AsName(asn),
                    ASN_INFO.get(str(asn), {}).get("cc", ""),
                    gained[asn],
                    lost[asn],
                ]
            )


def HourlyShareOff(pairs, selected):
    """
    Share of traces that were off their baseline route, per hour.
    """

    counts = collections.defaultdict(lambda: [0, 0])

    for pair in pairs:
        if not selected(pair):
            continue
        for timestamp, state, _ in pair["timeline"]:
            if state in ("baseline", "off"):
                hour = timestamp // 3600 * 3600
                counts[hour][1] += 1
                counts[hour][0] += state == "off"

    hours = sorted(counts)

    return (
        [dt.datetime.fromtimestamp(t, U) for t in hours],
        [100 * counts[t][0] / counts[t][1] for t in hours],
    )


def PlotRouteTimeline(pairs, path):
    """
    Route state per pair over time, with the share of off-baseline pairs above.

    The heatmap shows who re-routed and when; the top panel answers how much of
    the measured mesh was off its baseline route, overall and per origin.
    """

    order = sorted(pairs, key=lambda p: (p["anchor"], p["origin"], p["probe"]))
    bins = list(range(START, STOP + 900, 900))
    index = {t: i for i, t in enumerate(bins)}

    states = {"baseline": 0, "off": 1, "incomplete": 2, "no-data": 2}
    grid = np.full((len(order), len(bins)), np.nan)

    for row, pair in enumerate(order):
        for timestamp, state, _ in pair["timeline"]:
            column = index.get(timestamp // 900 * 900)
            if column is not None:
                grid[row, column] = states[state]

    fig, (top, heat) = plt.subplots(
        2,
        1,
        figsize=(13, 9),
        sharex=True,
        gridspec_kw={"height_ratios": [1, 2.6]},
    )

    # Top panel: share of pairs off their baseline route, overall and per origin
    times, share = HourlyShareOff(pairs, lambda pair: True)
    top.plot(times, share, color="#444444", lw=2.2, label="All pairs")

    colours = plt.get_cmap("tab10")
    for i, origin in enumerate(sorted({p["origin"] for p in order})):
        times, share = HourlyShareOff(order, lambda pair, o=origin: pair["origin"] == o)
        top.plot(times, share, color=colours(i), lw=1.4, label=f"{origin} probes")

    top.set_ylabel("Pairs off baseline (%)")
    top.set_ylim(-3, 103)
    top.grid(alpha=0.3)
    top.legend(fontsize=8, loc="upper left", ncol=3)

    # Heatmap
    cmap = ListedColormap(["#c7e9c0", "#d7301f", "#d9d9d9"])
    cmap.set_bad("white")
    heat.imshow(
        grid,
        aspect="auto",
        cmap=cmap,
        vmin=-0.5,
        vmax=2.5,
        interpolation="nearest",
        extent=[
            md.date2num(dt.datetime.fromtimestamp(START, U)),
            md.date2num(dt.datetime.fromtimestamp(STOP, U)),
            len(order) - 0.5,
            -0.5,
        ],
    )

    labels = [f"{p['anchor'].split()[0]} · {p['origin']} {p['probe']}" for p in order]
    heat.set_yticks(range(len(order)))
    heat.set_yticklabels(labels, fontsize=7)

    # Separate the anchors visually
    previous = None
    for row, pair in enumerate(order):
        if previous and pair["anchor"] != previous:
            heat.axhline(row - 0.5, color="black", lw=1.1)
        previous = pair["anchor"]

    for ax in (top, heat):
        ax.axvline(dt.datetime.fromtimestamp(EVENT, U), color="red", ls="--", lw=1)

    heat.xaxis.set_major_formatter(md.DateFormatter("%d %b"))
    heat.set_xlabel("Time (UTC)")
    heat.set_title("Route state per probe–anchor pair (15-minute traces)", fontsize=10)

    heat.legend(
        handles=[
            Patch(facecolor="#c7e9c0", label="On baseline route"),
            Patch(facecolor="#d7301f", label="Off baseline route"),
            Patch(facecolor="#d9d9d9", label="Trace did not reach anchor"),
            Patch(facecolor="white", edgecolor="#999999", label="No trace"),
        ],
        fontsize=8,
        loc="upper left",
        bbox_to_anchor=(1.005, 1),
        frameon=False,
    )

    fig.suptitle(
        "Route changes to Pakistani anchors around the SMW5 fault "
        "(red line = 18 Nov 2026 13:00 UTC)"
    )
    fig.tight_layout()
    fig.savefig(path, dpi=150, bbox_inches="tight")
    plt.close(fig)


def PlotPathChanges(pairs, path):
    """
    Baseline and post-fault AS paths side by side for every displaced pair.

    Each pair gets two strips: the dominant pre-fault path on top and the route
    it settled on after the fault below, so the inserted and removed transit
    ASes are visible hop by hop.
    """

    changed = sorted(
        [p for p in pairs if p["displaced"]],
        key=lambda p: (p["anchor"], p["origin"], p["probe"]),
    )
    if not changed:
        return

    asns = sorted(
        {asn for p in changed for asn in p["baseline_path"] + p["settled_path"]}
    )
    palette = plt.get_cmap("tab20")
    colour = {asn: palette(i % 20) for i, asn in enumerate(asns)}

    row_height = 2.0
    fig, ax = plt.subplots(figsize=(12, 0.5 * row_height * len(changed) + 1.8))

    ticks, labels = [], []

    for row, pair in enumerate(changed):
        # Draw the first pair at the top of the figure
        base = (len(changed) - 1 - row) * row_height

        if row % 2 == 0:
            ax.axhspan(base - 0.15, base + 1.85, color="#f4f4f4", zorder=0)

        for offset, sequence, tag in (
            (0.95, pair["baseline_path"], "pre"),
            (0.15, pair["settled_path"], "post"),
        ):
            for position, asn in enumerate(sequence):
                ax.add_patch(
                    Rectangle(
                        (position, base + offset),
                        0.94,
                        0.62,
                        facecolor=colour[asn],
                        edgecolor="white",
                        lw=0.6,
                    )
                )
                if len(sequence) <= 14:
                    ax.text(
                        position + 0.47,
                        base + offset + 0.31,
                        str(asn),
                        ha="center",
                        va="center",
                        fontsize=5.5,
                        color="black",
                    )

            ax.text(
                len(sequence) + 0.15,
                base + offset + 0.31,
                tag,
                va="center",
                fontsize=6,
                color="#666666",
            )

        # Mark where the post-fault route leaves the baseline route
        if pair["shared_prefix"]:
            ax.plot(
                [pair["shared_prefix"] - 0.03, pair["shared_prefix"] - 0.03],
                [base + 0.1, base + 1.62],
                color="black",
                ls=":",
                lw=0.8,
            )

        ticks.append(base + 0.85)
        labels.append(f"{pair['anchor'].split()[0]} · {pair['origin']} {pair['probe']}")

    longest = max(len(p["baseline_path"]) for p in changed)
    longest = max(longest, max(len(p["settled_path"]) for p in changed))

    ax.set_yticks(ticks)
    ax.set_yticklabels(labels, fontsize=7)
    ax.set_xlim(-0.1, longest + 1.4)
    ax.set_ylim(-0.2, len(changed) * row_height + 0.2)
    ax.set_xlabel("Hop index (AS-level, LAN and unknown hops removed)")
    ax.set_title(
        "AS paths before (pre) and after (post) the SMW5 fault, displaced pairs only; "
        "dotted line = end of the shared prefix, where the paths diverge"
    )
    ax.grid(axis="x", alpha=0.25)

    for spine in ("top", "right", "left"):
        ax.spines[spine].set_visible(False)

    handles = [Patch(facecolor=colour[asn], label=AsLabel(asn, 30)) for asn in asns]
    ax.legend(
        handles=handles,
        fontsize=6.5,
        loc="upper left",
        bbox_to_anchor=(1.005, 1),
        frameon=False,
        title="AS",
        title_fontsize=7,
    )

    fig.tight_layout()
    fig.savefig(path, dpi=150, bbox_inches="tight")
    plt.close(fig)


def PlotTransitShift(gained, lost, path):
    """Which transit ASes gained and lost pairs."""

    asns = set(gained) | set(lost)
    if not asns:
        return

    ordered = sorted(asns, key=lambda a: (gained[a] - lost[a], int(a)))
    up = [gained[a] for a in ordered]
    down = [-lost[a] for a in ordered]

    fig, ax = plt.subplots(figsize=(9, 0.42 * len(ordered) + 1.6))
    positions = np.arange(len(ordered))

    ax.barh(positions, up, color="#2ca25f", label="Appears after the fault")
    ax.barh(positions, down, color="#de2d26", label="Disappears after the fault")

    for position, (gain, loss) in enumerate(zip(up, down)):
        if gain:
            ax.text(gain + 0.1, position, str(gain), va="center", fontsize=7)
        if loss:
            ax.text(
                loss - 0.1, position, str(-loss), va="center", ha="right", fontsize=7
            )

    ax.set_yticks(positions)
    ax.set_yticklabels([AsLabel(asn, 26) for asn in ordered], fontsize=8)
    ax.axvline(0, color="black", lw=0.8)
    ax.set_xlabel("Number of displaced probe–anchor pairs")
    ax.set_title("Transit ASes added to and removed from the paths after the fault")
    ax.grid(axis="x", alpha=0.3)
    ax.legend(fontsize=8, loc="lower right")

    for spine in ("top", "right"):
        ax.spines[spine].set_visible(False)

    fig.tight_layout()
    fig.savefig(path, dpi=150, bbox_inches="tight")
    plt.close(fig)


def CheckRerouting(refresh=False):
    """Measure how much of the mesh was re-routed and where it went."""

    labels = GetAnchorLabels(refresh=refresh)
    probe_info = GetProbeInfo(
        [probe for group in PROBES for probe in group], refresh=refresh
    )
    origins = {tuple(group): OriginCode(group, probe_info) for group in PROBES}

    # Resolve every hop address of every trace in one bulk query
    traces = {}
    hop_ips = set()

    for msm in TRACE:
        for group in PROBES:
            results = GetResults(msm, group, refresh=refresh)
            traces[(msm, tuple(group))] = results

            for x in results:
                for entry in x.get("result", []):
                    for response in entry.get("result", []):
                        if response.get("from"):
                            hop_ips.add(response["from"])

    asn_map = GetAsnMap(hop_ips, refresh=refresh)

    # Analyse every pair
    pairs = []

    for (msm, group), results in traces.items():
        for probe in group:
            subset = [x for x in results if x["prb_id"] == probe]
            pair = AnalysePaths(subset, asn_map, labels[msm], probe, origins[group])

            if pair is not None:
                pairs.append(pair)

    gained, lost = TransitShift(pairs)

    WritePairTable(pairs, Path("mesh_reroute_pairs.csv"))
    WriteTimelineTable(pairs, Path("mesh_route_timeline.csv"))
    WriteTransitTable(gained, lost, Path("mesh_transit_shift.csv"))

    PlotRouteTimeline(pairs, "mesh_route_timeline.png")
    PlotPathChanges(pairs, "mesh_path_changes.png")
    PlotTransitShift(gained, lost, "mesh_transit_shift.png")

    # Console summary: the headline numbers, not just the file names
    displaced = [p for p in pairs if p["displaced"]]
    delays = [p["delay_h"] for p in displaced if p["delay_h"] is not None]

    print()
    print(f"Displaced pairs: {len(displaced)}/{len(pairs)}")
    if delays:
        print(f"Median change after onset: {statistics.median(delays):+.1f} h")

    if gained:
        print(
            "Transit ASes added: "
            + ", ".join(f"{AsLabel(asn, 26)} ({n})" for asn, n in gained.most_common(6))
        )
    if lost:
        print(
            "Transit ASes removed: "
            + ", ".join(f"{AsLabel(asn, 26)} ({n})" for asn, n in lost.most_common(6))
        )


def main():
    parser = argparse.ArgumentParser(
        description="Re-routing of the anchoring mesh towards Pakistani anchors (SMW5)."
    )
    parser.add_argument(
        "--refresh",
        action="store_true",
        help="ignore ripe_atlas_cache/ and download the measurements again",
    )
    args = parser.parse_args()

    CheckRerouting(refresh=args.refresh)
    print("Finished")


if __name__ == "__main__":
    main()
