"""
National reachability of web services, measured from RIPE Atlas vantage points.

Builds a fixed list of websites, and for one country (optionally for a region inside
it), asks every connected Atlas probe and anchor there to resolve each site,
ping it, traceroute to it and complete a TLS handshake with it. Reports what
each vantage point could and could not reach. The list has two halves of equal
size: the most popular global sites that are *not* served from inside the
country, and the most popular sites that *are* served from inside it. Hosting is
decided by resolving the domain and looking up the country of the origin AS of
the address, so a .com site hosted in the country is classified as local and a
.uk site behind a foreign CDN is not.

Measurements are one-off: one campaign is one sweep. Nothing is created on RIPE
Atlas unless --execute is given; without it the script reuses a campaign it made
earlier for the same country, region and site list. The same measurements are also
run from a global baseline to determine whether a site is reachable at all.
Campaigns are recorded in reachability_campaigns.json so that a later run can
attach to the same measurements instead of initiating new ones.

Creates the following files:

    reachability_matrix.csv      one row per website and vantage point
    reachability_summary.csv     one row per website
    reachability_categories.csv  one row per category and role
    reachability_coverage.csv    one row per vantage point
    reachability_paths.csv       one row per website and vantage point with a trace
    reachability_heatmap.png     TLS success per website and vantage point
    reachability_latency.png     DNS, ICMP and handshake time per category and role
    reachability_paths.png       how much of the path is abroad, and who carries it

Example usage:

    python3 test_national_reachability.py --country PK --per-category 10
    python3 test_national_reachability.py --country PK --per-category 10 --execute
    python3 test_national_reachability.py --country PK --region Lahore --radius-km 50
    python3 test_national_reachability.py --country PK --baseline-probes 40
    python3 test_national_reachability.py --list-campaigns
"""

import argparse
import base64
import collections
import concurrent.futures
import csv
import datetime as dt
import difflib
import hashlib
import io
import ipaddress
import json
import random
import socket
import statistics
import struct
import time
import zipfile
from pathlib import Path

import matplotlib
import requests

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch
from matplotlib.ticker import NullFormatter

U = dt.UTC
ATLAS = "https://atlas.ripe.net/api/v2"

# Credit cost of one result, from the RIPE Atlas credit model.
UNIT_COST = {"dns": 10, "ping": 3, "traceroute": 30, "sslcert": 10}
ONE_OFF_FACTOR = 2  # one-off results costs twice as much.

CACHE_DIR = Path("ripe_atlas_cache")
CACHE_DIR.mkdir(exist_ok=True)
PROBE_CACHE = CACHE_DIR / "probes_{}.json"
WORLD_CACHE = CACHE_DIR / "probes_world.json"
GEONAME_CACHE = CACHE_DIR / "geonames_{}.json"
TRANCO_CACHE = CACHE_DIR / "tranco_{}.csv"
DNS_CACHE = CACHE_DIR / "site_dns.json"
ASN_CACHE = CACHE_DIR / "asn_map.json"
STATE_FILE = Path("reachability_campaigns.json")


# --------------------------------------------------------------------------
# Small helpers
# --------------------------------------------------------------------------


def LoadJson(path, default):
    """Read a JSON file, returning `default` when it does not exist yet."""

    if Path(path).exists():
        with Path(path).open("r") as f:
            return json.load(f)

    return default


def SaveJson(path, data):
    """Write sorted JSON to file."""

    with Path(path).open("w") as f:
        json.dump(data, f, indent=0, sort_keys=True)


def Haversine(lat1, lon1, lat2, lon2):
    """
    Great-circle distance in kilometres.
    https://en.wikipedia.org/wiki/Haversine_formula
    """

    radius = 6371.0
    phi = np.radians
    dlat = phi(lat2 - lat1)
    dlon = phi(lon2 - lon1)
    a = (
        np.sin(dlat / 2) ** 2
        + np.cos(phi(lat1)) * np.cos(phi(lat2)) * np.sin(dlon / 2) ** 2
    )

    return float(2 * radius * np.arcsin(np.sqrt(a)))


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


def HttpGet(path, params=None, key=None, timeout=120, tries=3):
    """GET against the Atlas API with retries."""

    url = path if path.startswith("http") else f"{ATLAS}{path}"
    headers = {}
    if key:
        headers["Authorization"] = f"Key {key}"

    last = None
    for attempt in range(tries):
        try:
            response = requests.get(
                url, params=params, headers=headers, timeout=timeout
            )
            if response.status_code == 429:  # Handle case of too many requests
                time.sleep(5 * (attempt + 1))
                continue
            response.raise_for_status()
            return response.json()
        except requests.RequestException as exc:
            last = exc
            time.sleep(2 * (attempt + 1))

    raise RuntimeError(f"GET {url} failed after {tries} attempts: {last}")


def HttpPost(path, payload, key, timeout=120, tries=3):
    """POST a measurement definition set to Atlas, with retries on 5xx/429."""

    url = path if path.startswith("http") else f"{ATLAS}{path}"
    headers = {"Authorization": f"Key {key}"}

    last = None
    for attempt in range(tries):
        try:
            response = requests.post(
                url, json=payload, headers=headers, timeout=timeout
            )
            if response.status_code in (429, 500, 502, 503, 504):
                last = f"{response.status_code}: {response.text[:300]}"
                time.sleep(5 * (attempt + 1))
                continue
            if response.status_code >= 400:
                raise RuntimeError(
                    f"POST {url} -> {response.status_code}: {response.text[:500]}"
                )
            return response.json()
        except requests.RequestException as exc:
            last = exc
            time.sleep(3 * (attempt + 1))

    raise RuntimeError(f"POST {url} failed after {tries} attempts: {last}")


def ReadEnv(path):
    """
    Minimal .env reader.

    Lines of the form KEY=VALUE. A value already present in the process
    environment is used instead.
    """

    env = {}
    path = Path(path)
    if not path.exists():
        return env

    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        name, _, value = line.partition("=")
        value = value.strip()
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        env[name.strip()] = value

    return env


def Chunks(items, size):
    """Yield consecutive slices of at most `size` items."""

    for start in range(0, len(items), size):
        yield items[start : start + size]


# --------------------------------------------------------------------------
# Vantage points
# --------------------------------------------------------------------------


def FetchProbes(country, refresh=False):
    """All Atlas probes registered in a country, from cache when possible."""

    cache = Path(str(PROBE_CACHE).format(country))
    if cache.exists() and not refresh:
        return LoadJson(cache, [])

    probes = []
    url, params = f"{ATLAS}/probes/", {"country_code": country, "page_size": 500}
    while url:
        page = HttpGet(url, params=params)
        probes.extend(page.get("results", []))
        url = page.get("next")
        params = None

    SaveJson(cache, probes)
    print(f"Fetched {len(probes)} probes registered in {country}")

    return probes


def ProbeTags(probe):
    """Tag slugs of a probe, whether the API returned dicts or plain strings."""

    tags = []
    for tag in probe.get("tags", []) or []:
        tags.append(tag.get("slug") if isinstance(tag, dict) else str(tag))

    return tags


def SelectProbes(probes, region, max_probes, seed, country=None):
    """
    Connected probes and anchors inside the target area.

    A region keeps only probes within its radius. When more probes qualify than
    `max_probes`, a seeded sample is taken so that repeated runs with the same
    seed pick the same vantage points.
    """

    usable = [p for p in probes if p.get("status", {}).get("id") == 1]

    if region:
        inside = []
        for probe in usable:
            point = probe.get("geometry", {}).get("coordinates") or []
            if len(point) < 2:
                continue
            distance = Haversine(region["lat"], region["lon"], point[1], point[0])
            if distance <= region["radius_km"]:
                inside.append(probe)
        usable = inside

    usable.sort(key=lambda p: p["id"])

    if max_probes and len(usable) > max_probes:
        rng = random.Random(seed)
        usable = sorted(rng.sample(usable, max_probes), key=lambda p: p["id"])

    selected = []
    for probe in usable:
        point = probe.get("geometry", {}).get("coordinates") or [None, None]
        selected.append(
            {
                "id": probe["id"],
                "asn": probe.get("asn_v4"),
                "is_anchor": bool(probe.get("is_anchor")),
                "lat": point[1],
                "lon": point[0],
                "tags": ProbeTags(probe),
                "role": "target",
                "country": probe.get("country_code", country),
            }
        )

    return selected


def FetchWorldProbes(refresh=False):
    """
    Every connected probe worldwide, from cache when possible.

    Only the fields needed to draw a baseline are requested, which keeps the
    response small enough to cache as one file (~16k probes).
    """

    if WORLD_CACHE.exists() and not refresh:
        return LoadJson(WORLD_CACHE, [])

    probes = []
    url = f"{ATLAS}/probes/"
    params = {
        "status": 1,
        "fields": "id,country_code,asn_v4,status,is_anchor,tags",
        "page_size": 500,
    }
    while url:
        page = HttpGet(url, params=params, timeout=180)
        probes.extend(page.get("results", []))
        url = page.get("next")
        params = None

    # Tags are the bulk of the response and only the stability flag is used, so
    # the cache keeps a compact record (under 2 MB) rather than the raw objects.
    compact = []
    for probe in probes:
        status = probe.get("status") or {}
        compact.append(
            {
                "id": probe["id"],
                "country_code": probe.get("country_code"),
                "asn_v4": probe.get("asn_v4"),
                "status": {"id": status.get("id")},
                "is_anchor": bool(probe.get("is_anchor")),
                "stable_30d": "system-ipv4-stable-30d" in ProbeTags(probe),
            }
        )

    SaveJson(WORLD_CACHE, compact)
    print(f"Fetched {len(compact)} connected probes worldwide")

    return compact


def SelectBaselineProbes(probes, country, count, seed):
    """
    A deterministic baseline: `count` probes outside the target country.

    Countries are visited in a seeded order and one probe is taken from each
    per round, so a baseline of 18 covers 18 countries instead of 18 probes in
    the three countries that happen to host most Atlas probes. Inside a country
    the order prefers stable probes and then distinct ASes, both decided by a
    hash of the seed.
    """

    if count <= 0:
        return []

    eligible = [
        probe
        for probe in probes
        if probe.get("country_code")
        and probe["country_code"].upper() != country
        and probe.get("status", {}).get("id") == 1
    ]
    stable = [
        probe
        for probe in eligible
        if probe.get("stable_30d") or "system-ipv4-stable-30d" in ProbeTags(probe)
    ]
    frame = stable if len(stable) >= count else eligible

    def digest(text):
        return hashlib.sha256(f"{seed}:{text}".encode()).hexdigest()

    by_country = collections.defaultdict(list)
    for probe in frame:
        by_country[probe["country_code"].upper()].append(probe)

    # Within a country: ASes in seeded order, then probes in seeded order, so
    # the second probe of a country is normally in a different network.
    for code in by_country:
        by_country[code].sort(
            key=lambda p: (digest(f"asn:{p.get('asn_v4')}"), digest(p["id"]))
        )

    order = sorted(by_country)
    random.Random(seed).shuffle(order)

    chosen, round_index = [], 0
    while len(chosen) < count and any(
        len(by_country[code]) > round_index for code in order
    ):
        for code in order:
            if len(chosen) >= count:
                break
            if len(by_country[code]) > round_index:
                chosen.append(by_country[code][round_index])
        round_index += 1

    selected = []
    for probe in chosen:
        selected.append(
            {
                "id": probe["id"],
                "asn": probe.get("asn_v4"),
                "is_anchor": bool(probe.get("is_anchor")),
                "lat": None,
                "lon": None,
                "tags": ProbeTags(probe),
                "role": "baseline",
                "country": probe["country_code"].upper(),
            }
        )

    return selected


def LoadGazetteer(country, refresh=False):
    """
    City coordinates for one country, from the GeoNames `cities15000` dump.

    The dump is a 3 MB zip; only the rows of the requested country are kept, so
    later runs read a small JSON file instead of the full table. Names are
    keyed in lower case, and where a name repeats the most populous city wins.
    """

    cache = Path(str(GEONAME_CACHE).format(country))
    if cache.exists() and not refresh:
        return LoadJson(cache, {})

    response = requests.get(
        "https://download.geonames.org/export/dump/cities15000.zip", timeout=300
    )
    response.raise_for_status()

    with zipfile.ZipFile(io.BytesIO(response.content)) as archive:
        text = archive.read("cities15000.txt").decode("utf-8", errors="replace")

    cities = {}
    for line in text.splitlines():
        fields = line.split("\t")
        if len(fields) < 15 or fields[8] != country:
            continue
        try:
            entry = {
                "name": fields[1],
                "lat": float(fields[4]),
                "lon": float(fields[5]),
                "population": int(fields[14] or 0),
            }
        except ValueError:
            continue
        key = fields[1].lower()
        if key not in cities or entry["population"] > cities[key]["population"]:
            cities[key] = entry

    SaveJson(cache, cities)
    print(f"Loaded {len(cities)} places in {country} from GeoNames")

    return cities


def ResolveRegion(name, country, radius_km, refresh=False):
    """Turn a place name into a centre point and a radius."""

    cities = LoadGazetteer(country, refresh=refresh)
    key = name.strip().lower()

    if key not in cities:
        close = difflib.get_close_matches(key, cities.keys(), n=5, cutoff=0.6)
        hint = f" Did you mean: {', '.join(close)}?" if close else ""
        raise SystemExit(f"No place called {name!r} in {country}.{hint}")

    city = cities[key]

    return {
        "name": city["name"],
        "lat": city["lat"],
        "lon": city["lon"],
        "radius_km": radius_km,
    }


def RegionLabel(region):
    """Short label used in tags, the state file and console output."""

    if not region:
        return "all"

    return f"{region['name']} +-{region['radius_km']:.0f}km"


def RegionKey(region):
    """Stable string for hashing and for matching campaigns."""

    if not region:
        return "all"

    return "{:.4f},{:.4f},{:.1f}".format(
        region["lat"], region["lon"], region["radius_km"]
    )


# --------------------------------------------------------------------------
# Website list
# --------------------------------------------------------------------------


def LoadTranco(list_id, refresh=False):
    """
    Download (once) a Tranco list and return its ID and ranked domains.

    Tranco combines several popularity providers into one reproducible daily
    list, each with an ID, so the same ID always yields the same ranking.
    """

    if list_id in (None, "latest"):
        meta = HttpGet("https://tranco-list.eu/api/lists/date/latest")
    else:
        meta = HttpGet(f"https://tranco-list.eu/api/lists/id/{list_id}")

    resolved = meta["list_id"]
    cache = Path(str(TRANCO_CACHE).format(resolved))

    if not cache.exists() or refresh:
        response = requests.get(meta["download"], timeout=600)
        response.raise_for_status()
        cache.write_bytes(response.content)

    rows = []
    for line in cache.read_text().splitlines():
        rank, _, domain = line.partition(",")
        domain = domain.strip().lower()
        if not domain or not rank.isdigit():
            continue
        rows.append((int(rank), domain))

    return resolved, rows


def ResolveOne(domain):
    """A record for one domain, or an empty list when it does not resolve."""

    try:
        infos = socket.getaddrinfo(domain, None, socket.AF_INET)
    except (socket.gaierror, UnicodeError, OSError):
        return domain, []

    return domain, sorted({info[4][0] for info in infos})


def ResolveDomains(domains, refresh=False):
    """Resolve many domains in parallel, caching both hits and misses."""

    cache = LoadJson(DNS_CACHE, {})
    todo = [d for d in dict.fromkeys(domains) if refresh or d not in cache]

    if todo:
        print(f"Resolving {len(todo)} domains...")
        with concurrent.futures.ThreadPoolExecutor(max_workers=40) as pool:
            for domain, addresses in pool.map(ResolveOne, todo):
                cache[domain] = addresses
        SaveJson(DNS_CACHE, cache)

    return {domain: cache.get(domain, []) for domain in domains}


def CymruMap(addresses, refresh=False):
    """
    Origin AS and registered country per address, via Team Cymru's bulk whois.

    The country field is the registration country of the covering prefix, which
    is what separates a site served from inside the target country from one
    served from a CDN edge abroad.
    """

    cache = LoadJson(ASN_CACHE, {})
    todo = [ip for ip in dict.fromkeys(addresses) if IsPublic(ip)]
    todo = [ip for ip in todo if refresh or ip not in cache]

    for batch in Chunks(todo, 500):
        query = "begin\nverbose\n" + "\n".join(batch) + "\nend\n"
        with socket.create_connection(("whois.cymru.com", 43), timeout=180) as sock:
            sock.sendall(query.encode())
            chunks = []
            while True:
                data = sock.recv(65536)
                if not data:
                    break
                chunks.append(data)

        for line in b"".join(chunks).decode(errors="replace").splitlines():
            fields = [field.strip() for field in line.split("|")]
            if len(fields) < 7 or fields[0] == "AS":
                continue
            ip = fields[1]
            if ip not in batch:
                continue
            cache[ip] = {
                "asn": None if fields[0] in ("NA", "") else fields[0],
                "cc": "" if fields[3] == "NA" else fields[3],
                "name": "" if fields[6] == "NA" else fields[6],
            }

    if todo:
        SaveJson(ASN_CACHE, cache)

    return cache


def ClassifyHosting(domains, addresses, asn_map, country):
    """Label each domain with its origin countries, ASes and network names."""

    labels = {}
    for domain in domains:
        ips = addresses.get(domain, [])
        entries = [asn_map[ip] for ip in ips if ip in asn_map]
        countries = sorted({entry["cc"] for entry in entries if entry["cc"]})
        ases = sorted({entry["asn"] for entry in entries if entry["asn"]}, key=int)
        names = sorted({entry["name"] for entry in entries if entry["name"]})
        labels[domain] = {
            "ips": ips,
            "countries": countries,
            "asns": ases,
            "as_names": names,
            "local": country in countries,
        }

    return labels


def BuildSiteList(
    country, per_category, tranco_id, global_scan, local_scan, refresh=False
):
    """
    Pick the global and local halves of the site list.

    Global sites are the highest-ranked domains outside the country's ccTLD that
    do not resolve to a network registered in the country. Local sites are the
    highest-ranked domains that do, drawn from the ccTLD and from the first
    `global_scan` domains of the list so that a country site on a .com address
    is still found. Both halves are cut at `per_category`.
    """

    list_id, rows = LoadTranco(tranco_id, refresh=refresh)
    suffix = "." + country.lower()

    global_pool = [
        (rank, domain) for rank, domain in rows if not domain.endswith(suffix)
    ]
    local_pool = [(rank, domain) for rank, domain in rows if domain.endswith(suffix)]

    if local_scan:
        local_pool = local_pool[:local_scan]
    if global_scan:
        scan = global_pool[:global_scan]
    else:
        scan = []

    head = global_pool[: max(100, per_category * 10)]
    candidates = sorted(
        {domain for _, domain in local_pool}
        | {domain for _, domain in scan}
        | {domain for _, domain in head}
    )

    addresses = ResolveDomains(candidates, refresh=refresh)
    asn_map = CymruMap(
        [ip for ips in addresses.values() for ip in ips], refresh=refresh
    )
    labels = ClassifyHosting(candidates, addresses, asn_map, country)

    def MakeSite(rank, domain, category):
        label = labels[domain]
        return {
            "domain": domain,
            "category": category,
            "rank": rank,
            "hosting": "local" if label["local"] else "foreign",
            "countries": label["countries"],
            "asns": label["asns"],
            "origin_asns": ",".join(label["asns"]),
            "origin_as": label["as_names"][0] if label["as_names"] else "",
        }

    global_sites = []
    for rank, domain in head:
        if len(global_sites) >= per_category:
            break
        label = labels.get(domain)
        if not label or not label["ips"] or label["local"]:
            continue
        global_sites.append(MakeSite(rank, domain, "global"))

    local_candidates = sorted(
        {(rank, domain) for rank, domain in local_pool}
        | {
            (rank, domain)
            for rank, domain in scan
            if labels.get(domain, {}).get("local")
        }
    )
    local_sites = []
    for rank, domain in local_candidates:
        if len(local_sites) >= per_category:
            break
        label = labels.get(domain)
        if not label or not label["local"]:
            continue
        local_sites.append(MakeSite(rank, domain, "local"))

    if len(global_sites) < per_category:
        print(f"Only {len(global_sites)} global sites could be selected")
    if len(local_sites) < per_category:
        print(f"Only {len(local_sites)} local sites could be selected")

    return list_id, global_sites + local_sites


# --------------------------------------------------------------------------
# Campaigns
# --------------------------------------------------------------------------


def CampaignKey(country, region, sites):
    """Short hash of everything that makes two campaigns the same study."""

    payload = json.dumps(
        {
            "country": country,
            "region": RegionKey(region),
            "sites": sorted(site["domain"] for site in sites),
        },
        sort_keys=True,
    )

    return "nr-" + hashlib.sha256(payload.encode()).hexdigest()[:10]


def LoadCampaigns():
    """All campaigns this script has created, oldest first."""

    return LoadJson(STATE_FILE, {"campaigns": []})["campaigns"]


def SaveCampaigns(campaigns):
    SaveJson(STATE_FILE, {"campaigns": campaigns})


def FindCampaign(campaigns, key):
    """Most recent campaign with this key, or None."""

    matches = [campaign for campaign in campaigns if campaign["key"] == key]

    return matches[-1] if matches else None


def LatestForCountry(campaigns, country, region):
    """Most recent campaign for a country and region, whatever its site list."""

    matches = [
        campaign
        for campaign in campaigns
        if campaign["country"] == country
        and RegionKey(campaign.get("region")) == RegionKey(region)
    ]

    return matches[-1] if matches else None


def EstimateCost(sites, probes, types):
    """Expected credits for one one-off sweep."""

    results = len(sites) * len(probes)
    per_type = {kind: UNIT_COST[kind] * results * ONE_OFF_FACTOR for kind in types}

    return sum(per_type.values()), per_type, results


# --------------------------------------------------------------------------
# Creating measurements
# --------------------------------------------------------------------------


def CreateMeasurementDefinitions(site, key, types, af):
    """
    The four measurement definitions for one site.

    The DNS definition asks the probe to resolve the name with its own resolver.
    The other three resolve the name themselves, so they set `skip_dns_check`
    (the built-in check would resolve from Atlas instead of from the probe).
    """

    domain = site["domain"]
    tags = ["natreach", f"natreach-{key}", f"natreach-{site['category']}"]
    common = {
        "af": af,
        "is_oneoff": True,
        "is_public": True,
        "description": f"natreach {key} {site['category']} {domain}",
        "tags": tags,
    }

    definitions = []
    for kind in types:
        if kind == "dns":
            definitions.append(
                {
                    **common,
                    "type": "dns",
                    "query_class": "IN",
                    "query_type": "A",
                    "query_argument": domain,
                    "use_probe_resolver": True,
                }
            )
        elif kind == "ping":
            definitions.append(
                {
                    **common,
                    "type": "ping",
                    "target": domain,
                    "resolve_on_probe": True,
                    "packets": 3,
                    "size": 48,
                    "skip_dns_check": True,
                }
            )
        elif kind == "traceroute":
            definitions.append(
                {
                    **common,
                    "type": "traceroute",
                    "target": domain,
                    "resolve_on_probe": True,
                    "protocol": "TCP",
                    "port": 443,
                    "packets": 3,
                    "size": 40,
                    "skip_dns_check": True,
                }
            )
        elif kind == "sslcert":
            definitions.append(
                {
                    **common,
                    "type": "sslcert",
                    "target": domain,
                    "hostname": domain,
                    "port": 443,
                    "resolve_on_probe": True,
                    "skip_dns_check": True,
                }
            )

    return definitions


def CreateSite(site, probes, key, types, af, api_key):
    """One POST per site: four definitions, one probe selector."""

    definitions = CreateMeasurementDefinitions(site, key, types, af)
    payload = {
        "definitions": definitions,
        "probes": [
            {
                "requested": len(probes),
                "type": "probes",
                "value": ",".join(str(probe["id"]) for probe in probes),
            }
        ],
        "is_oneoff": True,
    }

    response = HttpPost("/measurements/", payload, api_key)
    ids = response.get("measurements", [])
    if len(ids) != len(definitions):
        raise RuntimeError(
            f"Expected {len(definitions)} measurement IDs for {site['domain']}, got {len(ids)}"
        )

    return dict(zip([definition["type"] for definition in definitions], ids))


def CreateCampaign(country, region, sites, probes, types, af, api_key, key):
    """Create every site's measurements and record the campaign."""

    measurements = {}
    for position, site in enumerate(sites, start=1):
        try:
            measurements[site["domain"]] = CreateSite(
                site, probes, key, types, af, api_key
            )
            print(
                f"[{position}/{len(sites)}] {site['domain']}: {measurements[site['domain']]}"
            )
        except RuntimeError as exc:
            print(f"[{position}/{len(sites)}] {site['domain']}: failed ({exc})")

    if not measurements:
        raise SystemExit("No measurement could be created; nothing was recorded.")

    created = dt.datetime.now(U).strftime("%Y-%m-%d %H:%M:%S")
    now = int(time.time())
    campaign = {
        "key": key,
        "created_utc": created,
        "country": country,
        "region": region,
        "tranco_list_id": None,
        "sites": sites,
        "probes": probes,
        "baseline_probes": sum(1 for p in probes if p.get("role") == "baseline"),
        "types": types,
        "af": af,
        "measurements": measurements,
        "status": "created",
        # Atlas rejects result queries spanning more than seven days, so the
        # window is fixed at creation and reused for every later fetch.
        "window": {"start": now - 3600, "stop": now + 86400},
    }

    return campaign


def MeasurementStatus(ids, api_key=None):
    """Status name per measurement ID, one request for the whole set."""

    status = {}
    for batch in Chunks(sorted(ids), 100):
        page = HttpGet(
            "/measurements/",
            params={
                "id__in": ",".join(str(i) for i in batch),
                "fields": "id,status",
                "page_size": 500,
            },
            key=api_key,
        )
        for item in page.get("results", []):
            status[item["id"]] = item.get("status", {}).get("name", "")

    return status


TERMINAL = {"Stopped", "Forced to stop", "No suitable probes", "Failed", "Archived"}


def WaitForSweep(ids, timeout):
    """
    Block until every one-off measurement has finished, or the timeout hits.

    Returns the number of measurements that had not finished, so that a partial
    sweep is not mistaken for a complete one and its results are fetched again
    on the next run.
    """

    if not ids:
        return 0

    deadline = time.time() + timeout
    while True:
        status = MeasurementStatus(ids)
        done = sum(1 for name in status.values() if name in TERMINAL)
        print(f"  {done}/{len(ids)} measurements finished")
        if done == len(ids) or time.time() >= deadline:
            return len(ids) - done
        time.sleep(20)


def FetchResults(measurement, start=None, stop=None, refresh=False):
    """
    All results of one measurement, cached by measurement ID.
    """

    cache = CACHE_DIR / f"msm_{measurement}.json"
    if cache.exists() and not refresh:
        return LoadJson(cache, [])

    results, page = [], 1
    while True:
        params = {"page_size": 500, "page": page}
        if start is not None:
            params["start"] = start
        if stop is not None:
            params["stop"] = stop

        batch = HttpGet(
            f"/measurements/{measurement}/results/", params=params, timeout=300
        )
        if not isinstance(batch, list) or not batch:
            break
        results.extend(batch)
        if len(batch) < 500:
            break
        page += 1

    SaveJson(cache, results)

    return results


# --------------------------------------------------------------------------
# Parsing results
# --------------------------------------------------------------------------


def ErrorText(result):
    """
    Human-readable failure reason from an Atlas result object used
    for debugging.
    """

    error = result.get("error")
    if isinstance(error, dict):
        return "; ".join(f"{key}: {value}" for key, value in error.items())
    if error:
        return str(error)

    payload = result.get("result")
    if isinstance(payload, dict) and payload.get("status"):
        return str(payload["status"])

    return ""


DNS_RETURN_CODES = {
    0: "NOERROR",
    1: "FORMERR",
    2: "SERVFAIL",
    3: "NXDOMAIN",
    5: "REFUSED",
}


def DecodeDns(abuf):
    """
    Decode a base64-encoded DNS response and extract IPv4 addresses.

    A DNS measurement that uses the probe's resolver comes back as a Tdig
    payload: the reply is the raw message in `abuf`, not a list of answers, so
    the wire format has to be walked to get at the response code and the addresses.
    Returns (None, []) when the payload cannot be read, which is different from
    an empty answer and is treated as a timeout.
    """

    try:
        raw = base64.b64decode(abuf)
        flags, _, count, _, _ = struct.unpack(">HHHHH", raw[2:12])
        rcode = flags & 0xF

        pos = 12
        while pos < len(raw) and raw[pos]:
            pos += raw[pos] + 1
        pos += 5  # root label, query type, query class

        records = []
        for _ in range(count):
            if pos >= len(raw):
                break
            if raw[pos] & 0xC0 == 0xC0:
                pos += 2
            else:
                while pos < len(raw) and raw[pos]:
                    pos += raw[pos] + 1
                pos += 1
            if pos + 10 > len(raw):
                break
            rtype, _, _, length = struct.unpack(">HHIH", raw[pos : pos + 10])
            pos += 10
            data = raw[pos : pos + length]
            pos += length
            if rtype == 1 and length == 4:
                records.append(".".join(str(byte) for byte in data))

        return rcode, records
    except Exception:
        return None, []


def ParseDns(results):
    """
    Resolution outcome per probe, from the probe's own resolvers.

    Atlas answers a probe-resolver measurement with an entry per configured
    resolver, each holding the raw reply. A probe counts as having resolved
    the name when any of its resolvers returned an A record.
    """

    parsed = {}
    for result in results:
        probe = result.get("prb_id")
        if probe is None:
            continue

        subs = result.get("resultset") or []
        payloads = []
        if subs:
            for sub in subs:
                payloads.append((sub.get("dst_addr"), sub.get("result") or {}))
        else:
            payloads.append((result.get("dst_addr"), result.get("result") or {}))

        records, resolvers, rcodes, times = [], [], [], []
        answered = 0
        for resolver, payload in payloads:
            resolvers.append(resolver)
            if payload.get("abuf"):
                rcode, answers = DecodeDns(payload["abuf"])
            else:
                rcode, answers = (
                    None,
                    [
                        answer.get("RDATA")
                        for answer in payload.get("answers", [])
                        if answer.get("TYPE") == "A"
                    ],
                )
            rcodes.append(rcode)
            if answers:
                answered += 1
                records.extend(answers)
                if payload.get("rt") is not None:
                    times.append(payload["rt"])

        silent = sum(1 for rcode in rcodes if rcode is None and not records)
        parsed[probe] = {
            "ok": bool(answered) if payloads else None,
            "ips": list(dict.fromkeys(records)),
            "ms": min(times) if times else None,
            "resolver": resolvers[0] if resolvers else None,
            "resolvers": resolvers,
            "rcode": DNS_RETURN_CODES.get(rcodes[0], str(rcodes[0]))
            if rcodes
            else None,
            "timeouts": silent,
            "answered": answered,
            "error": "timeout" if payloads and not answered and silent else "",
        }

    return parsed


def ParsePing(results):
    """
    Packet loss and mean RTT per probe.

    Atlas reports `avg: -1` when nothing came back, it is turned into None
    so that medians are not dragged down by hosts that simply do not answer ICMP.
    """

    parsed = {}
    for result in results:
        probe = result.get("prb_id")
        if probe is None:
            continue
        sent = result.get("sent") or 0
        received = result.get("rcvd") or 0
        rtts = [
            entry["rtt"]
            for entry in result.get("result", [])
            if isinstance(entry, dict) and entry.get("rtt") is not None
        ]
        average = result.get("avg")
        if received == 0 or average is None or average < 0:
            average = statistics.mean(rtts) if rtts else None
        parsed[probe] = {
            "ok": received > 0,
            "sent": sent,
            "received": received,
            "loss": (1 - received / sent) if sent else None,
            "avg": average,
            "error": ErrorText(result),
        }

    return parsed


def ParseTrace(results):
    """
    Whether the trace reached the target, how many hops it took, and the path.

    The path keeps the first responding address of every hop, in order, which is
    what the AS-level analysis maps to networks and countries.
    """

    parsed = {}
    for result in results:
        probe = result.get("prb_id")
        if probe is None:
            continue
        hops = result.get("result") or []
        path, last = [], None
        for hop in hops:
            nodes = [
                node["from"] for node in hop.get("result") or [] if node.get("from")
            ]
            path.append(nodes[0] if nodes else None)
            if nodes:
                last = nodes[0]
        target = result.get("dst_addr")
        responded = result.get("destination_ip_responded")
        reached = bool(responded) if responded is not None else (last == target)
        parsed[probe] = {
            "ok": reached,
            "hops": len(hops),
            "last": last,
            "target": target,
            "path": path,
            "reached": reached,
            "error": ErrorText(result),
        }

    return parsed


def ParseTls(results):
    """Whether a certificate was retrieved, and how long the handshake took."""

    parsed = {}
    for result in results:
        probe = result.get("prb_id")
        if probe is None:
            continue
        parsed[probe] = {
            "ok": bool(result.get("cert")) and not result.get("error"),
            "ms": result.get("ttc"),
            "version": result.get("ver"),
            "ip": result.get("dst_addr"),
            "error": ErrorText(result),
        }

    return parsed


PARSERS = {
    "dns": ParseDns,
    "ping": ParsePing,
    "traceroute": ParseTrace,
    "sslcert": ParseTls,
}


def MeasurementWindow(ids):
    """
    Smallest window that covers every measurement in a campaign.

    Atlas only returns a one-off result when the query starts at or before the
    measurement's own start time, so the window has to be derived from the
    measurements rather than from the moment the script happens to run. The
    service also refuses windows longer than seven days, hence the clamp.
    """

    if not ids:
        return None, None

    page = HttpGet(
        "/measurements/",
        params={
            "id__in": ",".join(str(i) for i in sorted(ids)),
            "fields": "id,start_time,stop_time",
            "page_size": 500,
        },
    )

    now = int(time.time())
    starts = [m["start_time"] for m in page.get("results", []) if m.get("start_time")]
    stops = [m["stop_time"] for m in page.get("results", []) if m.get("stop_time")]

    if not starts:
        return None, None

    start = min(starts) - 60
    stop = (max(stops) if stops else now) + 3600

    # Clamp the end, because Atlas refuses windows longer than 7 days.
    stop = min(stop, start + 6 * 86400)

    return start, stop


def BuildRows(campaign, refresh=False):
    """Join the four measurements into one row per site and vantage point."""

    all_ids = [
        measurement
        for per_site in campaign["measurements"].values()
        for measurement in per_site.values()
    ]
    try:
        start, stop = MeasurementWindow(all_ids)
    except RuntimeError as exc:
        print(f"  could not read measurement times ({exc}); using the stored window")
        start, stop = None, None

    if start is None:
        window = campaign.get("window") or {}
        start, stop = window.get("start"), window.get("stop")

    parsed = {kind: {} for kind in campaign["types"]}
    for site in campaign["sites"]:
        domain = site["domain"]
        for kind, measurement in campaign["measurements"].get(domain, {}).items():
            if kind not in parsed:
                continue
            try:
                results = FetchResults(
                    measurement,
                    start=start,
                    stop=stop,
                    refresh=refresh,
                )
            except RuntimeError as exc:
                print(f"  {domain} {kind}: {exc}")
                results = []
            parsed[kind][domain] = PARSERS[kind](results)

    rows = []
    for site in campaign["sites"]:
        domain = site["domain"]
        for probe in campaign["probes"]:
            pid = probe["id"]
            dns = parsed.get("dns", {}).get(domain, {}).get(pid, {})
            ping = parsed.get("ping", {}).get(domain, {}).get(pid, {})
            trace = parsed.get("traceroute", {}).get(domain, {}).get(pid, {})
            tls = parsed.get("sslcert", {}).get(domain, {}).get(pid, {})

            rows.append(
                {
                    "domain": domain,
                    "category": site["category"],
                    "hosting": site["hosting"],
                    "origin_asns": site.get("origin_asns")
                    or ",".join(site.get("asns", [])),
                    "origin_as": site.get("origin_as") or site.get("cdn", ""),
                    "rank": site["rank"],
                    "probe_id": pid,
                    "probe_role": probe.get("role", "target"),
                    "probe_country": probe.get("country"),
                    "is_anchor": probe["is_anchor"],
                    "probe_asn": probe["asn"],
                    "dns_ok": dns.get("ok"),
                    "dns_ms": dns.get("ms"),
                    "dns_resolver": dns.get("resolver"),
                    "dns_rcode": dns.get("rcode"),
                    "dns_timeouts": dns.get("timeouts"),
                    "resolved_ip": ",".join(dns.get("ips", [])[:3]),
                    "ping_ok": ping.get("ok"),
                    "ping_loss": ping.get("loss"),
                    "ping_ms": ping.get("avg"),
                    "trace_ok": trace.get("ok"),
                    "trace_hops": trace.get("hops"),
                    "trace_last": trace.get("last"),
                    "trace_path": trace.get("path"),
                    "tls_ok": tls.get("ok"),
                    "tls_ms": tls.get("ms"),
                    "tls_version": tls.get("version"),
                    "tls_ip": tls.get("ip"),
                    "errors": " | ".join(
                        text
                        for text in (
                            dns.get("error"),
                            ping.get("error"),
                            trace.get("error"),
                            tls.get("error"),
                        )
                        if text
                    )[:300],
                }
            )

    for row in rows:
        row["outcome"] = Outcome(row)

    return rows


# --------------------------------------------------------------------------
# Summaries and files
# --------------------------------------------------------------------------


def Rate(values):
    """Share of True values, ignoring missing ones; None when nothing is known."""

    known = [value for value in values if value is not None]

    return sum(1 for value in known if value) / len(known) if known else None


def Median(values):
    known = [value for value in values if value is not None]

    return statistics.median(known) if known else None


def SummariseSites(rows):
    """
    One row per site, with success rates for the target and the baseline.

    The two halves are kept apart: the target rate says whether the population
    in the country reaches the site, the baseline rate says whether the world does.
    A site that fails in both is probably broken; a site that fails only in the
    target country is the interesting case.
    """

    sites = collections.OrderedDict()
    for row in rows:
        sites.setdefault(row["domain"], []).append(row)

    summary = []
    for domain, group in sites.items():
        target = [row for row in group if row["probe_role"] == "target"]
        base = [row for row in group if row["probe_role"] == "baseline"]
        tls_target = Rate([row["tls_ok"] for row in target])
        tls_base = Rate([row["tls_ok"] for row in base])
        summary.append(
            {
                "domain": domain,
                "category": group[0]["category"],
                "hosting": group[0]["hosting"],
                "origin_asns": group[0]["origin_asns"],
                "origin_as": group[0]["origin_as"],
                "rank": group[0]["rank"],
                "probes": sum(1 for row in target if row["tls_ok"] is not None),
                "probes_baseline": sum(1 for row in base if row["tls_ok"] is not None),
                "dns_ok_rate": Rate([row["dns_ok"] for row in target]),
                "dns_ok_rate_baseline": Rate([row["dns_ok"] for row in base]),
                "ping_ok_rate": Rate([row["ping_ok"] for row in target]),
                "ping_ok_rate_baseline": Rate([row["ping_ok"] for row in base]),
                "trace_ok_rate": Rate([row["trace_ok"] for row in target]),
                "trace_ok_rate_baseline": Rate([row["trace_ok"] for row in base]),
                "tls_ok_rate": tls_target,
                "tls_ok_rate_baseline": tls_base,
                "tls_delta": (
                    None
                    if tls_target is None or tls_base is None
                    else tls_target - tls_base
                ),
                "dns_ms_median": Median([row["dns_ms"] for row in target]),
                "ping_ms_median": Median([row["ping_ms"] for row in target]),
                "tls_ms_median": Median([row["tls_ms"] for row in target]),
                "ping_ms_median_baseline": Median([row["ping_ms"] for row in base]),
                "tls_ms_median_baseline": Median([row["tls_ms"] for row in base]),
            }
        )

    return summary


def Outcome(row):
    """
    The furthest stage one site-probe pair reached.

    The stages are ordered so that every pair lands in exactly one bucket:
    TLS success wins over everything: a pair that completes a handshake is
    reachable even if ICMP was filtered, and many hosts do filter it.
    """

    if row["tls_ok"] is None:
        return "no data"
    if row["tls_ok"]:
        return "TLS"
    if row["ping_ok"]:
        return "ICMP only"
    if row["dns_ok"]:
        return "DNS only"
    if row["dns_ok"] is False:
        return "no DNS"

    return "no data"


def SummariseCategories(rows):
    """
    One row per category and role: how far the site-probe pairs got.

    Each row pools every site of the category with every probe of the role, so
    the denominator is pairs (sites x probes), not sites. Pairs where the probe
    reported nothing are counted separately in `pairs_no_data` and left out of
    the rates, because a silent probe is a measurement gap rather than evidence
    that the site was unreachable.
    """

    groups = collections.OrderedDict()
    for row in rows:
        groups.setdefault((row["category"], row["probe_role"]), []).append(row)

    summary = []
    for (category, role), group in groups.items():
        known = [row for row in group if row["tls_ok"] is not None]
        outcomes = collections.Counter(Outcome(row) for row in known)
        summary.append(
            {
                "category": category,
                "role": role,
                "pairs": len(group),
                "pairs_with_data": len(known),
                "pairs_no_data": len(group) - len(known),
                "tls_ok": outcomes["TLS"],
                "icmp_only": outcomes["ICMP only"],
                "dns_only": outcomes["DNS only"],
                "no_dns": outcomes["no DNS"],
                "tls_rate": outcomes["TLS"] / len(known) if known else None,
                "dns_rate": Rate([row["dns_ok"] for row in group]),
                "ping_rate": Rate([row["ping_ok"] for row in group]),
                "trace_rate": Rate([row["trace_ok"] for row in group]),
                "dns_ms_median": Median([row["dns_ms"] for row in known]),
                "ping_ms_median": Median([row["ping_ms"] for row in known]),
                "tls_ms_median": Median([row["tls_ms"] for row in known]),
            }
        )

    return summary


def SummariseCoverage(rows, campaign):
    """
    How many sites each probe reported on.
    """

    probes = {probe["id"]: probe for probe in campaign["probes"]}
    counts = collections.OrderedDict()
    for row in rows:
        key = row["probe_id"]
        if key not in counts:
            counts[key] = {
                "probe_id": key,
                "role": row["probe_role"],
                "country": row["probe_country"],
                "asn": row["probe_asn"],
                "sites": 0,
                "dns": 0,
                "ping": 0,
                "trace": 0,
                "tls": 0,
            }
        entry = counts[key]
        entry["sites"] += 1
        for field, column in (
            ("dns_ok", "dns"),
            ("ping_ok", "ping"),
            ("trace_ok", "trace"),
            ("tls_ok", "tls"),
        ):
            if row[field] is not None:
                entry[column] += 1

    coverage = []
    for probe_id, entry in counts.items():
        entry["share"] = entry["tls"] / entry["sites"] if entry["sites"] else None
        entry["is_anchor"] = bool(probes.get(probe_id, {}).get("is_anchor"))
        coverage.append(entry)

    return coverage


def SummarisePaths(rows, country):
    """
    AS-level description of the forward path to every site.

    Each hop address is mapped to its origin AS and registered country with Team
    Cymru. The transit ASes are the ones in the middle of the path: the probe's
    own access AS and the destination's AS are excluded, because what matters for
    a chokepoint is who carries the traffic, not who originates or terminates it.
    """

    addresses = {ip for row in rows for ip in (row.get("trace_path") or []) if ip}
    if not addresses:
        return [], {}

    asn_map = CymruMap(sorted(addresses))

    names = {
        entry["asn"]: entry.get("name") or ""
        for entry in asn_map.values()
        if entry.get("asn")
    }

    def describe(ip):
        entry = asn_map.get(ip) or {}
        return entry.get("asn"), entry.get("cc") or ""

    paths = []
    for row in rows:
        path = row.get("trace_path") or []
        if not path:
            continue
        mapped = [(ip,) + describe(ip) for ip in path if ip]
        countries = [cc for _, _, cc in mapped if cc]
        ases = [(asn, cc) for _, asn, cc in mapped if asn]
        destination_asn = ases[-1][0] if ases else None
        probe_asn = str(row["probe_asn"]) if row["probe_asn"] else None
        transit = [
            asn
            for asn, cc in ases[1:-1]
            if asn not in (destination_asn, probe_asn) and cc != country
        ]
        first_foreign = next(
            ((asn, cc) for _, asn, cc in mapped if cc and cc != country), (None, "")
        )
        paths.append(
            {
                "domain": row["domain"],
                "category": row["category"],
                "probe_id": row["probe_id"],
                "probe_role": row["probe_role"],
                "probe_country": row["probe_country"],
                "hops": len(path),
                "mapped_hops": len(mapped),
                "reached": bool(row["trace_ok"]),
                "leaves_country": any(cc and cc != country for cc in countries),
                "foreign_hops": sum(1 for cc in countries if cc and cc != country),
                "foreign_share": (
                    round(
                        100
                        * sum(1 for cc in countries if cc != country)
                        / len(countries),
                        1,
                    )
                    if countries
                    else ""
                ),
                "first_foreign_asn": first_foreign[0],
                "first_foreign_cc": first_foreign[1],
                "transit_ases": ",".join(dict.fromkeys(transit)),
                "transit_count": len(dict.fromkeys(transit)),
                "last_cc": countries[-1] if countries else "",
            }
        )

    return paths, names


def WriteCsv(path, rows, fields):
    """Write a list of dicts with a fixed column order."""

    with Path(path).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        for row in rows:
            writer.writerow(row)


def WriteTables(rows, sites, categories, coverage, paths):
    """The five CSV outputs."""

    WriteCsv(
        "reachability_matrix.csv",
        rows,
        [
            "domain",
            "category",
            "hosting",
            "origin_asns",
            "origin_as",
            "rank",
            "probe_id",
            "probe_role",
            "probe_country",
            "is_anchor",
            "probe_asn",
            "dns_ok",
            "dns_ms",
            "dns_resolver",
            "dns_rcode",
            "dns_timeouts",
            "resolved_ip",
            "ping_ok",
            "ping_loss",
            "ping_ms",
            "trace_ok",
            "trace_hops",
            "trace_last",
            "tls_ok",
            "tls_ms",
            "tls_version",
            "tls_ip",
            "outcome",
            "errors",
        ],
    )
    WriteCsv(
        "reachability_summary.csv",
        sites,
        [
            "domain",
            "category",
            "hosting",
            "origin_asns",
            "origin_as",
            "rank",
            "probes",
            "probes_baseline",
            "dns_ok_rate",
            "dns_ok_rate_baseline",
            "ping_ok_rate",
            "ping_ok_rate_baseline",
            "trace_ok_rate",
            "trace_ok_rate_baseline",
            "tls_ok_rate",
            "tls_ok_rate_baseline",
            "tls_delta",
            "dns_ms_median",
            "ping_ms_median",
            "ping_ms_median_baseline",
            "tls_ms_median",
            "tls_ms_median_baseline",
        ],
    )
    WriteCsv(
        "reachability_categories.csv",
        categories,
        [
            "category",
            "role",
            "pairs",
            "pairs_with_data",
            "pairs_no_data",
            "tls_ok",
            "icmp_only",
            "dns_only",
            "no_dns",
            "tls_rate",
            "dns_rate",
            "ping_rate",
            "trace_rate",
            "dns_ms_median",
            "ping_ms_median",
            "tls_ms_median",
        ],
    )
    WriteCsv(
        "reachability_coverage.csv",
        coverage,
        [
            "probe_id",
            "role",
            "country",
            "asn",
            "is_anchor",
            "sites",
            "dns",
            "ping",
            "trace",
            "tls",
            "share",
        ],
    )
    WriteCsv(
        "reachability_paths.csv",
        paths,
        [
            "domain",
            "category",
            "probe_id",
            "probe_role",
            "probe_country",
            "hops",
            "mapped_hops",
            "reached",
            "leaves_country",
            "foreign_hops",
            "foreign_share",
            "first_foreign_asn",
            "first_foreign_cc",
            "transit_ases",
            "transit_count",
            "last_cc",
        ],
    )


# --------------------------------------------------------------------------
# Figures
# --------------------------------------------------------------------------


def SiteOrder(rows):
    """Sites grouped by category, then by rank."""

    order = []
    for row in rows:
        if row["domain"] not in order:
            order.append(row["domain"])

    return sorted(
        order,
        key=lambda domain: (
            next(row["category"] for row in rows if row["domain"] == domain),
            next(row["rank"] for row in rows if row["domain"] == domain),
        ),
    )


def PlotHeatmap(rows, path, country):
    """
    TLS success for every website and vantage point.

    Rows are websites grouped by category. Columns are probes grouped by roles.
    """

    sites = SiteOrder(rows)
    target = sorted({row["probe_id"] for row in rows if row["probe_role"] == "target"})
    baseline = sorted(
        {row["probe_id"] for row in rows if row["probe_role"] == "baseline"}
    )
    probes = target + baseline

    columns = {probe: position for position, probe in enumerate(probes)}
    lines = {site: position for position, site in enumerate(sites)}
    category_of = {row["domain"]: row["category"] for row in rows}
    grid = np.full((len(sites), len(probes)), np.nan)

    for row in rows:
        if row["tls_ok"] is None:
            continue
        grid[lines[row["domain"]], columns[row["probe_id"]]] = (
            1.0 if row["tls_ok"] else 0.0
        )

    cmap = ListedColormap(["#c0392b", "#27ae60"])
    cmap.set_bad("#dcdcdc")

    width = max(9.0, 0.24 * len(probes) + 6.4)
    height = max(5.0, 0.115 * len(sites) + 1.8)
    fig = plt.figure(figsize=(width, height))
    left, bottom, right, top = 0.21, 0.075, 0.995, 0.93
    ax = fig.add_axes((left, bottom, right - left, top - bottom))

    ax.imshow(np.ma.masked_invalid(grid), cmap=cmap, vmin=0, vmax=1, aspect="auto")
    ax.set_xticks(range(len(probes)))
    ax.set_xticklabels([str(probe) for probe in probes], rotation=90, fontsize=5.5)
    ax.set_yticks(range(len(sites)))
    ax.set_yticklabels(sites, fontsize=5.5)
    ax.tick_params(axis="y", length=0, pad=2)
    ax.set_xlabel("RIPE Atlas probe", fontsize=8)

    # One label per category, centred on its block
    block_start = 0
    for index in range(1, len(sites) + 1):
        if (
            index < len(sites)
            and category_of[sites[index]] == category_of[sites[block_start]]
        ):
            continue
        category = category_of[sites[block_start]]
        gloss = (
            f"hosted outside {country}"
            if category == "global"
            else f"hosted inside {country}"
        )
        centre = 1 - ((block_start + index - 1) / 2) / max(1, len(sites) - 1)
        fig.text(
            0.075,
            bottom + centre * (top - bottom),
            f"{category.upper()}  ·  {gloss}",
            rotation=90,
            ha="center",
            va="center",
            fontsize=6.5,
            color="#333333",
        )
        if block_start:
            ax.axhline(block_start - 0.5, color="white", lw=3)
        block_start = index

    if target and baseline:
        ax.axvline(len(target) - 0.5, color="white", lw=3)
        for count, start, label in (
            (len(target), 0, f"PROBES IN {country}\n{len(target)} vantage points"),
            (
                len(baseline),
                len(target),
                f"PROBES OUTSIDE {country}\n{len(baseline)} vantage points",
            ),
        ):
            ax.annotate(
                label,
                xy=((start + count / 2) / len(probes), 1.006),
                xycoords="axes fraction",
                fontsize=7.5,
                va="bottom",
                ha="center",
                color="#333333",
                linespacing=1.3,
            )

    handles = [
        Patch(facecolor="#27ae60", label="TLS completed"),
        Patch(facecolor="#c0392b", label="TLS failed"),
        Patch(facecolor="#dcdcdc", label="no data from probe"),
    ]
    ax.legend(
        handles=handles,
        frameon=False,
        fontsize=7.5,
        loc="upper center",
        bbox_to_anchor=(0.5, -0.085),
        ncol=3,
    )
    ax.set_title(
        "TLS handshake success per website and vantage point", fontsize=10, pad=22
    )

    fig.savefig(path, dpi=150, bbox_inches="tight")
    plt.close(fig)


def PlotLatency(categories, path):
    """
    Resolution, round-trip and handshake time for each group.
    """

    order = [
        ("global", "target"),
        ("global", "baseline"),
        ("local", "target"),
        ("local", "baseline"),
    ]
    rows = [
        row
        for key in order
        for row in categories
        if (row["category"], row["role"]) == key
    ]
    if not rows:
        return

    colours = {"target": "#4c72b0", "baseline": "#b0b0b0"}
    panels = [
        ("dns_ms_median", "DNS resolution", "Resolver response time (ms)"),
        ("ping_ms_median", "ICMP round trip", "Ping RTT (ms)"),
        ("tls_ms_median", "TLS handshake", "Handshake time (ms)"),
    ]

    fig, axes = plt.subplots(1, 3, figsize=(11.0, 3.9), sharey=True)
    positions = np.arange(len(rows))
    for ax, (field, title, xlabel) in zip(axes, panels):
        values = [row[field] or 0 for row in rows]
        bars = ax.barh(
            positions,
            values,
            height=0.55,
            color=[colours[row["role"]] for row in rows],
        )
        for bar, value in zip(bars, values):
            if value:
                ax.text(
                    value * 1.10,
                    bar.get_y() + bar.get_height() / 2,
                    f"{value:.0f}",
                    va="center",
                    fontsize=7,
                )
        ax.set_xscale("log")
        ax.set_xlim(1, 1000)
        ax.set_xticks([1, 10, 100, 1000])
        ax.set_xticklabels(["1", "10", "100", "1000"])
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.set_title(title, fontsize=9, pad=8)
        ax.set_xlabel(xlabel, fontsize=8)
        ax.grid(axis="x", color="#dddddd", lw=0.6)
        ax.set_axisbelow(True)

    axes[0].set_yticks(positions)
    axes[0].set_yticklabels(
        [f"{row['category']} / {row['role']}" for row in rows], fontsize=8
    )
    axes[0].invert_yaxis()

    handles = [
        Patch(facecolor=colours["target"], label="target (in country)"),
        Patch(facecolor=colours["baseline"], label="baseline (abroad)"),
    ]
    fig.legend(
        handles=handles,
        frameon=False,
        fontsize=8,
        ncol=2,
        loc="lower center",
        bbox_to_anchor=(0.5, -0.04),
    )
    fig.suptitle(
        "Median time to resolve, to answer and to hand shake", fontsize=10, y=1.0
    )
    fig.tight_layout(rect=(0, 0.06, 1, 0.97))

    fig.savefig(path, dpi=150, bbox_inches="tight")
    plt.close(fig)


def PlotPaths(paths, asn_names, country, path):
    """
    Where the traffic goes: paths that leave the country, and who carries them.

    The left panel is the share of a path's mapped hops that sit outside the
    country, averaged per category and role. For the target probes it separates
    domestic from foreign delivery; for the baseline probes, which start abroad,
    it says how much foreign transit a path to the country still crosses before
    it arrives. The right panel counts the transit ASes seen in the middle of
    paths from the target probes: the networks that a country's traffic actually
    depends on, with the destination and the probe's own access network excluded.
    """

    if not paths:
        return

    order = [
        ("global", "target"),
        ("global", "baseline"),
        ("local", "target"),
        ("local", "baseline"),
    ]
    colours = {"target": "#4c72b0", "baseline": "#b0b0b0"}

    fig, (left, right) = plt.subplots(
        1, 2, figsize=(11.6, 4.0), gridspec_kw={"width_ratios": [1.0, 1.5]}
    )

    shares, labels, bar_colours = [], [], []
    for category, role in order:
        subset = [
            p for p in paths if (p["category"], p["probe_role"]) == (category, role)
        ]
        if not subset:
            continue
        measured = [p["foreign_share"] for p in subset if p["foreign_share"] != ""]
        if not measured:
            continue
        shares.append(sum(measured) / len(measured))
        labels.append(f"{category} / {role} (n={len(measured)})")
        bar_colours.append(colours[role])

    positions = np.arange(len(labels))
    left.barh(positions, shares, height=0.55, color=bar_colours)
    for index, value in enumerate(shares):
        left.text(value + 1.5, index, f"{value:.0f}%", va="center", fontsize=7.5)
    left.set_yticks(positions)
    left.set_yticklabels(labels, fontsize=8)
    left.invert_yaxis()
    left.set_xlim(0, 110)
    left.set_xlabel(f"Share of mapped hops outside {country} (%)", fontsize=8)
    left.set_title("How much of the path is abroad?", fontsize=9)
    left.grid(axis="x", color="#dddddd", lw=0.6)
    left.set_axisbelow(True)

    transit = collections.Counter()
    for entry in paths:
        if entry["probe_role"] != "target":
            continue
        for asn in filter(None, entry["transit_ases"].split(",")):
            transit[asn] += 1

    if transit:
        top = transit.most_common(12)
        values = [count for _, count in top]
        right.barh(np.arange(len(top)), values, height=0.6, color="#4c72b0")
        for index, value in enumerate(values):
            right.text(value + 0.5, index, str(value), va="center", fontsize=7.5)
        right.set_yticks(np.arange(len(top)))
        right.set_yticklabels(
            [
                f"AS{asn} " + (asn_names.get(asn, "")[:24] or "").strip()
                for asn, _ in top
            ],
            fontsize=6.5,
        )
        right.invert_yaxis()
        right.set_xlabel("Paths from target probes that cross this AS", fontsize=8)
        right.set_title("Transit networks carrying the country's traffic", fontsize=9)
        right.grid(axis="x", color="#dddddd", lw=0.6)
        right.set_axisbelow(True)

    fig.tight_layout()
    fig.savefig(path, dpi=150, bbox_inches="tight")
    plt.close(fig)


# --------------------------------------------------------------------------
# Console
# --------------------------------------------------------------------------


def PrintEstimate(
    sites, target, baseline, types, cost, per_type, results, country, region, key
):
    """What would be created, and what it would cost."""

    probes = target + baseline
    print()
    print(f"Country:        {country} ({RegionLabel(region)})")
    print(f"Campaign:       {key}")
    anchors = sum(1 for probe in target if probe["is_anchor"])
    print(
        f"Vantage points: {len(target)} target ({anchors} anchors)"
        f" + {len(baseline)} baseline = {len(probes)}"
    )
    if baseline:
        countries = sorted({probe["country"] for probe in baseline})
        print(
            f"Baseline from:  {len(countries)} countries, {', '.join(countries[:8])}"
            + (" ..." if len(countries) > 8 else "")
        )
    print(
        "Sites:          {} global, {} local".format(
            sum(1 for site in sites if site["category"] == "global"),
            sum(1 for site in sites if site["category"] == "local"),
        )
    )
    print(f"Types:          {', '.join(types)}")
    print(
        f"Results:        {len(sites)} sites x {len(probes)} probes x {len(types)} types = {results * len(types)}"
    )
    print()
    for kind in types:
        print(
            f"  {kind:<11} {UNIT_COST[kind]:>3} credits/result  ->  {per_type[kind]:>7,} credits"
        )
    print(f"  {'total':<11} {'':>3}                    ->  {cost:>7,} credits")
    print()


def PrintSites(sites):
    """The chosen websites, so the selection can be judged before starting measurements."""

    for category in ("global", "local"):
        chosen = [site for site in sites if site["category"] == category]
        if not chosen:
            continue
        print(f"{category.capitalize()} sites:")
        for site in chosen:
            hosting = site["hosting"]
            origin = f", {site['origin_as'][:26]}" if site.get("origin_as") else ""
            print(
                f"  {site['domain']:<32} rank {site['rank']:>7}  "
                f"{hosting}{origin}  AS {','.join(site['asns'][:2]) or '-'}"
            )
        print()


def PrintCampaigns(campaigns):
    """Table of campaigns known to this script."""

    if not campaigns:
        print("No campaigns recorded yet.")
        return

    print(
        f"{'key':<16}{'created (UTC)':<21}{'country':<9}{'region':<22}{'sites':>6}"
        f"{'probes':>7}{'base':>6}"
    )
    for campaign in campaigns:
        print(
            f"{campaign['key']:<16}{campaign['created_utc']:<21}{campaign['country']:<9}"
            f"{RegionLabel(campaign.get('region')):<22}{len(campaign['sites']):>6}"
            f"{len(campaign['probes']):>7}{campaign.get('baseline_probes', 0):>6}"
        )


def PrintSummary(categories, coverage, country):
    """Final console table, plus the measurement gaps that explain it."""

    print()
    print(
        f"global = websites hosted outside {country};  local = websites hosted inside it"
    )
    print(
        f"target = vantage points in {country};  baseline = vantage points outside it"
    )
    print("pairs = website and vantage point combinations that returned any result")
    print()
    print(
        f"{'group':<22}{'pairs':>7}{'silent':>7}{'DNS':>8}{'ICMP':>8}{'path':>8}"
        f"{'TLS':>8}{'DNS ms':>8}{'ping ms':>9}{'TLS ms':>8}"
    )
    for row in categories:

        def percent(value):
            return "-" if value is None else f"{100 * value:.0f}%"

        def number(value):
            return "-" if value is None else f"{value:.0f}"

        print(
            f"{row['category'] + ' / ' + row['role']:<22}{row['pairs_with_data']:>7}"
            f"{row['pairs_no_data']:>7}{percent(row['dns_rate']):>8}"
            f"{percent(row['ping_rate']):>8}{percent(row['trace_rate']):>8}"
            f"{percent(row['tls_rate']):>8}{number(row['dns_ms_median']):>8}"
            f"{number(row['ping_ms_median']):>9}{number(row['tls_ms_median']):>8}"
        )

    silent = [entry for entry in coverage if not entry["tls"]]
    partial = [
        entry for entry in coverage if entry["tls"] and entry["tls"] < entry["sites"]
    ]
    if silent:
        names = ", ".join(
            f"{entry['probe_id']} ({entry['role']}, {entry['country']})"
            for entry in silent
        )
        print()
        print(f"{len(silent)} probes returned nothing: {names}")
        print(
            "A one-off measurement reaches only the probes that are online when it is dispatched."
        )
    if partial:
        names = ", ".join(
            f"{entry['probe_id']} ({entry['tls']}/{entry['sites']})"
            for entry in partial[:8]
        )
        print(f"{len(partial)} probes answered for only part of the sites: {names}")
    print()


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def ParseArgs():
    parser = argparse.ArgumentParser(
        description=(
            "Reachability of global and in-country websites from RIPE Atlas "
            "vantage points in one country, against a global baseline."
        )
    )
    parser.add_argument("--country", help="two-letter country code, e.g. PK")
    parser.add_argument("--region", help="place name inside the country, e.g. Lahore")
    parser.add_argument(
        "--radius-km", type=float, default=50.0, help="region radius (default 50)"
    )
    parser.add_argument(
        "--lat", type=float, help="region centre latitude (skips the gazetteer)"
    )
    parser.add_argument(
        "--lon", type=float, help="region centre longitude (skips the gazetteer)"
    )
    parser.add_argument(
        "--per-category", type=int, default=10, help="sites per category (default 10)"
    )
    parser.add_argument(
        "--max-probes", type=int, default=25, help="cap on vantage points (default 25)"
    )
    parser.add_argument(
        "--baseline-probes",
        type=int,
        default=None,
        help=(
            "probes outside the country used as a global baseline "
            "(default: as many as were selected inside the country; 0 disables)"
        ),
    )
    parser.add_argument(
        "--types",
        default="dns,ping,traceroute,sslcert",
        help="comma-separated measurement types (default all four)",
    )
    parser.add_argument(
        "--af", type=int, default=4, choices=[4, 6], help="address family (default 4)"
    )
    parser.add_argument(
        "--global-scan",
        type=int,
        default=2000,
        help="domains to scan for in-country hosting outside the ccTLD",
    )
    parser.add_argument(
        "--local-scan",
        type=int,
        default=2000,
        help="ccTLD domains to consider (default 2000)",
    )
    parser.add_argument(
        "--tranco-list-id",
        default=None,
        help="pin a Tranco list ID (default: reuse the previous one, else latest)",
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=0,
        help="sampling seed for probe selection, target and baseline",
    )
    parser.add_argument(
        "--campaign", help="attach to this campaign key instead of looking one up"
    )
    parser.add_argument(
        "--new", action="store_true", help="create a new campaign even if one exists"
    )
    parser.add_argument(
        "--execute",
        action="store_true",
        help="actually create the measurements on RIPE Atlas",
    )
    parser.add_argument(
        "--wait",
        type=int,
        default=900,
        help="seconds to wait for results (default 900)",
    )
    parser.add_argument(
        "--refresh", action="store_true", help="ignore caches and download again"
    )
    parser.add_argument(
        "--env-file",
        default=".env",
        help="file holding RIPE_ATLAS_API_KEY (default .env)",
    )
    parser.add_argument(
        "--no-figures", action="store_true", help="write the tables only"
    )
    parser.add_argument(
        "--list-campaigns", action="store_true", help="show recorded campaigns and exit"
    )

    return parser.parse_args()


def Main():
    args = ParseArgs()

    if args.list_campaigns:
        PrintCampaigns(LoadCampaigns())
        return 0

    campaigns = LoadCampaigns()

    # An explicit campaign key skips list building entirely.
    if args.campaign:
        campaign = next((c for c in campaigns if c["key"] == args.campaign), None)
        if not campaign:
            raise SystemExit(
                f"No campaign with key {args.campaign}; try --list-campaigns"
            )
        country = campaign["country"]
        region = campaign.get("region")
        sites = campaign["sites"]
        key = campaign["key"]
        list_id = campaign.get("tranco_list_id")
        types = campaign.get("types", [])
    else:
        if not args.country:
            raise SystemExit("--country is required (for example --country PK)")

        country = args.country.strip().upper()
        types = [
            kind.strip() for kind in args.types.split(",") if kind.strip() in UNIT_COST
        ]
        if not types:
            raise SystemExit("No valid measurement type in --types")

        region = None
        if args.region or (args.lat is not None and args.lon is not None):
            if args.lat is not None and args.lon is not None:
                region = {
                    "name": args.region or f"{args.lat:.2f},{args.lon:.2f}",
                    "lat": args.lat,
                    "lon": args.lon,
                    "radius_km": args.radius_km,
                }
            else:
                region = ResolveRegion(
                    args.region, country, args.radius_km, refresh=args.refresh
                )
            print(f"Region: {RegionLabel(region)}")

        previous = LatestForCountry(campaigns, country, region)
        tranco_id = args.tranco_list_id
        if tranco_id is None:
            tranco_id = (
                previous["tranco_list_id"]
                if previous and previous.get("tranco_list_id")
                else "latest"
            )

        list_id, sites = BuildSiteList(
            country,
            args.per_category,
            tranco_id,
            args.global_scan,
            args.local_scan,
            refresh=args.refresh,
        )
        key = CampaignKey(country, region, sites)
        campaign = None if args.new else FindCampaign(campaigns, key)
        if campaign:
            key = campaign["key"]
            print(f"Reusing campaign {key} created {campaign['created_utc']} UTC")
            sites = campaign["sites"]
            recorded = campaign.get("baseline_probes", 0)
            if args.baseline_probes is not None and args.baseline_probes != recorded:
                print(
                    f"Note: that campaign used {recorded} baseline probes; "
                    f"--baseline-probes {args.baseline_probes} needs --new to take effect"
                )

    # A known campaign only needs its results fetched and analysed.
    if campaign:
        if not campaign["measurements"]:
            raise SystemExit(f"Campaign {key} has no measurements recorded")
        ids = [
            m
            for per_site in campaign["measurements"].values()
            for m in per_site.values()
        ]
        remaining = 0
        if campaign.get("status") != "complete":
            print("Waiting for measurements to finish...")
            remaining = WaitForSweep(ids, args.wait)
            if remaining:
                print(
                    f"{remaining} measurements are still running; results may be partial"
                )
        rows = BuildRows(
            campaign, refresh=args.refresh or campaign.get("status") != "complete"
        )
        if not rows:
            raise SystemExit("No results yet; try again later or raise --wait")
        campaign["status"] = "complete" if not remaining else "partial"
        SaveCampaigns(campaigns)

        Analyse(rows, campaign, country, args)
        return 0

    # No campaign yet: show the plan, and only spend credits on request.
    if not sites:
        raise SystemExit(
            "No websites could be selected; try a larger --per-category or --global-scan"
        )

    target = SelectProbes(
        FetchProbes(country, refresh=args.refresh),
        region,
        args.max_probes,
        args.seed,
        country,
    )
    if not target:
        raise SystemExit(
            f"No connected probes found in {country} ({RegionLabel(region)})"
        )

    # By default the baseline mirrors the target: as many probes as could be
    # selected inside the country, so the two rates rest on the same number of
    # observations and the cost of the campaign is exactly doubled.
    baseline_count = (
        len(target) if args.baseline_probes is None else args.baseline_probes
    )
    baseline = []
    if baseline_count > 0:
        baseline = SelectBaselineProbes(
            FetchWorldProbes(refresh=args.refresh), country, baseline_count, args.seed
        )
        if len(baseline) < baseline_count:
            print(
                f"Only {len(baseline)} baseline probes available, {baseline_count} requested"
            )
    probes = target + baseline

    cost, per_type, results = EstimateCost(sites, probes, types)
    PrintEstimate(
        sites, target, baseline, types, cost, per_type, results, country, region, key
    )
    PrintSites(sites)

    if not args.execute:
        print(
            "Nothing was created. Re-run the same command with --execute to create these measurements."
        )
        return 2

    env = {**ReadEnv(args.env_file)}
    api_key = env.get("RIPE_ATLAS_API_KEY")
    if not api_key:
        raise SystemExit(
            f"RIPE_ATLAS_API_KEY is not set. Add it to {args.env_file} as "
            "RIPE_ATLAS_API_KEY=... and try again."
        )

    print("Creating measurements...")
    campaign = CreateCampaign(
        country, region, sites, probes, types, args.af, api_key, key
    )
    campaign["tranco_list_id"] = list_id
    campaigns.append(campaign)
    SaveCampaigns(campaigns)

    ids = [
        m for per_site in campaign["measurements"].values() for m in per_site.values()
    ]
    print(f"Created {len(ids)} measurements; waiting for the sweep to finish...")
    remaining = WaitForSweep(ids, args.wait)

    rows = BuildRows(
        campaign, refresh=args.refresh or campaign.get("status") != "complete"
    )
    if not rows:
        raise SystemExit(
            "Measurements were created but no results arrived yet; run the script again later."
        )

    campaign["status"] = "complete" if not remaining else "partial"
    SaveCampaigns(campaigns)

    Analyse(rows, campaign, country, args)

    return 0


def Analyse(rows, campaign, country, args):
    """Everything that happens after the results are in: tables and figures."""

    sites_summary = SummariseSites(rows)
    categories = SummariseCategories(rows)
    coverage = SummariseCoverage(rows, campaign)
    paths, asn_names = SummarisePaths(rows, country)

    WriteTables(rows, sites_summary, categories, coverage, paths)
    if not args.no_figures:
        PlotHeatmap(rows, "reachability_heatmap.png", country)
        PlotLatency(categories, "reachability_latency.png")
        PlotPaths(paths, asn_names, country, "reachability_paths.png")

    PrintSummary(categories, coverage, country)
    print(
        "Wrote reachability_matrix.csv, reachability_summary.csv, "
        "reachability_categories.csv, reachability_coverage.csv, "
        "reachability_paths.csv and figures"
    )

    return 0


if __name__ == "__main__":
    raise SystemExit(Main())
