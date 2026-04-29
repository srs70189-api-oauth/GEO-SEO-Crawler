#!/usr/bin/env python3
"""
Cisco Community GEO/SEO Audit Crawler  (Deep Edition v2)
=======================================================
Performs a deep-structure audit of https://community.cisco.com/ to identify
how content can be optimized for Generative Engine Optimization (GEO) so
that "approved solutions" and high-value community content surface in
LLM-driven search (ChatGPT, Claude, Gemini) and Google AI Overviews.

v2 changes vs. the original script:
  * Depth raised: MAX_DEPTH = 10
  * Scope raised: MAX_PAGES = 5000
  * Sitemap-based seeding  — ingests /sitemap.xml (+ nested sitemap indexes)
    so the crawl reaches thread pages the BFS would never find unaided.
  * robots.txt + AI-bot allowlist audit  — explicitly checks GPTBot,
    OAI-SearchBot, ChatGPT-User, PerplexityBot, ClaudeBot, anthropic-ai,
    Google-Extended, Applebot-Extended, Bytespider, CCBot.
  * /llms.txt detection (emerging GEO standard for LLM-friendly site maps).
  * Priority queue  — thread / accepted-answer URL patterns (`/td-p/`,
    `/qa-p/`, `/discussion/`, etc.) are crawled first so partial runs
    still capture the highest-value content.
  * Concurrent fetching  — ThreadPoolExecutor (default 6 workers) with a
    per-worker polite delay and adaptive back-off on 429 / 5xx.
  * Retry with exponential back-off on transient failures.
  * Richer per-page signals: canonical URL, og:type, language,
    dateModified / dateCreated, internal + external link counts,
    image alt-text coverage %, TL;DR / summary-block detection,
    microdata @itemtype (not just JSON-LD).
  * Duplicate-title / duplicate-H1 clustering (content cannibalization).
  * Output: CSV, JSON, and executive Markdown report.
  * Health-score rubric updated to weight AI-bot allowlist compliance.
  * Resumable: checkpoint file stores the priority queue, visited set,
    and all accumulated records.

Outputs:
  - cisco_community_geo_audit.csv   (raw page-level data)
  - cisco_community_geo_audit.json  (same data, machine-readable)
  - cisco_community_geo_report.md   (executive Markdown report)

Safety governors:
  - MAX_DEPTH       (default: 10)
  - MAX_PAGES       (default: 5000)
  - MAX_WORKERS     (default: 6)
  - REQUEST_DELAY   (default: 0.25s per worker) — politeness floor
  - REQUEST_TIMEOUT (default: 12s)
"""

from __future__ import annotations

import heapq
import itertools
import json
import os as _os
import random
import re
import sys
import threading
import time
from collections import Counter, defaultdict, deque
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass, field
from typing import Iterable, Optional
from urllib.parse import urljoin, urlparse, urldefrag
from xml.etree import ElementTree as ET

import pandas as pd
import requests
from bs4 import BeautifulSoup

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
BASE_URL = "https://community.cisco.com/"
ALLOWED_HOST = "community.cisco.com"
SITE_NAME = "Cisco Community"
ORG_NAME = "Cisco"

MAX_DEPTH = 10
MAX_PAGES = 5000
MAX_WORKERS = 6              # concurrent HTTP workers
REQUEST_DELAY = 0.25         # per-worker polite floor (seconds)
REQUEST_TIMEOUT = 12         # seconds per request
MAX_RETRIES = 3              # per-URL retry budget on transient failures
FLUSH_EVERY = 100            # flush partial CSV / checkpoint every N pages
SITEMAP_MAX_URLS = 8000      # cap sitemap seed ingestion

USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36 "
    "GeoSEOAuditCrawler/2.0"
)

# URL fragments / patterns to skip (asset endpoints, login, etc.)
SKIP_PATTERNS = re.compile(
    r"(/login|/logout|/register|/sign-in|/sign-up|/print/|/rss/|"
    r"/feed/|/static/|/plugins/custom/|/html/assets/|"
    r"\.(?:png|jpe?g|gif|webp|svg|ico|pdf|zip|mp4|mp3|css|js|json|xml)(?:\?|$))",
    re.IGNORECASE,
)

# URL patterns that indicate HIGH-VALUE solution / thread / Q&A content.
# These are pushed to the front of the priority queue.
HIGH_VALUE_URL_PATTERNS = re.compile(
    r"(/td-p/|/qa-p/|/m-p/|/bd-p/|/tkb-p/|"
    r"/discussion[s]?/|/question[s]?/|/thread/|/solved/|/solution/|/answer/|"
    r"/how-to/|/kb/|/knowledge-base/|/documentation/|/tutorial/)",
    re.IGNORECASE,
)

# Medium-value: forum / category / board listing pages (hubs).
MEDIUM_VALUE_URL_PATTERNS = re.compile(
    r"(/ct-p/|/category/|/board/|/forum/|/group[s]?/|/community/)",
    re.IGNORECASE,
)

# Keywords that signal "Approved Solution" type content
SOLUTION_SIGNALS = [
    "approved solution",
    "marked as solution",
    "accepted solution",
    "solved",
    "resolved",
    "answered",
    "solution",
    "answer",
]

# AI bots that matter for GEO surfacing. Presence of explicit Allow (or
# absence of Disallow) on these is the single biggest off-page GEO lever.
AI_BOTS = [
    "GPTBot",
    "OAI-SearchBot",
    "ChatGPT-User",
    "ClaudeBot",
    "anthropic-ai",
    "Claude-Web",
    "PerplexityBot",
    "Perplexity-User",
    "Google-Extended",
    "Applebot-Extended",
    "Bytespider",
    "CCBot",
    "Amazonbot",
    "Cohere-ai",
    "DuckAssistBot",
    "Meta-ExternalAgent",
    "YouBot",
]

CSV_OUT = "cisco_community_geo_audit.csv"
JSON_OUT = "cisco_community_geo_audit.json"
MD_OUT = "cisco_community_geo_report.md"
CHECKPOINT_FILE = "cisco_crawl_checkpoint.json"
BOT_AUDIT_FILE = "cisco_community_bot_audit.json"

# When CISCO_CRAWL_CHUNK (or GEO_CRAWL_CHUNK) is set, the crawler will stop
# after that many new pages this invocation (so it fits in a bounded shell
# timeout). Without it, it runs until MAX_PAGES is hit.
CHUNK_PAGES = int(_os.environ.get("CISCO_CRAWL_CHUNK")
                  or _os.environ.get("GEO_CRAWL_CHUNK")
                  or "0") or None


# ---------------------------------------------------------------------------
# Data model
# ---------------------------------------------------------------------------
@dataclass
class PageRecord:
    url: str
    status: int = 0
    depth: int = 0
    page_title: str = ""
    h1_header: str = ""
    h2_count: int = 0
    h3_count: int = 0
    meta_description: str = ""
    canonical_url: str = ""
    og_type: str = ""
    language: str = ""
    primary_tag: str = ""
    schema_detected: str = ""
    microdata_detected: str = ""
    date_modified: str = ""
    date_published: str = ""
    has_solution_signal: bool = False
    solution_signal_terms: str = ""
    has_tldr_block: bool = False
    list_count: int = 0
    table_count: int = 0
    word_count: int = 0
    internal_link_count: int = 0
    external_link_count: int = 0
    image_count: int = 0
    image_alt_coverage: float = 0.0
    fetch_time_ms: int = 0
    content_density_score: float = 0.0
    schema_attribution_readiness_score: float = 0.0
    geo_optimization_opportunity: str = ""
    error: str = ""


# ---------------------------------------------------------------------------
# HTTP / parsing helpers
# ---------------------------------------------------------------------------
_backoff_lock = threading.Lock()
_adaptive_delay = [REQUEST_DELAY]  # mutable single-slot shared delay


def _get_delay() -> float:
    with _backoff_lock:
        return _adaptive_delay[0]


def _bump_delay(reason: str) -> None:
    with _backoff_lock:
        cur = _adaptive_delay[0]
        new = min(cur * 1.5 + 0.1, 5.0)
        _adaptive_delay[0] = new
        print(f"  ! adaptive back-off: delay {cur:.2f}s -> {new:.2f}s ({reason})",
              file=sys.stderr)


def _relax_delay() -> None:
    with _backoff_lock:
        cur = _adaptive_delay[0]
        if cur > REQUEST_DELAY:
            _adaptive_delay[0] = max(cur * 0.9, REQUEST_DELAY)


def fetch(url: str, session: requests.Session,
          extra_headers: Optional[dict] = None) -> tuple[Optional[requests.Response], int]:
    """Polite GET with retry + exponential back-off.
    Returns (response, elapsed_ms). response is None on permanent failure."""
    headers = {"User-Agent": USER_AGENT, "Accept": "text/html,*/*;q=0.9",
               "Accept-Language": "en-US,en;q=0.9"}
    if extra_headers:
        headers.update(extra_headers)

    start = time.monotonic()
    for attempt in range(1, MAX_RETRIES + 1):
        try:
            time.sleep(_get_delay())
            resp = session.get(
                url,
                timeout=REQUEST_TIMEOUT,
                headers=headers,
                allow_redirects=True,
            )
            elapsed_ms = int((time.monotonic() - start) * 1000)
            if resp.status_code in (429, 503):
                _bump_delay(f"{resp.status_code} on {url}")
                if attempt < MAX_RETRIES:
                    time.sleep((2 ** attempt) + random.random())
                    continue
            elif 500 <= resp.status_code < 600:
                if attempt < MAX_RETRIES:
                    time.sleep((2 ** attempt) + random.random())
                    continue
            else:
                _relax_delay()
            return resp, elapsed_ms
        except requests.RequestException as exc:
            print(f"  ! request error (try {attempt}/{MAX_RETRIES}) for {url}: {exc}",
                  file=sys.stderr)
            if attempt < MAX_RETRIES:
                time.sleep((2 ** attempt) + random.random())
    return None, int((time.monotonic() - start) * 1000)


def normalize_url(url: str, base: str) -> Optional[str]:
    """Resolve, strip fragment, validate same-host and skip-list."""
    if not url:
        return None
    absolute = urljoin(base, url)
    absolute, _ = urldefrag(absolute)
    parsed = urlparse(absolute)
    if parsed.scheme not in ("http", "https"):
        return None
    if parsed.netloc.lower() != ALLOWED_HOST:
        return None
    if SKIP_PATTERNS.search(parsed.path or ""):
        return None
    return parsed._replace(fragment="").geturl()


def url_priority(url: str) -> int:
    """Lower = crawled first. 0 for solution/thread, 1 for category, 2 default."""
    if HIGH_VALUE_URL_PATTERNS.search(url):
        return 0
    if MEDIUM_VALUE_URL_PATTERNS.search(url):
        return 1
    return 2


def extract_jsonld_types(soup: BeautifulSoup) -> tuple[list[str], dict]:
    """Pull @type values and key dates from any JSON-LD script blocks."""
    types: list[str] = []
    meta = {"dateModified": "", "datePublished": ""}
    for tag in soup.find_all("script", type="application/ld+json"):
        raw = tag.string or tag.get_text() or ""
        if not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except (json.JSONDecodeError, ValueError):
            continue

        def collect(node):
            if isinstance(node, dict):
                t = node.get("@type")
                if isinstance(t, str):
                    types.append(t)
                elif isinstance(t, list):
                    types.extend([x for x in t if isinstance(x, str)])
                for key in ("dateModified", "datePublished"):
                    val = node.get(key)
                    if isinstance(val, str) and not meta[key]:
                        meta[key] = val[:40]
                if "@graph" in node and isinstance(node["@graph"], list):
                    for g in node["@graph"]:
                        collect(g)
                for v in node.values():
                    if isinstance(v, (dict, list)):
                        collect(v)
            elif isinstance(node, list):
                for item in node:
                    collect(item)

        collect(data)
    # de-dupe preserving order
    seen, ordered = set(), []
    for t in types:
        if t not in seen:
            seen.add(t)
            ordered.append(t)
    return ordered, meta


def extract_microdata_types(soup: BeautifulSoup) -> list[str]:
    """Pull itemtype URIs (microdata) — fall-back signal when JSON-LD missing."""
    types: list[str] = []
    for el in soup.find_all(attrs={"itemtype": True}):
        it = el.get("itemtype", "")
        if isinstance(it, str):
            # Last path segment is the type name
            name = it.rstrip("/").split("/")[-1]
            if name and name not in types:
                types.append(name)
    return types


def extract_primary_tag(soup: BeautifulSoup) -> str:
    """Most likely 'primary tag' via meta keywords, og:section, breadcrumb, etc."""
    mk = soup.find("meta", attrs={"name": re.compile("keywords", re.I)})
    if mk and mk.get("content"):
        first = mk["content"].split(",")[0].strip()
        if first:
            return first[:80]

    for prop in ("article:section", "og:section"):
        m = soup.find("meta", attrs={"property": prop})
        if m and m.get("content"):
            return m["content"].strip()[:80]

    crumbs = soup.select(
        "nav[aria-label*='breadcrumb' i] a, ol.breadcrumb a, "
        ".breadcrumb a, .lia-breadcrumb a, [class*='Breadcrumb'] a"
    )
    if crumbs:
        text = crumbs[-1].get_text(strip=True)
        if text:
            return text[:80]

    for sel in ["[class*='tag-']", "[class*='Tag']",
                "[class*='label-']", "[class*='Label']"]:
        el = soup.select_one(sel)
        if el:
            text = el.get_text(strip=True)
            if text and len(text) < 80:
                return text
    return ""


def detect_solution_signals(text: str, soup: BeautifulSoup) -> tuple[bool, list[str]]:
    """Look for 'approved solution' / 'resolved' / 'answered' markers."""
    haystack = text.lower()
    found: list[str] = []
    for term in SOLUTION_SIGNALS:
        if term in haystack:
            found.append(term)
    for cls in ["lia-accepted-solution", "accepted-solution",
                "accepted-answer", "solved", "is-solution"]:
        if soup.select_one(f"[class*='{cls}']"):
            if cls not in found:
                found.append(cls)
    return (len(found) > 0, found)


def detect_tldr_block(soup: BeautifulSoup) -> bool:
    """Detect a TL;DR / summary / BLUF block near the top of the page.
    LLMs preferentially quote the first ~200 tokens; a curated summary here
    massively improves extraction fidelity."""
    candidates = []
    for el in soup.find_all(["section", "div", "p", "aside", "blockquote"], limit=40):
        txt = (el.get_text(" ", strip=True) or "").lower()
        if not txt or len(txt) > 500:
            continue
        if any(marker in txt for marker in
               ("tl;dr", "tldr", "summary:", "bottom line", "in short",
                "key takeaway", "bluf")):
            candidates.append(el)
            break
    return bool(candidates)


def compute_schema_attribution_score(schema_types: list[str],
                                     microdata_types: list[str]) -> float:
    """Schema & Attribution Readiness Score (0–1)."""
    all_types = set(schema_types) | set(microdata_types)
    if not all_types:
        return 0.0
    score = 0.0
    if all_types & {"QAPage", "Question", "Answer", "FAQPage"}:
        score += 0.40
    if all_types & {"HowTo", "TechArticle", "Article", "BlogPosting",
                    "DefinedTerm", "DefinedTermSet", "SoftwareApplication"}:
        score += 0.20
    if all_types & {"Organization", "WebSite", "WebPage"}:
        score += 0.20
    if "BreadcrumbList" in all_types:
        score += 0.10
    score += 0.10  # baseline for having any structured data
    return round(min(score, 1.0), 3)


def compute_density(word_count: int, list_count: int, table_count: int,
                    h2_count: int, h3_count: int,
                    schema_types: list[str], has_tldr: bool) -> float:
    """Content Density Score (0–1)."""
    score = 0.0
    score += min(word_count / 600.0, 1.0) * 0.22
    structured = list_count + (table_count * 2)
    score += min(structured / 5.0, 1.0) * 0.22
    headings = h2_count + h3_count
    score += min(headings / 6.0, 1.0) * 0.18
    geo_friendly = {
        "FAQPage", "HowTo", "Article", "QAPage", "Question", "Answer",
        "TechArticle", "DefinedTerm", "DefinedTermSet", "SoftwareApplication",
        "BreadcrumbList",
    }
    if any(t in geo_friendly for t in schema_types):
        score += 0.28
    elif schema_types:
        score += 0.10
    if has_tldr:
        score += 0.10
    return round(min(score, 1.0), 3)


def derive_opportunity(rec: PageRecord, schema_types: list[str]) -> str:
    """One-line, prioritized GEO optimization recommendation per page."""
    issues: list[str] = []

    if not schema_types and not rec.microdata_detected:
        issues.append(
            "Add JSON-LD schema (QAPage/Question/Answer or FAQPage) so LLMs "
            "can attribute this content to Cisco."
        )
    else:
        ideal = {"QAPage", "Question", "Answer", "FAQPage", "HowTo", "TechArticle"}
        combined = set(schema_types) | set(
            (rec.microdata_detected or "").split(",") if rec.microdata_detected else []
        )
        if not (combined & ideal):
            issues.append(
                f"Detected schema {schema_types or rec.microdata_detected} "
                "lacks Q&A/HowTo/FAQ semantics; add Question + Answer schema "
                "with acceptedAnswer."
            )

    if rec.has_solution_signal and "acceptedAnswer" not in (rec.schema_detected or ""):
        issues.append(
            "Page contains a Solution/Answer marker but no acceptedAnswer "
            "schema — wrap the approved solution in Question→acceptedAnswer JSON-LD."
        )

    if not rec.h1_header:
        issues.append("Missing H1 — add a single descriptive H1 with the question/topic.")

    if not rec.meta_description:
        issues.append("Missing meta description — add a 150-160 char summary of the answer.")

    if rec.list_count == 0 and rec.table_count == 0 and rec.word_count > 150:
        issues.append(
            "No lists or tables — restructure prose into bulleted steps so "
            "LLMs can extract 'snackable' facts."
        )

    if not rec.has_tldr_block and rec.word_count > 300:
        issues.append(
            "No TL;DR / summary block at top — add a BLUF paragraph so the "
            "first 200 tokens carry the accepted answer."
        )

    if not rec.primary_tag:
        issues.append(
            "No primary tag/taxonomy detected — apply consistent topic taxonomy "
            "(product + version + workflow) for knowledge-graph coherence."
        )

    if not rec.canonical_url:
        issues.append(
            "Missing canonical URL — add rel=canonical to prevent duplicate-"
            "URL dilution of LLM citation authority."
        )

    if not rec.date_modified:
        issues.append(
            "No dateModified in schema — freshness is a ranking signal for "
            "AI Overviews; emit ISO-8601 dateModified on every thread."
        )

    if rec.image_count > 0 and rec.image_alt_coverage < 0.5:
        issues.append(
            f"{int((1-rec.image_alt_coverage)*100)}% of images lack alt text — "
            "add descriptive alt so multimodal LLMs can reason about screenshots."
        )

    if rec.word_count < 80 and rec.status == 200:
        issues.append("Thin content (<80 words) — expand or de-index to avoid noise.")

    if not issues:
        return "Solid baseline; maintain freshness via dateModified and expand tags."
    return " | ".join(issues[:3])


# ---------------------------------------------------------------------------
# Sitemap + robots.txt + llms.txt seeding
# ---------------------------------------------------------------------------
def fetch_sitemap_urls(session: requests.Session, base: str,
                       limit: int = SITEMAP_MAX_URLS) -> list[str]:
    """Walk /sitemap.xml (and sitemap indexes it references) and return
    unique same-host URLs. Safely bounded by `limit`."""
    seeds = [
        urljoin(base, "/sitemap.xml"),
        urljoin(base, "/sitemap_index.xml"),
    ]
    visited: set[str] = set()
    collected: list[str] = []
    to_visit = list(seeds)

    while to_visit and len(collected) < limit:
        sm_url = to_visit.pop(0)
        if sm_url in visited:
            continue
        visited.add(sm_url)
        try:
            resp = session.get(sm_url, timeout=REQUEST_TIMEOUT,
                               headers={"User-Agent": USER_AGENT})
        except requests.RequestException as exc:
            print(f"  ! sitemap fetch error {sm_url}: {exc}", file=sys.stderr)
            continue
        if resp.status_code != 200 or not resp.text.strip():
            continue
        try:
            root = ET.fromstring(resp.text)
        except ET.ParseError:
            continue
        tag = root.tag.lower()
        ns = "{http://www.sitemaps.org/schemas/sitemap/0.9}"
        # sitemap index — recurse
        if tag.endswith("sitemapindex"):
            for sm in root.findall(f"{ns}sitemap"):
                loc = sm.find(f"{ns}loc")
                if loc is not None and loc.text:
                    to_visit.append(loc.text.strip())
        else:
            for url_el in root.findall(f"{ns}url"):
                loc = url_el.find(f"{ns}loc")
                if loc is not None and loc.text:
                    norm = normalize_url(loc.text.strip(), base)
                    if norm:
                        collected.append(norm)
                        if len(collected) >= limit:
                            break
    # de-dupe preserving order
    seen: set[str] = set()
    out: list[str] = []
    for u in collected:
        if u not in seen:
            seen.add(u)
            out.append(u)
    print(f"Sitemap seeding: {len(out)} URLs discovered "
          f"({len(visited)} sitemaps parsed)")
    return out


def audit_robots_txt(session: requests.Session, base: str) -> dict:
    """Parse robots.txt and check status of every AI bot we care about."""
    url = urljoin(base, "/robots.txt")
    out: dict = {"url": url, "fetched": False, "raw": "",
                 "agents": {}, "sitemaps": [], "ai_bot_status": {}}
    try:
        resp = session.get(url, timeout=REQUEST_TIMEOUT,
                           headers={"User-Agent": USER_AGENT})
    except requests.RequestException as exc:
        out["error"] = str(exc)
        return out
    if resp.status_code != 200:
        out["error"] = f"HTTP {resp.status_code}"
        return out
    out["fetched"] = True
    out["raw"] = resp.text[:40000]

    # Minimal robots.txt parser: group rules by user-agent.
    agents: dict[str, dict[str, list[str]]] = {}
    current: list[str] = []
    for raw_line in resp.text.splitlines():
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            current = []
            continue
        if ":" not in line:
            continue
        key, _, val = line.partition(":")
        key, val = key.strip().lower(), val.strip()
        if key == "user-agent":
            current = [val]
            agents.setdefault(val, {"allow": [], "disallow": []})
        elif key == "allow" and current:
            for a in current:
                agents.setdefault(a, {"allow": [], "disallow": []})
                agents[a]["allow"].append(val)
        elif key == "disallow" and current:
            for a in current:
                agents.setdefault(a, {"allow": [], "disallow": []})
                agents[a]["disallow"].append(val)
        elif key == "sitemap":
            out["sitemaps"].append(val)
    out["agents"] = agents

    star = agents.get("*", {"allow": [], "disallow": []})
    for bot in AI_BOTS:
        # case-insensitive lookup
        match = None
        for a in agents:
            if a.lower() == bot.lower():
                match = agents[a]
                break
        if match is None:
            # falls under '*' rules
            blocked = any(d == "/" for d in star.get("disallow", []))
            out["ai_bot_status"][bot] = {
                "explicit_rule": False,
                "effective": "blocked_by_wildcard" if blocked else "allowed_via_wildcard",
                "disallow": star.get("disallow", []),
                "allow": star.get("allow", []),
            }
        else:
            blocked = any(d == "/" for d in match.get("disallow", []))
            out["ai_bot_status"][bot] = {
                "explicit_rule": True,
                "effective": "blocked" if blocked else "allowed",
                "disallow": match.get("disallow", []),
                "allow": match.get("allow", []),
            }
    return out


def check_llms_txt(session: requests.Session, base: str) -> dict:
    """Check for /llms.txt and /llms-full.txt (emerging GEO standard)."""
    out: dict = {}
    for path in ("/llms.txt", "/llms-full.txt"):
        url = urljoin(base, path)
        try:
            resp = session.get(url, timeout=REQUEST_TIMEOUT,
                               headers={"User-Agent": USER_AGENT})
            out[path] = {"status": resp.status_code,
                         "present": resp.status_code == 200
                         and "text" in (resp.headers.get("content-type", "")
                                        .lower())}
        except requests.RequestException as exc:
            out[path] = {"status": 0, "present": False, "error": str(exc)}
    return out


# ---------------------------------------------------------------------------
# Priority queue + concurrent crawler
# ---------------------------------------------------------------------------
class PriorityQueue:
    """Thread-safe priority queue of (priority, counter, url, depth)."""

    def __init__(self) -> None:
        self._heap: list[tuple[int, int, str, int]] = []
        self._counter = itertools.count()
        self._lock = threading.Lock()

    def push(self, url: str, depth: int, priority: int) -> None:
        with self._lock:
            heapq.heappush(self._heap,
                           (priority, next(self._counter), url, depth))

    def pop(self) -> Optional[tuple[int, int, str, int]]:
        with self._lock:
            if not self._heap:
                return None
            return heapq.heappop(self._heap)

    def __len__(self) -> int:
        with self._lock:
            return len(self._heap)

    def snapshot(self) -> list[tuple[int, int, str, int]]:
        with self._lock:
            return list(self._heap)

    def restore(self, items: Iterable[tuple[int, int, str, int]]) -> None:
        with self._lock:
            self._heap = list(items)
            heapq.heapify(self._heap)
            # Advance counter past any we restored
            max_c = max((c for _, c, _, _ in self._heap), default=-1)
            self._counter = itertools.count(max_c + 1)

def normalize_legacy_record_text(records: list[PageRecord]) -> None:
    """Normalize legacy checkpoint wording to current site branding."""
    for rec in records:
        if rec.geo_optimization_opportunity:
            text = rec.geo_optimization_opportunity
            text = re.sub(r"\b[Ee]sri's\b", "Cisco's", text)
            text = re.sub(r"\b[Ee]sri\b", "Cisco", text)
            text = text.replace("ArcGIS UI", "Cisco UI")
            rec.geo_optimization_opportunity = text


def save_checkpoint(visited: set[str], pq: PriorityQueue,
                    records: list[PageRecord],
                    path: str = CHECKPOINT_FILE) -> None:
    data = {
        "visited": list(visited),
        "queue": [list(t) for t in pq.snapshot()],
        "records": [r.__dict__ for r in records],
    }
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh)
    _os.replace(tmp, path)


def load_checkpoint(path: str = CHECKPOINT_FILE):
    if not _os.path.exists(path):
        return None
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        visited = set(data.get("visited", []))
        pq = PriorityQueue()
        items = []
        for row in data.get("queue", []):
            # Backward-compat: old checkpoints stored (url, depth) tuples.
            if len(row) == 2:
                url, depth = row
                items.append((url_priority(url), 0, url, depth))
            else:
                pr, c, url, depth = row
                items.append((pr, c, url, depth))
        pq.restore(items)
        records = [PageRecord(**r) for r in data.get("records", [])]
        normalize_legacy_record_text(records)
        return visited, pq, records
    except Exception as exc:
        print(f"  ! checkpoint load failed: {exc}", file=sys.stderr)
        return None


def process_response(url: str, depth: int, resp: requests.Response,
                     elapsed_ms: int) -> tuple[PageRecord, list[str]]:
    """Parse an HTTP response into a PageRecord + outbound same-host links."""
    rec = PageRecord(url=url, depth=depth, status=resp.status_code,
                     fetch_time_ms=elapsed_ms)
    ctype = (resp.headers.get("content-type") or "").lower()
    if "text/html" not in ctype or resp.status_code >= 400:
        rec.error = f"non_html_or_error:{ctype}"
        return rec, []

    try:
        soup = BeautifulSoup(resp.text, "lxml")
    except Exception:
        soup = BeautifulSoup(resp.text, "html.parser")

    # <html lang="...">
    html_tag = soup.find("html")
    if html_tag and html_tag.get("lang"):
        rec.language = html_tag["lang"].strip()[:20]

    # Title
    if soup.title and soup.title.string:
        rec.page_title = soup.title.string.strip()[:300]

    # H1 / H2 / H3
    h1 = soup.find("h1")
    if h1:
        rec.h1_header = h1.get_text(" ", strip=True)[:300]
    rec.h2_count = len(soup.find_all("h2"))
    rec.h3_count = len(soup.find_all("h3"))

    # Meta description
    md = soup.find("meta", attrs={"name": re.compile("description", re.I)})
    if md and md.get("content"):
        rec.meta_description = md["content"].strip()[:400]

    # Canonical
    canon = soup.find("link", rel=lambda v: v and "canonical" in v)
    if canon and canon.get("href"):
        rec.canonical_url = canon["href"].strip()[:500]

    # og:type
    ogt = soup.find("meta", attrs={"property": "og:type"})
    if ogt and ogt.get("content"):
        rec.og_type = ogt["content"].strip()[:80]

    # Tagging / taxonomy
    rec.primary_tag = extract_primary_tag(soup)

    # JSON-LD + microdata
    schema_types, sm_meta = extract_jsonld_types(soup)
    rec.schema_detected = ",".join(schema_types) if schema_types else ""
    rec.date_modified = sm_meta.get("dateModified", "")
    rec.date_published = sm_meta.get("datePublished", "")
    microdata_types = extract_microdata_types(soup)
    rec.microdata_detected = ",".join(microdata_types) if microdata_types else ""

    # Content body signals
    body_text = soup.get_text(" ", strip=True)
    rec.word_count = len(body_text.split())
    rec.list_count = len(soup.find_all(["ul", "ol"]))
    rec.table_count = len(soup.find_all("table"))

    # Images + alt coverage
    imgs = soup.find_all("img")
    rec.image_count = len(imgs)
    if imgs:
        with_alt = sum(1 for i in imgs if (i.get("alt") or "").strip())
        rec.image_alt_coverage = round(with_alt / len(imgs), 3)

    # Links
    outbound: list[str] = []
    internal = external = 0
    for a in soup.find_all("a", href=True):
        href = a["href"]
        absolute = urljoin(url, href)
        parsed = urlparse(absolute)
        if parsed.netloc.lower() == ALLOWED_HOST:
            internal += 1
            nxt = normalize_url(href, url)
            if nxt:
                outbound.append(nxt)
        elif parsed.scheme in ("http", "https"):
            external += 1
    rec.internal_link_count = internal
    rec.external_link_count = external

    # Solution + TL;DR signals
    signal, terms = detect_solution_signals(body_text, soup)
    rec.has_solution_signal = signal
    rec.solution_signal_terms = ",".join(terms[:6])
    rec.has_tldr_block = detect_tldr_block(soup)

    rec.content_density_score = compute_density(
        rec.word_count, rec.list_count, rec.table_count,
        rec.h2_count, rec.h3_count, schema_types, rec.has_tldr_block,
    )
    rec.schema_attribution_readiness_score = compute_schema_attribution_score(
        schema_types, microdata_types,
    )
    rec.geo_optimization_opportunity = derive_opportunity(rec, schema_types)
    return rec, outbound


def crawl(seed: str = BASE_URL) -> tuple[list[PageRecord], dict, dict]:
    session = requests.Session()

    # Bot / llms.txt audit happen once, up-front
    bot_audit = audit_robots_txt(session, seed)
    llms_audit = check_llms_txt(session, seed)

    resumed = load_checkpoint()
    if resumed is not None:
        visited, pq, records = resumed
        print(f"Resuming crawl: {len(records)} pages collected, "
              f"{len(pq)} URLs queued, {len(visited)} visited.\n")
    else:
        visited = set()
        pq = PriorityQueue()
        pq.push(seed, 0, url_priority(seed))
        # Seed with sitemap URLs at depth 1 (respecting MAX_DEPTH)
        sitemap_urls = fetch_sitemap_urls(session, seed)
        for u in sitemap_urls:
            if u not in visited:
                pq.push(u, 1, url_priority(u))
        # Also seed robots-declared sitemaps
        for sm in bot_audit.get("sitemaps", []):
            norm = normalize_url(sm, seed)
            if norm:
                pq.push(norm, 1, url_priority(norm))
        records = []
        print(f"Starting crawl: {seed}")
        print(f"MAX_DEPTH={MAX_DEPTH}  MAX_PAGES={MAX_PAGES}  "
              f"workers={MAX_WORKERS}  delay={REQUEST_DELAY}s\n")

    if CHUNK_PAGES:
        print(f"(Chunk mode: stopping after {CHUNK_PAGES} new pages this run.)\n")
    chunk_start = len(records)

    stop = False
    inflight: dict[Future, tuple[str, int]] = {}

    def submit_next(executor: ThreadPoolExecutor) -> bool:
        while len(inflight) < MAX_WORKERS and len(records) + len(inflight) < MAX_PAGES:
            item = pq.pop()
            if item is None:
                return False
            _pr, _c, url, depth = item
            if url in visited or depth > MAX_DEPTH:
                continue
            visited.add(url)
            fut = executor.submit(fetch, url, session)
            inflight[fut] = (url, depth)
        return True

    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as executor:
        submit_next(executor)
        while inflight and not stop:
            done, _pending = wait(list(inflight.keys()),
                                  return_when=FIRST_COMPLETED)
            for fut in done:
                url, depth = inflight.pop(fut)
                try:
                    resp, elapsed_ms = fut.result()
                except Exception as exc:
                    print(f"  ! worker exception on {url}: {exc}", file=sys.stderr)
                    rec = PageRecord(url=url, depth=depth, error=f"worker_exc:{exc}")
                    records.append(rec)
                    continue

                if resp is None:
                    rec = PageRecord(url=url, depth=depth,
                                     fetch_time_ms=elapsed_ms,
                                     error="request_failed")
                    records.append(rec)
                else:
                    rec, outbound = process_response(url, depth, resp, elapsed_ms)
                    records.append(rec)
                    if depth < MAX_DEPTH:
                        for nxt in outbound:
                            if nxt not in visited:
                                pq.push(nxt, depth + 1, url_priority(nxt))

                print(f"[{len(records)}/{MAX_PAGES}] d={depth} "
                      f"p={url_priority(url)} {url}")

                if len(records) % FLUSH_EVERY == 0:
                    try:
                        export_csv(records, CSV_OUT)
                        save_checkpoint(visited, pq, records)
                    except Exception as exc:
                        print(f"  ! flush error: {exc}", file=sys.stderr)

                if CHUNK_PAGES and (len(records) - chunk_start) >= CHUNK_PAGES:
                    print(f"\n(Reached chunk limit of {CHUNK_PAGES} new pages — "
                          f"saving checkpoint and exiting.)")
                    stop = True
                    break
                if len(records) >= MAX_PAGES:
                    stop = True
                    break

            if not stop:
                submit_next(executor)
            # natural exit: queue empty AND nothing in-flight
            if not inflight and len(pq) == 0:
                break

    if stop and inflight:
        # Cancel what we can; in-flight futures may still complete in background
        for fut in list(inflight.keys()):
            fut.cancel()

    # Persist final checkpoint + CSV
    save_checkpoint(visited, pq, records)
    export_csv(records, CSV_OUT)

    if not stop and len(pq) == 0:
        # Fully drained: clean up checkpoint
        print(f"\nCrawl complete. Pages collected: {len(records)}")
        if _os.path.exists(CHECKPOINT_FILE):
            try:
                _os.remove(CHECKPOINT_FILE)
            except OSError:
                pass

    return records, bot_audit, llms_audit


# ---------------------------------------------------------------------------
# Reporting
# ---------------------------------------------------------------------------
def export_csv(records: list[PageRecord], path: str = CSV_OUT) -> pd.DataFrame:
    rows = [r.__dict__ for r in records]
    df = pd.DataFrame(rows)
    # Stable column order
    preferred = [
        "url", "status", "depth", "page_title", "h1_header",
        "meta_description", "canonical_url", "og_type", "language",
        "primary_tag", "schema_detected", "microdata_detected",
        "date_modified", "date_published",
        "has_solution_signal", "solution_signal_terms", "has_tldr_block",
        "h2_count", "h3_count", "list_count", "table_count",
        "word_count", "internal_link_count", "external_link_count",
        "image_count", "image_alt_coverage", "fetch_time_ms",
        "content_density_score", "schema_attribution_readiness_score",
        "geo_optimization_opportunity", "error",
    ]
    cols = [c for c in preferred if c in df.columns] + \
           [c for c in df.columns if c not in preferred]
    df = df[cols] if not df.empty else df

    csv_header_map = {
        "url": "URL",
        "status": "HTTP_Status",
        "depth": "Depth",
        "page_title": "Page_Title",
        "h1_header": "H1_Header",
        "meta_description": "Meta_Description",
        "canonical_url": "canonical_url",
        "og_type": "og_type",
        "language": "language",
        "primary_tag": "Primary_Tag",
        "schema_detected": "Schema_Detected",
        "microdata_detected": "microdata_detected",
        "date_modified": "date_modified",
        "date_published": "date_published",
        "has_solution_signal": "Has_Solution_Signal",
        "solution_signal_terms": "Solution_Signal_Terms",
        "has_tldr_block": "has_tldr_block",
        "h2_count": "H2_Count",
        "h3_count": "H3_Count",
        "list_count": "List_Count",
        "table_count": "Table_Count",
        "word_count": "Word_Count",
        "internal_link_count": "internal_link_count",
        "external_link_count": "external_link_count",
        "image_count": "image_count",
        "image_alt_coverage": "image_alt_coverage",
        "fetch_time_ms": "fetch_time_ms",
        "content_density_score": "Content_Density_Score",
        "schema_attribution_readiness_score": "Schema_Attribution_Readiness_Score",
        "geo_optimization_opportunity": "GEO_Optimization_Opportunity",
        "error": "Error",
    }
    df_export = df.rename(columns=csv_header_map)
    df_export.to_csv(path, index=False)
    print(f"CSV written: {path}  ({len(df)} rows)")
    return df


def export_json(records: list[PageRecord], path: str = JSON_OUT) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        json.dump([r.__dict__ for r in records], fh, indent=2)
    print(f"JSON written: {path}  ({len(records)} rows)")


def compute_health_score(df: pd.DataFrame, bot_audit: dict) -> int:
    """GEO Readiness Health Score (0–100). Weighted average of:
      - % pages with any JSON-LD schema               (20 pts)
      - % pages with GEO-friendly schema (Q&A/FAQ)    (18 pts)
      - mean Content_Density_Score                    (18 pts)
      - % solution pages with acceptedAnswer schema   (14 pts)
      - % pages with primary tag/taxonomy             (8 pts)
      - % pages with meta description                 (7 pts)
      - AI-bot allowlist compliance                   (15 pts)
    """
    if df.empty:
        return 0
    valid = df[df["status"] == 200]
    if valid.empty:
        return 0

    pct_schema = (valid["schema_detected"].str.len() > 0).mean()

    geo_friendly_re = re.compile(
        r"(?:QAPage|Question|Answer|FAQPage|HowTo|TechArticle|DefinedTerm)"
    )
    pct_geo_schema = valid["schema_detected"].str.contains(
        geo_friendly_re, na=False).mean()

    mean_density = valid["content_density_score"].mean()

    sol = valid[valid["has_solution_signal"] == True]  # noqa: E712
    if len(sol) > 0:
        pct_sol_with_aa = sol["schema_detected"].str.contains("Answer", na=False).mean()
    else:
        pct_sol_with_aa = 0.0

    pct_tag = (valid["primary_tag"].str.len() > 0).mean()
    pct_meta = (valid["meta_description"].str.len() > 0).mean()

    # AI-bot allowlist compliance: fraction of critical bots that are
    # effectively allowed.
    critical_bots = ["GPTBot", "OAI-SearchBot", "ClaudeBot",
                     "PerplexityBot", "Google-Extended"]
    statuses = bot_audit.get("ai_bot_status", {})
    if statuses:
        allowed = sum(
            1 for b in critical_bots
            if statuses.get(b, {}).get("effective", "").startswith("allowed")
        )
        bot_compliance = allowed / len(critical_bots)
    else:
        bot_compliance = 0.0

    score = (
        pct_schema * 20
        + pct_geo_schema * 18
        + mean_density * 18
        + pct_sol_with_aa * 14
        + pct_tag * 8
        + pct_meta * 7
        + bot_compliance * 15
    )
    return int(round(score))


def _duplicate_clusters(series: pd.Series, min_size: int = 2, top: int = 10):
    """Group identical non-empty strings and return the largest clusters."""
    s = series.fillna("").astype(str).str.strip()
    s = s[s.str.len() > 0]
    counts = s.value_counts()
    dupes = counts[counts >= min_size].head(top)
    return dupes


def generate_report(df: pd.DataFrame, bot_audit: dict, llms_audit: dict,
                    script_text: str, path: str = MD_OUT) -> None:
    total = len(df)
    if df.empty:
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(f"# {SITE_NAME} — GEO/SEO Audit\n\n_No pages crawled._\n")
        print(f"Markdown report written (empty): {path}")
        return

    ok = int((df["status"] == 200).sum())
    errored = int((df["status"] != 200).sum())
    valid = df[df["status"] == 200]

    pct_schema = (valid["schema_detected"].str.len() > 0).mean() if len(valid) else 0
    pct_meta = (valid["meta_description"].str.len() > 0).mean() if len(valid) else 0
    pct_h1 = (valid["h1_header"].str.len() > 0).mean() if len(valid) else 0
    pct_tag = (valid["primary_tag"].str.len() > 0).mean() if len(valid) else 0
    pct_canonical = (valid["canonical_url"].str.len() > 0).mean() if len(valid) else 0
    pct_tldr = (valid["has_tldr_block"] == True).mean() if len(valid) else 0  # noqa: E712
    pct_datemod = (valid["date_modified"].str.len() > 0).mean() if len(valid) else 0
    n_solution = int(valid["has_solution_signal"].sum()) if len(valid) else 0
    n_sol_w_answer_schema = (
        int(valid[valid["has_solution_signal"]]
            ["schema_detected"].str.contains("Answer", na=False).sum())
        if len(valid) else 0
    )
    mean_density = valid["content_density_score"].mean() if len(valid) else 0
    mean_attr = valid["schema_attribution_readiness_score"].mean() if len(valid) else 0
    mean_fetch_ms = valid["fetch_time_ms"].mean() if len(valid) else 0
    mean_alt = valid["image_alt_coverage"].mean() if len(valid) else 0

    schema_counts: dict[str, int] = {}
    for s in valid["schema_detected"].fillna(""):
        for t in [x for x in s.split(",") if x]:
            schema_counts[t] = schema_counts.get(t, 0) + 1
    top_schemas = sorted(schema_counts.items(), key=lambda kv: -kv[1])[:12]

    tag_counts: dict[str, int] = {}
    for t in valid["primary_tag"].fillna(""):
        if t:
            tag_counts[t] = tag_counts.get(t, 0) + 1
    top_tags = sorted(tag_counts.items(), key=lambda kv: -kv[1])[:15]

    dup_titles = _duplicate_clusters(valid["page_title"], min_size=3, top=10)
    dup_h1s = _duplicate_clusters(valid["h1_header"], min_size=3, top=10)

    health = compute_health_score(df, bot_audit)

    if health >= 75:
        verdict = "Strong"
    elif health >= 50:
        verdict = "Moderate — meaningful gaps"
    elif health >= 25:
        verdict = "Weak — material risk to LLM surfacing"
    else:
        verdict = "Critical — LLMs cannot reliably attribute or cite this content"

    sample_opps = (
        valid[valid["content_density_score"] < 0.5]
        [["url", "geo_optimization_opportunity"]]
        .head(20)
    )

    md: list[str] = []
    md.append(f"# {SITE_NAME} — GEO/SEO Readiness Audit")
    md.append("")
    md.append(f"**Target:** {BASE_URL}  ")
    md.append(f"**Crawl scope:** depth ≤ {MAX_DEPTH}, pages ≤ {MAX_PAGES}, "
              f"workers = {MAX_WORKERS}, base delay = {REQUEST_DELAY}s  ")
    md.append(f"**Pages crawled:** {total}  (200 OK: {ok}, errored/non-HTML: {errored})  ")
    md.append(f"**Mean fetch time:** {mean_fetch_ms:.0f} ms  ")
    md.append("")
    md.append("---")
    md.append("")
    md.append("## 1. Audit Summary")
    md.append("")
    md.append(f"### GEO Readiness Health Score: **{health} / 100** — _{verdict}_")
    md.append("")
    md.append("| Pillar | Result |")
    md.append("| --- | --- |")
    md.append(f"| Pages with any JSON-LD schema | **{pct_schema*100:.1f}%** |")
    md.append(f"| Pages with H1 | **{pct_h1*100:.1f}%** |")
    md.append(f"| Pages with meta description | **{pct_meta*100:.1f}%** |")
    md.append(f"| Pages with canonical URL | **{pct_canonical*100:.1f}%** |")
    md.append(f"| Pages with primary tag/taxonomy | **{pct_tag*100:.1f}%** |")
    md.append(f"| Pages with TL;DR / summary block | **{pct_tldr*100:.1f}%** |")
    md.append(f"| Pages with `dateModified` in schema | **{pct_datemod*100:.1f}%** |")
    md.append(f"| Mean image alt-text coverage | **{mean_alt*100:.1f}%** |")
    md.append(f"| Mean Content Density Score (0–1) | **{mean_density:.2f}** |")
    md.append(f"| Mean Schema Attribution Readiness Score (0–1) | **{mean_attr:.2f}** |")
    md.append(f"| Pages flagged Solution/Answer/Resolved | **{n_solution}** |")
    md.append(f"| Solution pages with `Answer`-style schema | **{n_sol_w_answer_schema}** |")
    md.append("")
    md.append(f"**What this score means:** the share of {SITE_NAME} content that "
              "an LLM can deterministically extract, attribute, and cite as an "
              "authoritative source for a user query. A high score means ChatGPT, "
              "Claude, Gemini, and Google AI Overviews can confidently surface "
              "Cisco's approved solutions; a low score means user queries get "
              "answered by third-party rewrites instead.")
    md.append("")
    md.append("---")
    md.append("")

    # Section 2 — AI Bot Allowlist
    md.append("## 2. AI Bot Allowlist (robots.txt)")
    md.append("")
    if bot_audit.get("fetched"):
        md.append(f"Fetched `{bot_audit['url']}` — "
                  f"{len(bot_audit.get('agents', {}))} user-agent blocks parsed, "
                  f"{len(bot_audit.get('sitemaps', []))} sitemaps declared.")
        md.append("")
        md.append("| Bot | Explicit rule? | Effective status |")
        md.append("| --- | --- | --- |")
        for bot, s in bot_audit.get("ai_bot_status", {}).items():
            md.append(f"| `{bot}` | {'yes' if s['explicit_rule'] else 'no (wildcard)'} "
                      f"| **{s['effective']}** |")
        md.append("")
        md.append("_`allowed` = the bot can crawl `/` based on current rules. "
                  "`blocked_by_wildcard` = no explicit rule, but `User-agent: *` "
                  "disallows `/` globally. `blocked` = explicit Disallow on the bot._")
    else:
        md.append(f"_Could not fetch `/robots.txt` "
                  f"({bot_audit.get('error', 'unknown error')}).  "
                  f"**Default state is 'crawlable' but auditors cannot verify.**_")
    md.append("")
    md.append("### `/llms.txt` (emerging LLM sitemap standard)")
    md.append("")
    md.append("| Path | HTTP | Present? |")
    md.append("| --- | ---: | --- |")
    for p, info in llms_audit.items():
        md.append(f"| `{p}` | {info.get('status', 0)} "
                  f"| {'yes' if info.get('present') else 'no'} |")
    md.append("")
    md.append("Publishing `/llms.txt` + `/llms-full.txt` gives LLM retrievers a "
              "curated index of high-value URLs and is becoming table stakes "
              "for GEO (Anthropic, Perplexity, and Mistral already honor it).")
    md.append("")
    md.append("---")
    md.append("")

    # Section 3 — Key findings
    md.append("## 3. Key Findings — The Gaps Preventing LLM Surfacing")
    md.append("")
    findings: list[str] = []
    if pct_schema < 0.7:
        findings.append(
            f"**Schema coverage gap.** Only {pct_schema*100:.0f}% of crawled pages "
            "expose JSON-LD. LLMs and AI Overviews rely on structured data as "
            "the primary attribution signal — without it, Cisco's expertise is "
            "invisible to the retrieval layer."
        )
    if n_solution > 0 and n_sol_w_answer_schema / max(n_solution, 1) < 0.5:
        findings.append(
            f"**Approved Solutions are not machine-readable.** {n_solution} pages "
            f"contain Solution/Answer/Resolved markers, but only "
            f"{n_sol_w_answer_schema} expose `Question`/`Answer` JSON-LD with "
            "`acceptedAnswer`. This is the single biggest GEO failure: the "
            "best content cannot be cited by an LLM as 'Cisco's answer'."
        )
    if mean_density < 0.5:
        findings.append(
            f"**Low information density.** Mean density score is "
            f"{mean_density:.2f}/1.0. Pages skew toward unstructured prose "
            "(few lists, few tables, missing headings). LLMs preferentially "
            "extract bulleted steps, definition tables, and Q&A blocks."
        )
    if pct_tldr < 0.2:
        findings.append(
            f"**Missing TL;DR blocks.** Only {pct_tldr*100:.0f}% of pages have "
            "a summary paragraph near the top. LLMs quote the first 200 tokens "
            "heavily — a curated TL;DR is the highest-leverage single edit."
        )
    if pct_tag < 0.7:
        findings.append(
            f"**Taxonomy fragmentation.** Only {pct_tag*100:.0f}% of pages "
            "carry a discoverable primary tag. Without a consistent topic "
            "taxonomy (product × version × workflow), LLMs cannot build a "
            "coherent knowledge graph of 'how Cisco products and workflows connect'."
        )
    if pct_datemod < 0.5:
        findings.append(
            f"**Freshness signals missing.** Only {pct_datemod*100:.0f}% of "
            "pages emit `dateModified` in structured data. AI Overviews weight "
            "freshness heavily; stale-looking content is demoted."
        )
    if pct_canonical < 0.8:
        findings.append(
            f"**Canonical URL gap.** {(1-pct_canonical)*100:.0f}% of pages "
            "lack `rel=canonical`, risking duplicate-URL dilution of citation "
            "authority across LLMs."
        )
    if pct_meta < 0.8:
        findings.append(
            f"**Meta description gaps.** {(1-pct_meta)*100:.0f}% of pages "
            "have no meta description — a missed chance to feed a curated "
            "summary into AI Overview snippets."
        )
    if pct_h1 < 0.9:
        findings.append(
            f"**H1 coverage gap.** {(1-pct_h1)*100:.0f}% of pages lack an H1 — "
            "weakens topical clarity for both classical SERPs and LLM context "
            "windows."
        )
    if mean_alt < 0.7:
        findings.append(
            f"**Image alt-text gap.** Mean alt-text coverage is "
            f"{mean_alt*100:.0f}%. Multimodal LLMs (GPT-4o, Gemini, Claude) "
            "use alt attributes to reason about screenshots of Cisco UI."
        )

    # Bot-level finding
    statuses = bot_audit.get("ai_bot_status", {})
    blocked_critical = [
        b for b in ["GPTBot", "OAI-SearchBot", "ClaudeBot",
                    "PerplexityBot", "Google-Extended"]
        if not statuses.get(b, {}).get("effective", "").startswith("allowed")
    ]
    if blocked_critical:
        findings.append(
            f"**AI bots blocked or unverified:** {', '.join(blocked_critical)}. "
            "If any of these is Disallowed, Cisco content is silently removed "
            "from ChatGPT / Claude / Perplexity / Google AI Overview eligibility."
        )

    if not findings:
        findings.append(
            "No structural blockers detected at the crawl scope sampled. "
            "Recommend deeper sweep or content-level review."
        )
    for i, f in enumerate(findings, 1):
        md.append(f"{i}. {f}")
    md.append("")

    if top_schemas:
        md.append("**Schema types observed (top 12):**")
        md.append("")
        md.append("| Schema @type | Pages |")
        md.append("| --- | ---: |")
        for t, c in top_schemas:
            md.append(f"| `{t}` | {c} |")
        md.append("")

    if top_tags:
        md.append("**Top primary tags / taxonomies (top 15):**")
        md.append("")
        md.append("| Tag | Pages |")
        md.append("| --- | ---: |")
        for t, c in top_tags:
            md.append(f"| {t[:80]} | {c} |")
        md.append("")

    # Duplicate clusters — content cannibalization
    if len(dup_titles) > 0 or len(dup_h1s) > 0:
        md.append("### Duplicate title / H1 clusters (content cannibalization)")
        md.append("")
        md.append("LLMs and AI Overviews deduplicate near-identical pages and "
                  "pick one canonical citation; duplicate titles split authority.")
        md.append("")
        if len(dup_titles) > 0:
            md.append("**Duplicate `<title>` values:**")
            md.append("")
            md.append("| Title | Occurrences |")
            md.append("| --- | ---: |")
            for title, count in dup_titles.items():
                md.append(f"| {title[:120]} | {count} |")
            md.append("")
        if len(dup_h1s) > 0:
            md.append("**Duplicate `<h1>` values:**")
            md.append("")
            md.append("| H1 | Occurrences |")
            md.append("| --- | ---: |")
            for h1, count in dup_h1s.items():
                md.append(f"| {h1[:120]} | {count} |")
            md.append("")

    md.append("---")
    md.append("")
    md.append("## 4. Optimization Roadmap (Recommendations)")
    md.append("")
    md.append("Ranked by impact on GEO surfacing of *Approved Solutions*.")
    md.append("")
    md.append("### P0 — Make Approved Solutions machine-citable")
    md.append("- For every thread containing an Approved Solution, emit "
              "`QAPage` JSON-LD with `mainEntity: Question` and a single "
              "`acceptedAnswer: Answer`. Include `author`, `dateCreated`, "
              "`dateModified`, `upvoteCount`, and `url`.")
    md.append("- Add `BreadcrumbList` JSON-LD on every thread, mirroring the "
              "Cisco community navigation (Community → Product → Forum → Thread).")
    md.append("- Prepend a TL;DR block with the accepted answer in the first "
              "~200 tokens of every solved thread.")
    md.append("")
    md.append("### P1 — Strengthen entity / attribution signals")
    md.append("- Add a site-wide `Organization` + `WebSite` `@graph` JSON-LD "
              "in the shared shell so LLMs always resolve the publisher to "
              "**Cisco** with the correct logo, sameAs links, and search action.")
    md.append("- For knowledge-base style pages, emit `TechArticle` or `HowTo` "
              "schema with `step` arrays.")
    md.append("- Publish `/llms.txt` + `/llms-full.txt` to expose a curated "
              "index of high-authority solutions and KB articles for LLM retrievers.")
    md.append("")
    md.append("### P2 — Restructure prose into snackable facts")
    md.append("- Convert step-by-step solutions from paragraphs into ordered lists. "
              "Convert comparison content into tables with header rows. LLM "
              "extractors weight `<ol>`, `<table>`, and `<dl>` far higher than `<p>`.")
    md.append("- Enforce a 1–2 sentence TL;DR block at the top of every thread.")
    md.append("")
    md.append("### P3 — Unify taxonomy for knowledge-graph coherence")
    md.append("- Enforce a consistent tag schema: `product` (Networking / "
              "Security / Collaboration / Data Center / DevNet) × `feature` × `workflow`. "
              "Surface tags as `keywords` on the page schema and as visible breadcrumbs.")
    md.append("- Add `dateModified` everywhere — freshness is a primary "
              "ranking signal for AI Overviews.")
    md.append("- Consolidate duplicate titles / H1s via canonicalization + "
              "redirects to stop authority fragmentation.")
    md.append("")
    md.append("### P4 — Bot allowlist + crawl hygiene")
    md.append("- In `/robots.txt`, explicitly **Allow** `GPTBot`, `OAI-SearchBot`, "
              "`ChatGPT-User`, `ClaudeBot`, `anthropic-ai`, `PerplexityBot`, "
              "`Google-Extended`, and `Applebot-Extended` on solution / KB directories.")
    md.append("- Backfill missing H1s, canonicals, meta descriptions, and image alt text.")
    md.append("- Confirm sitemap coverage: every high-authority thread URL "
              "should appear in `sitemap.xml` with an accurate `<lastmod>`.")
    md.append("")
    md.append("---")
    md.append("")

    md.append("## 5. Sample Page-Level Opportunities")
    md.append("")
    if not sample_opps.empty:
        md.append("| URL | Top GEO Opportunity |")
        md.append("| --- | --- |")
        for _, row in sample_opps.iterrows():
            url_short = (row["url"][:90] + "…") if len(row["url"]) > 90 else row["url"]
            opp = (row["geo_optimization_opportunity"] or "").replace("|", "/")
            md.append(f"| {url_short} | {opp} |")
    else:
        md.append("_No low-density pages found in the sample._")
    md.append("")
    md.append(f"Full per-page detail: see `{CSV_OUT}` / `{JSON_OUT}`.")
    md.append("")
    md.append("---")
    md.append("")
    md.append("## 6. Methodology — The Crawler")
    md.append("")
    md.append(f"- **Scope:** same-host priority BFS from `{BASE_URL}`, seeded "
              "by `/sitemap.xml` + declared sitemap indexes.")
    md.append(f"- **Safety governors:** `MAX_DEPTH={MAX_DEPTH}`, "
              f"`MAX_PAGES={MAX_PAGES}`, `MAX_WORKERS={MAX_WORKERS}`, "
              f"`REQUEST_DELAY={REQUEST_DELAY}s`, "
              f"`REQUEST_TIMEOUT={REQUEST_TIMEOUT}s`.")
    md.append("- **Adaptive politeness:** delay automatically backs off on "
              "429/503 and relaxes on clean responses; 3x retry with "
              "exponential back-off.")
    md.append("- **URL prioritization:** thread / QA / solution URL patterns "
              "crawled before forum/category hubs and misc pages so partial "
              "runs still capture the highest-value content.")
    md.append("- **Extraction:** `requests` + `BeautifulSoup` (lxml). JSON-LD "
              "parsed for `@type` and dateModified (including `@graph`); "
              "microdata `itemtype` parsed as fallback.")
    md.append("- **Solution signal detection:** keyword scan for "
              "_solution / answer / resolved / solved / approved_ plus "
              "Khoros-style class markers (`lia-accepted-solution`, etc.).")
    md.append("- **Content Density Score (0–1):** weighted blend of word count, "
              "lists+tables, heading hierarchy, presence of GEO-friendly schema "
              "types, and TL;DR/summary block.")
    md.append("- **Schema Attribution Readiness Score (0–1):** Q&A semantics "
              "(0.40), knowledge/how-to (0.20), entity identity (0.20), "
              "navigation (0.10), + 0.10 baseline. Microdata counts as a "
              "fallback signal.")
    md.append("- **Health Score:** weighted average of schema coverage, "
              "GEO-friendly schema coverage, mean density, accepted-answer "
              "schema coverage on solution pages, taxonomy coverage, "
              "meta-description coverage, and AI-bot allowlist compliance.")
    md.append("")
    md.append("### Complete Python Source")
    md.append("")
    md.append("```python")
    md.append(script_text)
    md.append("```")
    md.append("")

    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(md))
    print(f"Markdown report written: {path}")


# ---------------------------------------------------------------------------
# Entrypoint
# ---------------------------------------------------------------------------
def main() -> None:
    records, bot_audit, llms_audit = crawl(BASE_URL)
    df = export_csv(records, CSV_OUT)
    export_json(records, JSON_OUT)

    # Persist the bot audit alongside the report for downstream use
    with open(BOT_AUDIT_FILE, "w", encoding="utf-8") as fh:
        json.dump({"robots": bot_audit, "llms_txt": llms_audit}, fh, indent=2)
    print(f"Bot audit written: {BOT_AUDIT_FILE}")

    # In chunk mode, skip the heavy report until the crawl has actually finished
    if CHUNK_PAGES and _os.path.exists(CHECKPOINT_FILE):
        print(f"\nChunk done. {len(records)} pages so far. "
              f"Re-run to continue. (Checkpoint: {CHECKPOINT_FILE})")
        return

    with open(__file__, "r", encoding="utf-8") as fh:
        script_text = fh.read()
    generate_report(df, bot_audit, llms_audit, script_text, MD_OUT)
    print("\nDone.")


if __name__ == "__main__":
    main()
