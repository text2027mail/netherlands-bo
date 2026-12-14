#!/usr/bin/env python3
"""
Netherlands Indian Cinema Box-Office & Advance-Booking Tracker
(+ GitHub private-repo sync, + null-gross estimation, + precision-tier merge)

Modes:
  --mode-label boxoffice  → scrape today, seeds from advance/ first, writes boxoffice/
  --mode-label advance    → scrape target date, writes advance/
  --mode-label custom     → alias for advance

GitHub sync (optional):
  Env: GH_TOKEN, GH_REPO, GH_BRANCH (default main)
  Explicit --output disables sync.
  Exit codes: 0 ok · 1 no data · 2 push failed · 3 auth pre-check failed
"""

from __future__ import annotations

import argparse
import base64
import csv
import datetime as dt
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import quote, urlencode, urlparse
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup

try:
    from curl_cffi import requests as curl_cffi_requests  # type: ignore
except ImportError:
    curl_cffi_requests = None

try:
    import cloudscraper  # type: ignore
except ImportError:
    cloudscraper = None

AMSTERDAM_TZ = ZoneInfo("Europe/Amsterdam")

VUE_SOLD_STATUSES = {1, 4, 8, 9, 10, 11}
VUE_RESERVED_STATUSES = {4, 8, 10}
VUE_NOT_BOOKABLE = 12

# ─── GH sync + behavior config ─────────────────────────────────────────
GH_TOKEN_ENV = "GH_TOKEN"
GH_REPO_ENV = "GH_REPO"
GH_BRANCH_ENV = "GH_BRANCH"
GH_DEFAULT_BRANCH = "main"
MODE_LABEL = os.environ.get("MODE_LABEL", "advance").strip() or "advance"
ENABLE_ADVANCE_SEED = os.environ.get("ENABLE_ADVANCE_SEED", "true").lower() in ("1", "true", "yes")
NORMALIZE_CINEMA_KEY = os.environ.get("NORMALIZE_CINEMA_KEY", "false").lower() in ("1", "true", "yes")
ESTIMATED_ATP_FALLBACK = float(os.environ.get("ESTIMATED_ATP_EUR", "12.50"))

_PRECISION_RANK = {
    "schedule_only": 0,
    "capacity_only": 1,
    "live_occupancy": 2,
    "live_seat_map": 2,
}


@dataclass(frozen=True)
class BrowserProfile:
    name: str
    user_agent: str
    is_mobile: bool
    sec_ch_ua: Optional[str] = None
    sec_ch_ua_mobile: Optional[str] = None
    sec_ch_ua_platform: Optional[str] = None
    accept_language: str = "nl-NL,nl;q=0.9,en-US;q=0.8,en;q=0.7"


BROWSER_PROFILES: List[BrowserProfile] = [
    BrowserProfile(
        name="chrome-android-13",
        user_agent="Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36",
        is_mobile=True,
        sec_ch_ua='"Chromium";v="131", "Not_A Brand";v="24", "Google Chrome";v="131"',
        sec_ch_ua_mobile="?1", sec_ch_ua_platform='"Android"',
    ),
    BrowserProfile(
        name="chrome-win-131",
        user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
        is_mobile=False,
        sec_ch_ua='"Chromium";v="131", "Not_A Brand";v="24", "Google Chrome";v="131"',
        sec_ch_ua_mobile="?0", sec_ch_ua_platform='"Windows"',
    ),
    BrowserProfile(
        name="chrome-mac-131",
        user_agent="Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
        is_mobile=False,
        sec_ch_ua='"Chromium";v="131", "Not_A Brand";v="24", "Google Chrome";v="131"',
        sec_ch_ua_mobile="?0", sec_ch_ua_platform='"macOS"',
    ),
    BrowserProfile(
        name="firefox-win-133",
        user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:133.0) Gecko/20100101 Firefox/133.0",
        is_mobile=False,
    ),
    BrowserProfile(
        name="safari-ios-18",
        user_agent="Mozilla/5.0 (iPhone; CPU iPhone OS 18_1 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.1 Mobile/15E148 Safari/604.1",
        is_mobile=True,
    ),
    BrowserProfile(
        name="edge-win-131",
        user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36 Edg/131.0.0.0",
        is_mobile=False,
        sec_ch_ua='"Microsoft Edge";v="131", "Chromium";v="131", "Not_A Brand";v="24"',
        sec_ch_ua_mobile="?0", sec_ch_ua_platform='"Windows"',
    ),
]


@dataclass
class ProxyNode:
    url: str
    is_residential: bool
    healthy: bool = True
    failures: int = 0
    cooldown_until: float = 0.0
    avg_latency_ms: float = 400.0


class ProxyPool:
    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._nodes: List[ProxyNode] = []
        self._cursor = 0
        self._health_checked_at = 0.0
        res = os.environ.get("RESIDENTIAL_PROXY_URL", "").strip()
        if res:
            self._nodes.append(ProxyNode(url=res, is_residential=True))
        raw_list = os.environ.get("PROXY_URLS", "").strip()
        for entry in re.split(r"[\s,;]+", raw_list):
            entry = entry.strip()
            if not entry or any(n.url == entry for n in self._nodes):
                continue
            self._nodes.append(ProxyNode(url=entry, is_residential=False))

    def has_proxies(self) -> bool:
        return len(self._nodes) > 0

    def next_proxy(self, prefer_residential: bool = False) -> Optional[ProxyNode]:
        with self._lock:
            now = time.time()
            usable = [n for n in self._nodes if n.cooldown_until <= now]
            if not usable and self._nodes:
                usable = sorted(self._nodes, key=lambda n: n.cooldown_until)[:1]
            if not usable:
                return None
            if prefer_residential:
                res_nodes = [n for n in usable if n.is_residential]
                if res_nodes:
                    return res_nodes[0]
            node = usable[self._cursor % len(usable)]
            self._cursor += 1
            return node

    def record_success(self, node: Optional[ProxyNode], latency_ms: float) -> None:
        if not node:
            return
        with self._lock:
            node.healthy = True
            node.failures = 0
            node.cooldown_until = 0.0
            node.avg_latency_ms = round(node.avg_latency_ms * 0.7 + latency_ms * 0.3, 1)

    def record_failure(self, node: Optional[ProxyNode]) -> None:
        if not node:
            return
        with self._lock:
            node.failures += 1
            backoff_s = min(300.0, (2 ** min(node.failures, 6)) * 5.0)
            node.cooldown_until = time.time() + backoff_s
            if node.failures >= 3:
                node.healthy = False

    def run_health_checks(self) -> None:
        if not self._nodes:
            return
        now = time.time()
        if now - self._health_checked_at < 300.0:
            return
        self._health_checked_at = now
        for node in list(self._nodes):
            t0 = time.time()
            try:
                r = requests.get(
                    "https://api.cineville.nl/venues?page[limit]=1",
                    proxies={"http": node.url, "https": node.url},
                    timeout=8,
                )
                if 200 <= r.status_code < 400:
                    self.record_success(node, (time.time() - t0) * 1000.0)
                else:
                    self.record_failure(node)
            except Exception:
                self.record_failure(node)


@dataclass
class HostCircuit:
    consecutive_failures: int = 0
    open_until: float = 0.0


class ResilientHttpClient:
    def __init__(self) -> None:
        self.proxy_pool = ProxyPool()
        self._lock = threading.Lock()
        self._cookie_jars: Dict[str, Dict[str, str]] = {}
        self._circuits: Dict[str, HostCircuit] = {}
        self._cache: Dict[str, Tuple[float, int, str]] = {}
        self._stale_cache: Dict[str, Tuple[int, str]] = {}
        self._profile_idx = 0
        self._session = requests.Session()
        adapter = requests.adapters.HTTPAdapter(pool_connections=32, pool_maxsize=64)
        self._session.mount("https://", adapter)
        self._session.mount("http://", adapter)

    def _next_profile(self, prefer_mobile: bool) -> BrowserProfile:
        with self._lock:
            candidates = [p for p in BROWSER_PROFILES if p.is_mobile] if prefer_mobile else BROWSER_PROFILES
            prof = candidates[self._profile_idx % len(candidates)]
            self._profile_idx += 1
            return prof

    def _build_headers(self, url, prof, extra, expect_json):
        parsed = urlparse(url)
        host = parsed.hostname or ""
        headers = {
            "User-Agent": prof.user_agent,
            "Accept": ("application/json, text/plain, */*" if expect_json else "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"),
            "Accept-Language": prof.accept_language,
            "Referer": f"{parsed.scheme}://{parsed.netloc}/",
        }
        if prof.sec_ch_ua:
            headers["Sec-CH-UA"] = prof.sec_ch_ua
            if prof.sec_ch_ua_mobile:
                headers["Sec-CH-UA-Mobile"] = prof.sec_ch_ua_mobile
            if prof.sec_ch_ua_platform:
                headers["Sec-CH-UA-Platform"] = prof.sec_ch_ua_platform
        if extra:
            headers.update(extra)
        with self._lock:
            jar = self._cookie_jars.get(host)
            if jar and "Cookie" not in headers:
                headers["Cookie"] = "; ".join(f"{k}={v}" for k, v in jar.items())
        return headers

    def _store_cookies(self, host, cookies_dict):
        if not cookies_dict or not host:
            return
        with self._lock:
            jar = self._cookie_jars.setdefault(host, {})
            jar.update(cookies_dict)

    @staticmethod
    def _is_challenge_block(status, text):
        if status in (403, 429, 503, 520, 521, 522, 523, 524):
            return True
        head = text[:2000].lower()
        return any(m in head for m in (
            "just a moment", "cf-browser-verification", "_cf_chl_opt",
            "attention required! | cloudflare", "access denied",
            "error from ip", "ddos-guard",
        ))

    def _try_curl_cffi(self, method, url, headers, body, proxy, timeout):
        if curl_cffi_requests is None:
            return None
        try:
            proxies = {"http": proxy.url, "https": proxy.url} if proxy else None
            r = curl_cffi_requests.request(method, url, headers=headers, data=body, proxies=proxies, impersonate="chrome", timeout=timeout)
            return r.status_code, r.text, dict(r.cookies)
        except Exception:
            return None

    def _try_curl_subprocess(self, method, url, headers, body, proxy, timeout):
        try:
            cmd = ["curl", "-sS", "-L", "--http2", "--max-time", str(max(3, int(timeout))), "-X", method, "-w", "\n__STATUS__:%{http_code}"]
            for k, v in headers.items():
                if k.lower() in ("connection", "content-length", "host"):
                    continue
                cmd.extend(["-H", f"{k}: {v}"])
            if body is not None:
                cmd.extend(["--data-raw", body])
            if proxy:
                cmd.extend(["-x", proxy.url])
            cmd.append(url)
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 2)
            out = proc.stdout or ""
            idx = out.rfind("\n__STATUS__:")
            if idx == -1:
                return None
            status = int(out[idx + 12:].strip() or "0")
            return status, out[:idx]
        except Exception:
            return None

    def _try_cloudscraper(self, method, url, headers, body, proxy, timeout):
        if cloudscraper is None:
            return None
        try:
            scraper = cloudscraper.create_scraper()
            proxies = {"http": proxy.url, "https": proxy.url} if proxy else None
            r = scraper.request(method, url, headers=headers, data=body, proxies=proxies, timeout=timeout)
            return r.status_code, r.text, dict(r.cookies)
        except Exception:
            return None

    def _try_flaresolverr(self, method, url, body, proxy):
        fs_url = os.environ.get("FLARESOLVERR_URL", "").strip()
        if not fs_url:
            return None
        if not fs_url.endswith("/v1"):
            fs_url = f"{fs_url.rstrip('/')}/v1"
        payload = {
            "cmd": "request.post" if method == "POST" else "request.get",
            "url": url, "maxTimeout": 45000,
        }
        if method == "POST" and body:
            payload["postData"] = body
        if proxy:
            payload["proxy"] = {"url": proxy.url}
        try:
            r = requests.post(fs_url, json=payload, timeout=50)
            if not r.ok:
                return None
            data = r.json()
            sol = data.get("solution") or {}
            cookies = {c["name"]: c["value"] for c in (sol.get("cookies") or []) if c.get("name")}
            return int(sol.get("status") or 200), str(sol.get("response") or ""), cookies
        except Exception:
            return None

    def _try_headless_browser(self, url, proxy):
        if os.environ.get("ENABLE_PLAYWRIGHT") == "1" or os.environ.get("BROWSER_WS_ENDPOINT"):
            try:
                from playwright.sync_api import sync_playwright  # type: ignore
                with sync_playwright() as p:
                    ws = os.environ.get("BROWSER_WS_ENDPOINT", "").strip()
                    if ws:
                        browser = p.chromium.connect_over_cdp(ws)
                    else:
                        launch_opts = {"headless": True}
                        if proxy:
                            launch_opts["proxy"] = {"server": proxy.url}
                        browser = p.chromium.launch(**launch_opts)
                    ctx = browser.new_context(user_agent=BROWSER_PROFILES[1].user_agent, locale="nl-NL")
                    page = ctx.new_page()
                    resp = page.goto(url, wait_until="domcontentloaded", timeout=25000)
                    page.wait_for_timeout(1200)
                    html = page.content()
                    cookies = {c["name"]: c["value"] for c in ctx.cookies()}
                    status = resp.status if resp else 200
                    browser.close()
                    return status, html, cookies
            except Exception:
                pass
        if os.environ.get("ENABLE_SELENIUM") == "1" or os.environ.get("SELENIUM_REMOTE_URL"):
            try:
                from selenium import webdriver  # type: ignore
                from selenium.webdriver.chrome.options import Options  # type: ignore
                opts = Options()
                opts.add_argument("--headless=new")
                opts.add_argument("--no-sandbox")
                opts.add_argument("--disable-dev-shm-usage")
                opts.add_argument("--lang=nl-NL")
                if proxy:
                    opts.add_argument(f"--proxy-server={proxy.url}")
                remote = os.environ.get("SELENIUM_REMOTE_URL", "").strip()
                driver = webdriver.Remote(command_executor=remote, options=opts) if remote else webdriver.Chrome(options=opts)
                driver.set_page_load_timeout(25)
                driver.get(url)
                html = driver.page_source
                cookies = {c["name"]: c["value"] for c in driver.get_cookies()}
                driver.quit()
                return 200, html, cookies
            except Exception:
                pass
        return None

    def request(self, url, method="GET", headers=None, body=None, params=None, expect_json=False,
                prefer_mobile=False, prefer_residential=False, cache_ttl=0.0, timeout=14.0, max_retries=2):
        if params:
            sep = "&" if "?" in url else "?"
            url = f"{url}{sep}{urlencode(params)}"

        cache_key = f"{method}:{url}:{body or ''}"
        if method == "GET" and cache_ttl > 0:
            hit = self._cache.get(cache_key)
            if hit and time.time() < hit[0]:
                return hit[1], hit[2], requests.structures.CaseInsensitiveDict()

        host = urlparse(url).hostname or ""
        with self._lock:
            circ = self._circuits.setdefault(host, HostCircuit())
            if circ.open_until > time.time():
                stale = self._stale_cache.get(cache_key)
                if stale:
                    return stale[0], stale[1], requests.structures.CaseInsensitiveDict()

        last_status = 0
        last_text = ""
        last_headers = requests.structures.CaseInsensitiveDict()
        last_err = None

        for attempt in range(max_retries + 1):
            prof = self._next_profile(prefer_mobile)
            req_headers = self._build_headers(url, prof, headers, expect_json)
            proxy = self.proxy_pool.next_proxy(prefer_residential or attempt > 0)
            proxies = {"http": proxy.url, "https": proxy.url} if proxy else None
            t0 = time.time()
            try:
                r = self._session.request(method, url, headers=req_headers, data=body, proxies=proxies, timeout=timeout)
                last_status = r.status_code
                last_text = r.text
                last_headers = r.headers
                self._store_cookies(host, dict(r.cookies))

                if 200 <= r.status_code < 400 and not self._is_challenge_block(r.status_code, r.text):
                    self.proxy_pool.record_success(proxy, (time.time() - t0) * 1000.0)
                    with self._lock:
                        self._circuits[host] = HostCircuit()
                    if method == "GET" and cache_ttl > 0:
                        self._cache[cache_key] = (time.time() + cache_ttl, r.status_code, r.text)
                    if method == "GET":
                        self._stale_cache[cache_key] = (r.status_code, r.text)
                    return r.status_code, r.text, r.headers

                self.proxy_pool.record_failure(proxy)

                if self._is_challenge_block(r.status_code, r.text):
                    cffi_res = self._try_curl_cffi(method, url, req_headers, body, proxy, timeout)
                    if cffi_res and 200 <= cffi_res[0] < 400 and not self._is_challenge_block(cffi_res[0], cffi_res[1]):
                        self._store_cookies(host, cffi_res[2])
                        if method == "GET" and cache_ttl > 0:
                            self._cache[cache_key] = (time.time() + cache_ttl, cffi_res[0], cffi_res[1])
                        if method == "GET":
                            self._stale_cache[cache_key] = (cffi_res[0], cffi_res[1])
                        return cffi_res[0], cffi_res[1], last_headers

                    curl_res = self._try_curl_subprocess(method, url, req_headers, body, proxy, timeout)
                    if curl_res and 200 <= curl_res[0] < 400 and not self._is_challenge_block(curl_res[0], curl_res[1]):
                        if method == "GET" and cache_ttl > 0:
                            self._cache[cache_key] = (time.time() + cache_ttl, curl_res[0], curl_res[1])
                        if method == "GET":
                            self._stale_cache[cache_key] = (curl_res[0], curl_res[1])
                        return curl_res[0], curl_res[1], last_headers

                    cs_res = self._try_cloudscraper(method, url, req_headers, body, proxy, timeout)
                    if cs_res and 200 <= cs_res[0] < 400 and not self._is_challenge_block(cs_res[0], cs_res[1]):
                        self._store_cookies(host, cs_res[2])
                        if method == "GET" and cache_ttl > 0:
                            self._cache[cache_key] = (time.time() + cache_ttl, cs_res[0], cs_res[1])
                        if method == "GET":
                            self._stale_cache[cache_key] = (cs_res[0], cs_res[1])
                        return cs_res[0], cs_res[1], last_headers

                retry_after = r.headers.get("Retry-After")
                if retry_after and retry_after.isdigit():
                    delay = min(12.0, float(retry_after))
                else:
                    delay = min(5.0, (0.35 * (2 ** attempt)) + random.uniform(0.05, 0.35))
                if attempt < max_retries:
                    time.sleep(delay)
            except Exception as exc:
                last_err = exc
                self.proxy_pool.record_failure(proxy)
                if attempt < max_retries:
                    time.sleep(min(5.0, (0.35 * (2 ** attempt)) + random.uniform(0.05, 0.35)))

        if method == "GET" and (last_status == 0 or self._is_challenge_block(last_status, last_text)):
            proxy = self.proxy_pool.next_proxy(prefer_residential=True)
            fs_res = self._try_flaresolverr(method, url, body, proxy)
            if fs_res and 200 <= fs_res[0] < 400 and not self._is_challenge_block(fs_res[0], fs_res[1]):
                self._store_cookies(host, fs_res[2])
                if cache_ttl > 0:
                    self._cache[cache_key] = (time.time() + cache_ttl, fs_res[0], fs_res[1])
                self._stale_cache[cache_key] = (fs_res[0], fs_res[1])
                return fs_res[0], fs_res[1], last_headers

            hb_res = self._try_headless_browser(url, proxy)
            if hb_res and 200 <= hb_res[0] < 400 and not self._is_challenge_block(hb_res[0], hb_res[1]):
                self._store_cookies(host, hb_res[2])
                if cache_ttl > 0:
                    self._cache[cache_key] = (time.time() + cache_ttl, hb_res[0], hb_res[1])
                self._stale_cache[cache_key] = (hb_res[0], hb_res[1])
                return hb_res[0], hb_res[1], last_headers

        if method == "GET" and cache_key in self._stale_cache:
            st_status, st_text = self._stale_cache[cache_key]
            return st_status, st_text, last_headers

        with self._lock:
            circ = self._circuits.setdefault(host, HostCircuit())
            circ.consecutive_failures += 1
            if circ.consecutive_failures >= 5:
                circ.open_until = time.time() + 45.0

        if last_status > 0:
            return last_status, last_text, last_headers
        if last_err:
            raise last_err
        raise RuntimeError(f"Request failed for {url}")

    def get_json(self, url, **kwargs):
        status, text, _ = self.request(url, expect_json=True, **kwargs)
        if status < 200 or status >= 400:
            raise RuntimeError(f"HTTP {status} from {url}")
        return json.loads(text)

    def get_text(self, url, **kwargs):
        status, text, _ = self.request(url, **kwargs)
        return status, text


HTTP = ResilientHttpClient()

# ---------------------------------------------------------------------------
# INDIAN MOVIE CLASSIFIER
# ---------------------------------------------------------------------------

INDIAN_LANGUAGES = [
    "hindi", "tamil", "telugu", "malayalam", "punjabi",
    "marathi", "kannada", "bengali", "gujarati", "bhojpuri",
]

KNOWN_INDIAN_PEOPLE = [
    "shah rukh khan", "salman khan", "aamir khan", "ranbir kapoor",
    "hrithik roshan", "akshay kumar", "ajay devgn", "deepika padukone",
    "alia bhatt", "shraddha kapoor", "katrina kaif", "kareena kapoor",
    "ranveer singh", "vicky kaushal", "kartik aaryan", "varun dhawan",
    "anil kapoor", "abhishek bachchan", "amitabh bachchan", "suhana khan",
    "arshad warsi", "anupam kher", "randeep hooda", "chitrangada singh",
    "shruti seth", "shaad randhawa", "seema pahwa", "saumya tandon",
    "sai pallavi", "ravi dubey", "prabhas", "allu arjun", "ram charan",
    "jr ntr", "rajinikanth", "joseph vijay", "kamal haasan", "mohanlal",
    "mammootty", "dulquer salmaan", "fahadh faasil", "dhanush", "suriya",
    "ajith kumar", "sivakarthikeyan", "mahesh babu", "pawan kalyan",
    "chiranjeevi", "rashmika mandanna", "yash", "rishab shetty",
    "diljit dosanjh", "gippy grewal", "ammy virk", "sonam bajwa",
    "siddharth anand", "nitesh tiwari", "rajamouli", "atlee",
    "lokesh kanagaraj", "nag ashwin", "laxman utekar", "rajkumar hirani",
    "satyajit ray",
]

KNOWN_INDIAN_TITLES = {
    "maatrubhumi: may war rest in peace", "maatrubhumi", "yeh prem mol liya",
    "eetha", "ramayana", "pather panchali",
}

EXCLUDED_NON_INDIAN_TITLES = (
    "lord of the rings", "amziah king", "comeback king",
    "honolulu king", "til kingdom come", "lion king",
    "moonrise kingdom", "king of kings", "kenmure street",
)

ISO_INDIAN_LANGS = {
    "hi": "Hindi", "ta": "Tamil", "te": "Telugu", "ml": "Malayalam",
    "mr": "Marathi", "kn": "Kannada", "bn": "Bengali", "gu": "Gujarati",
}


def classify_indian_movie(title, genres=None, cast=None, director=None, attributes=None, tags=None):
    title_l = title.lower().strip()
    if any(ex in title_l for ex in EXCLUDED_NON_INDIAN_TITLES):
        return False, "", "Excluded non-Indian title"
    genres_l = [g.lower() for g in (genres or [])]
    attrs_l = [a.lower() for a in (attributes or [])]
    tags_l = [t.lower() for t in (tags or [])]
    combined = " ".join(genres_l + attrs_l + tags_l)
    people = f"{cast or ''} {director or ''}".lower()
    if any(k in combined for k in ("bollywood", "indiase", "indian")):
        lang = next((l.capitalize() for l in INDIAN_LANGUAGES if re.search(rf"\b{l}\b", combined)), "Hindi")
        return True, lang, "Tagged Bollywood / Indian"
    for lang in INDIAN_LANGUAGES:
        if any(lang in a for a in attrs_l) or re.search(rf"\({lang}\)", title, re.I):
            return True, lang.capitalize(), f"Spoken language: {lang.capitalize()}"
    for person in KNOWN_INDIAN_PEOPLE:
        if person in people:
            lang = next((l.capitalize() for l in INDIAN_LANGUAGES if re.search(rf"\b{l}\b", combined)), "Hindi")
            return True, lang, f"Indian cast/director ({person})"
    if title_l in KNOWN_INDIAN_TITLES:
        if title_l == "eetha":
            return True, "Marathi", "Verified Indian release"
        if title_l == "pather panchali":
            return True, "Bengali", "Verified Indian release"
        return True, "Hindi", "Verified Indian release"
    return False, "", "Non-Indian release"


def _norm_title_key(title):
    cleaned = re.sub(
        r"\((?:ov|nl|hindi|tamil|telugu|malayalam|punjabi|marathi|2d|3d|imax|4dx)\)",
        "", title.lower(), flags=re.I,
    )
    return re.sub(r"[^a-z0-9]+", " ", cleaned).strip()


def _norm_venue_key(name):
    cleaned = re.sub(r"\b(?:filmtheater|filmhuis|bioscoop|cinema|de)\b", "", name.lower())
    return re.sub(r"[^a-z0-9]+", "", cleaned).strip()


_NL_CITY_TAIL_RE = re.compile(
    r"\b(amsterdam|rotterdam|den haag|the hague|utrecht|eindhoven|breda|groningen|"
    r"nijmegen|arnhem|haarlem|zoetermeer|delft|tilburg|almere|maastricht|leeuwarden|"
    r"zwolle|ede|oss|emmen|enschede|dordrecht|schiedam|zaandam|helmond|purmerend|"
    r"vlaardingen|gorinchem|kerkrade|hoorn|scheveningen|spuimarkt|arena|noord|"
    r"leidsche rijn|jaarbeurs|rembrandt|de kuip|schouwburgplein|buitenhof|ypenburg|"
    r"stappegoor|de pijp|vu)\b",
    re.I,
)


def _norm_cinema_key(name: str) -> str:
    """Strip trailing city/branch tokens so venue renames don't orphan records.
    Off by default — set NORMALIZE_CINEMA_KEY=true to enable."""
    n = (name or "").lower()
    n = _NL_CITY_TAIL_RE.sub(" ", n)
    return re.sub(r"[^a-z0-9]+", " ", n).strip()


# ---------------------------------------------------------------------------
# VENUE REGISTRIES (unchanged from previous version)
# ---------------------------------------------------------------------------

KINEPOLIS_VENUES = [
    ("kinepolis-almere", "kinepolis-almere-almere", "Kinepolis Almere", "Almere", "UALM"),
    ("kinepolis-breda", "kinepolis-breda-breda", "Kinepolis Breda", "Breda", "BREDA"),
    ("kinepolis-den-bosch", "kinepolis-den-bosch-den-bosch", "Kinepolis Den Bosch", "Den Bosch", "BOSCH"),
    ("kinepolis-den-helder", "kinepolis-den-helder-den-helder", "Kinepolis Den Helder", "Den Helder", "NHDEL"),
    ("kinepolis-dordrecht", "kinepolis-dordrecht-dordrecht", "Kinepolis Dordrecht", "Dordrecht", "DORD"),
    ("kinepolis-emmen", "kinepolis-emmen-emmen", "Kinepolis Emmen", "Emmen", "UEMM"),
    ("kinepolis-enschede", "kinepolis-enschede-enschede", "Kinepolis Enschede", "Enschede", "WCST"),
    ("kinepolis-groningen", "kinepolis-groningen-groningen", "Kinepolis Groningen", "Groningen", "WGRN"),
    ("kinepolis-haarlem", "kinepolis-haarlem-haarlem", "Kinepolis Haarlem", "Haarlem", "NHSCH"),
    ("kinepolis-cinemeerse-hoofddorp", "kinepolis-hoofddorp-hoofddorp", "Kinepolis Hoofddorp", "Hoofddorp", "NHMEE"),
    ("kinepolis-leidschendam", "kinepolis-leidschendam-leidschendam", "Kinepolis Leidschendam", "Leidschendam", "LEIDS"),
    ("kinepolis-oss", "kinepolis-oss-oss", "Kinepolis Oss", "Oss", "UOSS"),
    ("kinepolis-schagen", "kinepolis-schagen-schagen", "Kinepolis Schagen", "Schagen", "NHMAG"),
    ("kinepolis-spijkenisse", "kinepolis-spijkenisse-spijkenisse", "Kinepolis Spijkenisse", "Spijkenisse", "SPIJK"),
    ("kinepolis-jaarbeurs-utrecht", "kinepolis-jaarbeurs-utrecht-utrecht", "Kinepolis Utrecht Jaarbeurs", "Utrecht", "UTRE"),
    ("utrecht-city", "utrecht-city-utrecht", "Kinepolis City Utrecht", "Utrecht", "UTREC"),
    ("kinepolis-zoetermeer", "kinepolis-zoetermeer-zoetermeer", "Kinepolis Zoetermeer", "Zoetermeer", "UZOET"),
]

VUE_FAILOVER_VENUES = [
    ("vue-alkmaar", "vue-alkmaar-alkmaar", "Vue Alkmaar", "Alkmaar"),
    ("vue-alphen-aan-den-rijn", "vue-alphen-aan-den-rijn-alphen-aan-den-rijn", "Vue Alphen aan den Rijn", "Alphen aan den Rijn"),
    ("vue-amersfoort", "vue-amersfoort-amersfoort", "Vue Amersfoort", "Amersfoort"),
    ("vue-amsterdam", "vue-amsterdam-amsterdam", "Vue Amsterdam", "Amsterdam"),
    ("vue-apeldoorn", "vue-apeldoorn-apeldoorn", "Vue Apeldoorn", "Apeldoorn"),
    ("vue-arnhem", "vue-arnhem-arnhem", "Vue Arnhem", "Arnhem"),
    ("vue-den-bosch", "vue-den-bosch", "Vue Den Bosch", "Den Bosch"),
    ("vue-deventer", "vue-deventer-deventer", "Vue Deventer", "Deventer"),
    ("vue-doetinchem", "vue-doetinchem-doetinchem", "Vue Doetinchem", "Doetinchem"),
    ("vue-eindhoven", "vue-eindhoven-eindhoven", "Vue Eindhoven", "Eindhoven"),
    ("vue-enschede", "vue-enschede-enschede", "Vue Enschede", "Enschede"),
    ("vue-gorinchem", "vue-gorinchem-gorinchem", "Vue Gorinchem", "Gorinchem"),
    ("vue-heerhugowaard", "vue-heerhugowaard-heerhugowaard", "Vue Heerhugowaard", "Heerhugowaard"),
    ("vue-hilversum", "vue-hilversum-hilversum", "Vue Hilversum", "Hilversum"),
    ("vue-hoogeveen", "vue-hoogeveen-hoogeveen", "Vue Hoogeveen", "Hoogeveen"),
    ("vue-hoogezand", "vue-hoogezand-hoogezand", "Vue Hoogezand", "Hoogezand"),
    ("vue-hoorn", "vue-hoorn-enschede", "Vue Hoorn", "Hoorn"),
    ("vue-kerkrade", "vue-kerkrade-kerkrade", "Vue Kerkrade", "Kerkrade"),
    ("vue-nijmegen", "vue-nijmegen-nijmegen", "Vue Nijmegen", "Nijmegen"),
    ("vue-purmerend", "vue-purmerend-purmerend", "Vue Purmerend", "Purmerend"),
    ("vue-vlaardingen", "vue-vlaardingen-vlaardingen", "Vue Vlaardingen", "Vlaardingen"),
]

PATHE_FAILOVER_VENUES = [
    ("pathe-amersfoort-amersfoort", "Pathé Amersfoort", "Amersfoort"),
    ("pathe-amsterdam-noord-amsterdam", "Pathé Amsterdam Noord", "Amsterdam"),
    ("pathe-arena-amsterdam", "Pathé Arena", "Amsterdam"),
    ("pathe-city-amsterdam", "Pathé City", "Amsterdam"),
    ("pathe-de-munt-amsterdam", "Pathé de Munt", "Amsterdam"),
    ("pathe-tuschinski-amsterdam", "Pathé Tuschinski", "Amsterdam"),
    ("pathe-arnhem-arnhem", "Pathé Arnhem", "Arnhem"),
    ("pathe-breda-breda", "Pathé Breda", "Breda"),
    ("pathe-delft-delft", "Pathé Delft", "Delft"),
    ("pathe-buitenhof-den-haag", "Pathé Buitenhof", "Den Haag"),
    ("pathe-scheveningen-den-haag", "Pathé Scheveningen", "Den Haag"),
    ("pathe-spuimarkt-den-haag", "Pathé Spuimarkt", "Den Haag"),
    ("pathe-ypenburg-den-haag", "Pathé Ypenburg", "Den Haag"),
    ("pathe-ede-ede", "Pathé Ede", "Ede"),
    ("pathe-eindhoven-eindhoven", "Pathé Eindhoven", "Eindhoven"),
    ("pathe-groningen-groningen", "Pathé Groningen", "Groningen"),
    ("pathe-haarlem-haarlem", "Pathé Haarlem", "Haarlem"),
    ("pathe-helmond-helmond", "Pathé Helmond", "Helmond"),
    ("pathe-leeuwarden-leeuwarden", "Pathé Leeuwarden", "Leeuwarden"),
    ("pathe-maastricht-maastricht", "Pathé Maastricht", "Maastricht"),
    ("pathe-nijmegen-nijmegen", "Pathé Nijmegen", "Nijmegen"),
    ("pathe-de-kuip-rotterdam", "Pathé de Kuip", "Rotterdam"),
    ("pathe-schouwburgplein-rotterdam", "Pathé Schouwburgplein", "Rotterdam"),
    ("pathe-euroscoop-schiedam-schiedam", "Pathé Schiedam", "Schiedam"),
    ("pathe-euroscoop-tilburg-tilburg", "Pathé Stappegoor", "Tilburg"),
    ("pathe-tilburg-tilburg", "Pathé Tilburg", "Tilburg"),
    ("pathe-rembrandt-utrecht-utrecht", "Pathé Rembrandt Utrecht", "Utrecht"),
    ("pathe-utrecht-leidsche-rijn-utrecht", "Pathé Utrecht Leidsche Rijn", "Utrecht"),
    ("pathe-zaandam-zaandam", "Pathé Zaandam", "Zaandam"),
    ("pathe-zwolle-zwolle", "Pathé Zwolle", "Zwolle"),
]

INDEPENDENT_FILMLADDER_VENUES = [
    ("corendon-cinema-badhoevedorp", "Corendon Cinema", "Badhoevedorp"),
    ("filmhallen-amsterdam", "De FilmHallen", "Amsterdam"),
    ("cinerama-rotterdam", "Cinerama", "Rotterdam"),
    ("rialto-de-pijp-amsterdam", "Rialto De Pijp", "Amsterdam"),
    ("rialto-vu-amsterdam", "Rialto VU", "Amsterdam"),
    ("kino-rotterdam", "Kino Rotterdam", "Rotterdam"),
    ("eye-amsterdam", "EYE", "Amsterdam"),
    ("lantarenvenster-rotterdam", "LantarenVenster", "Rotterdam"),
    ("forum-groningen-groningen", "Forum Groningen", "Groningen"),
    ("filmhuis-den-haag-den-haag", "Filmhuis Den Haag", "Den Haag"),
    ("focus-filmtheater-arnhem-arnhem", "Focus Filmtheater", "Arnhem"),
    ("lux-nijmegen", "LUX", "Nijmegen"),
    ("chasse-cinema-breda", "Chassé Cinema", "Breda"),
]

NL_MONTHS = {
    "januari": "01", "jan": "01", "februari": "02", "feb": "02",
    "maart": "03", "mrt": "03", "april": "04", "apr": "04",
    "mei": "05", "juni": "06", "jun": "06", "juli": "07", "jul": "07",
    "augustus": "08", "aug": "08", "september": "09", "sep": "09",
    "oktober": "10", "okt": "10", "november": "11", "nov": "11",
    "december": "12", "dec": "12",
}

# ---------------------------------------------------------------------------
# SHARED SCHEDULE PARSERS
# ---------------------------------------------------------------------------

def _fetch_filmplanner_venue_date(fp_slug, target_date):
    try:
        status, html = HTTP.get_text(
            f"https://www.filmplanner.nl/bioscopen/{fp_slug}",
            params={"date": target_date}, cache_ttl=900.0, timeout=15.0,
        )
        if status < 200 or status >= 400:
            return []
        soup = BeautifulSoup(html, "html.parser")
        items = []
        for li in soup.select("li.day-schedule__item"):
            starts_at = str(li.get("data-starts-at") or "")
            if not starts_at.startswith(target_date):
                continue
            start_time = starts_at[11:16]
            time_el = li.select_one("time")
            end_time = ""
            if time_el:
                m_end = re.search(r"[–-]\s*(\d{2}:\d{2})", time_el.get_text(" ", strip=True))
                if m_end:
                    end_time = m_end.group(1)
            film_a = li.select_one('a[href^="/films/"]')
            if not film_a:
                continue
            title = film_a.get_text(strip=True)
            redirect_a = li.select_one('a[href^="https://kinepolis.nl/direct-vista-redirect/"]')
            booking_url = redirect_a.get("href") if redirect_a else None
            session_id = None
            cinema_code = None
            if booking_url:
                vm = re.search(r"direct-vista-redirect/(\d+)/\d+/([A-Z0-9]+)", booking_url, re.I)
                if vm:
                    session_id = vm.group(1)
                    cinema_code = vm.group(2).upper()
            badges = [sp.get_text(strip=True) for sp in li.select("span.rounded-md") if sp.get_text(strip=True)]
            items.append({
                "title": title, "start_time": start_time, "end_time": end_time,
                "booking_url": booking_url, "cinema_code": cinema_code,
                "session_id": session_id, "format_tags": list(dict.fromkeys(badges)),
            })
        return items
    except Exception:
        return []


def _fetch_filmladder_venue_date(fl_slug, target_date):
    try:
        status, html = HTTP.get_text(
            f"https://www.filmladder.nl/bioscoop/{fl_slug}",
            prefer_mobile=True, cache_ttl=900.0, timeout=15.0,
        )
        if status < 200 or status >= 400:
            return []
        soup = BeautifulSoup(html, "html.parser")
        items = []
        for hall in soup.select("div.hall"):
            a_tag = hall.select_one("a.movie-link.text-link")
            if not a_tag:
                continue
            title = str(a_tag.get("title") or a_tag.get_text(strip=True))
            for sd in hall.select('div[itemprop="startDate"]'):
                content = str(sd.get("content") or "")
                if not content.startswith(target_date):
                    continue
                start_time = content[11:16]
                link = sd.select_one("a.ticket")
                booking_url = str(link.get("href")) if link and link.get("href") else None
                end_time = ""
                title_attr = str((link.get("title") if link else sd.get("title")) or "")
                m_end = re.search(r"tot\s+(\d{2}:\d{2})", title_attr)
                if m_end:
                    end_time = m_end.group(1)
                items.append({
                    "title": title, "start_time": start_time, "end_time": end_time,
                    "booking_url": booking_url, "cinema_code": None,
                    "session_id": None, "format_tags": [],
                })
        return items
    except Exception:
        return []


# ---------------------------------------------------------------------------
# 1. VUE CINEMAS NL
# ---------------------------------------------------------------------------

def _scrape_vue_failover(target_date, scope):
    rows = []

    def fetch_one(v):
        fp_slug, fl_slug, name, city = v
        merged = {}
        for it in _fetch_filmplanner_venue_date(fp_slug, target_date):
            key = f"{_norm_title_key(it['title'])}::{it['start_time']}"
            merged[key] = it
        for it in _fetch_filmladder_venue_date(fl_slug, target_date):
            key = f"{_norm_title_key(it['title'])}::{it['start_time']}"
            if key not in merged:
                merged[key] = it
        out = []
        for it in merged.values():
            is_ind, lang, _ = classify_indian_movie(it["title"])
            if scope == "indian" and not is_ind:
                continue
            out.append({
                "chain": "Vue NL", "movie_title": it["title"], "language": lang or "OV",
                "cinema": name, "city": city, "date": target_date,
                "start_time": it["start_time"], "end_time": it["end_time"],
                "screen": "Listed", "data_precision": "schedule_only",
                "retrieval_method": "Filmplanner/Filmladder Failover",
                "total_seats": None, "tickets_sold": None, "reserved_seats": None,
                "available_seats": None, "occupancy_pct": None, "gross_eur": None,
                "avg_ticket_price_eur": None, "ticket_price_range": None,
                "status": "scheduled", "booking_url": it["booking_url"],
            })
        return out

    with ThreadPoolExecutor(max_workers=6) as pool:
        for fut in as_completed([pool.submit(fetch_one, v) for v in VUE_FAILOVER_VENUES]):
            try:
                rows.extend(fut.result())
            except Exception:
                pass
    return rows


def scrape_vue(target_date, scope):
    try:
        status, _, _ = HTTP.request(
            "https://www.vuecinemas.nl/api/microservice/auth/token",
            method="POST",
            headers={"Origin": "https://www.vuecinemas.nl", "Referer": "https://www.vuecinemas.nl/", "Content-Type": "application/json"},
            expect_json=True, prefer_mobile=True, timeout=15.0,
        )
        if status < 200 or status >= 400:
            raise RuntimeError(f"Vue auth HTTP {status}")

        cin_json = HTTP.get_json("https://www.vuecinemas.nl/api/microservice/showings/cinemas", prefer_mobile=True, cache_ttl=3600.0)
        cinemas = [{"id": str(c["cinemaId"]), "name": c["cinemaName"]} for grp in (cin_json.get("result") or []) for c in (grp.get("cinemas") or [])]
        films = HTTP.get_json("https://www.vuecinemas.nl/api/microservice/showings/films", prefer_mobile=True, cache_ttl=600.0).get("result") or []

        target_sessions = []
        for f in films:
            attrs = [a.get("name", "") for a in (f.get("sessionAttributes") or [])]
            is_ind, lang, _ = classify_indian_movie(f.get("filmTitle", ""), genres=f.get("genres"), cast=f.get("cast"), director=f.get("director"), attributes=attrs)
            if scope == "indian" and not is_ind:
                continue
            active_cins = f.get("showingInCinemas") or [c["id"] for c in cinemas]
            for cid in active_cins:
                cinema = next((c for c in cinemas if c["id"] == str(cid)), None)
                if not cinema:
                    continue
                try:
                    sg = HTTP.get_json(
                        f"https://www.vuecinemas.nl/api/microservice/showings/cinemas/{cid}/films/{f['filmId']}/showingGroups",
                        params={"showingDate": target_date}, prefer_mobile=True, timeout=12.0,
                    )
                    for g in sg.get("result") or []:
                        for s in g.get("sessions") or []:
                            target_sessions.append((f, cinema, s, lang or "OV"))
                except Exception:
                    continue

        def process_session(item):
            film, cinema, s, default_lang = item
            cid = cinema["id"]
            sid = str(s["sessionId"])
            seats_data = HTTP.get_json(f"https://www.vuecinemas.nl/api/microservice/booking/Session/{cid}/{sid}/seats", prefer_mobile=True, timeout=12.0).get("result") or {}
            try:
                tix_data = HTTP.get_json(f"https://www.vuecinemas.nl/api/microservice/booking/Session/{cid}/{sid}/tickets", prefer_mobile=True, timeout=12.0).get("result") or []
            except Exception:
                tix_data = []
            price_by_area = {}
            for grp in sorted(tix_data, key=lambda x: not x.get("isDefaultTicketGroup")):
                for tk in grp.get("tickets") or []:
                    code = str(tk.get("areaCategoryCode") or "")
                    cents = tk.get("priceInCents")
                    if code and cents and code not in price_by_area:
                        price_by_area[code] = cents / 100.0
            fallback_price = next(iter(price_by_area.values()), 13.5)
            total_seats = sold_seats = reserved_seats = 0
            gross_eur = 0.0
            for row in seats_data.get("seatRows") or []:
                for col in row.get("columns") or []:
                    if not col:
                        continue
                    st_val = int(col.get("seatStatus", 0))
                    if st_val == VUE_NOT_BOOKABLE:
                        continue
                    total_seats += 1
                    if st_val in VUE_SOLD_STATUSES:
                        sold_seats += 1
                        if st_val in VUE_RESERVED_STATUSES:
                            reserved_seats += 1
                        code = str(col.get("areaCategoryCode") or "")
                        gross_eur += price_by_area.get(code, fallback_price)
            occ = round((sold_seats / total_seats) * 100.0, 1) if total_seats else 0.0
            screen_label = (seats_data.get("seatingData") or {}).get("screenLabel") or "Hall"
            gross_rounded = round(gross_eur, 2)
            avg_price = round(gross_rounded / sold_seats, 2) if sold_seats > 0 else None
            price_vals = sorted(set(price_by_area.values()))
            if len(price_vals) == 1:
                price_range = f"€{price_vals[0]:.2f}"
            elif len(price_vals) > 1:
                price_range = f"€{price_vals[0]:.2f}–€{price_vals[-1]:.2f}"
            else:
                price_range = s.get("formattedPrice")
            return {
                "chain": "Vue NL", "movie_title": film.get("filmTitle", ""), "language": default_lang,
                "cinema": f"Vue {cinema['name']}", "city": cinema["name"], "date": target_date,
                "start_time": str(s.get("startTime", ""))[11:16], "end_time": str(s.get("endTime", ""))[11:16],
                "screen": screen_label, "data_precision": "live_seat_map",
                "retrieval_method": "Vue Seat Map & Ticket API",
                "total_seats": total_seats, "tickets_sold": sold_seats, "reserved_seats": reserved_seats,
                "available_seats": max(0, total_seats - sold_seats), "occupancy_pct": occ,
                "gross_eur": gross_rounded, "avg_ticket_price_eur": avg_price,
                "ticket_price_range": price_range,
                "status": "sold_out" if s.get("isSoldOut") else "available",
                "booking_url": f"https://www.vuecinemas.nl{s.get('bookingUrl', '')}",
            }

        rows = []
        with ThreadPoolExecutor(max_workers=6) as pool:
            for fut in as_completed([pool.submit(process_session, item) for item in target_sessions]):
                try:
                    rows.append(fut.result())
                except Exception:
                    pass
        return rows
    except Exception:
        return _scrape_vue_failover(target_date, scope)


# ---------------------------------------------------------------------------
# 2. PATHÉ NEDERLAND
# ---------------------------------------------------------------------------

def _fetch_pathe_occupation(showing_id):
    if not showing_id:
        return None
    try:
        data = HTTP.get_json(f"https://s.pathe.nl/api/app/occupation/{quote(showing_id)}", prefer_mobile=True, cache_ttl=90.0, timeout=8.0)
        raw = data.get("filling")
        if raw is None:
            return None
        val = float(raw)
        if 0.0 <= val <= 100.0:
            return round(val, 1)
    except Exception:
        return None
    return None


def _scrape_pathe_failover(target_date, scope):
    rows = []

    def fetch_one(v):
        fl_slug, name, city = v
        out = []
        for it in _fetch_filmladder_venue_date(fl_slug, target_date):
            is_ind, lang, _ = classify_indian_movie(it["title"])
            if scope == "indian" and not is_ind:
                continue
            out.append({
                "chain": "Pathé NL", "movie_title": it["title"], "language": lang or "OV",
                "cinema": name, "city": city, "date": target_date,
                "start_time": it["start_time"], "end_time": it["end_time"],
                "screen": "Listed", "data_precision": "schedule_only",
                "retrieval_method": "Filmladder Pathé Failover",
                "total_seats": None, "tickets_sold": None, "reserved_seats": None,
                "available_seats": None, "occupancy_pct": None, "gross_eur": None,
                "avg_ticket_price_eur": None, "ticket_price_range": None,
                "status": "scheduled", "booking_url": it["booking_url"],
            })
        return out

    with ThreadPoolExecutor(max_workers=8) as pool:
        for fut in as_completed([pool.submit(fetch_one, v) for v in PATHE_FAILOVER_VENUES]):
            try:
                rows.extend(fut.result())
            except Exception:
                pass
    return rows


def scrape_pathe(target_date, scope):
    try:
        cinemas = HTTP.get_json("https://www.pathe.nl/api/cinemas", prefer_mobile=True, cache_ttl=3600.0)
        shows = HTTP.get_json("https://www.pathe.nl/api/shows", prefer_mobile=True, cache_ttl=600.0).get("shows", [])
        show_map = {}
        for s in shows:
            is_ind, lang, _ = classify_indian_movie(
                s.get("title", ""), genres=s.get("genres"),
                cast=s.get("hubbleCasting"), director=", ".join(s.get("directors") or []),
                tags=s.get("genresSlug"),
            )
            if scope == "indian" and not is_ind:
                continue
            show_map[s["slug"]] = (s, is_ind, lang or "OV")

        def fetch_cinema(c):
            out = []
            c_slug = c["slug"]
            city = (c.get("theaters") or [{}])[0].get("addressCity") or c.get("citySlug", "").capitalize()
            cs_data = HTTP.get_json(f"https://www.pathe.nl/api/cinema/{c_slug}/shows", prefer_mobile=True, cache_ttl=600.0, timeout=12.0)
            for slug, info in (cs_data.get("shows") or {}).items():
                if slug not in show_map:
                    continue
                if target_date not in (info.get("days") or {}):
                    continue
                show_obj, _, lang = show_map[slug]
                st_list = HTTP.get_json(f"https://www.pathe.nl/api/show/{slug}/showtimes/{c_slug}/{target_date}", prefer_mobile=True, cache_ttl=300.0, timeout=12.0)
                for st in st_list:
                    cap = int(st["auditoriumCapacity"]) if st.get("auditoriumCapacity") else None
                    ref_cmd = st.get("refCmd") or ""
                    sid_match = re.search(r"/nl/([^/]+)/", ref_cmd)
                    showing_id = sid_match.group(1) if sid_match else None
                    filling = _fetch_pathe_occupation(showing_id) if (showing_id and (scope == "indian" or cap)) else None
                    has_occ = cap is not None and filling is not None
                    sold = round(cap * (filling / 100.0)) if has_occ else None
                    avail = max(0, cap - sold) if (has_occ and sold is not None) else None
                    status = st.get("status", "available")
                    if filling is not None and filling >= 100.0:
                        status = "sold_out"
                    elif filling is not None and filling >= 75.0 and status == "available":
                        status = "almost_full"
                    out.append({
                        "chain": "Pathé NL", "movie_title": show_obj.get("title", ""), "language": lang,
                        "cinema": c["name"], "city": city, "date": target_date,
                        "start_time": str(st.get("time", ""))[11:16], "end_time": str(st.get("endTime", ""))[11:16],
                        "screen": f"Zaal {st['auditoriumName']}" if st.get("auditoriumName") else "Hall",
                        "data_precision": "live_occupancy" if has_occ else ("capacity_only" if cap else "schedule_only"),
                        "retrieval_method": "Pathé API + s.pathe.nl Occupation",
                        "total_seats": cap, "tickets_sold": sold, "reserved_seats": None,
                        "available_seats": avail, "occupancy_pct": filling,
                        "gross_eur": None, "avg_ticket_price_eur": None, "ticket_price_range": None,
                        "status": status, "booking_url": ref_cmd or f"https://www.pathe.nl/nl/films/{slug}",
                    })
            return out

        rows = []
        with ThreadPoolExecutor(max_workers=8) as pool:
            for fut in as_completed([pool.submit(fetch_cinema, c) for c in cinemas]):
                try:
                    rows.extend(fut.result())
                except Exception:
                    pass
        return rows
    except Exception:
        return _scrape_pathe_failover(target_date, scope)


# ---------------------------------------------------------------------------
# 3. KINEPOLIS NL
# ---------------------------------------------------------------------------

def _fetch_kinepolis_ocapi(target_date, site_code):
    token = os.environ.get("KINEPOLIS_OCAPI_TOKEN", "").strip()
    if not token:
        return {}
    headers = {
        "Authorization": token if token.startswith("Bearer ") else f"Bearer {token}",
        "Accept": "application/json",
        "Connect-Region-Code": os.environ.get("KINEPOLIS_OCAPI_REGION", "KINNL").strip() or "KINNL",
    }
    api_key = os.environ.get("KINEPOLIS_API_KEY", "").strip()
    if api_key:
        headers["Vista-Api-Key"] = api_key
    out = {}
    try:
        data = HTTP.get_json(
            f"https://digital-api.kinepolis.nl/ocapi/v1/showtimes/by-business-date/{target_date}",
            params={"siteId": site_code}, headers=headers, prefer_residential=True, timeout=15.0,
        )
        items = data.get("showtimes") if isinstance(data, dict) else data
        if not isinstance(items, list):
            return out
        for st in items:
            sid = re.sub(r"^[A-Z]+-", "", str(st.get("sessionId") or st.get("id") or ""))
            avail = st.get("seatsAvailable")
            avail_int = int(avail) if avail is not None else None
            sold_out = bool(st.get("isSoldOut") or st.get("soldOut") or avail_int == 0)
            screen = st.get("screenName") or (f"Zaal {st['screenNumber']}" if st.get("screenNumber") else None)
            info = {"available_seats": avail_int, "sold_out": sold_out, "screen": screen}
            if sid:
                out[sid] = info
            st_time = str((st.get("schedule") or {}).get("startsAt") or st.get("startTime") or "")[11:16]
            if st_time:
                out[f"time:{st_time}"] = info
    except Exception:
        pass
    return out


def scrape_kinepolis(target_date, scope):
    rows = []

    def fetch_venue(v):
        fp_slug, fl_slug, name, city, vista_code = v
        merged = {}
        for it in _fetch_filmplanner_venue_date(fp_slug, target_date):
            key = f"{_norm_title_key(it['title'])}::{it['start_time']}"
            merged[key] = {**it, "cinema_code": it["cinema_code"] or vista_code}
        for it in _fetch_filmladder_venue_date(fl_slug, target_date):
            key = f"{_norm_title_key(it['title'])}::{it['start_time']}"
            if key not in merged:
                merged[key] = {**it, "cinema_code": vista_code}
            elif not merged[key]["end_time"] and it["end_time"]:
                merged[key]["end_time"] = it["end_time"]
        ocapi_map = _fetch_kinepolis_ocapi(target_date, vista_code) if merged else {}
        out = []
        for item in merged.values():
            is_ind, lang, _ = classify_indian_movie(item["title"])
            if scope == "indian" and not is_ind:
                continue
            ocapi_info = ocapi_map.get(item.get("session_id") or "") or ocapi_map.get(f"time:{item['start_time']}")
            status = "scheduled"
            avail = None
            screen = f"Vista · {item['cinema_code']}"
            method = "Filmplanner + Filmladder"
            if ocapi_info:
                avail = ocapi_info["available_seats"]
                status = "sold_out" if ocapi_info["sold_out"] else "available"
                if ocapi_info["screen"]:
                    screen = ocapi_info["screen"]
                method = "Filmplanner + Vista OCAPI"
            out.append({
                "chain": "Kinepolis NL", "movie_title": item["title"], "language": lang or "OV",
                "cinema": name, "city": city, "date": target_date,
                "start_time": item["start_time"], "end_time": item["end_time"],
                "screen": screen, "data_precision": "schedule_only",
                "retrieval_method": method,
                "total_seats": None, "tickets_sold": None, "reserved_seats": None,
                "available_seats": avail, "occupancy_pct": None, "gross_eur": None,
                "avg_ticket_price_eur": None, "ticket_price_range": None,
                "status": status, "booking_url": item["booking_url"],
            })
        return out

    with ThreadPoolExecutor(max_workers=6) as pool:
        for fut in as_completed([pool.submit(fetch_venue, v) for v in KINEPOLIS_VENUES]):
            try:
                rows.extend(fut.result())
            except Exception:
                pass
    return rows


# ---------------------------------------------------------------------------
# 4. INDEPENDENT NL
# ---------------------------------------------------------------------------

def _extract_balanced_json(source, start_idx, open_ch, close_ch):
    if start_idx < 0 or start_idx >= len(source) or source[start_idx] != open_ch:
        return None
    depth = 0
    in_str = False
    escaped = False
    for i in range(start_idx, len(source)):
        ch = source[i]
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return source[start_idx:i + 1]
    return None


def _fetch_activetickets_telemetry(booking_url):
    try:
        status, html = HTTP.get_text(booking_url, cache_ttl=90.0, timeout=10.0)
        if status < 200 or status >= 400 or '"Items":' not in html:
            return None
        items_marker = html.find('"Items":[')
        items = []
        if items_marker != -1:
            ij = _extract_balanced_json(html, items_marker + len('"Items":'), "[", "]")
            if ij:
                items = json.loads(ij)
        rank_prices = {}
        default_price = None
        paid_prices = []
        for it in items:
            if it.get("IsProduct") or it.get("IsCinevilleTicketType") or it.get("IsPassProduct") or it.get("IsDinerTicketType"):
                continue
            if it.get("IsAvailableForVisitor") is False or it.get("IsAvailableForSale") is False:
                continue
            p = float(it.get("Price") or 0)
            if p <= 0:
                continue
            name = str(it.get("Name") or "Standaard").strip()
            rank_id = str(it.get("RankId") or "0")
            paid_prices.append(p)
            is_std = bool(re.match(r"^(?:normaal|standaard|standard|regulier|vol tarief)", name, re.I))
            if rank_id not in rank_prices or is_std:
                rank_prices[rank_id] = round(p, 2)
            if default_price is None or is_std:
                default_price = round(p, 2)
        seats_marker = html.find('"Seats":[')
        if seats_marker == -1:
            if default_price is None:
                return None
            lo, hi = (min(paid_prices), max(paid_prices)) if paid_prices else (default_price, default_price)
            return {
                "data_precision": "schedule_only", "screen": None,
                "total_seats": None, "tickets_sold": None, "reserved_seats": None,
                "available_seats": None, "occupancy_pct": None, "gross_eur": None,
                "avg_ticket_price_eur": default_price,
                "ticket_price_range": f"€{lo:.2f}" if lo == hi else f"€{lo:.2f}–€{hi:.2f}",
                "retrieval_method": "Cineville + ActiveTickets Tariffs",
            }
        sj = _extract_balanced_json(html, seats_marker + len('"Seats":'), "[", "]")
        if not sj:
            return None
        raw_seats = json.loads(sj)
        if not raw_seats:
            return None
        unit_fallback = default_price if default_price is not None else 12.5
        total_seats = sold_seats = available_seats = 0
        gross_eur = 0.0
        for s in raw_seats:
            on_val = s.get("On")
            is_off = on_val is False or str(on_val).lower() in ("false", "0")
            if s.get("B") or is_off:
                continue
            rank = str(s.get("Rang") or "0")
            seat_price = rank_prices.get(rank, unit_fallback)
            total_seats += 1
            if s.get("S") is True:
                available_seats += 1
            else:
                sold_seats += 1
                gross_eur += seat_price
        has_price = default_price is not None or len(rank_prices) > 0
        rounded_gross = round(gross_eur, 2) if has_price else None
        avg_p = round(rounded_gross / sold_seats, 2) if (has_price and sold_seats > 0 and rounded_gross is not None) else default_price
        lo, hi = (min(paid_prices), max(paid_prices)) if paid_prices else (default_price, default_price)
        p_range = (f"€{lo:.2f}" if (lo is not None and lo == hi) else f"€{lo:.2f}–€{hi:.2f}" if (lo is not None and hi is not None) else None)
        hall_m = re.search(r'"HallName"\s*:\s*"([^"]+)"', html) or re.search(r"\b(Zaal\s*\d+|Hall\s*\d+)\b", html, re.I)
        return {
            "data_precision": "live_seat_map",
            "screen": hall_m.group(1).strip() if hall_m else "Hall",
            "total_seats": total_seats, "tickets_sold": sold_seats, "reserved_seats": 0,
            "available_seats": available_seats,
            "occupancy_pct": round((sold_seats / total_seats) * 100.0, 1) if total_seats else 0.0,
            "gross_eur": rounded_gross, "avg_ticket_price_eur": avg_p,
            "ticket_price_range": p_range,
            "retrieval_method": "Cineville + ActiveTickets Live Seat Map",
        }
    except Exception:
        return None


def _fetch_votix_telemetry(booking_url):
    try:
        status, html = HTTP.get_text(booking_url, cache_ttl=90.0, timeout=10.0)
        if status < 200 or status >= 400:
            return None
        um = re.search(r"\butil\s*=\s*\{", html)
        if not um:
            return None
        uj = _extract_balanced_json(html, html.find("{", um.start()), "{", "}")
        if not uj:
            return None
        util_obj = json.loads(uj)
        regular_candidates = []
        std_price = None
        for tt in (util_obj.get("ticket_types") or {}).values():
            desc = str(tt.get("description") or "")
            if tt.get("restricted") or tt.get("requires"):
                continue
            if re.search(r"cineville|pas|vriend|medewerker|bestuur|korting|bon", desc, re.I):
                continue
            total = float(tt.get("price") or 0) + float(tt.get("surcharge") or 0)
            if total <= 0:
                continue
            regular_candidates.append(round(total, 2))
            if std_price is None or re.match(r"^(?:normaal|standaard|standard|regulier)$", desc.strip(), re.I):
                std_price = round(total, 2)
        raw_seats = (util_obj.get("seating") or {}).get("seats") or []
        loc_id = (util_obj.get("seating") or {}).get("locationid")
        screen = f"Zaal {loc_id}" if loc_id else None
        lo, hi = (min(regular_candidates), max(regular_candidates)) if regular_candidates else (std_price, std_price)
        p_range = (f"€{lo:.2f}" if (lo is not None and lo == hi) else f"€{lo:.2f}–€{hi:.2f}" if (lo is not None and hi is not None) else None)
        if not raw_seats:
            if std_price is None:
                return None
            return {
                "data_precision": "schedule_only", "screen": screen,
                "total_seats": None, "tickets_sold": None, "reserved_seats": None,
                "available_seats": None, "occupancy_pct": None, "gross_eur": None,
                "avg_ticket_price_eur": std_price, "ticket_price_range": p_range,
                "retrieval_method": "Cineville + Votix Tariffs",
            }
        total_seats = sold_seats = reserved_seats = available_seats = 0
        for st in raw_seats:
            state = int(st.get("state") or 0)
            if state == 1:
                continue
            total_seats += 1
            if state == 4:
                sold_seats += 1
            elif state == 3:
                reserved_seats += 1
            else:
                available_seats += 1
        gross_eur = round(sold_seats * std_price, 2) if std_price is not None else None
        return {
            "data_precision": "live_seat_map", "screen": screen or "Hall",
            "total_seats": total_seats, "tickets_sold": sold_seats, "reserved_seats": reserved_seats,
            "available_seats": available_seats,
            "occupancy_pct": round((sold_seats / total_seats) * 100.0, 1) if total_seats else 0.0,
            "gross_eur": gross_eur, "avg_ticket_price_eur": std_price,
            "ticket_price_range": p_range,
            "retrieval_method": "Cineville + Votix Live Seat Map",
        }
    except Exception:
        return None


def _fetch_koepel_schema_price(booking_url):
    try:
        status, html = HTTP.get_text(booking_url, cache_ttl=300.0, timeout=9.0)
        if status < 200 or status >= 400:
            return None
        prices = [float(m.group(1).replace(",", ".")) for m in re.finditer(r'"price"\s*:\s*"?(\d+(?:[.,]\d+)?)"?', html)]
        prices = [p for p in prices if 5.0 <= p <= 35.0]
        if not prices:
            return None
        max_p = round(max(prices), 2)
        return max_p, f"€{max_p:.2f}"
    except Exception:
        return None


def _parse_dutch_ztickets_dt(text):
    cleaned = re.sub(r"\s+", " ", text).strip().lower()
    m = re.search(r"(\d{1,2})\s+([a-z]+)\s+(\d{4})[,\s]+(\d{2}:\d{2})", cleaned)
    if not m:
        return None
    month = NL_MONTHS.get(m.group(2))
    if not month:
        return None
    return f"{m.group(3)}-{month}-{m.group(1).zfill(2)}", m.group(4)


def _fetch_ztickets_events(base_origin, list_path):
    try:
        status, html = HTTP.get_text(f"{base_origin}{list_path}", prefer_mobile=True, cache_ttl=600.0, timeout=15.0)
        if status < 200 or status >= 400:
            return []
        soup = BeautifulSoup(html, "html.parser")
        items = []
        for tr in soup.select("tr[data-show-id]"):
            show_id = str(tr.get("data-show-id") or "").strip()
            h4 = tr.select_one("h4")
            p = tr.select_one("p")
            a = tr.select_one('a[href*="/show/"]')
            if not (show_id and h4 and p and a):
                continue
            dt_parsed = _parse_dutch_ztickets_dt(p.get_text(" ", strip=True))
            if not dt_parsed:
                continue
            href = str(a.get("href") or "")
            if not href.startswith("http"):
                href = f"{base_origin}{href}"
            items.append({
                "show_id": show_id, "title": h4.get_text(" ", strip=True),
                "date": dt_parsed[0], "start_time": dt_parsed[1], "booking_url": href,
            })
        return items
    except Exception:
        return []


def _fetch_ztickets_detail_and_layout(show_url, show_id, fetch_layout):
    out = {
        "price_eur": None, "price_label": None, "hall": None,
        "total_seats": None, "tickets_sold": None, "reserved_seats": None,
        "available_seats": None, "occupancy_pct": None,
    }
    try:
        status, html = HTTP.get_text(show_url, prefer_mobile=True, cache_ttl=300.0, timeout=15.0)
        if status < 200 or status >= 400:
            return out
        tariffs = []
        for m in re.finditer(r'badge-type-label[^>]*>([\s\S]*?)</td>[\s\S]{0,500}?badge_type_price[^>]*>\s*([\d.,]+)', html, re.I):
            label = re.sub(r"<[^>]+>", "", m.group(1)).strip()
            try:
                val = float(m.group(2).replace(",", "."))
                tariffs.append((label, val))
            except ValueError:
                pass
        reg = (
            next((v for lbl, v in tariffs if re.match(r"^(?:regulier|standaard|standard|normaal)$", lbl, re.I) and v > 0), None)
            or next((v for lbl, v in tariffs if v >= 5 and not re.search(r"combo|diner|dinner|rittenkaart|socialdeal|vakantie|cineville", lbl, re.I)), None)
            or next((v for _, v in tariffs if v > 0), None)
        )
        if reg is not None:
            out["price_eur"] = round(reg, 2)
            out["price_label"] = f"€{reg:.2f}"
        hm = re.search(r"\b(Zaal\s*\d+|Hall\s*\d+|Cinema\s*\d+)\b", html, re.I)
        if hm:
            out["hall"] = hm.group(1)
        if not fetch_layout:
            return out
        tok_m = re.search(r"setAttribute\(['\"]data-token['\"]\s*,\s*['\"]([^'\"]+)['\"]\)", html)
        till_m = re.search(r"setAttribute\(['\"]data-tillId['\"]\s*,\s*['\"]([^'\"]+)['\"]\)", html)
        cus_m = re.search(r"setAttribute\(['\"]data-customerId['\"]\s*,\s*['\"]([^'\"]*)['\"]\)", html)
        bt_m = re.search(r"setAttribute\(['\"]data-badgeTypeId['\"]\s*,\s*['\"]([^'\"]*)['\"]\)", html)
        if not (tok_m and till_m):
            return out
        qs = urlencode({
            "token": tok_m.group(1), "customerId": cus_m.group(1) if cus_m else "",
            "badgeTypeId": bt_m.group(1) if bt_m else "", "tillId": till_m.group(1),
            "EIO": "4", "transport": "polling",
        })
        base = f"https://plz.jewellabs.net/socket.io/?{qs}"
        _, r1 = HTTP.get_text(base, timeout=10.0)
        sid_m = re.search(r'"sid":"([^"]+)"', r1)
        if not sid_m:
            return out
        s_url = f"{base}&sid={sid_m.group(1)}"
        HTTP.request(s_url, method="POST", body="40", headers={"Content-Type": "text/plain;charset=UTF-8"}, timeout=10.0)
        HTTP.get_text(s_url, timeout=10.0)
        HTTP.request(s_url, method="POST", body=f'42["show_layout",{int(show_id)}]', headers={"Content-Type": "text/plain;charset=UTF-8"}, timeout=10.0)
        payload_obj = None
        for _ in range(3):
            _, pkt = HTTP.get_text(s_url, timeout=10.0)
            idx = pkt.find('42["show_layout",')
            if idx != -1:
                chunk = pkt[idx + len('42["show_layout",'):]
                end_b = chunk.rfind("]")
                payload_obj = json.loads(chunk[:end_b] if end_b != -1 else chunk)
                break
        if not payload_obj or "show" not in payload_obj:
            return out
        blocks = (payload_obj.get("layout") or {}).get("lbk") or []
        if blocks and blocks[0].get("code"):
            cm = re.search(r"(Zaal\s*\d+)", str(blocks[0]["code"]), re.I)
            out["hall"] = cm.group(1) if cm else str(blocks[0]["code"])
        tix = payload_obj["show"].get("tix") or []
        saleable = [t for t in tix if t.get("sld") and t.get("act") is not False]
        total = len(saleable)
        sold = sum(1 for t in saleable if t.get("sts") == "s")
        reserved = sum(1 for t in saleable if t.get("sts") in ("r", "w"))
        avail = max(0, total - sold - reserved)
        out["total_seats"] = total
        out["tickets_sold"] = sold
        out["reserved_seats"] = reserved
        out["available_seats"] = avail
        out["occupancy_pct"] = round((sold / total) * 100.0, 1) if total else 0.0
    except Exception:
        pass
    return out


def _fetch_published_tariff(url, single_max=False):
    try:
        status, html = HTTP.get_text(url, prefer_mobile=True, cache_ttl=21600.0, timeout=10.0)
        if status < 200 or status >= 400:
            return None
        vals = [float(m.group(1).replace(",", ".")) for m in re.finditer(r"€\s*(\d+[.,]\d{2})", html)]
        vals = [v for v in vals if 5.0 <= v <= 30.0]
        if not vals:
            return None
        if single_max:
            return f"€{max(vals):.2f}"
        lo, hi = min(vals), max(vals)
        return f"€{lo:.2f}" if lo == hi else f"€{lo:.2f}–€{hi:.2f}"
    except Exception:
        return None


def _fetch_cineville_events_for_date(target_date):
    try:
        base_dt = dt.datetime.strptime(target_date, "%Y-%m-%d").replace(tzinfo=dt.timezone.utc)
    except ValueError:
        return []
    start_iso = (base_dt - dt.timedelta(hours=4)).strftime("%Y-%m-%dT%H:%M:%SZ")
    end_iso = (base_dt + dt.timedelta(hours=28)).strftime("%Y-%m-%dT%H:%M:%SZ")
    items = []
    next_path = (
        f"/events?startDate[gte]={quote(start_iso)}&startDate[lte]={quote(end_iso)}"
        "&page[limit]=100&embed[production]=true&embed[venue]=true"
    )
    pages = 0
    try:
        while next_path and pages < 18:
            pages += 1
            data = HTTP.get_json(f"https://api.cineville.nl{next_path}", cache_ttl=300.0, timeout=12.0)
            for ev in (data.get("_embedded") or {}).get("events") or []:
                if ev.get("isHidden"):
                    continue
                sd_str = str(ev.get("startDate") or "")
                try:
                    sd_ams = dt.datetime.fromisoformat(sd_str.replace("Z", "+00:00")).astimezone(AMSTERDAM_TZ)
                except Exception:
                    continue
                if sd_ams.strftime("%Y-%m-%d") != target_date:
                    continue
                end_time = ""
                if ev.get("endDate"):
                    try:
                        ed_ams = dt.datetime.fromisoformat(str(ev["endDate"]).replace("Z", "+00:00")).astimezone(AMSTERDAM_TZ)
                        end_time = ed_ams.strftime("%H:%M")
                    except Exception:
                        pass
                prod = ev.get("_embedded", {}).get("production") or {}
                venue = ev.get("_embedded", {}).get("venue") or {}
                title = str(prod.get("title") or (ev.get("productionHint") or {}).get("title") or "").strip()
                venue_name = str(venue.get("name") or "").strip()
                if not title or not venue_name:
                    continue
                attrs = prod.get("attributes") or {}
                items.append({
                    "event_id": str(ev.get("id") or ""),
                    "title": title, "venue_name": venue_name,
                    "city": str((venue.get("address") or {}).get("city") or "Netherlands"),
                    "start_time": sd_ams.strftime("%H:%M"), "end_time": end_time,
                    "cast": ", ".join((attrs.get("cast") or [])[:6]) or None,
                    "director": ", ".join(attrs.get("directors") or []) or None,
                    "spoken_languages": attrs.get("spokenLanguages") or [],
                    "ticketing_url": ev.get("ticketingUrl"),
                })
            next_path = ((data.get("_links") or {}).get("next") or {}).get("href")
    except Exception:
        pass
    return items


def scrape_independent(target_date, scope):
    rows = []
    handled_keys = set()
    corendon_times = set()
    zticket_specs = [
        ("https://tickets.corendonhotels.com", "/corendon/nl/flow_configs/tickets/z_events_list", "Corendon Cinema", "Badhoevedorp", True),
    ]
    with ThreadPoolExecutor(max_workers=6) as pool:
        zt_futs = [pool.submit(_fetch_ztickets_events, o, p) for (o, p, _, _, _) in zticket_specs]
        cv_fut = pool.submit(_fetch_cineville_events_for_date, target_date)
        rialto_fut = pool.submit(_fetch_published_tariff, "https://depijp.rialtofilm.nl/nl/informatie/ticketverkoop")
        kino_fut = pool.submit(_fetch_published_tariff, "https://kinorotterdam.nl/over-kino/", True)
        zt_lists = [f.result() for f in zt_futs]
        cv_events = cv_fut.result()
        rialto_tariff = rialto_fut.result()
        kino_tariff = kino_fut.result()

    for idx, (_, _, c_name, city, fetch_layout) in enumerate(zticket_specs):
        for ev in zt_lists[idx]:
            if ev["date"] != target_date:
                continue
            is_ind, lang, _ = classify_indian_movie(ev["title"])
            if scope == "indian" and not is_ind:
                continue
            det = _fetch_ztickets_detail_and_layout(ev["booking_url"], ev["show_id"], fetch_layout=fetch_layout)
            total = det["total_seats"]
            sold = det["tickets_sold"]
            price = det["price_eur"]
            gross = round(sold * price, 2) if (sold is not None and price is not None) else None
            avg_p = round(gross / sold, 2) if (gross is not None and sold and sold > 0) else price
            has_live = total is not None and sold is not None
            status = "scheduled"
            if has_live:
                if det["available_seats"] == 0 and total > 0:
                    status = "sold_out"
                elif (det["occupancy_pct"] or 0) >= 75:
                    status = "almost_full"
                else:
                    status = "available"
            n_title = _norm_title_key(ev["title"])
            handled_keys.add(f"{_norm_venue_key(c_name)}::{n_title}::{ev['start_time']}")
            if c_name == "Corendon Cinema":
                handled_keys.add(f"corendon::{n_title}::{ev['start_time']}")
                corendon_times.add(ev["start_time"])
            rows.append({
                "chain": "Independent NL", "movie_title": ev["title"], "language": lang or "OV",
                "cinema": c_name, "city": city, "date": target_date,
                "start_time": ev["start_time"], "end_time": "",
                "screen": det["hall"] or ("Zaal 1" if c_name == "Corendon Cinema" else "Listed"),
                "data_precision": "live_seat_map" if has_live else "schedule_only",
                "retrieval_method": "ZTickets + plz Live Seat Map" if has_live else "ZTickets Tariffs",
                "total_seats": total, "tickets_sold": sold, "reserved_seats": det["reserved_seats"],
                "available_seats": det["available_seats"], "occupancy_pct": det["occupancy_pct"],
                "gross_eur": gross, "avg_ticket_price_eur": avg_p,
                "ticket_price_range": det["price_label"], "status": status,
                "booking_url": ev["booking_url"],
            })

    filtered_cv = []
    for cv in cv_events:
        dedup_key = f"{_norm_venue_key(cv['venue_name'])}::{_norm_title_key(cv['title'])}::{cv['start_time']}"
        if dedup_key in handled_keys:
            continue
        spoken = [str(c).lower() for c in (cv.get("spoken_languages") or [])]
        iso_match = next((ISO_INDIAN_LANGS[c] for c in spoken if c in ISO_INDIAN_LANGS), None)
        if iso_match and not ("kenmure street" in cv["title"].lower()):
            is_ind, lang = True, iso_match
        else:
            is_ind, lang, _ = classify_indian_movie(cv["title"], cast=cv.get("cast"), director=cv.get("director"))
        if scope == "indian" and not is_ind:
            continue
        handled_keys.add(dedup_key)
        filtered_cv.append((cv, lang or "OV"))

    def enrich_cv(item):
        cv, lang = item
        b_url = cv.get("ticketing_url") or ""
        precision = "schedule_only"
        method = "Cineville REST API"
        screen = "Listed"
        total = sold = reserved = avail = occ = gross = avg_p = p_range = None
        status = "scheduled"
        if b_url and re.search(r"/Show/Details/", b_url, re.I):
            tel = _fetch_activetickets_telemetry(b_url)
            if tel:
                precision = tel["data_precision"]; method = tel["retrieval_method"]; screen = tel["screen"] or screen
                total = tel["total_seats"]; sold = tel["tickets_sold"]; reserved = tel["reserved_seats"]
                avail = tel["available_seats"]; occ = tel["occupancy_pct"]; gross = tel["gross_eur"]
                avg_p = tel["avg_ticket_price_eur"]; p_range = tel["ticket_price_range"]
                if precision == "live_seat_map":
                    status = "sold_out" if (avail == 0 and (total or 0) > 0) else ("almost_full" if (occ or 0) >= 75 else "available")
        elif b_url and "tickets-new.php" in b_url.lower():
            tel = _fetch_votix_telemetry(b_url)
            if tel:
                precision = tel["data_precision"]; method = tel["retrieval_method"]; screen = tel["screen"] or screen
                total = tel["total_seats"]; sold = tel["tickets_sold"]; reserved = tel["reserved_seats"]
                avail = tel["available_seats"]; occ = tel["occupancy_pct"]; gross = tel["gross_eur"]
                avg_p = tel["avg_ticket_price_eur"]; p_range = tel["ticket_price_range"]
                if precision == "live_seat_map":
                    status = "sold_out" if (avail == 0 and (total or 0) > 0) else ("almost_full" if (occ or 0) >= 75 else "available")
        elif b_url and re.search(r"/flow_configs/.*/show/", b_url, re.I):
            det = _fetch_ztickets_detail_and_layout(b_url, "", fetch_layout=False)
            if det.get("price_eur") is not None:
                avg_p = det["price_eur"]; p_range = det.get("price_label")
                if det.get("hall"):
                    screen = det["hall"]
                method = "Cineville + ZTickets Tariffs"
        elif b_url and re.search(r"(?:filmhallen|bioscopenleiden|themovies|filmkoepel|hartlooper|slachtstraat|springhaver)\.nl/tickets/", b_url, re.I):
            kp = _fetch_koepel_schema_price(b_url)
            if kp:
                avg_p, p_range = kp; method = "Cineville + Koepel JSON-LD Price"
        elif "rialto" in cv["venue_name"].lower() and rialto_tariff:
            p_range = rialto_tariff
        elif "kino" in cv["venue_name"].lower() and kino_tariff:
            p_range = kino_tariff
        return {
            "chain": "Independent NL", "movie_title": cv["title"], "language": lang,
            "cinema": cv["venue_name"], "city": cv["city"], "date": target_date,
            "start_time": cv["start_time"], "end_time": cv["end_time"],
            "screen": screen, "data_precision": precision, "retrieval_method": method,
            "total_seats": total, "tickets_sold": sold, "reserved_seats": reserved,
            "available_seats": avail, "occupancy_pct": occ, "gross_eur": gross,
            "avg_ticket_price_eur": avg_p, "ticket_price_range": p_range,
            "status": status, "booking_url": cv.get("ticketing_url"),
        }

    with ThreadPoolExecutor(max_workers=8) as pool:
        for fut in as_completed([pool.submit(enrich_cv, it) for it in filtered_cv]):
            try:
                rows.append(fut.result())
            except Exception:
                pass

    def fetch_fl_ind(v):
        slug, name, city = v
        out = []
        tariff = rialto_tariff if "rialto" in slug else kino_tariff if slug == "kino-rotterdam" else None
        for it in _fetch_filmladder_venue_date(slug, target_date):
            is_ind, lang, _ = classify_indian_movie(it["title"])
            if scope == "indian" and not is_ind:
                continue
            n_title = _norm_title_key(it["title"])
            dedup_key = f"{_norm_venue_key(name)}::{n_title}::{it['start_time']}"
            if dedup_key in handled_keys:
                continue
            if slug == "corendon-cinema-badhoevedorp" and (
                f"corendon::{n_title}::{it['start_time']}" in handled_keys
                or it["start_time"] in corendon_times
            ):
                continue
            handled_keys.add(dedup_key)
            out.append({
                "chain": "Independent NL", "movie_title": it["title"], "language": lang or "OV",
                "cinema": name, "city": city, "date": target_date,
                "start_time": it["start_time"], "end_time": it["end_time"],
                "screen": "Listed", "data_precision": "schedule_only",
                "retrieval_method": "Filmladder Schedule",
                "total_seats": None, "tickets_sold": None, "reserved_seats": None,
                "available_seats": None, "occupancy_pct": None, "gross_eur": None,
                "avg_ticket_price_eur": None, "ticket_price_range": tariff,
                "status": "scheduled", "booking_url": it["booking_url"],
            })
        return out

    with ThreadPoolExecutor(max_workers=6) as pool:
        for fut in as_completed([pool.submit(fetch_fl_ind, v) for v in INDEPENDENT_FILMLADDER_VENUES]):
            try:
                rows.extend(fut.result())
            except Exception:
                pass
    return rows


# ---------------------------------------------------------------------------
# MERGE / AGGREGATE / ESTIMATION (FIXED)
# ---------------------------------------------------------------------------

def date_to_filename(date_str: str) -> str:
    yyyy, mm, dd = date_str.split("-")
    return f"{dd}{mm}{yyyy}.json"


def mode_subdir(mode_label: str) -> str:
    return "boxoffice" if mode_label == "boxoffice" else "advance"


def _show_key(s: Dict[str, Any]) -> str:
    """Stable per-showtime key. Title always normalized. Cinema normalized only if enabled."""
    cinema = str(s.get("cinema", ""))
    if NORMALIZE_CINEMA_KEY:
        cinema = _norm_cinema_key(cinema)
    return "|".join([
        str(s.get("chain", "")),
        cinema,
        str(s.get("date", "")),
        str(s.get("start_time", "")),
        _norm_title_key(str(s.get("movie_title", ""))),
    ])


def _merge_show(old: Optional[Dict[str, Any]], new: Optional[Dict[str, Any]]) -> Dict[str, Any]:
    """Precision-tier aware merge.

    Rules (highest priority first):
      1. Higher precision tier wins  (live_seat_map == live_occupancy > capacity_only > schedule_only)
      2. Within same tier: higher tickets_sold wins
      3. Neither has tickets_sold: fresh wins
      4. If old exists, never return None
    """
    if not old:
        return new  # type: ignore
    if not new:
        return old

    old_rank = _PRECISION_RANK.get(old.get("data_precision") or "schedule_only", 0)
    new_rank = _PRECISION_RANK.get(new.get("data_precision") or "schedule_only", 0)

    if new_rank > old_rank:
        return new
    if old_rank > new_rank:
        return old

    old_sold = old.get("tickets_sold")
    new_sold = new.get("tickets_sold")
    if old_sold is not None and new_sold is not None:
        return new if new_sold >= old_sold else old
    if old_sold is None and new_sold is not None:
        return new
    if old_sold is not None and new_sold is None:
        return old
    return new


def _fill_estimated_gross(rows: List[Dict[str, Any]]) -> float:
    """Annotate each row with estimated_gross_eur / estimated_atp_eur / gross_source.

    reference_atp is derived from rows that DO report real EUR (Vue) so Pathé's
    estimate is anchored to observed Dutch pricing, not a hardcoded guess.

    Mutates rows in place. Returns the reference ATP used.
    """
    live_rows = [r for r in rows if r.get("gross_eur") is not None and r.get("tickets_sold")]
    if live_rows:
        total_live_tix = sum(r["tickets_sold"] for r in live_rows)
        total_live_gross = sum(r["gross_eur"] for r in live_rows)
        ref_atp = round(total_live_gross / total_live_tix, 2) if total_live_tix > 0 else ESTIMATED_ATP_FALLBACK
    else:
        ref_atp = ESTIMATED_ATP_FALLBACK

    for r in rows:
        sold = r.get("tickets_sold")
        gross = r.get("gross_eur")
        if gross is not None:
            r["estimated_gross_eur"] = gross
            r["estimated_atp_eur"] = r.get("avg_ticket_price_eur")
            r["gross_source"] = "live"
        elif sold is not None and sold > 0:
            r["estimated_gross_eur"] = round(sold * ref_atp, 2)
            r["estimated_atp_eur"] = ref_atp
            r["gross_source"] = "estimated"
        else:
            r["estimated_gross_eur"] = None
            r["estimated_atp_eur"] = None
            r["gross_source"] = "unknown"
    return ref_atp


def compute_summary_and_chains(rows: List[Dict[str, Any]]) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    ref_atp = _fill_estimated_gross(rows)

    total_sold = sum(r.get("tickets_sold") or 0 for r in rows)
    total_gross_live = round(sum(r.get("gross_eur") or 0.0 for r in rows), 2)
    total_gross_est = round(sum(r.get("estimated_gross_eur") or 0.0 for r in rows), 2)

    live_sold_with_gross = sum(
        r.get("tickets_sold") or 0 for r in rows
        if r.get("gross_eur") is not None and r.get("tickets_sold") is not None
    )
    avg_live = round(total_gross_live / live_sold_with_gross, 2) if live_sold_with_gross > 0 else None
    avg_est = round(total_gross_est / total_sold, 2) if total_sold > 0 else None

    live_seats = sum(r.get("total_seats") or 0 for r in rows if r.get("data_precision") == "live_seat_map")
    sold_tracked_seats = sum(
        r.get("total_seats") or 0 for r in rows
        if r.get("tickets_sold") is not None and r.get("total_seats") is not None
    )
    total_cap = sum(r.get("total_seats") or 0 for r in rows)

    chain_summary: Dict[str, Dict[str, Any]] = {}
    for r in rows:
        ch = r.get("chain", "Unknown")
        bucket = chain_summary.setdefault(ch, {
            "showtimes": 0, "cinemas": set(), "tickets_sold": 0,
            "gross_live": 0.0, "gross_est": 0.0,
            "live_sold_with_gross": 0, "sold_est": 0,
            "sold_tracked_seats": 0, "retrieval_methods": set(),
        })
        bucket["showtimes"] += 1
        bucket["cinemas"].add(r.get("cinema", ""))
        if r.get("tickets_sold") is not None:
            bucket["tickets_sold"] += r["tickets_sold"]
            bucket["sold_est"] += r["tickets_sold"]
            if r.get("total_seats") is not None:
                bucket["sold_tracked_seats"] += r["total_seats"]
        if r.get("gross_eur") is not None:
            bucket["gross_live"] += r["gross_eur"]
            if r.get("tickets_sold") is not None:
                bucket["live_sold_with_gross"] += r["tickets_sold"]
        if r.get("estimated_gross_eur") is not None:
            bucket["gross_est"] += r["estimated_gross_eur"]
        if r.get("retrieval_method"):
            bucket["retrieval_methods"].add(r["retrieval_method"])

    chains_out = []
    for ch_name, b in chain_summary.items():
        g_live = round(b["gross_live"], 2)
        g_est = round(b["gross_est"], 2)
        atp_live = round(g_live / b["live_sold_with_gross"], 2) if b["live_sold_with_gross"] > 0 else None
        atp_est = round(g_est / b["sold_est"], 2) if b["sold_est"] > 0 else None
        occ = round((b["tickets_sold"] / b["sold_tracked_seats"]) * 100.0, 1) if b["sold_tracked_seats"] > 0 else None
        chains_out.append({
            "chain": ch_name,
            "cinemas_active": len(b["cinemas"]),
            "showtimes": b["showtimes"],
            "tickets_sold": b["tickets_sold"],
            "gross_eur": g_live,
            "estimated_gross_eur": g_est,
            "avg_ticket_price_eur": atp_live,
            "estimated_avg_ticket_price_eur": atp_est,
            "occupancy_pct": occ,
            "retrieval_methods": sorted(b["retrieval_methods"]),
        })

    summary = {
        "showtimes": len(rows),
        "live_tickets_sold": total_sold,
        "live_gross_eur": total_gross_live,
        "gross_sold_tickets": live_sold_with_gross,
        "avg_ticket_price_eur": avg_live,
        "estimated_gross_eur": total_gross_est,
        "estimated_avg_ticket_price_eur": avg_est,
        "reference_atp_eur": ref_atp,
        "live_seat_map_capacity": live_seats,
        "sold_tracked_capacity": sold_tracked_seats,
        "total_tracked_capacity": total_cap,
        "avg_live_occupancy_pct": round((total_sold / sold_tracked_seats) * 100.0, 1) if sold_tracked_seats else None,
    }
    return summary, chains_out


def _load_prior_showtimes(path: Path) -> List[Dict[str, Any]]:
    if not path.exists():
        return []
    try:
        data = json.loads(path.read_text())
        return data.get("showtimes", []) or []
    except Exception as exc:
        print(f"  ⚠ Could not load {path}: {exc}")
        return []


def _resolve_final_showtimes(
    fresh_rows: List[Dict[str, Any]],
    base: Path,
    mode_label: str,
    target_date: str,
) -> List[Dict[str, Any]]:
    """Merge fresh with prior. Boxoffice seeds from advance first. No data loss."""
    merged: Dict[str, Dict[str, Any]] = {}
    fname = date_to_filename(target_date)

    # 1. Advance seed (boxoffice only)
    if mode_label == "boxoffice" and ENABLE_ADVANCE_SEED:
        adv_path = base / "advance" / fname
        adv = _load_prior_showtimes(adv_path)
        if adv:
            print(f"  ✓ Seeding from advance: {len(adv)} prior show(s)")
            for s in adv:
                merged[_show_key(s)] = s

    # 2. Prior same-mode
    mode_path = base / mode_subdir(mode_label) / fname
    prior = _load_prior_showtimes(mode_path)
    if prior:
        print(f"  ✓ Merging {len(prior)} prior {mode_label} show(s)")
        for s in prior:
            key = _show_key(s)
            merged[key] = _merge_show(merged.get(key), s)

    # 3. Fresh
    for s in fresh_rows:
        key = _show_key(s)
        merged[key] = _merge_show(merged.get(key), s)

    result = list(merged.values())
    result.sort(key=lambda r: (r.get("start_time", ""), r.get("cinema", "")))
    print(f"  ✓ Final merged: {len(result)} show(s)")
    return result


# ─── GH sync ────────────────────────────────────────────────────────────

def gh_config() -> Optional[Dict[str, str]]:
    token = os.environ.get(GH_TOKEN_ENV, "").strip()
    repo = os.environ.get(GH_REPO_ENV, "").strip()
    if not token or not repo:
        return None
    branch = os.environ.get(GH_BRANCH_ENV, GH_DEFAULT_BRANCH).strip() or GH_DEFAULT_BRANCH
    return {"token": token, "repo": repo, "branch": branch}


def _gh_api(method: str, path: str, token: str, **kwargs) -> Optional[requests.Response]:
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    try:
        return requests.request(method, f"https://api.github.com{path}", headers=headers, timeout=30, **kwargs)
    except Exception as exc:
        print(f"  ⚠ GitHub API {method} {path}: {exc}", file=sys.stderr)
        return None


def gh_verify_access(cfg: Dict[str, str]) -> bool:
    resp = _gh_api("GET", f"/repos/{cfg['repo']}", cfg["token"])
    if not resp:
        print("✗ GitHub API unreachable", file=sys.stderr); return False
    if resp.status_code == 401:
        print("✗ GitHub token invalid/expired (401)", file=sys.stderr); return False
    if resp.status_code == 404:
        print(f"✗ Repo {cfg['repo']} not found or no read access (404)", file=sys.stderr); return False
    if not resp.ok:
        print(f"✗ Auth check HTTP {resp.status_code}", file=sys.stderr); return False
    return True


def _gh_download(cfg: Dict[str, str], repo_path: str, dest: Path) -> bool:
    resp = _gh_api("GET", f"/repos/{cfg['repo']}/contents/{repo_path}?ref={cfg['branch']}", cfg["token"])
    if not resp or resp.status_code == 404:
        return False
    if not resp.ok:
        print(f"  ⚠ download {repo_path}: HTTP {resp.status_code}", file=sys.stderr); return False
    try:
        payload = resp.json()
        if payload.get("encoding") != "base64":
            return False
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(base64.b64decode(payload["content"]))
        return True
    except Exception as exc:
        print(f"  ⚠ download {repo_path}: {exc}", file=sys.stderr); return False


def _gh_upload(cfg: Dict[str, str], local: Path, repo_path: str, msg: str) -> bool:
    try:
        content_b64 = base64.b64encode(local.read_bytes()).decode("ascii")
    except Exception as exc:
        print(f"  ⚠ read {local}: {exc}", file=sys.stderr); return False
    sha = None
    resp = _gh_api("GET", f"/repos/{cfg['repo']}/contents/{repo_path}?ref={cfg['branch']}", cfg["token"])
    if resp and resp.ok:
        try:
            sha = resp.json().get("sha")
        except Exception:
            pass
    payload: Dict[str, Any] = {"message": msg, "content": content_b64, "branch": cfg["branch"]}
    if sha:
        payload["sha"] = sha
    up = _gh_api("PUT", f"/repos/{cfg['repo']}/contents/{repo_path}", cfg["token"], json=payload)
    if up and up.ok:
        return True
    if up:
        print(f"  ⚠ upload {repo_path}: HTTP {up.status_code} {(up.text or '')[:200]}", file=sys.stderr)
    return False


def gh_sync_down(cfg: Dict[str, str], out_dir: Path, target_date: str) -> int:
    fname = date_to_filename(target_date)
    files = [f"advance/{fname}", f"boxoffice/{fname}", "advance/index.json", "boxoffice/index.json"]
    n = 0
    for f in files:
        if _gh_download(cfg, f, out_dir / f):
            print(f"  ↓ {f}")
            n += 1
    return n


def gh_sync_up(cfg: Dict[str, str], out_dir: Path, target_date: str, mode_label: str) -> Tuple[int, int]:
    fname = date_to_filename(target_date)
    subdir = mode_subdir(mode_label)
    files = [f"{subdir}/{fname}", f"{subdir}/index.json"]
    msg = f"Update NL {target_date} ({mode_label})"
    ok = fail = 0
    for f in files:
        local = out_dir / f
        if not local.exists():
            continue
        if _gh_upload(cfg, local, f, msg):
            print(f"  ↑ {f}")
            ok += 1
        else:
            fail += 1
    return ok, fail


def _write_payload(base_out: Path, mode_label: str, target_date: str,
                   showtimes: List[Dict[str, Any]], scope: str) -> Path:
    """Recompute summary+chains (with estimated gross), write {base}/{subdir}/{ddmmyyyy}.json + index.json."""
    summary, chains = compute_summary_and_chains(showtimes)
    payload = {
        "date": target_date,
        "mode": mode_label,
        "scope": scope,
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "summary": summary,
        "chains": chains,
        "showtimes": showtimes,
    }
    subdir = mode_subdir(mode_label)
    out_dir = base_out / subdir
    out_dir.mkdir(parents=True, exist_ok=True)
    fname = date_to_filename(target_date)
    out_path = out_dir / fname
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")

    index_path = out_dir / "index.json"
    dates: Dict[str, Dict[str, Any]] = {}
    if index_path.exists():
        try:
            for d in json.loads(index_path.read_text()).get("dates", []):
                if isinstance(d, dict) and "date" in d:
                    dates[d["date"]] = d
        except Exception:
            dates = {}
    dates[target_date] = {
        "date": target_date,
        "file": fname,
        "showtimes": len(showtimes),
        "live_tickets_sold": summary.get("live_tickets_sold"),
        "live_gross_eur": summary.get("live_gross_eur"),
        "estimated_gross_eur": summary.get("estimated_gross_eur"),
    }
    index_path.write_text(json.dumps({
        "schema_version": 1,
        "country": "NL",
        "currency": "EUR",
        "mode": mode_label,
        "updated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "dates": sorted(dates.values(), key=lambda d: d["date"]),
    }, indent=2))
    print(f"  → {out_path} written ({len(showtimes)} showtimes)")
    return out_path


# ---------------------------------------------------------------------------
# MAIN
# ---------------------------------------------------------------------------

def main() -> int:
    env_date = os.environ.get("TARGET_DATE", "").strip()
    default_date = env_date if env_date else dt.datetime.now(AMSTERDAM_TZ).date().isoformat()

    parser = argparse.ArgumentParser(description="NL Indian Cinema Box-Office Tracker")
    parser.add_argument("--date", default=default_date, help=f"Target date YYYY-MM-DD (default: {default_date})")
    parser.add_argument("--scope", choices=["indian", "all"], default="indian")
    parser.add_argument("--chains", default="vue,pathe,kinepolis,independent")
    parser.add_argument("--output", default=None,
                        help="Output base dir. Explicit value disables GitHub sync.")
    parser.add_argument("--mode-label", default=MODE_LABEL,
                        choices=["advance", "boxoffice", "custom", "full"])
    args = parser.parse_args()

    explicit_output = args.output is not None
    gh_cfg = None if explicit_output else gh_config()
    sync_enabled = gh_cfg is not None
    temp_dir: Optional[Path] = None

    if sync_enabled:
        print(f"▸ GitHub sync enabled → {gh_cfg['repo']}@{gh_cfg['branch']}")
        if not gh_verify_access(gh_cfg):
            print("✗ Aborting before scrape (auth check failed)", file=sys.stderr)
            return 3
        temp_dir = Path(tempfile.mkdtemp(prefix="nl-gh-"))
        base_out = temp_dir
        n = gh_sync_down(gh_cfg, temp_dir, args.date)
        print(f"  ↓ Synced {n} prior file(s) into temp dir")
    else:
        base_out = Path(args.output or "reports")
        base_out.mkdir(parents=True, exist_ok=True)

    print(f"▸ NL Scraper · date={args.date} · scope={args.scope} · mode={args.mode_label} "
          f"· base={base_out} · advance_seed={ENABLE_ADVANCE_SEED} · cinema_norm={NORMALIZE_CINEMA_KEY}")

    try:
        HTTP.proxy_pool.run_health_checks()
        chains = [c.strip().lower() for c in args.chains.split(",") if c.strip()]
        chain_set = set(chains)

        all_rows: List[Dict[str, Any]] = []
        with ThreadPoolExecutor(max_workers=4) as pool:
            futs = []
            if "vue" in chain_set:
                futs.append(pool.submit(scrape_vue, args.date, args.scope))
            if "pathe" in chain_set:
                futs.append(pool.submit(scrape_pathe, args.date, args.scope))
            if "kinepolis" in chain_set:
                futs.append(pool.submit(scrape_kinepolis, args.date, args.scope))
            if "independent" in chain_set:
                futs.append(pool.submit(scrape_independent, args.date, args.scope))
            for fut in as_completed(futs):
                all_rows.extend(fut.result())

        print(f"  ✓ Fresh scrape: {len(all_rows)} showtime(s)")

        merged = _resolve_final_showtimes(all_rows, base_out, args.mode_label, args.date)
        if not merged:
            print("  ⚠ No data to write (fresh + prior both empty)")
            if sync_enabled:
                return 1
            return 0

        _write_payload(base_out, args.mode_label, args.date, merged, args.scope)

        # Optional CSV (local only — not pushed)
        csv_dir = base_out / mode_subdir(args.mode_label)
        csv_path = csv_dir / f"nl_boxoffice_{args.date}.csv"
        fieldnames = [
            "date", "chain", "cinema", "city", "movie_title", "language",
            "start_time", "end_time", "screen", "data_precision", "retrieval_method",
            "total_seats", "tickets_sold", "reserved_seats", "available_seats",
            "occupancy_pct", "gross_eur", "avg_ticket_price_eur", "ticket_price_range",
            "estimated_gross_eur", "estimated_atp_eur", "gross_source",
            "status", "booking_url",
        ]
        try:
            with csv_path.open("w", newline="", encoding="utf-8") as f:
                writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
                writer.writeheader()
                for r in merged:
                    writer.writerow(r)
        except Exception:
            pass

        summary, _ = compute_summary_and_chains(merged)
        atp_str = f"EUR {summary['avg_ticket_price_eur']:.2f}" if summary["avg_ticket_price_eur"] is not None else "N/A"
        est_str = f"EUR {summary['estimated_gross_eur']:.2f}" if summary["estimated_gross_eur"] is not None else "N/A"
        print(
            f"[{args.date}] Showtimes={summary['showtimes']} | "
            f"LiveSold={summary['live_tickets_sold']} | "
            f"LiveGross=EUR {summary['live_gross_eur']:.2f} | "
            f"EstGross={est_str} | ATP={atp_str} | "
            f"TrackedSeats={summary['total_tracked_capacity']} | "
            f"RefATP=EUR {summary['reference_atp_eur']:.2f}"
        )

        if sync_enabled:
            print(f"\n▸ Uploading to {gh_cfg['repo']} …")
            ok, fail = gh_sync_up(gh_cfg, base_out, args.date, args.mode_label)
            print(f"  ↑ Pushed {ok} file(s), {fail} failed")
            if fail > 0:
                return 2
    finally:
        if temp_dir is not None and temp_dir.exists():
            shutil.rmtree(temp_dir, ignore_errors=True)

    return 0


if __name__ == "__main__":
    sys.exit(main())
