#!/usr/bin/env python3
"""
Locket Web — All-in-one Flask app on Locket's official API (api.locketcamera.com,
Firebase Auth, Firestore) sent with iOS-style headers. The binhake action-API
(https://locket.binhake.dev/server/) is only a last-resort fallback.

Server-side console logs every Firebase/Locket call. The full friend feed is
walked page by page, cached, and refreshed through /api/moments/poll. Token
auto-refresh + Remember me (30-day permanent session).

Requires: pip install flask requests pillow websocket-client
"""

from __future__ import annotations

import hashlib
import io
import json
import logging
import threading
import os
import sys
import re
import base64
import tempfile
import time
import uuid
import urllib.request
import urllib.error
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

import requests
from requests.adapters import HTTPAdapter, Retry
from PIL import Image, ImageOps
from flask import Flask, request, session, jsonify, render_template_string

try:
    import websocket  # websocket-client
except ImportError:
    websocket = None

# ============================================================
# Console logger (server-side, colored) — separate from the
# per-request debug records that get shipped to the browser.
# ============================================================

class ColorFormatter(logging.Formatter):
    COLORS = {"DEBUG": "\033[36m", "INFO": "\033[32m", "WARNING": "\033[33m",
              "ERROR": "\033[31m", "CRITICAL": "\033[35m"}
    RESET = "\033[0m"; DIM = "\033[2m"; BOLD = "\033[1m"

    def format(self, record):
        c = self.COLORS.get(record.levelname, "")
        ts = self.formatTime(record, "%H:%M:%S")
        msg = record.getMessage()
        lines = msg.split("\n")
        out = f"{self.DIM}{ts}{self.RESET} {c}{record.levelname:8}{self.RESET} {self.BOLD}{lines[0]}{self.RESET}"
        for line in lines[1:]:
            out += f"\n{' '*20}{self.DIM}{line}{self.RESET}"
        return out


handler = logging.StreamHandler(sys.stdout)
handler.setFormatter(ColorFormatter())
logger = logging.getLogger("LocketWeb")
VERBOSE = os.environ.get("LOCKET_VERBOSE", "0") == "1"
logger.setLevel(logging.DEBUG if VERBOSE else logging.INFO)
logger.handlers = []
logger.addHandler(handler)


def _snip(text: Optional[str], n: int = 900) -> str:
    if text is None:
        return ""
    return text if len(text) <= n else text[:n] + f"…(+{len(text)-n}b)"


def console_log(label: str, method: str, url: str, payload=None, status=None, resp_text=None, duration=None):
    if not VERBOSE:
        # One compact line, no json.dumps / banner building on the hot path.
        logger.info("%s %s -> %s %s", label, method, status if status is not None else "-",
                    f"{duration:.2f}s" if duration is not None else "")
        return
    lines = [f"{'='*60}", f"  {label}", f"  {method} {url}"]
    if payload is not None:
        try:
            p = json.dumps(payload, ensure_ascii=False, indent=2)
        except Exception:
            p = str(payload)
        lines.append(f"  >>> PAYLOAD:\n    {_snip(p).replace(chr(10), chr(10)+'    ')}")
    if status is not None:
        color = "\033[32m" if status < 300 else "\033[33m" if status < 400 else "\033[31m"
        lines.append(f"  <<< STATUS: {color}{status}\033[0m")
    if resp_text is not None:
        lines.append(f"  <<< BODY: {_snip(resp_text, 600)}")
    if duration is not None:
        lines.append(f"  <<< TIME: {duration:.3f}s")
    lines.append("=" * 60)
    logger.info("\n".join(lines))


def make_debug(kind: str, label: str, method: str, url: str, payload=None,
                status=None, resp_text=None, duration=None, error=None) -> Dict[str, Any]:
    """One entry for the browser-side debug console."""
    return {
        "t": time.time(),
        "kind": kind,           # "send" | "recv" | "error"
        "label": label,
        "method": method,
        "url": url,
        "payload": payload if payload is None else json.loads(json.dumps(payload, default=str, ensure_ascii=False)),
        "status": status,
        "body": _snip(resp_text, 1500) if resp_text else None,
        "duration": round(duration, 3) if duration is not None else None,
        "error": str(error) if error else None,
    }


# ============================================================
# Config
# ============================================================

FIREBASE_API_KEY = "AIzaSyCQngaaXQIfJaH0aS2l7REgIjD7nL431So"
LOGIN_URL = f"https://www.googleapis.com/identitytoolkit/v3/relyingparty/verifyPassword?key={FIREBASE_API_KEY}"
ACCOUNT_URL = f"https://www.googleapis.com/identitytoolkit/v3/relyingparty/getAccountInfo?key={FIREBASE_API_KEY}"
REFRESH_URL = f"https://securetoken.googleapis.com/v1/token?key={FIREBASE_API_KEY}"

BINHAKE_API = "https://locket.binhake.dev/server/"
WS_URL = "wss://locket.binhake.dev/server/"

# Official Locket API (fallback when binhake uploadMedia is down).
# Captured via HTTP Toolkit from Android app 1.237.0 (2026-08-26):
#   1) resumable upload → firebasestorage bucket locket-img
#   2) POST https://api.locketcamera.com/postMomentV2
LOCKET_API = "https://api.locketcamera.com"
STORAGE_BUCKET = "locket-img"
FIREBASE_STORAGE_BASE = f"https://firebasestorage.googleapis.com/v0/b/{STORAGE_BUCKET}/o"


# Moments live-cache (per local_id). Avoids re-fetching the full history every tab open.
_MOMENTS_LOCK = threading.Lock()
_MOMENTS_CACHE: Dict[str, Dict[str, Any]] = {}
# token refresh tracking
_TOKEN_LOCK = threading.Lock()

_UPLOAD_DEDUPE_LOCK = threading.Lock()
_UPLOAD_DEDUPE: Dict[str, Any] = {}
_UPLOAD_DEDUPE_TTL_SEC = 600

def _dedupe_prune(now: float) -> None:
    stale = [k for k, v in _UPLOAD_DEDUPE.items() if now - v["at"] > _UPLOAD_DEDUPE_TTL_SEC]
    for k in stale:
        _UPLOAD_DEDUPE.pop(k, None)

IOS_UA = "com.locket.Locket/1.100.0 iPhone/18.2 hw/iPhone14_3"
FIREBASE_GMPID = "1:641029076083:ios:cc8eb46290d69b234fa606"
IOS_BUNDLE = "com.locket.Locket"
LOCKET_IOS_APP_VERSION = "3.0"
LOCKET_IOS_BUILD = "2523"
LOCKET_IOS_UA = f"{IOS_BUNDLE}/{LOCKET_IOS_APP_VERSION} iPhone/18.1.0 hw/iPhone16,1"
FEED_MAX_ITEMS = 1500
FEED_PER_FRIEND = 20
FEED_WINDOW_START = 60
FEED_WINDOW_STEP = 60
FEED_DEEPEN_BUDGET_SEC = 9.0
FEED_MAX_ROUNDS = 25
FEED_CRAWL_WORKERS = 12
FEED_CRAWL_BUDGET_SEC = 12.0
FEED_RECRAWL_SEC = 600
FEED_PRECHECK_MIN_SEC = 20
FEED_UIDS_TTL_SEC = 600
FEED_HISTORY_PER_USER = 20
FEED_FIRESTORE_HISTORY = os.environ.get("LOCKET_FIRESTORE_HISTORY", "1") != "0"
FEED_HISTORY_DIR = os.environ.get("LOCKET_HISTORY_DIR", "").strip() or tempfile.gettempdir()
FIREBASE_CLIENT_HEADER = "H4sIAAAAAAAAAKtWykhNLCpJSk0sKVayio7VUSpLLSrOzM9TslIyUqoFAFyivEQfAAAA"
LOCKET_READ_RETRIES = 2
LOCKET_APPCHECK_TOKEN = os.environ.get("LOCKET_APPCHECK_TOKEN", "").strip()
LOCKET_INSTANCE_ID_TOKEN = os.environ.get("LOCKET_INSTANCE_ID_TOKEN", "").strip()
LOCKET_INSTALLATION_ID = os.environ.get("LOCKET_INSTALLATION_ID", "").strip()
FEED_USE_HISTORY = os.environ.get("LOCKET_FEED_HISTORY", "1") != "0"
FEED_HISTORY_DB = os.environ.get("LOCKET_FIRESTORE_DB", "locket").strip() or "locket"
FEED_HISTORY_PAGE = 60
FEED_HISTORY_PAGE_MORE = 100
FEED_HISTORY_RETRY_SEC = 600
FIREBASE_AUTH_UA = "FirebaseAuth.iOS/10.23.1 com.locket.Locket/1.82.0 iPhone/18.0 hw/iPhone12_1"
APPCHECK_PROVIDER_URL = os.environ.get("LOCKET_APPCHECK_PROVIDER_URL", "").strip()
APPCHECK_PROVIDER_KEY = os.environ.get("LOCKET_APPCHECK_PROVIDER_KEY", "").strip()
APPCHECK_PROVIDER_APP_VERSION = os.environ.get("LOCKET_APPCHECK_PROVIDER_APP_VERSION", "2.5.2").strip()
APPCHECK_MIN_LEFT_SEC = 180
APPCHECK_RETRY_SEC = 30
FEED_DELETED_LIMIT = 60

WEB_UA_POOL = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/151.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/150.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/151.0.0.0 Safari/537.36",
]

GOLD_BADGE = "https://locket.binhake.dev/assets/images/locket_gold_badge_small_Normal@2x.png"
CELEB_BADGE = "https://locket.binhake.dev/assets/images/celebrity_badge_small_Normal@2x.png"
FONT_URL = "https://raw.githubusercontent.com/itskevinz/assets/main/proxima_soft_bold.otf"
FAVICON_URL = "https://locket.binhake.dev/assets/images/app_icon/app_icon_preview_Normal@2x.png"

# Engine name shown in Settings — "Lumen" for the light/glow theme this app already
# leans on (gold badge, glow shadows, moments = little bursts of light).
APP_CODENAME = "Lumen"
APP_VERSION = "3.4"
APP_BUILD = "2026.12.03"
APP_VERSION_STRING = f"{APP_CODENAME} {APP_VERSION} · build {APP_BUILD}"


class LocketError(RuntimeError):
    pass


@dataclass
class LocketSession:
    id_token: str
    refresh_token: Optional[str]
    local_id: str
    email: str
    display_name: str
    photo_url: str
    ua: str
    raw: Dict[str, Any] = field(default_factory=dict, repr=False)


# ============================================================
# binhake_core — auth (Firebase, unchanged) + every other call
# through https://locket.binhake.dev/server/ (action-based POST,
# cookie-authenticated with user_id, plus a WebSocket for moments).
# ============================================================

def _fb_headers() -> Dict[str, str]:
    return {
        "Accept": "*/*",
        "Content-Type": "application/json",
        "User-Agent": IOS_UA,
        "X-Client-Version": "iOS/FirebaseSDK/10.23.1/FirebaseCore-iOS",
        "X-Firebase-GMPID": FIREBASE_GMPID,
        "X-Ios-Bundle-Identifier": IOS_BUNDLE,
    }


def _web_headers(id_token: str, ua: str) -> Dict[str, str]:
    return {
        "Authorization": f"Bearer {id_token}",
        "Content-Type": "application/json",
        "Origin": "https://locket.binhake.dev",
        "Referer": "https://locket.binhake.dev/posts.html",
        "User-Agent": ua,
        "Accept": "*/*",
        "Accept-Language": "en-US,en;q=0.7",
        "X-Client-OS": "Windows",
        "Sec-Ch-Ua": '"Not=A?Brand";v="99", "Chromium";v="151"',
        "Sec-Ch-Ua-Mobile": "?0",
        "Sec-Ch-Ua-Platform": '"Windows"',
        "Sec-Fetch-Dest": "empty",
        "Sec-Fetch-Mode": "cors",
        "Sec-Fetch-Site": "same-origin",
        "Sec-Gpc": "1",
        "Dnt": "1",
    }


def _make_http() -> requests.Session:
    s = requests.Session()
    adapter = HTTPAdapter(
        pool_connections=20, pool_maxsize=40,
        # GET only — retrying POST automatically risks double-submitting a non-idempotent
        # action (e.g. posting the same moment twice) if the first attempt actually landed
        # server-side but the response got lost. Reads are safe to retry, writes aren't.
        max_retries=Retry(total=2, backoff_factor=0.6,
                           status_forcelist=[500, 502, 503, 504],
                           allowed_methods=["GET"]),
    )
    s.mount("https://", adapter)
    return s


# Shared retrying session for read-only upstream calls (currently: image proxy). A single
# transient 502/503/504 from Firebase/Google Storage used to fail the request outright and
# surface as our own 502 all the way to the browser — this was previously built but never
# actually wired up anywhere, so every hiccup was a hard failure with no retry.
_http = _make_http()


class LoginError(RuntimeError):
    """Carries whatever debug entries were captured before the failure, so
    the browser's debug console still shows the real request/response even
    when login fails (bad password, network down, Firebase change, etc)."""
    def __init__(self, message: str, debug: List[Dict[str, Any]], friendly: Optional[str] = None):
        super().__init__(message)
        self.debug = debug
        self.friendly = friendly or message


def login(email: str, password: str, timeout: int = 30) -> Tuple[LocketSession, List[Dict[str, Any]]]:
    """Firebase login — the one call that stays on Locket's own API, because
    binhake authenticates the exact same way under the hood."""
    debug: List[Dict[str, Any]] = []
    payload = {"email": email.strip(), "password": password,
               "clientType": "CLIENT_TYPE_IOS", "returnSecureToken": True}
    debug.append(make_debug("send", "FIREBASE LOGIN", "POST", LOGIN_URL, {"email": email, "password": "***"}))

    t0 = time.time()
    try:
        r = requests.post(LOGIN_URL, json=payload, headers=_fb_headers(), timeout=timeout)
    except requests.exceptions.RequestException as e:
        dt = time.time() - t0
        console_log("FIREBASE LOGIN — CONNECTION FAILED", "POST", LOGIN_URL, {"email": email}, None, str(e), dt)
        debug.append(make_debug("error", "FIREBASE LOGIN", "POST", LOGIN_URL, None, None, None, dt, e))
        raise LoginError(str(e), debug,
                          friendly=f"Không kết nối được tới máy chủ Firebase/Locket ({type(e).__name__}). "
                                    "Kiểm tra mạng, DNS, hoặc tường lửa trên máy chạy server.") from e

    dt = time.time() - t0
    console_log("FIREBASE LOGIN", "POST", LOGIN_URL, {"email": email}, r.status_code, r.text, dt)
    debug.append(make_debug("recv" if r.ok else "error", "FIREBASE LOGIN", "POST", LOGIN_URL,
                             None, r.status_code, r.text, dt))
    try:
        r.raise_for_status()
    except requests.HTTPError as e:
        friendly = "Sai email hoặc mật khẩu."
        try:
            msg = (r.json().get("error") or {}).get("message", "")
            if msg:
                friendly = f"Đăng nhập thất bại: {msg}"
        except Exception:
            pass
        raise LoginError(str(e), debug, friendly=friendly) from e
    data = r.json()

    t1 = time.time()
    try:
        r2 = requests.post(ACCOUNT_URL, json={"idToken": data["idToken"]}, headers=_fb_headers(), timeout=timeout)
        dt2 = time.time() - t1
        console_log("ACCOUNT INFO", "POST", ACCOUNT_URL, {"idToken": "***"}, r2.status_code, r2.text, dt2)
        debug.append(make_debug("recv", "ACCOUNT INFO", "POST", ACCOUNT_URL, None, r2.status_code, r2.text, dt2))
        display_name, photo_url = "", ""
        if r2.ok:
            users = (r2.json() or {}).get("users") or []
            if users:
                display_name = users[0].get("displayName") or ""
                photo_url = users[0].get("photoUrl") or ""
    except requests.exceptions.RequestException as e:
        # Non-fatal — we already have a valid id_token, account info is just extra polish.
        dt2 = time.time() - t1
        debug.append(make_debug("error", "ACCOUNT INFO", "POST", ACCOUNT_URL, None, None, None, dt2, e))
        display_name, photo_url = "", ""

    if not display_name:
        display_name = data.get("email", email).split("@")[0]

    ses = LocketSession(
        id_token=data["idToken"], refresh_token=data.get("refreshToken"),
        local_id=data["localId"], email=data.get("email", email),
        display_name=display_name, photo_url=photo_url,
        ua=WEB_UA_POOL[hash(data["localId"]) % len(WEB_UA_POOL)], raw=data,
    )
    return ses, debug


def refresh_id_token(s: LocketSession, timeout: int = 20) -> bool:
    """Exchange refreshToken for a fresh idToken. API key is iOS-restricted so
    we must send the same X-Ios-Bundle-Identifier / GMPID headers as login."""
    if not s.refresh_token:
        return False
    with _TOKEN_LOCK:
        t0 = time.time()
        try:
            headers = {
                "Content-Type": "application/x-www-form-urlencoded",
                "Accept": "*/*",
                "User-Agent": IOS_UA,
                "X-Client-Version": "iOS/FirebaseSDK/10.23.1/FirebaseCore-iOS",
                "X-Firebase-GMPID": FIREBASE_GMPID,
                "X-Ios-Bundle-Identifier": IOS_BUNDLE,
            }
            r = requests.post(
                REFRESH_URL,
                data={"grant_type": "refresh_token", "refresh_token": s.refresh_token},
                headers=headers,
                timeout=timeout,
            )
            dt = time.time() - t0
            console_log("FIREBASE REFRESH", "POST", REFRESH_URL, {"refresh_token": "***"}, r.status_code, r.text, dt)
            if not r.ok:
                return False
            data = r.json()
            new_id = data.get("id_token") or data.get("idToken")
            new_rt = data.get("refresh_token") or data.get("refreshToken") or s.refresh_token
            if not new_id:
                return False
            s.id_token = new_id
            s.refresh_token = new_rt
            try:
                session["token"] = new_id
                session["refresh_token"] = new_rt
                session["token_issued_at"] = time.time()
            except Exception:
                pass
            return True
        except Exception as e:
            logger.warning("Token refresh failed: %s", e)
            return False


def ensure_fresh_token(s: LocketSession) -> LocketSession:
    issued = session.get("token_issued_at") or 0
    if time.time() - issued > 50 * 60:
        if refresh_id_token(s):
            session["token_issued_at"] = time.time()
    return s


def binhake_call(action: str, s: LocketSession, extra: Optional[Dict[str, Any]] = None,
                  timeout: int = 25) -> Tuple[Any, Dict[str, Any]]:
    """Generic POST to the binhake action-API. Returns (parsed_json, debug_entry)."""
    payload = {"action": action, **(extra or {})}
    cookies = {"user_id": s.local_id}
    headers = _web_headers(s.id_token, s.ua)
    t0 = time.time()
    err = None
    r = None
    try:
        r = requests.post(BINHAKE_API, headers=headers, json=payload, cookies=cookies, timeout=timeout)
        dt = time.time() - t0
        console_log(f"LOCK {action}", "POST", "api://lock/" + action, payload, r.status_code, r.text, dt)
        r.raise_for_status()
        dbg = make_debug("recv", f"binhake:{action}", "POST", BINHAKE_API, payload, r.status_code, r.text, dt)
        try:
            return r.json(), dbg
        except ValueError:
            raise LocketError(f"binhake:{action} returned non-JSON body")
    except requests.HTTPError as e:
        dt = time.time() - t0
        dbg = make_debug("error", f"binhake:{action}", "POST", BINHAKE_API, payload,
                          getattr(r, "status_code", None), getattr(r, "text", None), dt, e)
        console_log(f"LOCK {action} FAIL", "POST", "api://lock/" + action, payload,
                     getattr(r, "status_code", None), getattr(r, "text", None), dt)
        raise
    except Exception as e:
        dt = time.time() - t0
        dbg = make_debug("error", f"binhake:{action}", "POST", BINHAKE_API, payload, None, None, dt, e)
        console_log(f"LOCK {action} ERROR", "POST", "api://lock/" + action, payload, None, str(e), dt)
        raise LocketError(str(e)) from e


def _first(d: Dict[str, Any], *keys, default=None):
    for k in keys:
        if isinstance(d, dict) and k in d and d[k] not in (None, ""):
            return d[k]
    return default


def _split_display_name(name: str) -> Tuple[str, str]:
    parts = (name or "").strip().split(None, 1)
    if not parts:
        return "", ""
    if len(parts) == 1:
        return parts[0], ""
    return parts[0], parts[1]



def _flatten_firestore_value(v):
    if not isinstance(v, dict):
        return v
    if "stringValue" in v:
        return v["stringValue"]
    if "integerValue" in v:
        return int(v["integerValue"])
    if "doubleValue" in v:
        return float(v["doubleValue"])
    if "booleanValue" in v:
        return v["booleanValue"]
    if "timestampValue" in v:
        from datetime import datetime, timezone
        try:
            raw_ts = v["timestampValue"]
            frac_match = re.search(r"\.(\d+)", raw_ts)
            nanos = int((frac_match.group(1) + "000000000")[:9]) if frac_match else 0
            base_ts = re.sub(r"\.\d+", "", raw_ts).replace("Z", "+00:00")
            dt = datetime.fromisoformat(base_ts)
            return {"_seconds": int(dt.timestamp()), "_nanoseconds": nanos}
        except Exception:
            return {"_seconds": 0, "_nanoseconds": 0}
    if "nullValue" in v:
        return None
    if "arrayValue" in v:
        values = v["arrayValue"].get("values", [])
        return [_flatten_firestore_value(x) for x in values]
    if "mapValue" in v:
        fields = v["mapValue"].get("fields", {})
        return {k: _flatten_firestore_value(val) for k, val in fields.items()}
    return v


def flatten_firestore(doc):
    if not isinstance(doc, dict):
        return doc
    fields = doc.get("fields")
    if not isinstance(fields, dict):
        return doc
    result = {}
    for k, v in fields.items():
        result[k] = _flatten_firestore_value(v)
    for key in ("createTime", "updateTime", "name"):
        if key in doc:
            result[key] = doc[key]
    return result

def _normalize_user(u: Dict[str, Any]) -> Dict[str, Any]:
    """binhake's exact field names aren't guaranteed everywhere, so every
    likely alias is checked. If a field is missing here, check the debug
    console — the raw payload is right there and this function just needs
    another key added to the matching _first(...) call."""
    if not isinstance(u, dict):
        return {}
    first_name = _first(u, "first_name", "firstName", default="")
    last_name = _first(u, "last_name", "lastName", default="")
    if not first_name and not last_name:
        # confirmed real shape from getInfo: only a combined "displayName"
        first_name, last_name = _split_display_name(_first(u, "displayName", "display_name", "name", default=""))
    pic = _first(u, "profile_picture_url", "profilePictureUrl",
                 "avatar", "avatar_url", "photo_url", "photoUrl", default="") or ""
    if isinstance(pic, str):
        pic = pic.replace("firebasestorage.googleapis.com:443", "firebasestorage.googleapis.com")
    return {
        "uid": _first(u, "uid", "user_id", "userId", "id", default=""),
        "username": _first(u, "username", "user_name", default=""),
        "first_name": first_name,
        "last_name": last_name,
        "profile_picture_url": pic,
        "celebrity": bool(_first(u, "celebrity", "is_celebrity", default=False)),
        "badge": _first(u, "badge", "badge_type", default="") or "",
        "streak": _find_streak(u) or 0,
        "celebrity_data": _norm_celeb_data(u.get("celebrity_data")),
    }


_SELF_INFO_LOCK = threading.Lock()
_SELF_INFO_CACHE: Dict[str, Tuple[float, Dict[str, Any]]] = {}
_SELF_INFO_TTL_SEC = 120


def get_self_info(s: LocketSession, force: bool = False) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    if not force:
        with _SELF_INFO_LOCK:
            hit = _SELF_INFO_CACHE.get(s.local_id)
        if hit and time.time() - hit[0] < _SELF_INFO_TTL_SEC:
            return dict(hit[1]), []

    debug: List[Dict[str, Any]] = []
    info: Dict[str, Any] = {}
    try:
        info, d = fetch_user_v2(s, s.local_id)
        debug.extend(d)
    except Exception as e:
        logger.warning("fetchUserV2 self failed: %s", e)

    streak = fetch_official_streak(s)
    if streak is None:
        streak = info.get("streak") or 0
        if not streak:
            try:
                streak = _find_streak(fetch_firestore_user_doc(s)) or 0
            except Exception as e:
                logger.debug("firestore user doc failed: %s", e)
        if not streak:
            try:
                data, dbg = binhake_call("getInfo", s)
                debug.append(dbg)
                if isinstance(data, dict):
                    streak = _find_streak({"streak": data.get("streak")}) or 0
                    if not info.get("first_name"):
                        body = data.get("data") if isinstance(data.get("data"), dict) else {}
                        info = {**_normalize_user(body), **{k: v for k, v in info.items() if v}}
            except Exception as e:
                logger.debug("binhake getInfo failed: %s", e)

    info["streak"] = streak
    info["uid"] = s.local_id
    if not info.get("first_name") and not info.get("username"):
        info["first_name"] = s.display_name
    if not info.get("profile_picture_url"):
        info["profile_picture_url"] = s.photo_url
    with _SELF_INFO_LOCK:
        _SELF_INFO_CACHE[s.local_id] = (time.time(), dict(info))
    return info, debug


def _friends_sparse(friends: List[Dict[str, Any]]) -> bool:
    """True when list is empty or almost all entries lack name/avatar (binhake
    returning bare UIDs)."""
    if not friends:
        return True
    rich = 0
    for p in friends:
        has_name = bool((p.get("first_name") or p.get("last_name") or p.get("username") or "").strip())
        has_pic = bool((p.get("profile_picture_url") or "").strip())
        if has_name or has_pic:
            rich += 1
    # If fewer than 20% have any profile field, treat as broken upstream
    return rich < max(1, len(friends) // 5)


_FRIEND_META: Dict[str, Dict[str, Any]] = {}


def _fs_doc_time(doc: Dict[str, Any]) -> int:
    # Ưu tiên field "date" (nếu có), sau đó createTime/updateTime của document Firestore.
    from datetime import datetime, timezone
    cands: List[str] = []
    f = (doc.get("fields") or {}).get("date")
    if isinstance(f, dict) and f.get("timestampValue"):
        cands.append(str(f["timestampValue"]))
    for k in ("createTime", "updateTime"):
        if doc.get(k):
            cands.append(str(doc[k]))
    for raw in cands:
        m = re.match(r"^(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2})(?:\.\d+)?Z?$", raw)
        if not m:
            continue
        try:
            return int(datetime.strptime(m.group(1), "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).timestamp())
        except Exception:
            continue
    return 0


def list_friend_uids_firestore(s: LocketSession, timeout: int = 25
                                 ) -> Tuple[List[str], List[Dict[str, Any]]]:
    """Official friends list via Firestore REST (same source the Android app
    listens on). Returns friend UIDs only — profiles come from fetchUserV2."""
    debug: List[Dict[str, Any]] = []
    url = (
        f"https://firestore.googleapis.com/v1/projects/locket-4252a/"
        f"databases/(default)/documents/users/{s.local_id}/friends"
        f"?pageSize=300"
    )
    headers = {
        "Authorization": f"Bearer {s.id_token}",
        "Accept": "application/json",
        "User-Agent": "okhttp/4.12.0",
    }
    debug.append(make_debug("send", "firestore:friends", "GET", url, None))
    t0 = time.time()
    try:
        r = requests.get(url, headers=headers, timeout=timeout)
        dt = time.time() - t0
        console_log("FIRESTORE friends", "GET", url, None, r.status_code, r.text[:400], dt)
        debug.append(make_debug("recv" if r.ok else "error", "firestore:friends", "GET", url,
                                 None, r.status_code, r.text, dt))
        r.raise_for_status()
        body = r.json() if r.text else {}
    except Exception as e:
        dt = time.time() - t0
        debug.append(make_debug("error", "firestore:friends", "GET", url, None, None, None, dt, e))
        raise LocketError(f"Firestore friends list failed: {e}") from e

    uids: List[str] = []
    seen = set()
    meta: Dict[str, int] = {}
    complete = True
    for doc in (body.get("documents") or []):
        if not isinstance(doc, dict):
            continue
        fields = doc.get("fields") or {}
        # doc name ends with /friends/{friendUid}; field "user" is the canonical uid
        uid = None
        user_f = fields.get("user")
        if isinstance(user_f, dict) and "stringValue" in user_f:
            uid = user_f["stringValue"]
        if not uid:
            name = doc.get("name") or ""
            if "/friends/" in name:
                uid = name.rsplit("/friends/", 1)[-1]
        if uid and uid not in seen:
            seen.add(uid)
            uids.append(uid)
            meta[uid] = _fs_doc_time(doc)
    # pagination
    next_token = body.get("nextPageToken")
    while next_token:
        page_url = url + f"&pageToken={next_token}"
        try:
            r2 = requests.get(page_url, headers=headers, timeout=timeout)
            r2.raise_for_status()
            body2 = r2.json() if r2.text else {}
            for doc in (body2.get("documents") or []):
                if not isinstance(doc, dict):
                    continue
                fields = doc.get("fields") or {}
                uid = None
                user_f = fields.get("user")
                if isinstance(user_f, dict) and "stringValue" in user_f:
                    uid = user_f["stringValue"]
                if not uid:
                    name = doc.get("name") or ""
                    if "/friends/" in name:
                        uid = name.rsplit("/friends/", 1)[-1]
                if uid and uid not in seen:
                    seen.add(uid)
                    uids.append(uid)
                    meta[uid] = _fs_doc_time(doc)
            next_token = body2.get("nextPageToken")
        except Exception as e:
            logger.warning("firestore friends page skip: %s", e)
            complete = False
            break
    logger.info("firestore friends → %d uids", len(uids))
    _FRIEND_META[s.local_id] = {"items": meta, "complete": complete, "at": time.time()}
    return uids, debug


def fetch_user_v2(s: LocketSession, user_uid: str, timeout: int = 15
                   ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    res = _locket_post_api(s, "fetchUserV2", {"user_uid": user_uid},
                            timeout=timeout, quiet=user_uid != s.local_id)
    data = res.get("data", res) if isinstance(res, dict) else {}
    profile = _normalize_user(data if isinstance(data, dict) else {})
    profile["uid"] = profile.get("uid") or user_uid
    return profile, []


def fetch_firestore_user_doc(s: LocketSession, timeout: int = 15) -> Dict[str, Any]:
    url = (f"https://firestore.googleapis.com/v1/projects/locket-4252a/"
           f"databases/(default)/documents/users/{s.local_id}")
    r = requests.get(url, headers={"Authorization": f"Bearer {s.id_token}",
                                    "Accept": "application/json"}, timeout=timeout)
    r.raise_for_status()
    return flatten_firestore(r.json())


def get_friends_official(s: LocketSession, timeout: int = 45
                          ) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Firestore friend UIDs + parallel fetchUserV2 profiles (official path)."""
    from concurrent.futures import ThreadPoolExecutor, as_completed
    debug: List[Dict[str, Any]] = []
    uids, d1 = list_friend_uids_firestore(s, timeout=min(25, timeout))
    debug.extend(d1)
    if not uids:
        return [], debug

    friends: List[Dict[str, Any]] = []
    # Cap concurrency so Vercel / Firebase don't rate-limit us
    workers = min(10, max(4, len(uids)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = {pool.submit(fetch_user_v2, s, uid, min(12, timeout)): uid for uid in uids}
        for fut in as_completed(futs):
            uid = futs[fut]
            try:
                profile, d = fut.result()
                debug.extend(d)
                if not profile.get("uid"):
                    profile["uid"] = uid
                friends.append(profile)
            except Exception as e:
                logger.warning("fetchUserV2 %s failed: %s", uid[:8], e)
                friends.append(_normalize_user({"uid": uid}))

    def sort_key(p):
        name = (f"{p.get('first_name','')} {p.get('last_name','')}").strip() or p.get("username") or p.get("uid") or ""
        return name.casefold()

    celebs = sorted([p for p in friends if p.get("celebrity")], key=sort_key)
    normals = sorted([p for p in friends if not p.get("celebrity")], key=sort_key)
    logger.info("official friends resolved %d/%d profiles",
                sum(1 for p in friends if p.get("first_name") or p.get("username") or p.get("profile_picture_url")),
                len(friends))
    return celebs + normals, debug


_PROFILE_LOCK = threading.Lock()
_PROFILE_CACHE: Dict[str, Dict[str, Any]] = {}
_FRIENDS_TTL_SEC = 600


def _profile_state(local_id: str) -> Dict[str, Any]:
    with _PROFILE_LOCK:
        st = _PROFILE_CACHE.get(local_id)
        if st is None:
            st = {"friends": [], "friends_at": 0.0, "profiles": {}}
            _PROFILE_CACHE[local_id] = st
        return st


def _sort_friends(friends: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    def sort_key(p):
        name = (f"{p.get('first_name','')} {p.get('last_name','')}").strip() or p.get("username") or p.get("uid") or ""
        return name.casefold()
    celebs = sorted([p for p in friends if p.get("celebrity")], key=sort_key)
    normals = sorted([p for p in friends if not p.get("celebrity")], key=sort_key)
    return celebs + normals


def _get_friends_binhake(s: LocketSession) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    debug = [make_debug("send", "binhake:getFriendsList_v3", "POST", BINHAKE_API,
                         {"action": "getFriendsList_v3"})]
    data, dbg = binhake_call("getFriendsList_v3", s)
    debug.append(dbg)
    raw_list: List[Any] = []
    if isinstance(data, dict):
        for path in (data.get("data"), data.get("friends")):
            if isinstance(path, list):
                raw_list = path
                break
    return [_normalize_user(u) for u in raw_list if isinstance(u, dict)], debug


def get_friends(s: LocketSession) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    debug: List[Dict[str, Any]] = []
    friends: List[Dict[str, Any]] = []
    try:
        friends, d = get_friends_official(s)
        debug.extend(d)
    except Exception as e:
        logger.warning("official friends failed: %s", e)
        debug.append(make_debug("error", "official:friends", "GET",
                                 "firestore+fetchUserV2", None, None, None, None, e))
    if _friends_sparse(friends):
        try:
            fallback, d = _get_friends_binhake(s)
            debug.extend(d)
            if fallback and (not friends or not _friends_sparse(fallback)):
                friends = fallback
        except Exception as e:
            logger.warning("binhake friends fallback failed: %s", e)
    return _sort_friends(friends), debug


def get_friends_cached(s: LocketSession, force: bool = False) -> List[Dict[str, Any]]:
    st = _profile_state(s.local_id)
    if not force and st["friends"] and time.time() - st["friends_at"] < _FRIENDS_TTL_SEC:
        return st["friends"]
    friends, _ = get_friends(s)
    if friends:
        with _PROFILE_LOCK:
            st["friends"] = friends
            st["friends_at"] = time.time()
            for f in friends:
                if f.get("uid"):
                    st["profiles"][f["uid"]] = f
    return st["friends"] or friends


def _enrich_moments(s: LocketSession, items: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    if not items:
        return []
    st = _profile_state(s.local_id)
    if not st["friends"]:
        try:
            get_friends_cached(s)
        except Exception as e:
            logger.warning("friends for enrich failed: %s", e)
    profiles = st["profiles"]
    if s.local_id not in profiles:
        try:
            profiles[s.local_id], _ = fetch_user_v2(s, s.local_id)
        except Exception as e:
            logger.debug("self profile failed: %s", e)

    missing: List[str] = []
    _seen_missing = set()
    for m in items:
        uid = m.get("user")
        if isinstance(uid, str) and uid and uid not in profiles and uid not in _seen_missing:
            _seen_missing.add(uid)
            missing.append(uid)
            if len(missing) >= 12:
                break
    if missing:
        with ThreadPoolExecutor(max_workers=min(6, len(missing))) as pool:
            futs = {pool.submit(fetch_user_v2, s, u, 12): u for u in missing}
            for fut in as_completed(futs):
                uid = futs[fut]
                try:
                    profile, _ = fut.result()
                except Exception:
                    profile = {}
                profile = profile or {}
                profile["uid"] = profile.get("uid") or uid
                profiles[uid] = profile

    out: List[Dict[str, Any]] = []
    for m in items:
        try:
            p = profiles.get(m.get("user")) or {}
            c = dict(m)
            c["first_name"] = c.get("first_name") or p.get("first_name") or ""
            c["last_name"] = c.get("last_name") or p.get("last_name") or ""
            c["profile_picture_url"] = c.get("profile_picture_url") or p.get("profile_picture_url") or ""
            c["from_celebrity"] = bool(c.get("from_celebrity") or p.get("celebrity"))
        except Exception as e:
            logger.debug("enrich: one moment failed (%s), keeping it unenriched", e)
            c = dict(m)
        out.append(c)
    return out


def _extract_moments_list(data: Any) -> List[Dict[str, Any]]:
    """Normalize binhake HTTP/WS payloads into a flat list of moment dicts."""
    if data is None:
        return []
    if isinstance(data, list):
        raw = data
    elif isinstance(data, dict):
        raw = None
        for path in (
            data.get("data"),
            data.get("moments"),
            (data.get("result") or {}).get("data") if isinstance(data.get("result"), dict) else None,
            data.get("items"),
        ):
            if isinstance(path, list):
                raw = path
                break
            if isinstance(path, dict):
                raw = [path]
                break
        if raw is None:
            # Single firestore doc?
            if "fields" in data or "thumbnail_url" in data or "canonical_uid" in data:
                raw = [data]
            else:
                raw = []
    else:
        raw = []

    out: List[Dict[str, Any]] = []
    seen = set()
    for item in raw:
        if not isinstance(item, dict):
            continue
        flat = flatten_firestore(item) if "fields" in item else item
        if not isinstance(flat, dict):
            continue
        k = _moment_key(flat)
        if k in seen:
            continue
        seen.add(k)
        out.append(flat)
    return out


def _moment_timestamp(m: Dict[str, Any]) -> int:
    """Unix seconds. Real Locket payloads use date as milliseconds (e.g. 1792164530909)."""
    if not isinstance(m, dict):
        return 0

    def _as_sec(v) -> int:
        if v is None:
            return 0
        if isinstance(v, bool):
            return 0
        if isinstance(v, (int, float)):
            x = float(v)
            if x > 1e12:  # milliseconds
                return int(x / 1000.0)
            if x > 1e9:   # seconds
                return int(x)
            return int(x) if x > 0 else 0
        if isinstance(v, str) and v.strip():
            s = v.strip()
            try:
                return _as_sec(float(s))
            except Exception:
                pass
            try:
                from datetime import datetime
                if s.endswith("Z"):
                    s = s[:-1] + "+00:00"
                return int(datetime.fromisoformat(s).timestamp())
            except Exception:
                return 0
        if isinstance(v, dict):
            for k in ("_seconds", "seconds", "secondsValue"):
                if k in v and v[k] is not None:
                    return _as_sec(v[k])
            if "timestampValue" in v:
                return _as_sec(v["timestampValue"])
        return 0

    for key in ("date", "createTime", "updateTime", "timestamp", "created_at", "createTime"):
        sec = _as_sec(m.get(key))
        if sec:
            return sec
    return 0


def _overlay_to_client_shape(ov: Dict[str, Any]) -> Dict[str, Any]:
    try:
        if isinstance(ov.get("data"), dict):
            out = dict(ov)
            text = ov["data"].get("text") or ov.get("alt_text") or ""
            out["alt_text"] = out.get("alt_text") or text
            return out
        skip = ("overlay_id", "overlay_type", "alt_text")
        data = {k: v for k, v in ov.items() if k not in skip and isinstance(k, str)}
        text = ov.get("text") or ov.get("alt_text") or ""
        kind = ov.get("type") or "standard"
        if not isinstance(kind, str):
            kind = "standard"
        return {
            "overlay_id": ov.get("overlay_id") or f"caption:{kind}",
            "overlay_type": ov.get("overlay_type") or "caption",
            "alt_text": text if isinstance(text, str) else "",
            "data": data,
        }
    except Exception as e:
        logger.debug("overlay shape fallback (%s): %r", e, ov)
        return {"overlay_id": "caption:standard", "overlay_type": "caption", "alt_text": "", "data": {}}


_OV_SEEN: set = set()


def _log_overlay_sample(ov: Dict[str, Any]) -> None:
    try:
        d = ov.get("data") if isinstance(ov.get("data"), dict) else {}
        kind = str(d.get("type") or ov.get("overlay_type") or "?")
        if kind in ("standard", "static_content"):
            return
        key = (kind, str(ov.get("overlay_id") or "")[:40])
        if key in _OV_SEEN or len(_OV_SEEN) > 60:
            return
        _OV_SEEN.add(key)
        logger.info("overlay sample [%s]: %s", kind, json.dumps(ov, ensure_ascii=False)[:900])
    except Exception:
        pass


def _normalize_overlays(overlays: Any) -> List[Dict[str, Any]]:
    try:
        if overlays is None:
            return []
        if isinstance(overlays, list):
            return [_overlay_to_client_shape(x) for x in overlays if isinstance(x, dict)]
        if isinstance(overlays, dict):
            if overlays.get("overlay_type") or overlays.get("type") or overlays.get("text"):
                return [_overlay_to_client_shape(overlays)]
            out = []
            for v in overlays.values():
                if isinstance(v, dict) and (v.get("text") or v.get("overlay_type") or v.get("type")):
                    out.append(_overlay_to_client_shape(v))
                elif isinstance(v, list):
                    # a friend's app version may wrap a single overlay in a 1-item list here
                    out.extend(_overlay_to_client_shape(x) for x in v if isinstance(x, dict))
            return out
        return []
    except Exception as e:
        logger.debug("overlays normalize fallback (%s): %r", e, overlays)
        return []


def _normalize_moment_official(m: Dict[str, Any]) -> Dict[str, Any]:
    """Normalize both official camelCase and binhake/snake_case moment payloads.

    Real official / CDN shape (from live capture):
      thumbnailUrl, videoUrl, date=<ms int>, overlays=<object>, user=<uid str>
    Binhake / cached shape:
      thumbnail_url, video_url, date={_seconds,_nanoseconds}, overlays=[...]
    """
    if not isinstance(m, dict):
        return {}
    out = dict(m)

    # ids
    cid = out.get("canonical_uid") or out.get("id") or out.get("moment_uid") or out.get("md5") or ""
    out["canonical_uid"] = cid
    if not out.get("name") and cid:
        out["name"] = f"moments/{cid}"

    # user → plain uid
    u = out.get("user")
    if isinstance(u, dict):
        out["user"] = u.get("uid") or u.get("user_id") or u.get("id") or ""
        if not out.get("first_name"):
            out["first_name"] = u.get("first_name") or u.get("firstName") or ""
        if not out.get("last_name"):
            out["last_name"] = u.get("last_name") or u.get("lastName") or ""
        if not out.get("profile_picture_url"):
            out["profile_picture_url"] = (
                u.get("profile_picture_url") or u.get("profilePictureUrl")
                or u.get("photo_url") or u.get("photoUrl") or ""
            )

    # media — camelCase first (official), then snake_case
    thumb = (
        out.get("thumbnail_url") or out.get("thumbnailUrl")
        or out.get("image_url") or out.get("imageUrl") or out.get("url") or ""
    )
    # strip erroneous :443 that some CDN URLs embed
    if isinstance(thumb, str):
        thumb = thumb.replace("cdn.locketcamera.com:443", "cdn.locketcamera.com")
        thumb = thumb.replace("firebasestorage.googleapis.com:443", "firebasestorage.googleapis.com")
    out["thumbnail_url"] = thumb
    out["url"] = out.get("url") or thumb

    vurl = out.get("video_url") or out.get("videoUrl") or out.get("video") or ""
    if isinstance(vurl, str):
        vurl = vurl.replace("cdn.locketcamera.com:443", "cdn.locketcamera.com")
        vurl = vurl.replace("firebasestorage.googleapis.com:443", "firebasestorage.googleapis.com")
    out["video_url"] = vurl

    # date always {_seconds, _nanoseconds} for the web UI timeAgo()
    sec = _moment_timestamp(out)
    ns = 0
    raw_date = out.get("date")
    if isinstance(raw_date, (int, float)) and float(raw_date) > 1e12:
        ns = int((float(raw_date) % 1000) * 1_000_000)
    elif isinstance(raw_date, dict) and "_nanoseconds" in raw_date:
        try:
            ns = int(raw_date.get("_nanoseconds") or 0)
        except Exception:
            ns = 0
    out["date"] = {"_seconds": sec, "_nanoseconds": ns}
    out["timestamp"] = sec

    # overlays → list; caption text
    ovs = _normalize_overlays(out.get("overlays"))
    for _o in ovs:
        _log_overlay_sample(_o)
    out["overlays"] = ovs
    if not out.get("caption"):
        for ov in ovs:
            text = ov.get("text") or ov.get("alt_text") or ""
            if not text and isinstance(ov.get("data"), dict):
                text = ov["data"].get("text") or ""
            if text:
                out["caption"] = text
                break

    if out.get("from_celebrity") is None and out.get("isCelebrity") is not None:
        out["from_celebrity"] = bool(out.get("isCelebrity"))

    return out


_STREAK_KEYS = {"streak", "streak_count", "streakcount", "current_streak", "currentstreak"}


def _find_streak(obj, depth=0):
    if depth > 4:
        return None
    if isinstance(obj, dict):
        for key, val in obj.items():
            if str(key).lower() not in _STREAK_KEYS or isinstance(val, bool):
                continue
            if isinstance(val, (int, float)):
                return int(val)
            if isinstance(val, str) and val.isdigit():
                return int(val)
            if isinstance(val, dict):
                count = _first(val, "count", "streak", "value", "current")
                if isinstance(count, (int, float)) and not isinstance(count, bool):
                    return int(count)
                if isinstance(count, str) and count.isdigit():
                    return int(count)
        for val in obj.values():
            found = _find_streak(val, depth + 1)
            if found is not None:
                return found
    elif isinstance(obj, list):
        for val in obj[:20]:
            found = _find_streak(val, depth + 1)
            if found is not None:
                return found
    return None


_APPCHECK_TOKENS: Dict[str, str] = {}


def _appcheck_for(s: LocketSession) -> str:
    return _APPCHECK_TOKENS.get(s.local_id) or LOCKET_APPCHECK_TOKEN


def _jwt_exp(token: str) -> float:
    try:
        part = token.split(".")[1]
        part += "=" * (-len(part) % 4)
        return float(json.loads(base64.urlsafe_b64decode(part)).get("exp") or 0)
    except Exception:
        return 0.0


def set_appcheck_token(local_id: str, token: str) -> None:
    if token:
        _APPCHECK_TOKENS[local_id] = token
    else:
        _APPCHECK_TOKENS.pop(local_id, None)


_APPCHECK_LOCK = threading.Lock()
_APPCHECK_FAIL: Dict[str, float] = {}
_APPCHECK_CLIENT_ID = str(uuid.uuid4())


def appcheck_status(local_id: str) -> Dict[str, Any]:
    provider = bool(APPCHECK_PROVIDER_URL and APPCHECK_PROVIDER_KEY)
    token = _APPCHECK_TOKENS.get(local_id) or LOCKET_APPCHECK_TOKEN
    if not token:
        return {"has": False, "source": "none", "expired": False, "expires_in": None, "provider": provider}
    exp = _jwt_exp(token)
    left = int(exp - time.time()) if exp else None
    return {"has": True, "source": "session" if local_id in _APPCHECK_TOKENS else "env",
            "expired": bool(exp) and left is not None and left <= 0, "expires_in": left,
            "provider": provider}


def fetch_appcheck_from_provider(s: LocketSession, timeout: int = 20) -> str:
    url = APPCHECK_PROVIDER_URL.rstrip("/") + "/config/app-check"
    headers = {
        "accept": "application/json, text/plain, */*",
        "content-type": "application/json",
        "authorization": f"Bearer {s.id_token}",
        "active-key": APPCHECK_PROVIDER_KEY,
        "app-version": APPCHECK_PROVIDER_APP_VERSION,
        "client-unique-id": _APPCHECK_CLIENT_ID,
        "User-Agent": "okhttp/4.12.0",
    }
    r = requests.post(url, json={"token": s.id_token}, headers=headers, timeout=timeout)
    r.raise_for_status()
    data = r.json()
    token = str((data or {}).get("appCheckToken") or (data or {}).get("token") or "").strip()
    if token.count(".") != 2:
        raise LocketError("App Check provider returned no token")
    return token


def ensure_appcheck(s: LocketSession) -> Dict[str, Any]:
    state = appcheck_status(s.local_id)
    fresh = state["has"] and not state["expired"] and (
        state["expires_in"] is None or state["expires_in"] > APPCHECK_MIN_LEFT_SEC)
    if fresh or not (APPCHECK_PROVIDER_URL and APPCHECK_PROVIDER_KEY):
        return state
    with _APPCHECK_LOCK:
        state = appcheck_status(s.local_id)
        if state["has"] and not state["expired"] and (
                state["expires_in"] is None or state["expires_in"] > APPCHECK_MIN_LEFT_SEC):
            return state
        if time.time() - _APPCHECK_FAIL.get(s.local_id, 0.0) < APPCHECK_RETRY_SEC:
            return state
        try:
            set_appcheck_token(s.local_id, fetch_appcheck_from_provider(s))
        except Exception as e:
            _APPCHECK_FAIL[s.local_id] = time.time()
            logger.warning("app check provider failed: %s", e)
    return appcheck_status(s.local_id)


_LOCKET_HEADER_PROFILE: Dict[str, str] = {"name": "full"}
_LOCKET_HEADER_ORDER = ("full", "minimal")


def _locket_installation_id(s: LocketSession) -> str:
    if LOCKET_INSTALLATION_ID:
        return LOCKET_INSTALLATION_ID
    return hashlib.md5(s.local_id.encode()).hexdigest()[:22]


def _locket_read_headers(s: LocketSession, profile: str = "full") -> Dict[str, str]:
    headers = {
        "User-Agent": LOCKET_IOS_UA,
        "Content-Type": "application/json; charset=utf-8",
        "Accept": "*/*",
        "x-ios-bundle-identifier": IOS_BUNDLE,
        "Authorization": f"Bearer {s.id_token}",
    }
    appcheck = _appcheck_for(s)
    if appcheck:
        headers["X-Firebase-AppCheck"] = appcheck
    if LOCKET_INSTANCE_ID_TOKEN:
        headers["Firebase-Instance-Id-Token"] = LOCKET_INSTANCE_ID_TOKEN
    if profile == "full":
        headers["User-Agent"] = FIREBASE_AUTH_UA
        headers["Accept"] = "application/json"
        headers["Accept-Language"] = "en-US"
        headers["X-Firebase-GMPID"] = FIREBASE_GMPID
        headers["X-Client-Version"] = "iOS/FirebaseSDK/10.23.1/FirebaseCore-iOS"
        headers["X-Firebase-Client"] = FIREBASE_CLIENT_HEADER
    return headers


def _locket_read_analytics(s: LocketSession) -> Dict[str, Any]:
    int64 = "type.googleapis.com/google.protobuf.Int64Value"
    return {
        "ios_version": f"{LOCKET_IOS_APP_VERSION}.{LOCKET_IOS_BUILD}",
        "experiments": {
            "flag_18": {"@type": int64, "value": "1203"},
            "flag_7": {"@type": int64, "value": "800"},
            "flag_10": {"@type": int64, "value": "505"},
        },
        "installation_id": _locket_installation_id(s),
        "platform": "ios",
    }


def _locket_http_post(url: str, headers: Dict[str, str], raw: bytes, timeout: int
                       ) -> Tuple[Optional[int], str, Optional[Exception]]:
    req = urllib.request.Request(url, data=raw, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read().decode("utf-8", "ignore"), None
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode("utf-8", "ignore"), None
    except Exception as e:
        return None, "", e


def _locket_post_api(s: LocketSession, endpoint: str, payload: Optional[Dict[str, Any]] = None,
                      timeout: int = 25, quiet: bool = False, retries: Optional[int] = None,
                      analytics: bool = True) -> Dict[str, Any]:
    max_retries = LOCKET_READ_RETRIES if retries is None else retries
    url = f"{LOCKET_API}/{endpoint}"
    data_body = dict(payload or {})
    if analytics:
        data_body["analytics"] = _locket_read_analytics(s)
    body = {"data": data_body}
    raw = json.dumps(body, ensure_ascii=False).encode("utf-8")
    preferred = _LOCKET_HEADER_PROFILE["name"]
    order = [preferred] + [p for p in _LOCKET_HEADER_ORDER if p != preferred]
    refreshed = False
    status: Optional[int] = None
    text = ""
    error: Optional[Exception] = None
    used = preferred
    t0 = time.time()
    for profile in order:
        used = profile
        for attempt in range(max_retries + 1):
            status, text, error = _locket_http_post(url, _locket_read_headers(s, profile), raw, timeout)
            if status == 401 and not refreshed:
                refreshed = True
                if refresh_id_token(s):
                    continue
                break
            transient = status is None or status in (429, 500, 502, 503, 504)
            if transient and attempt < max_retries:
                time.sleep(0.5 * (attempt + 1))
                continue
            break
        if status is not None and status not in (401, 403):
            break
    dt = time.time() - t0
    if status is None:
        raise LocketError(f"{endpoint} request failed: {error}")
    if not quiet or status >= 400:
        shown = {k: v for k, v in (payload or {}).items() if k != "excluded_users"}
        excluded = (payload or {}).get("excluded_users")
        if excluded:
            shown["excluded_users"] = f"[{len(excluded)} uids]"
        console_log(f"LOCKET {endpoint} [{used}]", "POST", url, shown, status, text[:400], dt)
    if status < 400:
        _LOCKET_HEADER_PROFILE["name"] = used
    try:
        data = json.loads(text) if text else {}
    except ValueError:
        raise LocketError(f"{endpoint} returned non-JSON body (HTTP {status})")
    if status >= 400:
        err = LocketError(f"{endpoint} HTTP {status}: {text[:200]}")
        err.status = status
        raise err
    if isinstance(data, dict) and isinstance(data.get("result"), dict):
        return data["result"]
    return data if isinstance(data, dict) else {"data": data}


def _moment_author(m: Dict[str, Any]) -> str:
    u = m.get("user")
    if isinstance(u, dict):
        u = u.get("uid") or u.get("user_id") or u.get("id")
    return str(u) if u else ""


def _official_feed_page(s: LocketSession, sync_token: Optional[str] = None,
                         excluded_users: Optional[List[str]] = None,
                         quiet: bool = True, timeout: int = 20, fetch_streak: bool = False
                         ) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    payload: Dict[str, Any] = {
        "excluded_users": list(excluded_users or []),
        "should_count_missed_moments": True,
    }
    if fetch_streak:
        payload["fetch_streak"] = True
    else:
        payload["include_group_moments"] = True
    if sync_token:
        payload["sync_token"] = sync_token
    res = _locket_post_api(s, "getLatestMomentV2", payload, timeout=timeout, quiet=quiet)
    data = res.get("data") if isinstance(res, dict) else None
    if isinstance(data, dict):
        data = data.get("moments") or data.get("data") or []
    return (data if isinstance(data, list) else []), (res if isinstance(res, dict) else {})


def fetch_official_streak(s: LocketSession) -> Optional[int]:
    try:
        _, res = _official_feed_page(s, None, [], quiet=True, timeout=15, fetch_streak=True)
    except Exception as e:
        logger.debug("official streak failed: %s", e)
        return None
    streak = res.get("streak")
    count = streak.get("count") if isinstance(streak, dict) else streak
    if isinstance(count, bool) or not isinstance(count, (int, float)):
        return None
    return int(count)


def _feed_entry_to_moment(entry: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    norm = _normalize_moment_official(entry)
    if not (norm.get("thumbnail_url") or norm.get("video_url")):
        return None
    norm["source"] = "official"
    return norm


_GLOBAL_CRAWL_SEM = threading.BoundedSemaphore(int(os.environ.get("LOCKET_MAX_CONCURRENT_CRAWLS", "40")))


def crawl_latest_per_user(s: LocketSession, uids: List[str],
                           budget: float = FEED_CRAWL_BUDGET_SEC) -> Dict[str, Any]:
    with _GLOBAL_CRAWL_SEM:
        return _crawl_latest_per_user_locked(s, uids, budget)


def _crawl_latest_per_user_locked(s: LocketSession, uids: List[str],
                                   budget: float) -> Dict[str, Any]:
    targets: List[str] = []
    for u in list(uids) + [s.local_id]:
        if u and u not in targets:
            targets.append(u)
    t0 = time.time()
    deadline = t0 + budget

    def work(uid: str):
        if time.time() > deadline:
            return uid, None, None
        excluded = [u for u in targets if u != uid]
        try:
            raw, _ = _official_feed_page(s, None, excluded, quiet=True, timeout=15)
        except Exception as e:
            return uid, [], str(e)
        out: List[Dict[str, Any]] = []
        for entry in raw:
            if isinstance(entry, dict):
                moment = _feed_entry_to_moment(entry)
                if moment is not None:
                    out.append(moment)
        return uid, out, None

    items: List[Dict[str, Any]] = []
    errors: List[str] = []
    empty_uids: List[str] = []
    empty = skipped = 0
    with ThreadPoolExecutor(max_workers=FEED_CRAWL_WORKERS) as pool:
        for uid, out, err in pool.map(work, targets):
            if out is None:
                skipped += 1
            elif err:
                errors.append(err)
            elif not out:
                empty += 1
                empty_uids.append(uid)
            else:
                items.extend(out)
    return {
        "items": items,
        "targets": len(targets),
        "empty_uids": empty_uids,
        "empty": empty,
        "skipped": skipped,
        "errors": errors,
        "elapsed": time.time() - t0,
    }


_FS_RUNQUERY_URL = "https://firestore.googleapis.com/v1/projects/locket-4252a/databases/(default)/documents:runQuery"
_HIST: Dict[str, Any] = {"method": None, "tried": {}, "none_at": 0.0}


def fetch_user_history_firestore(s: LocketSession, uid: str, limit: int = FEED_HISTORY_PER_USER,
                                  timeout: int = 15) -> List[Dict[str, Any]]:
    body = {"structuredQuery": {
        "from": [{"collectionId": "moments"}],
        "where": {"fieldFilter": {"field": {"fieldPath": "user"}, "op": "EQUAL",
                                  "value": {"stringValue": uid}}},
        "limit": limit,
    }}
    headers = {"Authorization": f"Bearer {s.id_token}", "Accept": "application/json",
               "Content-Type": "application/json", "User-Agent": "okhttp/4.12.0"}
    r = requests.post(_FS_RUNQUERY_URL, json=body, headers=headers, timeout=timeout)
    r.raise_for_status()
    rows = r.json()
    out: List[Dict[str, Any]] = []
    for row in rows if isinstance(rows, list) else []:
        doc = row.get("document") if isinstance(row, dict) else None
        if not isinstance(doc, dict):
            continue
        flat = flatten_firestore(doc)
        if not isinstance(flat, dict):
            continue
        name = str(doc.get("name") or "")
        if name and not flat.get("canonical_uid"):
            flat["canonical_uid"] = name.rsplit("/", 1)[-1]
        moment = _feed_entry_to_moment(flat)
        if moment is not None:
            out.append(moment)
    return out


def _excluding(targets: List[str], uid: str) -> List[str]:
    return [u for u in targets if u and u != uid]


def fetch_older_via_sync(s: LocketSession, uid: str, targets: List[str], after_id: str,
                          timeout: int = 15) -> List[Dict[str, Any]]:
    raw, _ = _official_feed_page(s, after_id, _excluding(targets, uid), quiet=True, timeout=timeout)
    out: List[Dict[str, Any]] = []
    for entry in raw:
        if not isinstance(entry, dict) or _moment_author(entry) != uid:
            continue
        moment = _feed_entry_to_moment(entry)
        if moment is not None:
            out.append(moment)
    return out


def detect_history_method(s: LocketSession, candidates: List[Tuple[str, str]],
                           targets: List[str]) -> str:
    method = _HIST["method"]
    if method in ("sync", "firestore"):
        return method
    if method == "none" and time.time() - _HIST["none_at"] < 1800:
        return "none"
    tried: Dict[str, Any] = {}
    found = "none"
    for uid, latest_id in candidates[:3]:
        try:
            older = [m for m in fetch_older_via_sync(s, uid, targets, latest_id) if _moment_id(m) != latest_id]
            tried["sync"] = len(older)
            if older:
                found = "sync"
                break
        except Exception as e:
            tried["sync"] = "error: " + str(e)[:120]
        if FEED_FIRESTORE_HISTORY:
            try:
                docs = fetch_user_history_firestore(s, uid)
                extra = {_moment_id(m) for m in docs} - {latest_id}
                tried["firestore"] = len(extra)
                if extra:
                    found = "firestore"
                    break
            except Exception as e:
                tried["firestore"] = "error: " + str(e)[:120]
    _HIST.update(method=found, tried=tried, none_at=time.time())
    logger.info("history method detected: %s %s", found, tried)
    return found


def fetch_history_page(s: LocketSession, page_token: Optional[str] = None,
                        page_size: int = FEED_HISTORY_PAGE, timeout: int = 20,
                        only_user: Optional[str] = None
                        ) -> Tuple[List[Dict[str, Any]], Optional[str]]:
    url = (f"https://firestore.googleapis.com/v1/projects/locket-4252a/databases/"
           f"{FEED_HISTORY_DB}/documents/history/{s.local_id}/entries")
    params: Dict[str, Any] = {"orderBy": "date desc", "pageSize": page_size}
    if page_token:
        params["pageToken"] = page_token
    refreshed = False
    r = None
    for attempt in range(LOCKET_READ_RETRIES + 1):
        headers = {
            "Authorization": f"Bearer {s.id_token}",
            "Accept": "application/json",
            "User-Agent": FIREBASE_AUTH_UA,
            "X-Ios-Bundle-Identifier": IOS_BUNDLE,
        }
        r = requests.get(url, params=params, headers=headers, timeout=timeout)
        if r.status_code == 401 and not refreshed:
            refreshed = True
            if refresh_id_token(s):
                continue
        if r.status_code in (429, 500, 502, 503, 504) and attempt < LOCKET_READ_RETRIES:
            time.sleep(0.5 * (attempt + 1))
            continue
        break
    if r is None or r.status_code >= 400:
        code = r.status_code if r is not None else "n/a"
        body = r.text[:160] if r is not None else ""
        raise LocketError(f"history list HTTP {code}: {body}")
    data = r.json()
    out: List[Dict[str, Any]] = []
    for doc in data.get("documents") or []:
        if not isinstance(doc, dict):
            continue
        if only_user:
            raw_u = ((doc.get("fields") or {}).get("user") or {})
            if isinstance(raw_u, dict) and "stringValue" in raw_u and raw_u["stringValue"] != only_user:
                continue
        flat = flatten_firestore(doc)
        if not isinstance(flat, dict):
            continue
        name = str(doc.get("name") or "")
        if name and not flat.get("canonical_uid"):
            flat["canonical_uid"] = name.rsplit("/", 1)[-1]
        moment = _feed_entry_to_moment(flat)
        if moment is not None:
            out.append(moment)
    return out, data.get("nextPageToken") or None


def fetch_deleted_moment_ids(s: LocketSession, limit: int = FEED_DELETED_LIMIT, timeout: int = 15) -> set:
    url = (f"https://firestore.googleapis.com/v1/projects/locket-4252a/databases/(default)/"
           f"documents/users/{s.local_id}:runQuery")
    body = {"structuredQuery": {
        "from": [{"collectionId": "deleted_moments"}],
        "orderBy": [{"field": {"fieldPath": "date"}, "direction": "DESCENDING"}],
        "limit": limit,
    }}
    headers = {"Authorization": f"Bearer {s.id_token}", "Accept": "application/json",
               "Content-Type": "application/json", "User-Agent": "okhttp/4.12.0"}
    r = requests.post(url, json=body, headers=headers, timeout=timeout)
    r.raise_for_status()
    out: set = set()
    for row in r.json() if isinstance(r.json(), list) else []:
        doc = row.get("document") if isinstance(row, dict) else None
        if not isinstance(doc, dict):
            continue
        flat = flatten_firestore(doc)
        mid = flat.get("moment_uid") if isinstance(flat, dict) else None
        if not mid:
            mid = str(doc.get("name") or "").rsplit("/", 1)[-1]
        if mid:
            out.add(str(mid))
    return out


def fetch_user_doc_firestore(s: LocketSession, uid: str, timeout: int = 12) -> Dict[str, Any]:
    url = (f"https://firestore.googleapis.com/v1/projects/locket-4252a/databases/"
           f"(default)/documents/users/{uid}")
    r = requests.get(url, headers={"Authorization": f"Bearer {s.id_token}",
                                    "Accept": "application/json"}, timeout=timeout)
    r.raise_for_status()
    flat = flatten_firestore(r.json())
    return flat if isinstance(flat, dict) else {}


def get_moments_http(s: LocketSession, page_token=None, client_target: str = "all",
                      timeout: int = 35) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Legacy binhake HTTP getMoments — kept only as last-resort fallback."""
    debug: List[Dict[str, Any]] = []
    extra = {
        "id": None,
        "pageToken": page_token,
        "clientTarget": client_target,
        "_client": {"os": "Windows"},
    }
    debug.append(make_debug("send", "binhake:getMoments:http", "POST", BINHAKE_API,
                             {"action": "getMoments", **extra}))
    try:
        data, dbg = binhake_call("getMoments", s, extra=extra, timeout=timeout)
        debug.append(dbg)
        items = _extract_moments_list(data)
        if not items and isinstance(data, dict):
            keys = list(data.keys())
            sample = str(data)[:400]
            logger.warning("getMoments HTTP empty — keys=%s sample=%s", keys, sample)
        else:
            logger.info("getMoments HTTP → %d items", len(items))
        return items, debug
    except Exception as e:
        debug.append(make_debug("error", "binhake:getMoments:http", "POST", BINHAKE_API,
                                 None, None, None, None, e))
        logger.warning("getMoments HTTP failed: %s", e)
        raise


def get_moments_ws(s: LocketSession, page_token=None, client_target="all", timeout: int = 55
                    ) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """binhake serves moment history over WebSocket.

    Real browser flow (captured HAR 2026-08-14):
      auth → authenticated → getMoments
      server sends keep-alive {"oa":N} every ~10s
      client sends {"action":"ping"} every ~25s
      data arrives as action=getNewMoments ~25–35s after getMoments

    Old timeout of 25s closed the socket before data arrived → empty list.
    """
    if not websocket:
        raise LocketError("websocket-client is not installed (pip install websocket-client)")

    debug: List[Dict[str, Any]] = []
    result = {"frames": [], "done": threading.Event()}
    ws_holder = [None]
    last_app_ping = [0.0]
    opened_at = [0.0]

    def on_open(ws):
        ws_holder[0] = ws
        opened_at[0] = time.time()
        last_app_ping[0] = time.time()
        auth_frame = {"action": "auth", "token": s.id_token, "_client": {"os": "Windows"}}
        debug.append(make_debug("send", "ws:auth", "WS", WS_URL, {"action": "auth", "token": "***"}))
        ws.send(json.dumps(auth_frame))

    def on_message(ws, message):
        try:
            data = json.loads(message)
        except Exception as e:
            debug.append(make_debug("error", "ws:message", "WS", WS_URL, None, None, message[:500], None, e))
            return

        # Heartbeat {"oa": 60} — ignore, do not treat as error / done
        if isinstance(data, dict) and "oa" in data and "action" not in data:
            return

        action = data.get("action")
        debug.append(make_debug("recv", f"ws:{action}", "WS", WS_URL, None, None,
                                 json.dumps(data, ensure_ascii=False)[:1500]))

        if action == "authenticated":
            req = {"action": "getMoments", "id": None, "pageToken": page_token,
                   "clientTarget": client_target, "_client": {"os": "Windows"}}
            debug.append(make_debug("send", "ws:getMoments", "WS", WS_URL, req))
            ws.send(json.dumps(req))
            return

        if action == "pong":
            return

        if action in ("getMoments", "getNewMoments"):
            result["frames"].append(data)
            # Only finish when we got a list payload (even empty). Prefer waiting a
            # little longer if first frame is empty — server sometimes sends an
            # empty getMoments then a filled getNewMoments.
            raw = data.get("data")
            has_list = isinstance(raw, list)
            has_items = has_list and len(raw) > 0
            if has_items or (has_list and action == "getNewMoments"):
                result["done"].set()
                try:
                    ws.close()
                except Exception:
                    pass
            return

        if action == "error" or data.get("error"):
            result["done"].set()
            try:
                ws.close()
            except Exception:
                pass

    def on_error(ws, error):
        debug.append(make_debug("error", "ws:error", "WS", WS_URL, None, None, None, None, error))
        result["done"].set()

    def on_close(ws, code, msg):
        result["done"].set()

    ws = websocket.WebSocketApp(
        WS_URL,
        header=["Origin: https://locket.binhake.dev", f"User-Agent: {s.ua}", f"Cookie: user_id={s.local_id}"],
        on_open=on_open, on_message=on_message, on_error=on_error, on_close=on_close,
    )
    # protocol-level pings + our app-level ping loop (binhake expects action=ping)
    wst = threading.Thread(
        target=lambda: ws.run_forever(ping_interval=20, ping_timeout=10),
        daemon=True,
    )
    wst.start()

    deadline = time.time() + max(15, timeout)
    while time.time() < deadline and not result["done"].is_set():
        result["done"].wait(timeout=1.0)
        # app-level ping every 25s (matches binhake posts.html)
        w = ws_holder[0]
        if w and (time.time() - last_app_ping[0]) >= 25:
            try:
                w.send(json.dumps({"action": "ping", "_client": {"os": "Windows"}}))
                last_app_ping[0] = time.time()
                debug.append(make_debug("send", "ws:ping", "WS", WS_URL, {"action": "ping"}))
            except Exception:
                break

    if ws_holder[0]:
        try:
            ws_holder[0].close()
        except Exception:
            pass
    wst.join(timeout=2)

    # Merge all frames that carried data
    items: List[Dict[str, Any]] = []
    seen = set()
    for frame in result["frames"]:
        raw = frame.get("data")
        if not isinstance(raw, list):
            raw = [raw] if raw else []
        for item in raw:
            if not isinstance(item, dict):
                continue
            flat = flatten_firestore(item)
            k = _moment_key(flat)
            if k in seen:
                continue
            seen.add(k)
            items.append(flat)

    if not items and result["frames"]:
        logger.warning("moments WS frames=%d but no items (timeout=%.0fs)", len(result["frames"]), timeout)
    elif not result["frames"]:
        logger.warning("moments WS returned no frames within %.0fs", timeout)
    else:
        logger.info("moments WS ok: %d items from %d frames", len(items), len(result["frames"]))
    return items, debug


def _moment_key(m: Dict[str, Any]) -> str:
    cid = m.get("canonical_uid") or m.get("id")
    if cid:
        return str(cid)
    name = m.get("name")
    if name:
        return str(name).rsplit("/", 1)[-1]
    key = m.get("md5") or m.get("thumbnail_url") or m.get("url") or m.get("video_url")
    if key:
        return str(key)
    d = m.get("date") or {}
    ts = (d.get("_seconds") if isinstance(d, dict) else None) or m.get("timestamp") or ""
    uid = m.get("user") if isinstance(m.get("user"), str) else (m.get("user") or {}).get("uid") or ""
    return f"{uid}:{ts}"


def _splice_feed(existing: List[Dict[str, Any]], fresh: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    if not fresh:
        return existing
    floor = min(_moment_timestamp(m) for m in fresh)
    older = [m for m in existing if _moment_timestamp(m) < floor]
    return _merge_moments(fresh, older)


def _merge_moments(existing: List[Dict[str, Any]], incoming: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    seen = {_moment_key(m) for m in existing}
    out = list(existing)
    for m in incoming:
        k = _moment_key(m)
        if k not in seen:
            seen.add(k)
            out.append(m)
    out.sort(key=_moment_timestamp, reverse=True)
    return out


def _live_moments_loop(s: LocketSession, state: Dict[str, Any]):
    """Long-lived WS: auth once, then keep listening for getNewMoments frames."""
    if not websocket:
        return
    stop: threading.Event = state["stop"]

    def on_open(ws):
        state["ws"] = ws
        ws.send(json.dumps({"action": "auth", "token": s.id_token, "_client": {"os": "Windows"}}))
        logger.info("LIVE WS open for %s", s.local_id[:8])

    def on_message(ws, message):
        try:
            data = json.loads(message)
        except Exception:
            return
        # Keep-alive {"oa": N} from binhake — ignore
        if isinstance(data, dict) and "oa" in data and "action" not in data:
            return
        action = data.get("action")
        if action == "authenticated":
            req = {"action": "getMoments", "id": None, "pageToken": None,
                   "clientTarget": "all", "_client": {"os": "Windows"}}
            ws.send(json.dumps(req))
            state["last_ws_pull"] = time.time()
            state["last_app_ping"] = time.time()
        elif action == "pong":
            return
        elif action in ("getMoments", "getNewMoments"):
            raw = data.get("data")
            if not isinstance(raw, list):
                raw = [raw] if raw else []
            items = [flatten_firestore(x) for x in raw if isinstance(x, dict)]
            if items:
                with state["lock"]:
                    state["items"] = _merge_moments(state.get("items") or [], items)
                    state["updated_at"] = time.time()
                    state["last_fetch_at"] = time.time()
                    state["bootstrapped"] = True
                logger.info("LIVE WS +%d moments for %s (total %d)",
                            len(items), s.local_id[:8], len(state["items"]))
        elif action == "error" or data.get("error"):
            logger.warning("LIVE WS error frame: %s", _snip(str(data), 200))

    def on_error(ws, error):
        logger.warning("LIVE WS error %s: %s", s.local_id[:8], error)

    def on_close(ws, code, msg):
        logger.info("LIVE WS closed %s code=%s", s.local_id[:8], code)
        state["ws"] = None

    while not stop.is_set():
        try:
            # refresh token periodically so long-lived WS can re-auth
            refresh_id_token(s)
            ws = websocket.WebSocketApp(
                WS_URL,
                header=["Origin: https://locket.binhake.dev", f"User-Agent: {s.ua}",
                        f"Cookie: user_id={s.local_id}"],
                on_open=on_open, on_message=on_message, on_error=on_error, on_close=on_close,
            )
            state["ws"] = ws
            wst = threading.Thread(target=lambda: ws.run_forever(ping_interval=25, ping_timeout=8), daemon=True)
            wst.start()
            # stay up until stop or socket dies; every ~45s re-pull getMoments so we
            # recover moments missed when the server skipped a push frame
            while not stop.is_set() and wst.is_alive():
                stop.wait(5)
                try:
                    now = time.time()
                    # App-level ping (binhake posts.html does this every ~25s)
                    last_ping = state.get("last_app_ping") or 0
                    if now - last_ping >= 25 and state.get("ws"):
                        state["last_app_ping"] = now
                        state["ws"].send(json.dumps({"action": "ping", "_client": {"os": "Windows"}}))
                    last_pull = state.get("last_ws_pull") or 0
                    if now - last_pull >= 45 and state.get("ws"):
                        state["last_ws_pull"] = now
                        state["ws"].send(json.dumps({
                            "action": "getMoments", "id": None, "pageToken": None,
                            "clientTarget": "all", "_client": {"os": "Windows"},
                        }))
                except Exception as e:
                    logger.debug("LIVE WS periodic pull skip: %s", e)
            try:
                ws.close()
            except Exception:
                pass
            wst.join(timeout=3)
        except Exception as e:
            logger.warning("LIVE WS loop exception: %s", e)
        if not stop.is_set():
            stop.wait(8)  # reconnect backoff


def _history_path(local_id: str) -> str:
    safe = "".join(c for c in local_id if c.isalnum())[:40] or "anon"
    return os.path.join(FEED_HISTORY_DIR, f"locket_feed_{safe}.json")


def _history_load(local_id: str) -> Tuple[List[Dict[str, Any]], set]:
    try:
        with open(_history_path(local_id), encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        return [], set()
    raw_items = data.get("items") if isinstance(data, dict) else data
    done = set(data.get("done") or []) if isinstance(data, dict) else set()
    items = [m for m in raw_items or [] if isinstance(m, dict)
             and m.get("source") == "official"
             and (m.get("thumbnail_url") or m.get("video_url"))]
    items.sort(key=_moment_timestamp, reverse=True)
    return items[:FEED_MAX_ITEMS], done


def _history_save(local_id: str, items: List[Dict[str, Any]], done: set) -> None:
    keep = [m for m in items if m.get("source") == "official"][:FEED_MAX_ITEMS]
    path = _history_path(local_id)
    try:
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"items": keep, "done": sorted(done)}, f, ensure_ascii=False)
        os.replace(tmp, path)
    except Exception as e:
        logger.debug("history save skipped: %s", e)


def _ensure_moments_state(local_id: str) -> Dict[str, Any]:
    with _MOMENTS_LOCK:
        st = _MOMENTS_CACHE.get(local_id)
        if st is None:
            saved_items, saved_done = _history_load(local_id)
            st = {
                "items": saved_items,
                "done_uids": saved_done,
                "window": FEED_WINDOW_START,
                "lock": threading.Lock(),
                "stop": threading.Event(),
                "thread": None,
                "ws": None,
                "updated_at": 0,
                "bootstrapped": False,
                "fetching": False,
                "last_fetch_at": 0,
                "last_crawl_at": 0.0,
                "source": "",
                "warnings": [],
                "diag": {},
                "uids": [],
                "uids_at": 0.0,
                "sync_token": None,
                "deleted_ids": set(),
                "hist_ok": None,
                "hist_fail_at": 0.0,
                "hist_next": None,
                "hist_started": False,
            }
            if st["items"]:
                st["source"] = "official"
            _MOMENTS_CACHE[local_id] = st
        return st


def _binhake_feed_fallback(s: LocketSession, timeout: int) -> List[Dict[str, Any]]:
    raw_items, _ = get_moments_http(s, timeout=min(30, max(12, timeout)))
    out: List[Dict[str, Any]] = []
    for m in raw_items:
        if not isinstance(m, dict):
            continue
        flat = flatten_firestore(m) if "fields" in m else m
        norm = _normalize_moment_official(flat)
        if norm.get("thumbnail_url") or norm.get("video_url"):
            norm["source"] = "binhake"
            out.append(norm)
    out.sort(key=_moment_timestamp, reverse=True)
    return out


def _friend_uids(s: LocketSession, st: Dict[str, Any]) -> List[str]:
    now = time.time()
    with st["lock"]:
        if st["uids"] and now - st["uids_at"] < FEED_UIDS_TTL_SEC:
            return list(st["uids"])
        previous = list(st["uids"])
    try:
        uids, _ = list_friend_uids_firestore(s)
    except Exception as e:
        logger.warning("friend uid list failed: %s", e)
        uids = []
    if uids:
        with st["lock"]:
            st["uids"] = list(uids)
            st["uids_at"] = now
        return list(uids)
    return previous


def _moment_id(m: Dict[str, Any]) -> str:
    return str(m.get("canonical_uid") or m.get("id") or "")


def _fetch_and_store_moments(s: LocketSession, st: Dict[str, Any], timeout: int = 55
                              ) -> List[Dict[str, Any]]:
    with st["lock"]:
        started_here = not st.get("fetching")
        if started_here:
            st["fetching"] = True

    if not started_here:
        deadline = time.time() + 15
        while time.time() < deadline:
            with st["lock"]:
                if not st.get("fetching"):
                    return list(st.get("items") or [])
            time.sleep(0.2)
        with st["lock"]:
            return list(st.get("items") or [])

    now = time.time()
    warnings: List[str] = []
    diag: Dict[str, Any] = {"at": now, "header_profile": _LOCKET_HEADER_PROFILE["name"]}
    crawled: List[Dict[str, Any]] = []
    history_items: List[Dict[str, Any]] = []
    empty_uids: set = set()
    crawl_ok = False
    fallback: List[Dict[str, Any]] = []

    try:
        with st["lock"]:
            last_crawl = st["last_crawl_at"]
            known_ids = {_moment_id(m) for m in st["items"]}
            token = st["sync_token"]
            have_items = bool(st["items"])
        with st["lock"]:
            hist_ok = st["hist_ok"]
            hist_failed_recently = now - st["hist_fail_at"] < FEED_HISTORY_RETRY_SEC
        if FEED_USE_HISTORY and not (hist_ok is False and hist_failed_recently):
            try:
                page, nxt = fetch_history_page(s, None, FEED_HISTORY_PAGE)
                try:
                    with st["lock"]:
                        st["deleted_ids"] |= fetch_deleted_moment_ids(s)
                except Exception as de:
                    diag["deleted_error"] = str(de)[:120]
                with st["lock"]:
                    dropped = st["deleted_ids"]
                page = [m for m in page if _moment_id(m) not in dropped]
                diag["deleted_known"] = len(dropped)
                history_items = page
                with st["lock"]:
                    st["hist_ok"] = True
                    if not st["hist_started"]:
                        st["hist_next"] = nxt
                        st["hist_started"] = True
                diag["history"] = "ok"
                diag["history_page"] = len(page)
                diag["self_in_history"] = any(_moment_author(m) == s.local_id for m in page)
            except Exception as e:
                history_items = []
                with st["lock"]:
                    st["hist_ok"] = False
                    st["hist_fail_at"] = time.time()
                diag["history"] = "failed"
                diag["history_error"] = str(e)[:200]
                warnings.append(f"Firestore history unavailable, using per-friend fallback: {str(e)[:120]}")
        age = now - last_crawl if last_crawl else None
        use_history = bool(history_items) or diag.get("history") == "ok"
        need_crawl = (not use_history) and ((not have_items) or age is None or age > FEED_RECRAWL_SEC)
        if not use_history and not need_crawl and age > FEED_PRECHECK_MIN_SEC:
            try:
                raw, _ = _official_feed_page(s, token, [], quiet=True, timeout=15)
                newer = [e for e in raw if isinstance(e, dict) and _moment_id(e) not in known_ids]
                diag["precheck_new"] = len(newer)
                need_crawl = bool(newer)
            except Exception as e:
                diag["precheck_error"] = str(e)
                need_crawl = True
        diag["crawled"] = need_crawl

        if need_crawl:
            uids = _friend_uids(s, st)
            diag["friends"] = len(uids)
            result = crawl_latest_per_user(s, uids)
            crawled = result["items"]
            diag.update({
                "crawl_targets": result["targets"],
                "crawl_found": len(crawled),
                "crawl_empty": result["empty"],
                "crawl_skipped": result["skipped"],
                "crawl_errors": len(result["errors"]),
                "crawl_ms": int(result["elapsed"] * 1000),
                "self_found": any(_moment_author(m) == s.local_id for m in crawled),
            })
            if result["errors"]:
                warnings.append(
                    f"{len(result['errors'])} of {result['targets']} official lookups failed: {result['errors'][0][:120]}")
            crawl_ok = bool(crawled) or not result["errors"]
            empty_uids = set(result["empty_uids"])
            if not crawled and result["errors"]:
                with st["lock"]:
                    have_official = any(m.get("source") == "official" for m in st["items"])
                if not have_official:
                    fallback = _binhake_feed_fallback(s, timeout)
                    if fallback:
                        warnings.append("Official lookups failed, showing binhake fallback (latest moment per friend)")
    except Exception as e:
        warnings.append(f"Feed refresh failed: {e}")
        logger.error("feed refresh failed: %s", e)

    with st["lock"]:
        before_ids = {_moment_id(m) for m in st["items"]}
        st["fetching"] = False
        st["last_fetch_at"] = time.time()
        st["warnings"] = warnings
        st["diag"] = {**st.get("diag", {}), **diag}
        st["done_uids"] |= empty_uids
        if history_items:
            crawled = history_items
            crawl_ok = True
        if st["deleted_ids"]:
            st["items"] = [m for m in st["items"] if _moment_id(m) not in st["deleted_ids"]]
        if crawled:
            kept = [m for m in st["items"] if m.get("source") != "binhake"]
            st["items"] = _merge_moments(kept, crawled)[:FEED_MAX_ITEMS]
            st["source"] = "official"
            st["sync_token"] = _moment_id(max(st["items"], key=_moment_timestamp))
        elif fallback and not any(m.get("source") == "official" for m in st["items"]):
            st["items"] = fallback
            st["source"] = "binhake"
        if crawl_ok:
            st["last_crawl_at"] = time.time()
        after_ids = {_moment_id(m) for m in st["items"]}
        if after_ids != before_ids:
            st["updated_at"] = time.time()
        st["bootstrapped"] = True
        out = list(st["items"])
        changed = after_ids != before_ids
    if changed:
        _history_save(s.local_id, out, st["done_uids"])
    return out


def _author_stats(items: List[Dict[str, Any]]) -> Dict[str, Tuple[int, float, str]]:
    stats: Dict[str, Tuple[int, float, str]] = {}
    for m in items:
        uid = _moment_author(m)
        if not uid:
            continue
        ts = _moment_timestamp(m)
        count, oldest_ts, oldest_id = stats.get(uid, (0, float("inf"), ""))
        if ts < oldest_ts:
            oldest_ts, oldest_id = ts, _moment_id(m)
        stats[uid] = (count + 1, oldest_ts, oldest_id)
    return stats


def _needy_friends(st: Dict[str, Any]) -> List[Tuple[str, str, float]]:
    items = sorted(st["items"], key=_moment_timestamp, reverse=True)
    window = st["window"]
    cut = _moment_timestamp(items[window - 1]) if len(items) >= window else 0.0
    needy = []
    for uid, (count, oldest_ts, oldest_id) in _author_stats(items).items():
        if uid in st["done_uids"] or count >= FEED_PER_FRIEND or oldest_ts <= cut:
            continue
        needy.append((uid, oldest_id, oldest_ts))
    needy.sort(key=lambda x: x[2], reverse=True)
    return needy


def feed_has_more(st: Dict[str, Any]) -> bool:
    with st["lock"]:
        if st["hist_ok"]:
            return bool(st["hist_next"]) or len(_apply_cap(st["items"])) > st["window"]
        if len(st["items"]) > st["window"]:
            return True
        if _HIST["method"] == "none":
            return False
        stats = _author_stats(st["items"])
        return any(uid not in st["done_uids"] and count < FEED_PER_FRIEND
                   for uid, (count, _, _) in stats.items())


def deepen_feed(s: LocketSession, st: Dict[str, Any], budget: float = FEED_DEEPEN_BUDGET_SEC
                ) -> Dict[str, Any]:
    with st["lock"]:
        use_history = bool(st["hist_ok"])
    if use_history:
        return deepen_history(s, st, budget)
    t0 = time.time()
    rounds = added = 0
    calls = 0
    before_ids: set = set()
    with st["lock"]:
        before_ids = {_moment_id(m) for m in st["items"]}
        targets = list(st["uids"]) + [s.local_id]
    while rounds < FEED_MAX_ROUNDS and time.time() - t0 < budget:
        with st["lock"]:
            needy = _needy_friends(st)
        if not needy:
            break
        method = detect_history_method(s, [(u, i) for u, i, _ in needy], targets)
        if method == "none":
            break
        rounds += 1

        def work(entry: Tuple[str, str, float]):
            uid, oldest_id, _ = entry
            if time.time() - t0 > budget:
                return uid, None
            try:
                if method == "firestore":
                    return uid, fetch_user_history_firestore(s, uid, FEED_PER_FRIEND)
                return uid, fetch_older_via_sync(s, uid, targets, oldest_id)
            except Exception as e:
                logger.debug("deepen %s failed: %s", uid[:8], e)
                return uid, []

        results: List[Tuple[str, Optional[List[Dict[str, Any]]]]] = []
        with ThreadPoolExecutor(max_workers=FEED_CRAWL_WORKERS) as pool:
            results = list(pool.map(work, needy))
        calls += len(needy)
        gained: List[Dict[str, Any]] = []
        with st["lock"]:
            known = {_moment_id(m) for m in st["items"]}
            for uid, got in results:
                if got is None:
                    continue
                fresh = [m for m in got if _moment_id(m) not in known]
                if not fresh or method == "firestore":
                    st["done_uids"].add(uid)
                gained.extend(fresh)
            if gained:
                st["items"] = _merge_moments(st["items"], gained)[:FEED_MAX_ITEMS]
        added += len(gained)
        if not gained and method == "sync":
            continue
    with st["lock"]:
        after_ids = {_moment_id(m) for m in st["items"]}
        changed = after_ids != before_ids
        if changed:
            st["updated_at"] = time.time()
        out = list(st["items"])
        done = set(st["done_uids"])
        st["diag"] = {**st["diag"], "history_method": _HIST["method"], "history_tried": dict(_HIST["tried"]),
                      "deepen_rounds": rounds, "deepen_calls": calls, "deepen_added": added,
                      "deepen_ms": int((time.time() - t0) * 1000), "window": st["window"],
                      "items_total": len(st["items"])}
    if changed:
        _history_save(s.local_id, out, done)
    return {"rounds": rounds, "added": added, "calls": calls}


def _apply_cap(items: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    ordered = sorted(items, key=_moment_timestamp, reverse=True)
    if FEED_PER_FRIEND <= 0:
        return ordered
    seen: Dict[str, int] = {}
    out: List[Dict[str, Any]] = []
    for m in ordered:
        uid = _moment_author(m)
        seen[uid] = seen.get(uid, 0) + 1
        if seen[uid] <= FEED_PER_FRIEND:
            out.append(m)
    return out


def moments_window(st: Dict[str, Any], items: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    return _apply_cap(items)[:st["window"]]


def deepen_history(s: LocketSession, st: Dict[str, Any], budget: float) -> Dict[str, Any]:
    t0 = time.time()
    rounds = added = 0
    error: Optional[str] = None
    while rounds < FEED_MAX_ROUNDS and time.time() - t0 < budget:
        with st["lock"]:
            token = st["hist_next"]
            enough = len(_apply_cap(st["items"])) >= st["window"]
        if enough or not token:
            break
        try:
            page, nxt = fetch_history_page(s, token, FEED_HISTORY_PAGE_MORE)
        except Exception as e:
            error = str(e)[:200]
            break
        rounds += 1
        with st["lock"]:
            st["hist_next"] = nxt
            before = len(st["items"])
            page = [m for m in page if _moment_id(m) not in st["deleted_ids"]]
            st["items"] = _merge_moments(st["items"], page)[:FEED_MAX_ITEMS]
            added += len(st["items"]) - before
    with st["lock"]:
        if added:
            st["updated_at"] = time.time()
        out = list(st["items"])
        done = set(st["done_uids"])
        st["diag"] = {**st["diag"], "history_rounds": rounds, "history_added": added,
                      "history_more_error": error, "history_has_next": bool(st["hist_next"]),
                      "deepen_ms": int((time.time() - t0) * 1000), "window": st["window"],
                      "items_total": len(st["items"])}
    if added:
        _history_save(s.local_id, out, done)
    return {"rounds": rounds, "added": added, "calls": rounds}


def get_moments_cached(s: LocketSession, force: bool = False) -> List[Dict[str, Any]]:
    st = _ensure_moments_state(s.local_id)
    with st["lock"]:
        has_items = bool(st.get("items"))
        last = st.get("last_fetch_at") or 0
        if st.get("bootstrapped") and not force and has_items and (time.time() - last) < 25:
            return list(st["items"])
    return _fetch_and_store_moments(s, st, timeout=55)


def poll_new_moments(s: LocketSession, since: float = 0) -> Tuple[List[Dict[str, Any]], float]:
    st = _ensure_moments_state(s.local_id)
    now = time.time()
    with st["lock"]:
        last = st.get("last_fetch_at") or 0
        has_data = bool(st.get("items"))
        fetching = bool(st.get("fetching"))
    if not fetching and (not has_data or now - last > FEED_PRECHECK_MIN_SEC + 25):
        try:
            get_moments_cached(s, force=True)
        except Exception as e:
            logger.warning("poll refresh failed: %s", e)
    with st["lock"]:
        updated = st.get("updated_at") or 0
        items = list(st.get("items") or [])
        if updated <= since:
            return [], updated
        return items, updated


def stop_moments_live(local_id: str):
    with _MOMENTS_LOCK:
        st = _MOMENTS_CACHE.pop(local_id, None)
    if not st:
        return
    st["stop"].set()
    ws = st.get("ws")
    if ws:
        try:
            ws.close()
        except Exception:
            pass


def _random_storage_name(ext: str = "webp") -> str:
    # Official client uses 20-char alphanumeric ids (e.g. f1q6Vca6JuumOlGtunpQ.webp)
    alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    return "".join(alphabet[b % len(alphabet)] for b in os.urandom(20)) + f".{ext}"


def _locket_api_headers(s: LocketSession) -> Dict[str, str]:
    # Shape matches Android 1.237.0 HAR (okhttp). Firebase-Instance-ID-Token is
    # present on every real client call; a stable placeholder is enough for
    # postMomentV2 (auth is the Bearer idToken).
    return {
        "Authorization": f"Bearer {s.id_token}",
        "Content-Type": "application/json; charset=utf-8",
        "Accept-Encoding": "gzip",
        "User-Agent": "okhttp/4.12.0",
        "Connection": "Keep-Alive",
        "Firebase-Instance-ID-Token": f"web_{s.local_id[:16]}:locket-mini",
    }


def _firebase_storage_headers(s: LocketSession, content_type: str) -> Dict[str, str]:
    # App Check failed on the captured emulator but uploads still succeeded with
    # this placeholder token — include it so the request shape matches production.
    return {
        "Authorization": f"Firebase {s.id_token}",
        "Content-Type": "application/json",
        "Accept-Encoding": "gzip",
        "User-Agent": IOS_UA,
        "X-Firebase-Storage-Version": "Android/21.0.1",
        "X-Goog-Upload-Command": "start",
        "X-Goog-Upload-Header-Content-Type": content_type,
        "X-Goog-Upload-Protocol": "resumable",
        "x-firebase-gmpid": FIREBASE_GMPID,
        "x-firebase-appcheck": "eyJlcnJvciI6IlVOS05PV05fRVJST1IifQ==",
    }


def _to_webp_or_jpeg(data: bytes, content_type: str) -> Tuple[bytes, str, str]:
    """Prefer webp (matches official Android client). Fall back to JPEG."""
    ct = (content_type or "").lower()
    if "webp" in ct and data[:4] == b"RIFF":
        return data, "image/webp", "webp"
    try:
        img = Image.open(io.BytesIO(data))
        if img.mode not in ("RGB", "RGBA"):
            img = img.convert("RGB")
        # Official moments are square thumbs ~1080; keep our compress size.
        w, h = img.size
        if w != h:
            side = min(w, h)
            left, top = (w - side) // 2, (h - side) // 2
            img = img.crop((left, top, left + side, top + side))
        max_side = globals().get('_LOCKET_MAX_SIDE', 1080)
        if img.size[0] > max_side:
            img = img.resize((max_side, max_side), Image.LANCZOS)
        buf = io.BytesIO()
        img.save(buf, format="WEBP", quality=95, method=5)
        out = buf.getvalue()
        if out:
            return out, "image/webp", "webp"
    except Exception as e:
        logger.debug("webp convert skipped: %s", e)
    # JPEG path
    if data[:3] == b"\xff\xd8\xff":
        return data, "image/jpeg", "jpg"
    try:
        img = Image.open(io.BytesIO(data)).convert("RGB")
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=88, optimize=True)
        return buf.getvalue(), "image/jpeg", "jpg"
    except Exception:
        return data, content_type or "application/octet-stream", "bin"


def upload_to_firebase_storage(s: LocketSession, data: bytes, content_type: str,
                                object_name: str, timeout: int = 60
                                ) -> Tuple[str, str, List[Dict[str, Any]]]:
    """Resumable upload to locket-img. Returns (download_url, md5_hex, debug).

    Flow from Android HAR:
      POST .../o?name=...&uploadType=resumable  (X-Goog-Upload-Command: start)
      POST same URL with upload_id             (upload, finalize) + binary body
      Response carries downloadTokens → public URL with ?alt=media&token=...
    """
    debug: List[Dict[str, Any]] = []
    from urllib.parse import quote
    name_q = quote(object_name, safe="")
    start_url = f"{FIREBASE_STORAGE_BASE}?name={name_q}&uploadType=resumable"
    headers = _firebase_storage_headers(s, content_type)
    meta = {"contentType": content_type, "cacheControl": "public, max-age=604800"}

    debug.append(make_debug("send", "storage:start", "POST", start_url,
                             {"name": object_name, "contentType": content_type}))
    t0 = time.time()
    r = requests.post(start_url, headers=headers, json=meta, timeout=timeout)
    dt = time.time() - t0
    console_log("STORAGE START", "POST", start_url, meta, r.status_code, r.text, dt)
    debug.append(make_debug("recv" if r.ok else "error", "storage:start", "POST", start_url,
                             None, r.status_code, r.text, dt))
    r.raise_for_status()
    upload_url = r.headers.get("X-Goog-Upload-URL") or r.headers.get("x-goog-upload-url")
    if not upload_url:
        raise LocketError("Firebase Storage did not return X-Goog-Upload-URL")

    put_headers = {
        "Authorization": f"Firebase {s.id_token}",
        "Content-Type": content_type,
        "Content-Length": str(len(data)),
        "X-Goog-Upload-Command": "upload, finalize",
        "X-Goog-Upload-Offset": "0",
        "X-Goog-Upload-Protocol": "resumable",
        "User-Agent": IOS_UA,
    }
    debug.append(make_debug("send", "storage:upload", "POST", upload_url,
                             {"bytes": len(data), "contentType": content_type}))
    t1 = time.time()
    r2 = requests.post(upload_url, headers=put_headers, data=data, timeout=timeout)
    dt2 = time.time() - t1
    console_log("STORAGE UPLOAD", "POST", upload_url[:120],
                {"bytes": len(data)}, r2.status_code, r2.text[:400], dt2)
    debug.append(make_debug("recv" if r2.ok else "error", "storage:upload", "POST", upload_url,
                             None, r2.status_code, r2.text, dt2))
    r2.raise_for_status()
    info = r2.json() if r2.text else {}
    token = info.get("downloadTokens") or ""
    if not token:
        raise LocketError("Storage upload missing downloadTokens")
    # Public media URL (same shape official postMomentV2 expects)
    media_url = (
        f"https://firebasestorage.googleapis.com/v0/b/{STORAGE_BUCKET}/o/"
        f"{name_q}?alt=media&token={token}"
    )
    md5_hex = hashlib.md5(data).hexdigest()
    return media_url, md5_hex, debug


def _locket_analytics() -> Dict[str, Any]:
    """Minimal analytics block matching Android 1.237.0 postMomentV2 HAR.
    Server ignores most fields; omitting the whole object caused intermittent 4xx
    on some builds, so we always send a stable shape."""
    return {
        "google_analytics": {"app_instance_id": "locket-mini-web"},
        "amplitude": {
            "device_id": "locket-mini-web",
            "session_id": int(time.time() * 1000),
        },
        "android_version": "1.237.0",
        "android_build": "584",
        "platform": "android",
        "experiments": {
            "android_flag_2": 800,
            "android_flag_1": 0,
            "android_flag_9": 0,
            "android_flag_8": 807,
            "android_flag_7": 200,
            "android_flag_6": 200,
            "android_flag_5": 403,
            "android_flag_4": 100,
            "android_flag_10": 0,
            "android_flag_3": 0,
        },
    }


# ---- Caption presets (official Locket badge styles: gradient + emoji) -----------------
_CAPTION_PRESETS_JSON = r'''{"standard":{"overlay_id":"caption:standard","type":"standard","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"halloween_2026":{"overlay_id":"caption:halloween_2026","type":"static_content","text":"Halloween","icon":"🎃","colors":["#150804","#C8540D"],"text_color":"#FFB182","section":"🎨 Holiday Caption"},"christmas_eve_2026":{"overlay_id":"caption:christmas_eve_2026","type":"static_content","text":"Giáng sinh an lành","icon":"🕯","colors":["#2FA85F","#176B3A"],"text_color":"#FFFFFF","section":"🎨 Holiday Caption"},"christmas_day_2026":{"overlay_id":"caption:christmas_day_2026","type":"static_content","text":"Giáng sinh an lành","icon":"🎄","colors":["#E53935","#A81818"],"text_color":"#FFFFFF","section":"🎨 Holiday Caption"},"new_years_eve_2026":{"overlay_id":"caption:new_years_eve_2026","type":"static_content","text":"Xin chào 2027!","icon":"🥂","colors":["#FFC64B","#FFEDBF"],"text_color":"#643F00","section":"🎨 Holiday Caption"},"new_years_day_2027":{"overlay_id":"caption:new_years_day_2027","type":"static_content","text":"Xin chào 2027!","icon":"💫","colors":["#3B00EC","#823FFF"],"text_color":"#FFFFFF","section":"🎨 Holiday Caption"},"new_years_day_2027_alternate":{"overlay_id":"caption:new_years_day_2027_alternate","type":"static_content","text":"2027","icon":null,"colors":["#FF0062","#FF783F"],"text_color":"#FFFFFF","section":"🎨 Holiday Caption"},"review":{"overlay_id":"caption:review","type":"review","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"music":{"overlay_id":"caption:music","type":"music","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"location":{"overlay_id":"caption:location","type":"location","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"weather":{"overlay_id":"caption:weather","type":"weather","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"time":{"overlay_id":"caption:time","type":"time","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"streak":{"overlay_id":"caption:streak","type":"streak","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"star_sign":{"overlay_id":"caption:star_sign","type":"star_sign","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"poll":{"overlay_id":"caption:poll","type":"poll","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"color_palette":{"overlay_id":"caption:color_palette","type":"color_palette","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"General"},"party_time":{"overlay_id":"caption:party_time","type":"static_content","text":"Party Time!","icon":"🪩","colors":["#5EFFF5","#FCFF57"],"text_color":"#000000E6","section":"🎨 Decorative by Locket"},"locket_count":{"overlay_id":"caption:locket_count","type":"locket_count","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"good_morning":{"overlay_id":"caption:good_morning","type":"static_content","text":"Good morning","icon":"☀","colors":["#EF7402","#EABF0F"],"text_color":"#FFFFFFE5","section":"🎨 Decorative by Locket"},"goodnight":{"overlay_id":"caption:goodnight","type":"static_content","text":"Goodnight","icon":"🌙","colors":["#370C6F","#575CD4"],"text_color":"#FFFFFFE6","section":"🎨 Decorative by Locket"},"ootd":{"overlay_id":"caption:ootd","type":"static_content","text":"OOTD","icon":"🕶","colors":["#FFFFFF","#DBDBDB"],"text_color":"#101010E6","section":"🎨 Decorative by Locket"},"miss_you":{"overlay_id":"caption:miss_you","type":"static_content","text":"Miss you","icon":"🥰","colors":["#EC0C00","#FF493F"],"text_color":"#FFFFFFDB","section":"🎨 Decorative by Locket"},"custom_4281443912454362723":{"overlay_id":"caption:custom_4281443912454362723","type":"static_content","text":"Dỗi rồi","icon":"😤","colors":["#FF5F6D","#FFC371"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_4278420056830692855":{"overlay_id":"caption:custom_4278420056830692855","type":"static_content","text":"Đang bận tương tư","icon":"💭","colors":["#1A2980","#26D0CE"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_-5230082930652109611":{"overlay_id":"caption:custom_-5230082930652109611","type":"static_content","text":"Rep tin nhắn đi","icon":"📩","colors":["#F00000","#DC281E"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_-3194172128167113174":{"overlay_id":"caption:custom_-3194172128167113174","type":"static_content","text":"Mỏ hỗn nhưng tâm hiền","icon":"🐤","colors":["#FFB75E","#ED8F03"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_951140262642706115":{"overlay_id":"caption:custom_951140262642706115","type":"static_content","text":"Muốn được ôm","icon":"🫂","colors":["#FF9A9E","#FECFEF"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_-2517074947356721928":{"overlay_id":"caption:custom_-2517074947356721928","type":"static_content","text":"Hơi bị nhớ","icon":"🤏","colors":["#A18CD1","#FBC2EB"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_8704346769822013791":{"overlay_id":"caption:custom_8704346769822013791","type":"static_content","text":"Đang ghen","icon":"🔥","colors":["#F00000","#DC281E"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_-6322769402934766020":{"overlay_id":"caption:custom_-6322769402934766020","type":"static_content","text":"Ngủ ngon giấc mơ có em","icon":"🌌","colors":["#30CFD0","#330867"],"text_color":"#FFFFFF","section":"In Love 💘"},"custom_-7748601173102319221":{"overlay_id":"caption:custom_-7748601173102319221","type":"static_content","text":"Hảo hán","icon":"🗡","colors":["#114357","#F29492"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_5086729225261087312":{"overlay_id":"caption:custom_5086729225261087312","type":"static_content","text":"Cảm lạnh","icon":"🤧","colors":["#2193B0","#6DD5ED"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_-8827799067762644667":{"overlay_id":"caption:custom_-8827799067762644667","type":"static_content","text":"Bất lực","icon":"🏳","colors":["#2C3E50","#3498DB"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_1207712346050008572":{"overlay_id":"caption:custom_1207712346050008572","type":"static_content","text":"Xin lũi được chưa","icon":"🥺","colors":["#F6D365","#FDA085"],"text_color":"#000000","section":"Gen Z Life 🩻"},"custom_7843091339669964287":{"overlay_id":"caption:custom_7843091339669964287","type":"static_content","text":"Rớt nước mắt","icon":"😭","colors":["#1CB5E0","#000046"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_-6209580156274658388":{"overlay_id":"caption:custom_-6209580156274658388","type":"static_content","text":"Gục ngã","icon":"📉","colors":["#3A1C71","#D76D77"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_2624241615109400076":{"overlay_id":"caption:custom_2624241615109400076","type":"static_content","text":"Tiền đình","icon":"🌪","colors":["#C33764","#1D2671"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_6333530155972530884":{"overlay_id":"caption:custom_6333530155972530884","type":"static_content","text":"Chê mạnh","icon":"👎","colors":["#FF4E50","#F9D423"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_5236262895016786086":{"overlay_id":"caption:custom_5236262895016786086","type":"static_content","text":"Xinh gái ấn phím 1","icon":"💅","colors":["#F77062","#FE5196"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_4629360466318251663":{"overlay_id":"caption:custom_4629360466318251663","type":"static_content","text":"Đi làm vì đam mê","icon":"🤡","colors":["#FDC830","#F37335"],"text_color":"#FFFFFF","section":"Gen Z Life 🩻"},"custom_2356683405459396780":{"overlay_id":"caption:custom_2356683405459396780","type":"static_content","text":"Yeuu Emm","icon":"💖","colors":["#FF0844","#FFB199"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-156517413958162274":{"overlay_id":"caption:custom_-156517413958162274","type":"static_content","text":"Yeuu Anhh","icon":"💙","colors":["#00C6FF","#0072FF"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-1002616293585878253":{"overlay_id":"caption:custom_-1002616293585878253","type":"static_content","text":"Hồi chiều trời mưa","icon":"🌧","colors":["#5C258D","#4389A2"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_2988924028358029735":{"overlay_id":"caption:custom_2988924028358029735","type":"static_content","text":"côn viên lá làn","icon":"🍂","colors":["#12C2E9","#F64F59"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-776650182805465343":{"overlay_id":"caption:custom_-776650182805465343","type":"static_content","text":"aiiii hoiiii ?","icon":"🐽","colors":["#FA709A","#FEE140"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_8807240841082552583":{"overlay_id":"caption:custom_8807240841082552583","type":"static_content","text":"Tai ông để ngoài đầu à","icon":"👂","colors":["#F953C6","#B91D73"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_9142722434980417998":{"overlay_id":"caption:custom_9142722434980417998","type":"static_content","text":"Chan bố mày đi","icon":"🙄","colors":["#870000","#190A05"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-2275483743616875628":{"overlay_id":"caption:custom_-2275483743616875628","type":"static_content","text":"oách xà lách","icon":"🥬","colors":["#11998E","#38EF7D"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-1964354746873974650":{"overlay_id":"caption:custom_-1964354746873974650","type":"static_content","text":"è hé","icon":"🤭","colors":["#FFE000","#799F0C"],"text_color":"#000000","section":"Wordsmith 📖"},"custom_-8051687911840908357":{"overlay_id":"caption:custom_-8051687911840908357","type":"static_content","text":"Ủa alo","icon":"📞","colors":["#8E2DE2","#4A00E0"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_5306143805773536410":{"overlay_id":"caption:custom_5306143805773536410","type":"static_content","text":"Máy chủ lá đu đủ","icon":"🍃","colors":["#0BA360","#3CBA92"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_8500361098265117961":{"overlay_id":"caption:custom_8500361098265117961","type":"static_content","text":"lạnh thấy mẹ","icon":"🥶","colors":["#E0EAFC","#CFDEF3"],"text_color":"#000000","section":"Wordsmith 📖"},"custom_9196689374819632769":{"overlay_id":"caption:custom_9196689374819632769","type":"static_content","text":"Đấy Là Cái Việc","icon":"🤷♂","colors":["#FF512F","#F09819"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-1593423561129370554":{"overlay_id":"caption:custom_-1593423561129370554","type":"static_content","text":"Đẹp trai ấn phím 2","icon":"📱","colors":["#F7B733","#FC4A1A"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_1826983258186006295":{"overlay_id":"caption:custom_1826983258186006295","type":"static_content","text":"Nho anh ch?","icon":"🥺","colors":["#FF758C","#FF7EB3"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-7090905829866915796":{"overlay_id":"caption:custom_-7090905829866915796","type":"static_content","text":"Biển ơi húuuuuuu","icon":"🌊","colors":["#0052D4","#6FB1FC"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_5774090202020534389":{"overlay_id":"caption:custom_5774090202020534389","type":"static_content","text":"Yêu Mẹ","icon":"❤","colors":["#D31027","#EA384D"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_158060084751342837":{"overlay_id":"caption:custom_158060084751342837","type":"static_content","text":"nhớ ngy","icon":"💔","colors":["#FF007F","#FF5E62"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-8740976725662466401":{"overlay_id":"caption:custom_-8740976725662466401","type":"static_content","text":"Oằn tà là vằn","icon":"🌀","colors":["#FF00CC","#333399"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_2881592073605293252":{"overlay_id":"caption:custom_2881592073605293252","type":"static_content","text":"Khả Năng Cao","icon":"🤔","colors":["#757F9A","#D7DDE8"],"text_color":"#000000","section":"Wordsmith 📖"},"custom_530435604131815207":{"overlay_id":"caption:custom_530435604131815207","type":"static_content","text":"ơ quá kiêu","icon":"💅","colors":["#FF9966","#FF5E62"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_3095077949020722512":{"overlay_id":"caption:custom_3095077949020722512","type":"static_content","text":"lạnh nhớ ai","icon":"❄","colors":["#89F7FE","#66A6FF"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-1835481008846003750":{"overlay_id":"caption:custom_-1835481008846003750","type":"static_content","text":"Đừng nhăng nhít","icon":"🙅♂","colors":["#CB2D3E","#EF473A"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_2800157096924376465":{"overlay_id":"caption:custom_2800157096924376465","type":"static_content","text":"hôm nay tôi buồn","icon":"🥀","colors":["#141E30","#243B55"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-1606761404320333220":{"overlay_id":"caption:custom_-1606761404320333220","type":"static_content","text":"gặp nhau cái nhỉ","icon":"🍻","colors":["#F09819","#EDDE5D"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-985711000650511532":{"overlay_id":"caption:custom_-985711000650511532","type":"static_content","text":"ank iu eim","icon":"🥰","colors":["#F53844","#42378F"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_8417033934333284867":{"overlay_id":"caption:custom_8417033934333284867","type":"static_content","text":"Mong tôn hoa sen thấy cảnh này","icon":"🪷","colors":["#FDB99B","#CF8BF3"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-8088027983880581018":{"overlay_id":"caption:custom_-8088027983880581018","type":"static_content","text":"đấm nhau không","icon":"🥊","colors":["#FF416C","#FF4B2B"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_2329667605952175965":{"overlay_id":"caption:custom_2329667605952175965","type":"static_content","text":"siêu cấp bá khí","icon":"🐉","colors":["#F857A6","#FF5858"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-3231089972810420922":{"overlay_id":"caption:custom_-3231089972810420922","type":"static_content","text":"dự án ma","icon":"👻","colors":["#0F2027","#203A43"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_5553591653597204903":{"overlay_id":"caption:custom_5553591653597204903","type":"static_content","text":"đọc số tài khoản","icon":"💳","colors":["#00B4DB","#0083B0"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-666096677004943582":{"overlay_id":"caption:custom_-666096677004943582","type":"static_content","text":"ai sợ thì đi về","icon":"🚶♂","colors":["#000000","#E52D27"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-3548848387881782452":{"overlay_id":"caption:custom_-3548848387881782452","type":"static_content","text":"còn cái nịt","icon":"🧶","colors":["#3E5151","#DECBA4"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_1285814533953315227":{"overlay_id":"caption:custom_1285814533953315227","type":"static_content","text":"cảnh báo có hát","icon":"🎤","colors":["#DA22FF","#9733EE"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-7627856025199367222":{"overlay_id":"caption:custom_-7627856025199367222","type":"static_content","text":"Thân chưa mà dỡn","icon":"😒","colors":["#16222A","#3A6073"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_1443622437168042269":{"overlay_id":"caption:custom_1443622437168042269","type":"static_content","text":"Ai mượn?","icon":"🤨","colors":["#FF512F","#DD2476"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_2923223443268332123":{"overlay_id":"caption:custom_2923223443268332123","type":"static_content","text":"Hay ra dẻ quá à!","icon":"🙄","colors":["#4CA1AF","#C4E0E5"],"text_color":"#000000","section":"Wordsmith 📖"},"custom_5807806141447560156":{"overlay_id":"caption:custom_5807806141447560156","type":"static_content","text":"Giảm sức mạnh con tướng này","icon":"🎮","colors":["#00C9FF","#92FE9D"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_7816289860114210553":{"overlay_id":"caption:custom_7816289860114210553","type":"static_content","text":"Mắc cỡ quá hai ơi","icon":"🫣","colors":["#ED4264","#FFEDBC"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-5360614187519837840":{"overlay_id":"caption:custom_-5360614187519837840","type":"static_content","text":"Mình là lốp","icon":"🛞","colors":["#4B79A1","#283E51"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"custom_-6998405490882227027":{"overlay_id":"caption:custom_-6998405490882227027","type":"static_content","text":"Đẹp trai có gì sai","icon":"😎","colors":["#F12711","#F5AF19"],"text_color":"#FFFFFF","section":"Wordsmith 📖"},"colors":{"overlay_id":"caption:colors","type":"colors","text":"","icon":null,"colors":[],"text_color":"#FFFFFF","section":"🎨 General"},"autumn_2026":{"overlay_id":"caption:autumn_2026","type":"static_content","text":"Xin chào Mùa Thu","icon":"🍂","colors":["#FFE0A0","#F6A53A"],"text_color":"#FFFFFF","section":"🎨 Holiday Caption"},"toi_nho_em":{"overlay_id":"caption:toi_nho_em","type":"static_content","text":"보고 싶어 🥺","icon":null,"colors":["#FFFFFF","#6D9EEB"],"text_color":"#000000E6","section":"🎨 Decorative by Locket"},"feeling_cute":{"overlay_id":"caption:feeling_cute","type":"static_content","text":"Feeling Cute","icon":"🌷","colors":["#F8BBD0","#E91E63"],"text_color":"#FFFFFFE5","section":"🎨 Decorative Presets"},"cu":{"overlay_id":"caption:cu","type":"static_content","text":"Cu 🐎","icon":null,"colors":["#FFD6A5","#FFF1A8","#FFC4D6"],"text_color":"#633B24","section":"🎨 Decorative Presets"},"wedding_time":{"overlay_id":"caption:wedding_time","type":"static_content","text":"Wedding Time!","icon":"💍","colors":["#FFE4E1","#E73C7E"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"cam_thay_hanh_phuc":{"overlay_id":"caption:cam_thay_hanh_phuc","type":"static_content","text":"Cảm thấy hạnh phúc","icon":"🇻🇳","colors":["#EC407A","#F8BBD0"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"coffee_time":{"overlay_id":"caption:coffee_time","type":"static_content","text":"Coffee Time!","icon":"☕","colors":["#4E342E","#8D6E63"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"snake_vibes":{"overlay_id":"caption:snake_vibes","type":"static_content","text":"Snake Vibes","icon":"🐍","colors":["#2E7D32","#66BB6A"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"mixue_time":{"overlay_id":"caption:mixue_time","type":"static_content","text":"Mixue Time!","icon":"🍦","colors":["#FFF9C4","#F8BBD0"],"text_color":"#000000E6","section":"🎨 Decorative Presets"},"locket_time":{"overlay_id":"caption:locket_time","type":"static_content","text":"Locket Time!","icon":"📷","colors":["#ECEFF1","#B3E5FC"],"text_color":"#000000E6","section":"🎨 Decorative Presets"},"cinema_time":{"overlay_id":"caption:cinema_time","type":"static_content","text":"Cinema Time!","icon":"🎬","colors":["#1A237E","#455A64"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"dating_time":{"overlay_id":"caption:dating_time","type":"static_content","text":"Dating Time!","icon":"💕","colors":["#E91E63","#F44336"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"graduation_day":{"overlay_id":"caption:graduation_day","type":"static_content","text":"Happy Graduation Day!","icon":"🎓","colors":["#1A237E","#283593"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"shopping_time":{"overlay_id":"caption:shopping_time","type":"static_content","text":"Shopping Time!","icon":"🛍","colors":["#B3E5FC","#FFFFFF"],"text_color":"#000000E6","section":"🎨 Decorative Presets"},"dinner_time":{"overlay_id":"caption:dinner_time","type":"static_content","text":"Dinner Time!","icon":"🍽","colors":["#FFCCBC","#FF8A80"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"chilling_time":{"overlay_id":"caption:chilling_time","type":"static_content","text":"Chilling Time!","icon":"🌴","colors":["#E1BEE7","#F8BBD0"],"text_color":"#FFFFFFE6","section":"🎨 Decorative Presets"},"xin_vinh_biet_cu":{"overlay_id":"caption:xin_vinh_biet_cu","type":"static_content","text":"Xin vĩnh biệt cụ","icon":"🕯","colors":["#232526","#414345"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"chay_ngay_di":{"overlay_id":"caption:chay_ngay_di","type":"static_content","text":"Chạy ngay đi","icon":"🏃💨","colors":["#D31027","#EA384D"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"cu_tu_tu_khoai_se_nhu":{"overlay_id":"caption:cu_tu_tu_khoai_se_nhu","type":"static_content","text":"Cứ từ từ khoai sẽ nhừ","icon":"🥔","colors":["#56AB2F","#A8E063"],"text_color":"#000000E6","section":"🌸 Độc lạ"},"kiem_tra_nhan_pham":{"overlay_id":"caption:kiem_tra_nhan_pham","type":"static_content","text":"Kiểm tra nhân phẩm","icon":"🎲","colors":["#654EA3","#EAAFC8"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"doc_so_tai_khoan":{"overlay_id":"caption:doc_so_tai_khoan","type":"static_content","text":"đọc số tài khoản","icon":"💳","colors":["#1E90FF","#00D4FF"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"ai_so_thi_di_ve":{"overlay_id":"caption:ai_so_thi_di_ve","type":"static_content","text":"ai sợ thì đi về","icon":"🏃","colors":["#B71C1C","#FF5722"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"con_cai_nit":{"overlay_id":"caption:con_cai_nit","type":"static_content","text":"còn cái nịt","icon":"🧶","colors":["#D7CCC8","#8D6E63"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"canh_bao_co_hat":{"overlay_id":"caption:canh_bao_co_hat","type":"static_content","text":"cảnh báo có hát","icon":"🎤","colors":["#9C27B0","#E91E63"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"than_chua_ma_don":{"overlay_id":"caption:than_chua_ma_don","type":"static_content","text":"Thân chưa mà dỡn","icon":"😔","colors":["#607D8B","#37474F"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"ai_muon":{"overlay_id":"caption:ai_muon","type":"static_content","text":"Ai mượn?","icon":"🤔","colors":["#E91E63","#F44336"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"hay_ra_de_qua_a":{"overlay_id":"caption:hay_ra_de_qua_a","type":"static_content","text":"Hay ra dẻ quá à!","icon":"🥺","colors":["#FFF59D","#80DEEA"],"text_color":"#000000E6","section":"🌸 Độc lạ"},"giam_suc_manh_con_tuong":{"overlay_id":"caption:giam_suc_manh_con_tuong","type":"static_content","text":"Giảm sức mạnh con tướng","icon":"🎮","colors":["#4CAF50","#00BCD4"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"mac_co_qua_hai_oi":{"overlay_id":"caption:mac_co_qua_hai_oi","type":"static_content","text":"Mắc cỡ quá hai ơi","icon":"😭","colors":["#FFB74D","#F8BBD0"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"minh_la_lop":{"overlay_id":"caption:minh_la_lop","type":"static_content","text":"Mình là lốp","icon":"🛞","colors":["#263238","#455A64"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"dep_trai_co_gi_sai":{"overlay_id":"caption:dep_trai_co_gi_sai","type":"static_content","text":"Đẹp trai có gì sai","icon":"😎","colors":["#FF5722","#FFC107"],"text_color":"#000000E6","section":"🌸 Độc lạ"},"mong_ton_hoa_sen":{"overlay_id":"caption:mong_ton_hoa_sen","type":"static_content","text":"Mong tôn hoa sen thấy cảnh này","icon":"🪷","colors":["#D8B4E2","#F8BBD0"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"dam_nhau_khong":{"overlay_id":"caption:dam_nhau_khong","type":"static_content","text":"đấm nhau không","icon":"🥊","colors":["#E53935","#FF7043"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"sieu_cap_ba_khi":{"overlay_id":"caption:sieu_cap_ba_khi","type":"static_content","text":"siêu cấp bá khí","icon":"🐉","colors":["#EC407A","#F44336"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"du_an_ma":{"overlay_id":"caption:du_an_ma","type":"static_content","text":"dự án ma","icon":"👻","colors":["#263238","#455A64"],"text_color":"#FFFFFFE6","section":"🌸 Độc lạ"},"hoi_chieu_troi_mua":{"overlay_id":"caption:hoi_chieu_troi_mua","type":"static_content","text":"Hồi chiều trời mưa...","icon":"🌧","colors":["#546E7A","#263238"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"tuyet_doi_khong_nghe":{"overlay_id":"caption:tuyet_doi_khong_nghe","type":"static_content","text":"Tuyệt đối không nghe","icon":"🙉","colors":["#FF416C","#FF4B2B"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"flex_den_hoi_tho_cuoi":{"overlay_id":"caption:flex_den_hoi_tho_cuoi","type":"static_content","text":"Flex đến hơi thở cuối","icon":"💎","colors":["#F7971E","#FFD200"],"text_color":"#000000E6","section":"🌸 Trend TikTok"},"overthinking_vai_chuong":{"overlay_id":"caption:overthinking_vai_chuong","type":"static_content","text":"Overthinking vai chưởng","icon":"🤯","colors":["#2C3E50","#4CA1AF"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"ke_chuyen_nghe_choi":{"overlay_id":"caption:ke_chuyen_nghe_choi","type":"static_content","text":"Kể chuyện nghe chơi","icon":"🍿","colors":["#8A2387","#E94057"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"xinh_dep_tuyet_voi":{"overlay_id":"caption:xinh_dep_tuyet_voi","type":"static_content","text":"Xinh đẹp tuyệt vời","icon":"💅","colors":["#FC5C7D","#6A82FB"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"tram_cam_nhe":{"overlay_id":"caption:tram_cam_nhe","type":"static_content","text":"Trầm cảm nhẹ","icon":"🫠","colors":["#1F1C2C","#928DAB"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"chua_du_wow":{"overlay_id":"caption:chua_du_wow","type":"static_content","text":"Chưa đủ wow","icon":"⭐","colors":["#FF5349","#EB0C00"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"boc_trung_sit_rit":{"overlay_id":"caption:boc_trung_sit_rit","type":"static_content","text":"Bóc trúng sít rịt","icon":"🎁","colors":["#9C27B0","#7B1FA2"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"hen_lam_moi_xui_duoc_vay_a":{"overlay_id":"caption:hen_lam_moi_xui_duoc_vay_a","type":"static_content","text":"Hèn lắm mới xui được vậy á","icon":"😅","colors":["#00BCD4","#0097A7"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"ra_duong_ne_moi_anh":{"overlay_id":"caption:ra_duong_ne_moi_anh","type":"static_content","text":"Ra đường nể mỗi anh","icon":"👤","colors":["#2196F3","#1976D2"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"cung_cung_di":{"overlay_id":"caption:cung_cung_di","type":"static_content","text":"Cũng cứng đi","icon":"🚀","colors":["#FFC107","#FFA000"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"tuyet_doi_dien_anh":{"overlay_id":"caption:tuyet_doi_dien_anh","type":"static_content","text":"Tuyệt đối điện ảnh","icon":"📷","colors":["#455A64","#263238"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"du_ba_khi_chua":{"overlay_id":"caption:du_ba_khi_chua","type":"static_content","text":"Đủ bá khí chưa","icon":"⚡","colors":["#FF5722","#E64A19"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"ua_alo":{"overlay_id":"caption:ua_alo","type":"static_content","text":"Ủa alo?","icon":"❓","colors":["#9C27B0","#7B1FA2"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"cai_gi_vay_troi":{"overlay_id":"caption:cai_gi_vay_troi","type":"static_content","text":"Cái gì vậy trời","icon":"❗","colors":["#F44336","#D32F2F"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"nay_la_het_cuu":{"overlay_id":"caption:nay_la_het_cuu","type":"static_content","text":"Này là hết cứu","icon":"❌","colors":["#607D8B","#455A64"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"qua_la_dien_anh":{"overlay_id":"caption:qua_la_dien_anh","type":"static_content","text":"Quá là điện ảnh","icon":"📷","colors":["#26A69A","#00897B"],"text_color":"#FFFFFFE6","section":"🌸 Trend TikTok"},"cuoi_xiu":{"overlay_id":"caption:cuoi_xiu","type":"static_content","text":"Cười xỉu","icon":"😎","colors":["#FFEB3B","#FF9800"],"text_color":"#000000E6","section":"🌸 Meme vui nhộn"},"toang_that_roi":{"overlay_id":"caption:toang_that_roi","type":"static_content","text":"Toang thật rồi","icon":"🐉","colors":["#F44336","#B71C1C"],"text_color":"#FFFFFFE6","section":"🌸 Meme vui nhộn"},"toi_roi_toi_roi":{"overlay_id":"caption:toi_roi_toi_roi","type":"static_content","text":"Tới rồi tới rồi","icon":"❗","colors":["#673AB7","#512DA8"],"text_color":"#FFFFFFE6","section":"🌸 Meme vui nhộn"},"khong_the_tin_noi":{"overlay_id":"caption:khong_the_tin_noi","type":"static_content","text":"Không thể tin nổi","icon":"❓","colors":["#00BCD4","#0097A7"],"text_color":"#FFFFFFE6","section":"🌸 Meme vui nhộn"},"ngay_moi_vui_ve":{"overlay_id":"caption:ngay_moi_vui_ve","type":"static_content","text":"Ngày mới vui vẻ","icon":"☀","colors":["#4CAF50","#2E7D32"],"text_color":"#FFFFFFE6","section":"🌸 Đời sống"},"ngu_ngon":{"overlay_id":"caption:ngu_ngon","type":"static_content","text":"Ngủ ngon","icon":"🌙","colors":["#3F51B5","#1A237E"],"text_color":"#FFFFFFE6","section":"🌸 Đời sống"},"an_com_chua":{"overlay_id":"caption:an_com_chua","type":"static_content","text":"Ăn cơm chưa?","icon":"🍽","colors":["#FF9800","#F57C00"],"text_color":"#FFFFFFE6","section":"🌸 Đời sống"},"di_choi_khong":{"overlay_id":"caption:di_choi_khong","type":"static_content","text":"Đi chơi không?","icon":"✈","colors":["#E91E63","#C2185B"],"text_color":"#FFFFFFE6","section":"🌸 Đời sống"},"tinh_hoa_hoi_tu":{"overlay_id":"caption:tinh_hoa_hoi_tu","type":"static_content","text":"Tinh hoa hội tụ","icon":"✨","colors":["#FFD700","#FF8C00"],"text_color":"#000000E6","section":"🌸 Gen Z Slay"},"phu_tinh_khong_phu_ban":{"overlay_id":"caption:phu_tinh_khong_phu_ban","type":"static_content","text":"Phụ tình không phụ bản","icon":"🕶","colors":["#8E2DE2","#4A00E0"],"text_color":"#FFFFFFE6","section":"🌸 Gen Z Slay"},"ngoan_xinh_yeu":{"overlay_id":"caption:ngoan_xinh_yeu","type":"static_content","text":"Ngoan xinh yêu của ai?","icon":"🌸","colors":["#FFAFBD","#FFC3A0"],"text_color":"#000000E6","section":"🌸 Gen Z Slay"},"nhin_la_biet_uy_tin":{"overlay_id":"caption:nhin_la_biet_uy_tin","type":"static_content","text":"Nhìn là biết uy tín","icon":"👌","colors":["#2980B9","#2C3E50"],"text_color":"#FFFFFFE6","section":"🌸 Gen Z Slay"},"luon_vui_tuoi":{"overlay_id":"caption:luon_vui_tuoi","type":"static_content","text":"Luôn vui tươi","icon":"🤡","colors":["#00F2FE","#4FACFE"],"text_color":"#FFFFFFE6","section":"🌸 Bất ổn & Khó đỡ"},"bat_on_that_su":{"overlay_id":"caption:bat_on_that_su","type":"static_content","text":"Bất ổn thật sự","icon":"🫠","colors":["#636363","#A2AB58"],"text_color":"#FFFFFFE6","section":"🌸 Bất ổn & Khó đỡ"},"khong_cam_xuc":{"overlay_id":"caption:khong_cam_xuc","type":"static_content","text":"Không cảm xúc","icon":"🗿","colors":["#434343","#000000"],"text_color":"#FFFFFFE6","section":"🌸 Bất ổn & Khó đỡ"},"phu_huynh_dung_xem":{"overlay_id":"caption:phu_huynh_dung_xem","type":"static_content","text":"Phụ huynh đừng xem","icon":"🙈","colors":["#FF0844","#FFB199"],"text_color":"#FFFFFFE6","section":"🌸 Bất ổn & Khó đỡ"},"check_var":{"overlay_id":"caption:check_var","type":"static_content","text":"Check VAR liền","icon":"📺","colors":["#11998E","#38EF7D"],"text_color":"#FFFFFFE6","section":"🌸 Check VAR & Hóng hớt"},"qua_nhieu_su_de_thuong":{"overlay_id":"caption:qua_nhieu_su_de_thuong","type":"static_content","text":"Quá nhiều sự dễ thương","icon":"🎀","colors":["#F38181","#FCE38A"],"text_color":"#000000E6","section":"🌸 Check VAR & Hóng hớt"},"mac_bay_tinh_yeu":{"overlay_id":"caption:mac_bay_tinh_yeu","type":"static_content","text":"Mắc bẫy tình yêu","icon":"💘","colors":["#EE9CA7","#FFDDE1"],"text_color":"#000000E6","section":"🌸 Check VAR & Hóng hớt"},"song_gio_phu_doi_trai":{"overlay_id":"caption:song_gio_phu_doi_trai","type":"static_content","text":"Sóng gió phủ đời trai","icon":"🌪","colors":["#3A1C71","#D76D77"],"text_color":"#FFFFFFE6","section":"🌸 Check VAR & Hóng hớt"},"deadline_ruot":{"overlay_id":"caption:deadline_ruot","type":"static_content","text":"Deadline dí tụt quần","icon":"🔥","colors":["#ED213A","#93291E"],"text_color":"#FFFFFFE6","section":"🌸 Góc Deadline & Đi Làm"},"tien_dau_ma_tieu":{"overlay_id":"caption:tien_dau_ma_tieu","type":"static_content","text":"Tiền đâu mà tiêu","icon":"💸","colors":["#11998E","#38EF7D"],"text_color":"#FFFFFFE6","section":"🌸 Góc Deadline & Đi Làm"},"nghien_cuu_khoa_hoc":{"overlay_id":"caption:nghien_cuu_khoa_hoc","type":"static_content","text":"Cần nạp cafein gấp","icon":"☕","colors":["#0F2027","#2C5364"],"text_color":"#FFFFFFE6","section":"🌸 Góc Deadline & Đi Làm"},"binhake_womens_day2026_vn":{"overlay_id":"caption:binhake_womens_day2026_vn","type":"static_content","text":"Mừng ngày Phụ nữ","icon":"🌸","colors":["#F6DAFB","#EB9596"],"text_color":"#4F003E","section":"🌟 Từ Binhake"},"binhake_hello2026_vn":{"overlay_id":"caption:binhake_hello2026_vn","type":"static_content","text":"Xin chào 2026!","icon":"🎊","colors":["#3B00EC","#823FFF"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_horse_year2026_vn":{"overlay_id":"caption:binhake_horse_year2026_vn","type":"static_content","text":"Xin chào Bính Ngọ!","icon":"🐴","colors":["#910000","#7B0909"],"text_color":"#F6D669","section":"🌟 Từ Binhake"},"binhake_valentines_day2026_vn":{"overlay_id":"caption:binhake_valentines_day2026_vn","type":"static_content","text":"Tình yêu của mình đây","icon":"💌","colors":["#EA4D9E","#D20034"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_new_years_day":{"overlay_id":"caption:binhake_new_years_day","type":"static_content","text":"2026","icon":null,"colors":["#FF0062","#FF783F"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_tis_the_season":{"overlay_id":"caption:binhake_tis_the_season","type":"static_content","text":"'Tis the season","icon":"❄","colors":["#0088FF","#BBC3DD"],"text_color":"#FFFFFFE5","section":"🌟 Từ Binhake"},"binhake_teachers_day_2025":{"overlay_id":"caption:binhake_teachers_day_2025","type":"static_content","text":"Tôn vinh thầy cô","icon":"📓","colors":["#355445","#4F7560"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_womens_day_2025":{"overlay_id":"caption:binhake_womens_day_2025","type":"static_content","text":"Ngày Phụ nữ","icon":"🌷","colors":["#F5DBFF","#D2C6EC"],"text_color":"#3E0667","section":"🌟 Từ Binhake"},"binhake_midautumn_2025":{"overlay_id":"caption:binhake_midautumn_2025","type":"static_content","text":"Vui Tết Trung Thu","icon":"🥮","colors":["#340D06","#7B2112"],"text_color":"#FFDFA0","section":"🌟 Từ Binhake"},"binhake_labor_day_2025":{"overlay_id":"caption:binhake_labor_day_2025","type":"static_content","text":"Quốc khánh 2/9","icon":"🇻🇳","colors":["#EA2A22","#C5231C"],"text_color":"#FCDE5C","section":"🌟 Từ Binhake"},"binhake_happy_july_4th":{"overlay_id":"caption:binhake_happy_july_4th","type":"static_content","text":"Happy July 4th!","icon":"🇺🇸","colors":["#F7F3E9","#D9D5CB"],"text_color":"#292C90","section":"🌟 Từ Binhake"},"binhake_fathers_day_2025":{"overlay_id":"caption:binhake_fathers_day_2025","type":"static_content","text":"Father's Day","icon":"🥇","colors":["#3141B8","#281B5A"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_memorial_day":{"overlay_id":"caption:binhake_memorial_day","type":"static_content","text":"Memorial Day","icon":"🎖","colors":["#F6F7E9","#D8D9CB"],"text_color":"#1A1200","section":"🌟 Từ Binhake"},"binhake_mothers_day":{"overlay_id":"caption:binhake_mothers_day","type":"static_content","text":"Mother's Day","icon":"💐","colors":["#F6D6D3","#DA9E99"],"text_color":"#C51749","section":"🌟 Từ Binhake"},"binhake_reunification_day":{"overlay_id":"caption:binhake_reunification_day","type":"static_content","text":"Chào mừng 30/4","icon":"🇻🇳","colors":["#910000","#7B0909"],"text_color":"#F6D669","section":"🌟 Từ Binhake"},"binhake_reunification_day_mtgpmn":{"overlay_id":"caption:binhake_reunification_day_mtgpmn","type":"static_content","text":"Chào mừng 30/4 (giải phóng)","icon":"🚩","colors":["#DA251D","#2596BE"],"text_color":"#F6D669","section":"🌟 Từ Binhake"},"binhake_earth_day":{"overlay_id":"caption:binhake_earth_day","type":"static_content","text":"Earth Day","icon":"🌎","colors":["#53C2FF","#033C9A"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_happy_easter":{"overlay_id":"caption:binhake_happy_easter","type":"static_content","text":"Happy Easter!","icon":"🐣","colors":["#FFFD89","#FFDA58"],"text_color":"#E24B6C","section":"🌟 Từ Binhake"},"binhake_valentines_day":{"overlay_id":"caption:binhake_valentines_day","type":"static_content","text":"Happy Valentine's Day!","icon":"💌","colors":["#FBDAE6","#EB95B5"],"text_color":"#D21514","section":"🌟 Từ Binhake"},"binhake_tet_nguyen_dan":{"overlay_id":"caption:binhake_tet_nguyen_dan","type":"static_content","text":"Tết Nguyên Đán","icon":"🧧","colors":["#910000","#7B0909"],"text_color":"#F6D669","section":"🌟 Từ Binhake"},"binhake_happy_new_year":{"overlay_id":"caption:binhake_happy_new_year","type":"static_content","text":"Happy New Year!","icon":"🎊","colors":["#3B00EC","#823FFF"],"text_color":"#FFFFFFDB","section":"🌟 Từ Binhake"},"binhake_merry_christmas":{"overlay_id":"caption:binhake_merry_christmas","type":"static_content","text":"Merry Christmas!","icon":"🎄","colors":["#A22821","#D1332D"],"text_color":"#FFFFFFDB","section":"🌟 Từ Binhake"},"binhake_star_sign_gemini":{"overlay_id":"caption:binhake_star_sign_gemini","type":"static_content","text":"Mùa Song Tử","icon":"♊","colors":["#FFFF00","#FFED01"],"text_color":"#875F02","section":"🌟 Từ Binhake"},"binhake_star_sign_taurus":{"overlay_id":"caption:binhake_star_sign_taurus","type":"static_content","text":"Mùa Kim Ngưu","icon":"♉","colors":["#55BE55","#228B22"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"},"binhake_star_sign_aries":{"overlay_id":"caption:binhake_star_sign_aries","type":"static_content","text":"Mùa Bạch Dương","icon":"♈","colors":["#FF2400","#FF5733"],"text_color":"#FFFFFF","section":"🌟 Từ Binhake"}}'''
CAPTION_PRESETS: Dict[str, Dict[str, Any]] = json.loads(_CAPTION_PRESETS_JSON)
_CAP_SECTION_ORDER: List[str] = []
for _v in CAPTION_PRESETS.values():
    if _v.get("section") not in _CAP_SECTION_ORDER:
        _CAP_SECTION_ORDER.append(_v.get("section"))


_HEX_RE = re.compile(r"^#[0-9A-Fa-f]{6}([0-9A-Fa-f]{2})?$")


def _clean_hex_list(raw: str, limit: int = 4) -> List[str]:
    out: List[str] = []
    for c in (raw or "").split(",")[:limit]:
        c = c.strip()
        if _HEX_RE.match(c):
            out.append(c)
    return out


def _preset_overlay(key: str, text: str = "", icon: str = "",
                    colors_override: Optional[List[str]] = None,
                    text_color_override: str = "") -> Optional[Dict[str, Any]]:
    """Build a caption overlay for a preset key (mirrors the official badge payload)."""
    p = CAPTION_PRESETS.get((key or "").replace("caption:", ""))
    if not p or p.get("type") == "standard":
        return None
    final_text = (text or "").strip() or (p.get("text") or "")
    if not final_text:                      # dynamic badges (time/location/...) need text
        return None
    final_icon = (icon or "").strip()[:8] or (p.get("icon") or "")
    colors = list(p.get("colors") or [])
    text_color = p.get("text_color") or "#FFFFFFE6"
    if p.get("type") != "static_content":          # dynamic badges may carry their own look
        if colors_override:
            colors = list(colors_override)
        if text_color_override and _HEX_RE.match(text_color_override):
            text_color = text_color_override
    data: Dict[str, Any] = {
        "text": final_text[:200],
        "type": p.get("type") or "static_content",
        "text_color": text_color,
        "max_lines": {"value": "1", "@type": "type.googleapis.com/google.protobuf.Int64Value"},
        "background": {"material_blur": "regular" if colors else "ultra_thin", "colors": colors},
    }
    if final_icon:
        data["icon"] = {"data": final_icon, "type": "emoji"}
    return {
        "overlay_id": p.get("overlay_id") or ("caption:" + key),
        "overlay_type": "caption",
        "alt_text": (final_icon + " " + final_text) if final_icon else final_text,
        "data": data,
    }


def post_moment_v2(s: LocketSession, thumbnail_url: str, md5_hex: str,
                   caption: str = "", recipients: Optional[List[str]] = None,
                   timeout: int = 30, overlay: Optional[Dict[str, Any]] = None
                   ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    """Official Locket post endpoint (api.locketcamera.com/postMomentV2).

    Payload shape captured from Android 1.237.0 (2026-08-26 HAR):
      data.thumbnail_url  — public Firebase Storage URL (?alt=media&token=…)
      data.recipients     — [] = all friends
      data.overlays       — caption overlay (type=standard) when text present
      data.md5            — md5 hex of uploaded bytes
      data.analytics      — required-ish wrapper the real client always sends
    """
    debug: List[Dict[str, Any]] = []
    overlays: List[Dict[str, Any]] = []
    cap = (caption or "").strip()
    if overlay:
        overlays.append(overlay)
    elif cap:
        overlays.append({
            "overlay_id": "caption:standard",
            "overlay_type": "caption",
            "data": {
                "text_color": "#FFFFFFE6",
                "text": cap,
                "type": "standard",
                "max_lines": 4,
                "background": {"colors": [], "material_blur": "regular"},
            },
            "alt_text": cap,
        })
    payload = {
        "data": {
            "analytics": _locket_analytics(),
            "thumbnail_url": thumbnail_url,
            "recipients": recipients if recipients is not None else [],
            "overlays": overlays,
            "md5": md5_hex,
        }
    }
    url = f"{LOCKET_API}/postMomentV2"
    headers = _locket_api_headers(s)
    debug.append(make_debug("send", "locket:postMomentV2", "POST", url,
                             {**payload, "data": {**payload["data"], "thumbnail_url": thumbnail_url[:80] + "…"}}))
    t0 = time.time()
    r = requests.post(url, headers=headers, json=payload, timeout=timeout)
    dt = time.time() - t0
    console_log("LOCKET postMomentV2", "POST", url,
                {"md5": md5_hex, "caption": cap[:40], "thumb": thumbnail_url[:80]},
                r.status_code, r.text, dt)
    debug.append(make_debug("recv" if r.ok else "error", "locket:postMomentV2", "POST", url,
                             None, r.status_code, r.text, dt))
    r.raise_for_status()
    return r.json(), debug


def upload_media_official(s: LocketSession, data: bytes, content_type: str = "image/jpeg",
                           caption: str = "", timeout: int = 90,
                           overlay: Optional[Dict[str, Any]] = None
                           ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    """Photo post via official Firebase Storage + postMomentV2 (binhake fallback)."""
    debug: List[Dict[str, Any]] = []
    blob, ct, ext = _to_webp_or_jpeg(data, content_type)
    object_name = f"users/{s.local_id}/moments/thumbnails/{_random_storage_name(ext)}"
    media_url, md5_hex, d1 = upload_to_firebase_storage(s, blob, ct, object_name, timeout=timeout)
    debug.extend(d1)
    result, d2 = post_moment_v2(s, media_url, md5_hex, caption=caption, timeout=min(30, timeout), overlay=overlay)
    debug.extend(d2)
    return result, debug


def upload_media(s: LocketSession, data: bytes, filename: str, content_type: str,
                  caption: str = "", recipients: str = "all", timeout: int = 90,
                  thumb_data: Optional[bytes] = None, thumb_name: Optional[str] = None,
                  thumb_type: Optional[str] = None, crop_payload: Optional[str] = None,
                  ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    """action=uploadMedia — binhake expects BOTH multipart fields:
    - thumb  (preview / square jpeg)
    - media  (full media; for photos same bytes as thumb)
    Missing either field returns MISSING_FIELDS 400.

    crop_payload: JSON string matching binhake's own web client, e.g. for video
    {"type":"video","crop":{"x":..,"y":..,"w":..,"h":..},"video":{"videoWidth":..,"videoHeight":..},"view":{"scale":1}}
    (captured from a real browser upload — see HAR notes). Falls back to "null"
    when not supplied, which is what photos already used successfully.
    """
    debug = []
    form = {
        "action": "uploadMedia",
        "captionID": "defaultCaption",
        "captionText": caption or "",
        "payload": "null",
        "mediaCropPayload": crop_payload if crop_payload else "null",
        "recipients": recipients,
        "mode": '{"restoreToggle":false,"restoreDate":null,"exceptGroupToggle":false}',
    }
    # Real binhake upload (HAR): sends both "thumb" and "media" as binary parts.
    t_data = thumb_data if thumb_data is not None else data
    t_name = thumb_name or filename
    t_type = thumb_type or content_type
    files = {
        "thumb": (t_name, t_data, t_type),
        "media": (filename, data, content_type),
    }
    h = _web_headers(s.id_token, s.ua)
    h.pop("Content-Type", None)
    cookies = {"user_id": s.local_id}

    debug.append(make_debug("send", "binhake:uploadMedia", "POST", BINHAKE_API,
                             {**form, "thumb": f"<{len(t_data)}b {t_type}>",
                              "media": f"<{len(data)}b {content_type}>"}))
    t0 = time.time()
    r = requests.post(BINHAKE_API, headers=h, data=form, files=files, cookies=cookies, timeout=timeout)
    dt = time.time() - t0
    console_log("LOCK uploadMedia", "POST", "api://lock/uploadMedia",
                {**form, "thumb": t_name, "media": filename}, r.status_code, r.text, dt)
    debug.append(make_debug("recv" if r.ok else "error", "binhake:uploadMedia", "POST", BINHAKE_API,
                             None, r.status_code, r.text, dt))
    r.raise_for_status()
    try:
        return r.json(), debug
    except ValueError:
        raise LocketError("uploadMedia returned non-JSON body")


# Locket-style limits: square ~1080, keep visual quality high, shrink if over size cap
_LOCKET_MAX_SIDE = 1080
_LOCKET_MAX_BYTES = 1_500_000  # ~1.5MB soft limit before quality steps down
# Ngân sách thực tế (chỉnh bằng biến môi trường). Locket không công bố giới hạn;
# 1080px vuông là kích thước của app chính thức, nên giữ nguyên kích thước và dồn chất lượng vào encode.
_LOCKET_IMG_BUDGET = int(os.environ.get("LOCKET_IMG_MAX_BYTES", "2000000"))
# Vercel giới hạn body request 4.5MB -> video phải nhỏ hơn mức này (đã trừ phần multipart/thumb).
_VIDEO_MAX_BYTES = int(os.environ.get("LOCKET_VIDEO_MAX_BYTES", "3800000"))


def _new_upload_name() -> str:
    return f"{int(time.time()*1000)}_{uuid.uuid4().hex[:8]}.jpg"


def compress_image(raw_bytes: bytes) -> Tuple[bytes, str]:
    """Crop to 1:1, resize to 1080, JPEG with high quality. Step quality down only if over size limit.

    Fast path: the client-side cropper already ships a square 1080 JPEG under the size cap in the
    common case, so we probe the header (cheap — no full decode) and pass those bytes through
    untouched instead of re-decoding/re-encoding an image that's already correct.
    """
    if len(raw_bytes) <= _LOCKET_MAX_BYTES and raw_bytes[:3] == b"\xff\xd8\xff":
        try:
            probe = Image.open(io.BytesIO(raw_bytes))
            if probe.format == "JPEG" and probe.mode == "RGB" and probe.size == (_LOCKET_MAX_SIDE, _LOCKET_MAX_SIDE):
                return raw_bytes, _new_upload_name()
        except Exception:
            pass

    img = Image.open(io.BytesIO(raw_bytes))
    # JPEG draft decode: have libjpeg decode straight to a lower DCT scale instead of full
    # resolution then downsampling in Python — several times faster on large source photos
    # and the exact same end quality once we resize down to _LOCKET_MAX_SIDE anyway.
    if img.format == "JPEG":
        try:
            img.draft("RGB", (_LOCKET_MAX_SIDE, _LOCKET_MAX_SIDE))
        except Exception:
            pass
    if img.mode not in ("RGB",):
        img = img.convert("RGB")
    w, h = img.size
    if w != h:
        side = min(w, h)
        left, top = (w - side) // 2, (h - side) // 2
        img = img.crop((left, top, left + side, top + side))
    if img.size[0] != _LOCKET_MAX_SIDE:
        # Plain LANCZOS, no reducing_gap shortcut — draft decode above already did the
        # heavy lifting for speed; this final resize runs at full quality so the upload
        # doesn't lose sharpness. (reducing_gap pre-shrinks with a cheap box filter before
        # LANCZOS, which is faster but visibly softer — not worth it on the one image the
        # user is actually posting.)
        img = img.resize((_LOCKET_MAX_SIDE, _LOCKET_MAX_SIDE), Image.LANCZOS)
    data = None
    for quality in (92, 88, 84, 80, 76, 72):
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=quality, optimize=True)
        data = buf.getvalue()
        if len(data) <= _LOCKET_MAX_BYTES:
            break
    return data, _new_upload_name()


def _photo_name(ext: str) -> str:
    return f"{int(time.time()*1000)}_{uuid.uuid4().hex[:8]}.{ext}"


def prepare_photo(raw: bytes) -> Tuple[bytes, str, str]:
    # Chỉ MỘT lần encode lossy (hoặc lossless cho ảnh chụp màn hình PNG).
    # Trước đây: JPEG 0.93 (4:2:0) -> decode -> WebP q85 = hai lần vỡ nét.
    side = _LOCKET_MAX_SIDE
    budget = _LOCKET_IMG_BUDGET
    is_png = raw[:8] == b"\x89PNG\r\n\x1a\n"
    is_webp = raw[:4] == b"RIFF" and raw[8:12] == b"WEBP"
    img = Image.open(io.BytesIO(raw))
    if (is_webp and not getattr(img, "is_animated", False) and img.size[0] == img.size[1]
            and img.size[0] <= side and len(raw) <= budget):
        return raw, _photo_name("webp"), "image/webp"   # client đã encode đẹp rồi, không encode lại
    if img.format == "JPEG":
        try:
            img.draft("RGB", (side * 2, side * 2))
        except Exception:
            pass
    if getattr(img, "is_animated", False):
        img.seek(0)
    try:
        img = ImageOps.exif_transpose(img) or img
    except Exception:
        pass
    if img.mode in ("RGBA", "LA") or (img.mode == "P" and "transparency" in img.info):
        rgba = img.convert("RGBA")
        bg = Image.new("RGB", rgba.size, (0, 0, 0))
        bg.paste(rgba, mask=rgba.split()[-1])
        img = bg
    elif img.mode != "RGB":
        img = img.convert("RGB")
    w, h = img.size
    if w != h:
        s = min(w, h)
        left, top = (w - s) // 2, (h - s) // 2
        img = img.crop((left, top, left + s, top + s))
    if img.size[0] > side:
        img = img.resize((side, side), Image.LANCZOS)   # không phóng to ảnh nhỏ hơn 1080
    try:
        out_bytes = None
        if is_png:
            buf = io.BytesIO()
            img.save(buf, format="WEBP", lossless=True, quality=90, method=4)
            if buf.tell() <= budget:
                out_bytes = buf.getvalue()
        if out_bytes is None:
            for q in (97, 94, 91, 88, 84, 80, 75, 70):
                buf = io.BytesIO()
                img.save(buf, format="WEBP", quality=q, method=5)
                out_bytes = buf.getvalue()
                if len(out_bytes) <= budget:
                    break
        return out_bytes, _photo_name("webp"), "image/webp"
    except Exception as e:
        logger.warning("webp encode failed (%s) - JPEG 4:4:4 fallback", e)
        out_bytes = b""
        for q in (95, 92, 88, 84, 80, 75):
            buf = io.BytesIO()
            img.save(buf, format="JPEG", quality=q, subsampling=0, optimize=True)
            out_bytes = buf.getvalue()
            if len(out_bytes) <= budget:
                break
        return out_bytes, _photo_name("jpg"), "image/jpeg"


_ALLOWED_IMG_HOSTS = (
    "firebasestorage.googleapis.com",
    "storage.googleapis.com",
    "lh3.googleusercontent.com",
    "googleusercontent.com",
    "cdn.locketcamera.com",
    "locketcamera.com",
    "locket.binhake.dev",
)
# cache key = (url, max_side) → (ts, bytes, mime)
from collections import OrderedDict as _OD
_img_cache: "_OD[Tuple[str, int, bool], Tuple[float, bytes, str]]" = _OD()
_img_cache_bytes = 0
_img_cache_lock = threading.Lock()
_IMG_CACHE_TTL = 3600
_IMG_CACHE_MAX = 600
_IMG_CACHE_BYTES = int(os.environ.get("LOCKET_IMG_CACHE_MB", "96")) * 1024 * 1024
_img_inflight: Dict[Tuple[str, int, bool], threading.Event] = {}


def _img_cache_get(key):
    with _img_cache_lock:
        hit = _img_cache.get(key)
        if hit and time.time() - hit[0] < _IMG_CACHE_TTL:
            _img_cache.move_to_end(key)
            return hit
        if hit:
            _drop_locked(key)
    return None


def _drop_locked(key):
    global _img_cache_bytes
    old = _img_cache.pop(key, None)
    if old:
        _img_cache_bytes -= len(old[1])


def _img_cache_put(key, data: bytes, mime: str):
    global _img_cache_bytes
    if len(data) > _IMG_CACHE_BYTES // 4:
        return
    with _img_cache_lock:
        _drop_locked(key)
        _img_cache[key] = (time.time(), data, mime)
        _img_cache_bytes += len(data)
        while _img_cache and (len(_img_cache) > _IMG_CACHE_MAX or _img_cache_bytes > _IMG_CACHE_BYTES):
            _drop_locked(next(iter(_img_cache)))

def _img_host_ok(url: str) -> bool:
    from urllib.parse import urlparse
    host = (urlparse(url).hostname or "").lower()
    return bool(host) and any(host == h or host.endswith("." + h) for h in _ALLOWED_IMG_HOSTS)


def _client_needs_jpeg(request) -> bool:
    """Detect browsers that cannot decode WebP (mainly Safari < 14 / iOS < 14)."""
    ua = (request.headers.get("User-Agent") or "").lower()
    accept = (request.headers.get("Accept") or "").lower()
    if "image/webp" in accept:
        return False
    if "safari/" in ua and "chrome/" not in ua and "crios/" not in ua:
        import re
        m = re.search(r"version/(\d+)", ua)
        if m and int(m.group(1)) >= 14:
            return False
        return True
    if "iphone os " in ua:
        import re
        m = re.search(r"iphone os (\d+)_", ua)
        if m and int(m.group(1)) >= 14:
            return False
        return True
    if "chrome/" in ua or "crios/" in ua or "firefox/" in ua or "edg/" in ua:
        return False
    return True


def fetch_image_as_jpeg(url: str, max_side: int = 720, timeout: int = 15, force_convert: bool = False) -> Tuple[bytes, str]:
    """Single-flight wrapper: N identical concurrent requests -> 1 download + 1 encode."""
    max_side = max(64, min(int(max_side or 720), 1280))
    key = (url, max_side, force_convert)
    hit = _img_cache_get(key)
    if hit:
        return hit[1], hit[2]
    with _img_cache_lock:
        ev = _img_inflight.get(key)
        leader = ev is None
        if leader:
            ev = _img_inflight[key] = threading.Event()
    if not leader:
        ev.wait(timeout + 5)
        hit = _img_cache_get(key)
        if hit:
            return hit[1], hit[2]
    try:
        return _fetch_image_impl(url, max_side, timeout, force_convert)
    finally:
        if leader:
            with _img_cache_lock:
                _img_inflight.pop(key, None)
            ev.set()


def _fetch_image_impl(url: str, max_side: int = 720, timeout: int = 15, force_convert: bool = False) -> Tuple[bytes, str]:
    """Download remote media. Smart convert: only re-encode to JPEG when the
    browser cannot display the original format (WebP on old Safari) or when
    resize is needed. Otherwise pass through untouched — saves CPU, bandwidth,
    and preserves original quality."""
    max_side = max(64, min(int(max_side or 720), 1280))
    cache_key = (url, max_side, force_convert)
    now = time.time()
    from urllib.parse import urlparse
    host = (urlparse(url).hostname or "").lower()
    if not host or not any(host == h or host.endswith("." + h) for h in _ALLOWED_IMG_HOSTS):
        raise LocketError("image host not allowed")
    r = _http.get(url, timeout=timeout, headers={
        "User-Agent": IOS_UA,
        "Accept": "image/webp,image/apng,image/*,*/*;q=0.8",
    })
    r.raise_for_status()
    raw = r.content
    ctype = (r.headers.get("Content-Type") or "").split(";")[0].strip().lower()
    if ctype.startswith("video/"):
        raise LocketError("video not proxyable as image")

    is_jpeg = ctype in ("image/jpeg", "image/jpg") or url.lower().endswith((".jpg", ".jpeg"))
    is_png = ctype == "image/png" or url.lower().endswith(".png")
    is_webp = ctype == "image/webp" or url.lower().endswith(".webp")

    # Fast path: no resize needed AND format is already JPEG/PNG AND no force → pass through
    if not force_convert and not is_webp:
        try:
            img = Image.open(io.BytesIO(raw))
            w0, h0 = img.size
            needs_resize = max(w0, h0) > max_side
            if not needs_resize:
                _img_cache_put(cache_key, raw, ctype)
                return raw, ctype
        except Exception:
            pass

    # Decode and optionally resize + convert
    try:
        img = Image.open(io.BytesIO(raw))
        if getattr(img, "is_animated", False):
            img.seek(0)
        w0, h0 = img.size
        needs_resize = max(w0, h0) > max_side

        if needs_resize and img.format == "JPEG":
            try:
                img.draft("RGB", (max_side, max_side))
            except Exception:
                pass
        img.load()
        if img.mode in ("RGBA", "LA", "P"):
            bg = Image.new("RGB", img.size, (0, 0, 0))
            rgba = img.convert("RGBA")
            bg.paste(rgba, mask=rgba.split()[-1])
            img = bg
        elif img.mode != "RGB":
            img = img.convert("RGB")
        if needs_resize and max(img.size) > max_side:
            img.thumbnail((max_side, max_side), Image.BILINEAR, reducing_gap=2.0)
        quality = 65 if max_side <= 400 else (72 if max_side <= 540 else (78 if max_side <= 800 else (85 if max_side < 1000 else 92)))
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=quality, optimize=False, subsampling=(0 if max_side >= 1000 else -1))
        data = buf.getvalue()
        out_mime = "image/jpeg"
    except Exception as e:
        logger.warning("JPEG convert fail (%s): %s — serving original", ctype, e)
        if ctype in ("image/jpeg", "image/jpg", "image/png", "image/gif"):
            data, out_mime = raw, ctype
        else:
            raise LocketError(f"cannot convert image ({ctype}): {e}")
    _img_cache_put(cache_key, data, out_mime)
    return data, out_mime


HTML = """\
<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no, viewport-fit=cover">
<title>Locket Mini</title>
<script>
(function(){
  function get(){var t=null;try{t=localStorage.getItem('locket_theme')}catch(e){}
    if(t!=='light'&&t!=='dark'){t=(window.matchMedia&&window.matchMedia('(prefers-color-scheme: dark)').matches)?'dark':'light'}
    return t}
  function apply(t){
    document.documentElement.setAttribute('data-theme',t);
    var m=document.getElementById('metaTheme');if(m)m.setAttribute('content',t==='dark'?'#0A0A0A':'#FFF3D0');
    var b=document.getElementById('themeBtn');
    if(b)b.innerHTML=t==='dark'?'<i class="bi bi-sun-fill"></i>':'<i class="bi bi-moon-stars-fill"></i>';
  }
  apply(get());
  document.addEventListener('DOMContentLoaded',function(){apply(get())});
  window.toggleTheme=function(){
    var t=document.documentElement.getAttribute('data-theme')==='dark'?'light':'dark';
    try{localStorage.setItem('locket_theme',t)}catch(e){}
    apply(t);
  };
})();
</script>
<meta name="description" content="Locket Mini — xem và đăng khoảnh khắc với bạn bè, nhanh gọn trên mọi thiết bị.">
<meta name="theme-color" id="metaTheme" content="#FFF3D0">
<meta name="application-name" content="Locket Mini">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="default">
<meta name="apple-mobile-web-app-title" content="Locket Mini">
<meta name="mobile-web-app-capable" content="yes">
<meta property="og:title" content="Locket Mini">
<meta property="og:description" content="Pics from your best friends — web mini client.">
<meta property="og:type" content="website">
<link rel="manifest" href="/manifest.webmanifest">
<link rel="icon" href="{{ favicon_url }}">
<link rel="apple-touch-icon" href="{{ favicon_url }}">
<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/cropperjs/1.6.2/cropper.min.css">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/bootstrap-icons@1.11.3/font/bootstrap-icons.min.css">
<link rel="preconnect" href="https://cdnjs.cloudflare.com">
<link rel="preconnect" href="https://cdn.jsdelivr.net">
<style>
/* LUMEN-UI v3 — Locket web design language: warm cream/gold, SF-Rounded-style type, big radii, pill buttons, floating stickers */
@font-face{
  font-family:'ProximaSoft';
  src:url('{{ font_url }}') format('opentype');
  font-weight:400 900;
  font-display:swap;
}
:root,html[data-theme=light]{
  --bg:#FFFBF1; --bg-rgb:255,251,241; --fg-rgb:26,18,0;
  --hero:#FFE091; --topbar-bg:rgba(255,240,200,.74);
  --accent:#FFB800; --accent-hover:#FFC857; --accent-rgb:255,184,0; --accent-ink:#B87A00; --on-accent:#1A1200;
  --text:#1A1200; --text2:rgba(26,18,0,.58); --muted:rgba(26,18,0,.38);
  --border:rgba(26,18,0,.08); --border-strong:rgba(26,18,0,.14);
  --surface:#FFF3D6; --surface2:#FFE9B5; --field:#FFFFFF; --glass:rgba(255,251,241,.82);
  --ring:rgba(26,18,0,.16);
  --shadow:0 12px 40px rgba(122,74,0,.16); --shadow-sm:0 4px 16px rgba(122,74,0,.12);
  --danger:#E5484D; --ok:#1FA971; --info:#2F7BFF;
  --nav-h:68px; --top-h:56px;
  color-scheme:light;
}
html[data-theme=dark]{
  --bg:#0A0A0A; --bg-rgb:10,10,10; --fg-rgb:245,245,245;
  --hero:#2C2000; --topbar-bg:rgba(20,16,4,.74);
  --accent-ink:#FFB800;
  --text:#F5F5F5; --text2:rgba(245,245,245,.62); --muted:rgba(245,245,245,.40);
  --border:rgba(255,255,255,.09); --border-strong:rgba(255,255,255,.16);
  --surface:#161616; --surface2:#222222; --field:#1C1C1C; --glass:rgba(22,22,22,.82);
  --ring:rgba(255,255,255,.2);
  --shadow:0 12px 40px rgba(0,0,0,.6); --shadow-sm:0 4px 16px rgba(0,0,0,.45);
  color-scheme:dark;
}
/* Full-screen media surfaces are always dark, whatever the page theme is */
.viewer,.crop-stage{
  --text:#F5F5F5; --text2:rgba(245,245,245,.62); --muted:rgba(245,245,245,.40);
  --border:rgba(255,255,255,.09); --surface:#161616; --surface2:#222222; --field:#1C1C1C;
  --ring:rgba(255,255,255,.2); --accent-ink:#FFB800; --fg-rgb:245,245,245;
  color:var(--text);
}

*{box-sizing:border-box;-webkit-tap-highlight-color:transparent;touch-action:manipulation}
html{height:100%;height:-webkit-fill-available}
html,body{margin:0;padding:0}
body{
  font-family:'ProximaSoft',ui-rounded,'SF Pro Rounded',-apple-system,'Segoe UI',sans-serif;
  background:var(--bg);color:var(--text);
  -webkit-font-smoothing:antialiased;overscroll-behavior-y:none;
  min-height:100vh;min-height:-webkit-fill-available;overflow-x:hidden;
}
body:before{
  content:'';position:fixed;top:0;left:0;right:0;height:560px;z-index:0;pointer-events:none;
  background:linear-gradient(180deg,var(--hero) 0%,rgba(var(--bg-rgb),0) 100%);
}
::selection{background:rgba(var(--accent-rgb),.35)}
.hidden{display:none !important}
.app{position:relative;z-index:1;width:100%;margin:0;min-height:100vh;min-height:-webkit-fill-available;padding-bottom:calc(var(--nav-h) + 30px + env(safe-area-inset-bottom))}

/* ---------- Topbar (translucent, like the web header) ---------- */
.topbar{
  position:-webkit-sticky;position:sticky;top:0;z-index:50;
  padding:calc(10px + env(safe-area-inset-top)) 16px 10px;
  display:flex;align-items:center;justify-content:space-between;
  background:var(--topbar-bg);
  -webkit-backdrop-filter:blur(18px) saturate(1.4);backdrop-filter:blur(18px) saturate(1.4);
}
.brand{display:flex;align-items:center;font-weight:800;letter-spacing:-.02em}
.brand img{width:32px;height:32px;border-radius:10px;margin-right:9px;box-shadow:0 2px 8px rgba(var(--accent-rgb),.45)}
.brand .wordmark{font-size:23px;line-height:1}
.brand .mini{margin-left:7px;font-size:10.5px;font-weight:800;letter-spacing:.03em;text-transform:uppercase;
  padding:3px 8px;border-radius:500px;background:rgba(var(--accent-rgb),.24);color:var(--text)}
.top-actions{display:flex;align-items:center}
.top-actions > * + *{margin-left:8px}
.pill{background:rgba(var(--fg-rgb),.08);color:var(--text);border:none;border-radius:500px;padding:9px 15px;
  font-family:inherit;font-size:14px;font-weight:800;display:inline-flex;align-items:center;cursor:pointer;transition:transform .15s,background .15s}
.pill > * + *{margin-left:6px}
.pill:active{transform:scale(.95);background:rgba(var(--fg-rgb),.14)}
.icon-btn{width:38px;height:38px;border-radius:50%;border:none;background:rgba(var(--fg-rgb),.08);color:var(--text);
  display:inline-flex;align-items:center;justify-content:center;font-size:16px;cursor:pointer;transition:transform .15s}
.icon-btn:active{transform:scale(.92)}

@media (min-width:768px){.topbar{background:linear-gradient(180deg,var(--topbar-bg) 55%,rgba(var(--bg-rgb),0) 100%);-webkit-backdrop-filter:none;backdrop-filter:none;padding-bottom:22px}}

/* ---------- Pages ---------- */
.page{padding:12px 16px 8px;display:none;max-width:560px;margin:0 auto;width:100%}
.page.active{display:block;animation:fadeIn .35s ease both}
@keyframes fadeIn{from{opacity:0}to{opacity:1}}
.page-title{margin:4px 0 14px;font-size:28px;font-weight:800;letter-spacing:-.03em;line-height:1.1}
.page-sub{margin:-8px 0 16px;color:var(--text2);font-size:14px;font-weight:700}

/* ---------- Buttons / fields / cards ---------- */
.btn{width:100%;padding:16px;border:none;border-radius:500px;background:var(--accent);color:var(--on-accent);
  font-family:inherit;font-weight:800;font-size:17px;letter-spacing:-.01em;cursor:pointer;
  transition:transform .12s,background .15s,opacity .2s;box-shadow:0 10px 28px rgba(var(--accent-rgb),.38)}
.btn:hover{background:var(--accent-hover)}
.btn:active{transform:scale(.97)}
.btn:disabled{opacity:.55;box-shadow:none}
.btn-ghost{background:rgba(var(--fg-rgb),.08);color:var(--text);box-shadow:none}
.btn-ghost:hover{background:rgba(var(--fg-rgb),.12)}
.btn-ghost.active{background:var(--accent);color:var(--on-accent)}
.input{width:100%;padding:15px 18px;border:none;border-radius:20px;background:var(--field);color:var(--text);
  font-family:inherit;font-size:16px;font-weight:700;outline:none;box-shadow:inset 0 0 0 1.5px var(--border);
  transition:box-shadow .2s}
.input::placeholder{color:var(--muted);font-weight:600}
.input:focus{box-shadow:inset 0 0 0 2px var(--accent),0 0 0 5px rgba(var(--accent-rgb),.2)}
.label{font-size:11px;font-weight:800;color:var(--text2);margin:0 0 7px 4px;display:block;text-transform:uppercase;letter-spacing:.7px}
.card{background:var(--surface);border-radius:28px;padding:18px;margin-bottom:14px}

/* ---------- Login ---------- */
.login-hero{text-align:center;padding:4px 0 8px}
.lh-stage{position:relative;height:240px;margin:0 -6px}
.lh-icon{position:absolute;left:50%;top:50%;width:104px;height:104px;margin:-58px 0 0 -52px;border-radius:30px;
  box-shadow:0 18px 50px rgba(var(--accent-rgb),.55);animation:pop .8s cubic-bezier(.2,1.4,.3,1) both}
@keyframes pop{from{opacity:0;transform:scale(.6)}to{opacity:1;transform:scale(1)}}
.stk{position:absolute;display:block;pointer-events:none;transition:transform .35s ease-out;animation:stkIn .9s cubic-bezier(.2,1.5,.4,1) backwards}
.stk-r{display:block}
.stk img{display:block;width:100%;height:auto;filter:drop-shadow(0 6px 10px rgba(122,74,0,.28));animation:floaty 6s ease-in-out infinite}
.stk.s1{left:3%;top:6%;width:96px;animation-delay:.15s}.stk.s1 .stk-r{-webkit-transform:rotate(-8deg);transform:rotate(-8deg)}
.stk.s2{right:5%;top:2%;width:62px;animation-delay:.3s}.stk.s2 .stk-r{-webkit-transform:rotate(10deg);transform:rotate(10deg)}
.stk.s3{left:2%;bottom:6%;width:60px;animation-delay:.45s}.stk.s3 .stk-r{-webkit-transform:rotate(-12deg);transform:rotate(-12deg)}
.stk.s4{right:3%;bottom:10%;width:70px;animation-delay:.6s}.stk.s4 .stk-r{-webkit-transform:rotate(8deg);transform:rotate(8deg)}
.stk.s5{left:27%;top:-2%;width:48px;animation-delay:.75s}.stk.s5 .stk-r{-webkit-transform:rotate(6deg);transform:rotate(6deg)}
.stk.s6{right:27%;bottom:-3%;width:54px;animation-delay:.9s}.stk.s6 .stk-r{-webkit-transform:rotate(-6deg);transform:rotate(-6deg)}
.stk.s7{right:24%;top:3%;width:46px;animation-delay:1.05s}.stk.s7 .stk-r{-webkit-transform:rotate(14deg);transform:rotate(14deg)}
.stk.s2 img{animation-delay:-1.2s}.stk.s3 img{animation-delay:-2.4s}.stk.s4 img{animation-delay:-3.1s}
.stk.s5 img{animation-delay:-4s}.stk.s6 img{animation-delay:-4.8s}.stk.s7 img{animation-delay:-5.5s}
@keyframes floaty{0%,100%{transform:translateY(0)}50%{transform:translateY(-9px)}}
@keyframes stkIn{from{opacity:0;-webkit-transform:translateY(-60px) scale(.4);transform:translateY(-60px) scale(.4)}to{opacity:1;-webkit-transform:none;transform:none}}
.lh-word{margin:6px 0 4px;font-size:46px;font-weight:800;letter-spacing:-.04em;line-height:1}
.lh-tag{margin:0 auto;color:var(--text2);font-size:18px;font-weight:700;max-width:280px;line-height:1.3}
.login-card{margin-top:22px;padding:20px;box-shadow:var(--shadow)}
.remember-row{display:flex;align-items:center;margin-top:14px;font-size:14px;font-weight:700;color:var(--text2);cursor:pointer;user-select:none}
.remember-row input{width:18px;height:18px;accent-color:#FFB800;margin:0 9px 0 2px}
.login-note{text-align:center;color:var(--muted);font-size:12px;font-weight:700;margin:14px 8px 0;line-height:1.5}

/* ---------- Dashboard ---------- */
.hello{display:flex;align-items:center;margin:2px 0 18px}
.hello .dash-greet{flex:1;min-width:0;margin-left:14px}
.dash-greet .hi{font-size:14px;color:var(--text2);font-weight:700;margin:0 0 3px}
.dash-greet .name{font-size:28px;font-weight:800;margin:0;letter-spacing:-.03em;line-height:1.05;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.streak-card{position:relative;overflow:hidden;isolation:isolate;-webkit-transform:translateZ(0);transform:translateZ(0);-webkit-mask-image:-webkit-radial-gradient(white,black);display:flex;align-items:center;justify-content:space-between;
  padding:20px 22px;margin-bottom:12px;border-radius:32px;color:var(--on-accent);
  background:linear-gradient(135deg,#FFCB3D 0%,#FFB800 60%,#FFA800 100%);box-shadow:0 14px 36px rgba(var(--accent-rgb),.4)}
.streak-card .sc-label{font-size:12px;font-weight:800;text-transform:uppercase;letter-spacing:.7px;opacity:.7}
.streak-card .sc-num{font-size:54px;font-weight:800;line-height:1;letter-spacing:-.04em;margin-top:4px}
.streak-card .sc-num small{font-size:16px;font-weight:800;letter-spacing:0;margin-left:6px;opacity:.65}
.streak-card .sc-img{width:92px;height:auto;margin:-6px -4px -10px 0;-webkit-transform:rotate(10deg);transform:rotate(10deg);
  filter:drop-shadow(0 8px 12px rgba(122,74,0,.35))}
.tiles{display:grid;grid-template-columns:1fr 1fr;grid-gap:12px;gap:12px}
.tile{position:relative;overflow:hidden;text-align:left;border:none;border-radius:30px;padding:16px 16px 18px;
  background:var(--surface);color:var(--text);font-family:inherit;cursor:pointer;transition:transform .15s,box-shadow .2s;
  display:block;width:100%;min-height:168px}
.tile:active{transform:scale(.97)}
.tile img{display:block;height:68px;width:auto;margin:0 0 12px;filter:drop-shadow(0 4px 8px rgba(122,74,0,.22))}
.tile h3{margin:0 0 4px;font-size:18px;font-weight:800;letter-spacing:-.02em}
.tile p{margin:0;font-size:13px;font-weight:700;color:var(--text2);line-height:1.35}
.tile.tile-primary{grid-column:1 / -1;min-height:0;background:var(--field);box-shadow:var(--shadow-sm);
  display:flex;align-items:center;justify-content:space-between;padding:18px 20px}
.tile.tile-primary img{height:86px;margin:-6px -2px -6px 10px;-webkit-transform:rotate(8deg);transform:rotate(8deg)}
.tile.tile-primary h3{font-size:21px}
.tile-cta{display:inline-block;margin-top:12px;padding:9px 18px;border-radius:500px;background:var(--accent);color:var(--on-accent);font-weight:800;font-size:14px}
.contact-card{margin-top:14px}
.contact-card .label-row{font-size:12px;font-weight:800;color:var(--text2);text-transform:uppercase;letter-spacing:.7px;margin-bottom:12px}
.contact-links{display:block}
.contact-link{display:flex;align-items:center;padding:13px 16px;border-radius:20px;background:rgba(var(--fg-rgb),.05);
  color:var(--text);text-decoration:none;font-weight:800;font-size:15px;margin-bottom:8px}
.contact-link:last-child{margin-bottom:0}
.contact-link:active{background:rgba(var(--fg-rgb),.1)}
.contact-link .bi{margin-right:12px;font-size:22px}
.contact-link span{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.contact-link .cl-handle{color:var(--text2);font-weight:700;font-size:13px;margin-left:auto}
.dash-foot{text-align:center;padding:26px 0 6px}
.dash-foot .df-brand{display:inline-flex;align-items:center;font-weight:800;font-size:19px;letter-spacing:-.02em}
.dash-foot .df-brand img{width:26px;height:26px;border-radius:8px;margin-right:8px}
.app-version{text-align:center;color:var(--muted);font-size:12px;font-weight:700;letter-spacing:.02em;padding:8px 0 0}

/* ---------- Settings switches ---------- */
.set-card{background:var(--surface);border-radius:28px;padding:2px 18px;margin-bottom:14px}
.switch-row{display:flex;align-items:center;justify-content:space-between;padding:14px 0;border-bottom:1px solid var(--border)}
.switch-row:last-child{border-bottom:none}
.switch-row .sw-text{font-size:15px;font-weight:800;line-height:1.3;padding-right:14px}
.switch-row .sw-sub{font-size:12px;color:var(--text2);font-weight:700;margin-top:3px;line-height:1.35}
.switch{position:relative;width:52px;height:32px;flex-shrink:0;display:inline-block}
.switch input{position:absolute;opacity:0;width:52px;height:32px;margin:0;z-index:2;cursor:pointer}
.switch .slider{position:absolute;top:0;left:0;right:0;bottom:0;background:rgba(var(--fg-rgb),.18);border-radius:500px;cursor:pointer;transition:background .2s}
.switch .slider:before{content:'';position:absolute;width:26px;height:26px;left:3px;top:3px;background:#fff;border-radius:50%;
  box-shadow:0 2px 6px rgba(0,0,0,.28);-webkit-transition:-webkit-transform .2s;transition:transform .2s}
.switch input:checked+.slider{background:var(--accent)}
.switch input:checked+.slider:before{-webkit-transform:translateX(20px);transform:translateX(20px)}
.offline-banner{display:none;padding:12px 16px;margin-bottom:12px;border-radius:20px;
  background:rgba(var(--accent-rgb),.2);font-size:13px;font-weight:800;color:var(--text)}
.offline-banner.show{display:block}

/* ---------- Avatar ---------- */
.avatar-wrap{position:relative;flex-shrink:0;overflow:visible}
.avatar-ring{position:absolute;top:0;left:0;width:100%;height:100%}
.avatar-img{position:absolute;border-radius:50%;overflow:hidden;background:var(--surface2)}
.avatar-img img{width:100%;height:100%;object-fit:cover;display:block}
.avatar-badge{position:absolute;bottom:-1px;right:-1px;pointer-events:none}
.fm-contentPunch{-webkit-mask-image:radial-gradient(circle at 100% 100%,transparent 11px,black 12px);
  mask-image:radial-gradient(circle at 100% 100%,transparent 11px,black 12px)}

/* ---------- Moments ---------- */
.moments-head{display:flex;align-items:center;justify-content:space-between;padding:4px 16px 14px}
.mu-bar{display:flex;gap:8px;align-items:center;padding:0 16px 12px}
.mu-btn{display:inline-flex;align-items:center;gap:8px;max-width:100%;min-width:0;border:none;background:var(--field);color:var(--text);font:inherit;font-weight:700;font-size:14px;padding:9px 14px;border-radius:999px;cursor:pointer}
.mu-btn span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:52vw}
.mu-btn.on{background:var(--accent);color:var(--on-accent)}
.mu-stat{flex:1;min-width:0;font-size:12px;color:var(--text2);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.mu-clear{flex:0 0 auto;border:none;background:var(--field);color:var(--text);width:34px;height:34px;border-radius:50%;cursor:pointer;font-size:14px}
.mu-clear.hidden{display:none}
.mu-list{flex:1;overflow-y:auto;display:flex;flex-direction:column;gap:6px;padding:10px 2px 6px;-webkit-overflow-scrolling:touch}
.mu-row{display:flex;align-items:center;gap:12px;border:none;background:var(--field);color:var(--text);font:inherit;padding:8px 12px;border-radius:16px;cursor:pointer;text-align:left;width:100%}
.mu-row.on{box-shadow:0 0 0 2px var(--accent) inset}
.mu-row .nm{font-weight:700;font-size:15px;line-height:1.25}
.mu-row .un{font-size:12px;color:var(--text2)}
.mu-row .ic{width:36px;height:36px;border-radius:50%;display:grid;place-items:center;background:var(--accent);color:var(--on-accent);flex:0 0 36px;font-size:17px}
.mu-row>div:last-child{min-width:0}
@media (min-width:821px){.mu-bar{padding:0 0 14px}.mu-row:hover{filter:brightness(1.06)}}
.moments-head h2{margin:0;font-size:28px;font-weight:800;letter-spacing:-.03em}
.moments-refresh-btn{background:rgba(var(--fg-rgb),.08);border:none;color:var(--text);font-size:17px;width:38px;height:38px;
  cursor:pointer;display:flex;align-items:center;justify-content:center;border-radius:50%;flex-shrink:0}
.moments-refresh-btn:active{background:rgba(var(--fg-rgb),.16)}
.icon-spin{animation:spin .7s linear infinite}
.mv-seg{display:flex;margin-left:auto;margin-right:8px;border-radius:500px;overflow:hidden;background:rgba(var(--fg-rgb),.08);padding:3px}
.mv-seg button{border:none;background:transparent;color:var(--text2);font-family:inherit;font-weight:800;font-size:13px;
  min-width:34px;height:32px;padding:0 10px;cursor:pointer;border-radius:500px;-webkit-appearance:none;appearance:none}
.mv-seg button.active{background:var(--accent);color:var(--on-accent)}
.moments-new-pill{position:fixed;top:calc(68px + env(safe-area-inset-top));left:50%;z-index:85;
  transform:translateX(-50%) translateY(-10px);background:var(--accent);color:var(--on-accent);border:none;border-radius:500px;padding:10px 20px;
  font-family:inherit;font-size:14px;font-weight:800;display:none;align-items:center;cursor:pointer;
  box-shadow:0 8px 24px rgba(var(--accent-rgb),.5);opacity:0;transition:opacity .2s,transform .2s}
.moments-new-pill.show{display:-webkit-box;display:-webkit-flex;display:flex;opacity:1;transform:translateX(-50%) translateY(0)}
.moments-top-btn{position:fixed;right:16px;bottom:calc(var(--nav-h) + 28px + env(safe-area-inset-bottom));z-index:80;
  width:52px;height:52px;border-radius:50%;border:none;background:var(--accent);color:var(--on-accent);
  display:none;align-items:center;justify-content:center;cursor:pointer;padding:0;box-shadow:0 8px 24px rgba(var(--accent-rgb),.5)}
.moments-top-btn.show{display:-webkit-box;display:-webkit-flex;display:flex}
.moments-top-btn:active{-webkit-transform:scale(.92);transform:scale(.92)}
.moments-top-btn i{color:var(--on-accent);pointer-events:none}
.moments-more{text-align:center;padding:16px;color:var(--muted);font-size:13px;font-weight:800}
.feed-skel{padding:12px;display:flex;flex-direction:column;align-items:center}
.feed-skel .skeleton{width:90%;height:0;padding-bottom:90%;border-radius:28px;margin-bottom:10px}
.moments-grid{display:grid;grid-template-columns:repeat(3,1fr);grid-gap:10px;gap:10px;padding:0 14px}
.moments-grid .skeleton{border-radius:22px !important}
.moment-card{position:relative;border-radius:22px;overflow:hidden;background:var(--surface2);cursor:pointer;width:100%;height:0;padding-bottom:100%;
  box-shadow:var(--shadow-sm);transition:transform .15s}
.moment-card:active{transform:scale(.97)}
.moment-card img,.moment-card video{position:absolute;top:0;left:0;width:100%;height:100%;object-fit:cover}
.moment-video-badge{position:absolute;top:50%;left:50%;transform:translate(-50%,-50%);z-index:2;
  width:36px;height:36px;border-radius:50%;background:rgba(0,0,0,.42);-webkit-backdrop-filter:blur(4px);backdrop-filter:blur(4px);
  display:flex;align-items:center;justify-content:center;color:#fff;font-size:16px;pointer-events:none}
.feed-slide .moment-video-badge{width:56px;height:56px;font-size:24px}
.moment-overlay{position:absolute;top:0;left:0;width:100%;height:100%;
  background:linear-gradient(180deg,rgba(0,0,0,.32) 0%,transparent 28%,transparent 58%,rgba(0,0,0,.5) 100%);pointer-events:none}
.moment-top{position:absolute;top:7px;left:7px;right:7px;z-index:3;display:flex;align-items:center;
  background:rgba(0,0,0,.45);-webkit-backdrop-filter:blur(8px);backdrop-filter:blur(8px);
  border-radius:500px;padding:3px 9px 3px 3px;max-width:calc(100% - 14px);color:#fff}
.moment-top .avatar-wrap{margin-right:5px}
.moment-top .mname{font-size:11px;font-weight:800;color:#fff;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0;flex:1}
.moment-top .mtime{font-size:10px;font-weight:700;color:rgba(255,255,255,.75);margin-left:auto;flex-shrink:0;padding-left:6px}
.moments-empty,.friends-empty{text-align:center;padding:56px 20px;color:var(--muted);font-weight:800}
.moments-empty i,.friends-empty i{opacity:.55;margin-bottom:10px;display:inline-block;color:var(--accent-ink)}
.moments-empty-retry{margin-top:14px;padding:10px 22px;border-radius:500px;border:none;
  background:var(--accent);color:var(--on-accent);font-family:inherit;font-size:14px;font-weight:800;cursor:pointer}
.moments-more .moments-empty-retry{background:rgba(var(--fg-rgb),.08);color:var(--text);margin-top:0}

.moments-feed{display:none;overflow-y:auto;-webkit-overflow-scrolling:touch}
.moments-feed .feed-slide{display:block;padding:6px 14px 18px;box-sizing:border-box;text-align:center;max-width:480px;margin-left:auto;margin-right:auto}
.moments-feed .feed-card{position:relative;display:block !important;width:100% !important;max-width:none !important;
  height:0;padding-bottom:100% !important;border-radius:30px;overflow:hidden;background:var(--surface2);box-shadow:var(--shadow)}
.moments-feed .feed-card img,.moments-feed .feed-card video{position:absolute;top:0;left:0;width:100%;height:100%;object-fit:cover}
.moments-feed .feed-meta{width:100% !important;max-width:none !important;margin:12px 0 0 !important;padding:0 6px;text-align:left}
.moments-feed .feed-name{font-size:15px;font-weight:800;display:flex;align-items:center;color:var(--text)}
.moments-feed .feed-name .avatar-wrap{margin-right:10px}
body.mv-grid .moments-grid{display:grid !important}
body.mv-grid .moments-feed{display:none !important}
body.mv-feed .moments-grid{display:none !important}
body.mv-feed .moments-feed{display:block !important}
.moments-grid.cols-2{grid-template-columns:repeat(2,1fr) !important}
.moments-grid.cols-3{grid-template-columns:repeat(3,1fr) !important}
.moments-grid.cols-4{grid-template-columns:repeat(4,1fr) !important}
/* cols-4: tile is narrower, so shrink the pills instead of hiding name/time/caption */
.moments-grid.cols-4 .moment-top{top:5px;left:5px;right:5px;padding:2px 7px 2px 2px;max-width:calc(100% - 10px)}
.moments-grid.cols-4 .moment-top .avatar-wrap{margin-right:3px;transform:scale(.82);transform-origin:left center}
.moments-grid.cols-4 .moment-top .mname{font-size:9.5px}
.moments-grid.cols-4 .moment-top .mtime{font-size:8.5px;padding-left:4px}
.moments-grid.cols-4 .moment-caption{bottom:6px;left:4%;right:4%}
.moments-grid.cols-4 .cap-pill{padding:0}
.moments-grid.cols-4 .cap-clip{font-size:10px;padding:3px 8px}
.moments-grid.cols-4 .cap-ico{margin-right:3px;font-size:1em}
.moments-grid.cols-4 .cap-ico svg{width:1em;height:1em}
.moments-grid.cols-4 .cap-sw{width:11px;height:11px;margin:0 1px}
/* cols-3 on a genuinely narrow window: same light shrink, never a hard hide */
@media (max-width:760px){
  .moments-grid.cols-3 .moment-top .mname{font-size:10px}
  .moments-grid.cols-3 .moment-top .mtime{font-size:9px}
  .moments-grid.cols-3 .cap-clip{font-size:11px;padding:3.5px 9px}
}
@media (max-width:520px){
  .moments-grid{display:none}
  .moments-feed{display:block}
  #page-moments.active{
    position:fixed;left:0;right:0;top:0;bottom:0;max-width:560px;margin:0 auto;
    padding-top:calc(var(--top-h) + 8px + env(safe-area-inset-top));
    padding-bottom:calc(var(--nav-h) + 40px + env(safe-area-inset-bottom));
    overflow-y:auto;-webkit-overflow-scrolling:touch;z-index:40;background:transparent;
  }
  #page-upload.active{padding-bottom:8px}
  .preview-box{max-height:46vh}
}

/* Caption pill: long text scrolls sideways */
.moment-caption{position:absolute;left:6%;right:6%;bottom:12px;z-index:3;text-align:center;pointer-events:none;display:block}
.cap-row{display:flex;gap:8px;align-items:stretch}
.cap-row .input{flex:1;min-width:0}
.cap-open{flex:0 0 auto;width:54px;border:none;border-radius:20px;background:var(--field);color:var(--text);font-size:22px;cursor:pointer}
.cap-open:active{transform:scale(.94)}
.cap-selbar{display:flex;align-items:center;gap:8px;margin-top:10px}
.cap-selbar .cap-static{flex:1;min-width:0}
.cap-selbar button{flex:0 0 auto;border:none;background:var(--field);color:var(--text);border-radius:50%;width:32px;height:32px;cursor:pointer;font-size:14px}
.cap-static{display:flex;justify-content:center}
.cap-static .cap-clip{white-space:normal}
.cap-pill.rich{-webkit-backdrop-filter:none;backdrop-filter:none}
.cap-ico{display:inline-flex;align-items:center;margin-right:6px;font-size:1.08em;line-height:1;vertical-align:middle;font-family:"Apple Color Emoji","Segoe UI Emoji","Noto Color Emoji",sans-serif}
.cap-ico svg{width:1.18em;height:1.18em;display:block;overflow:visible}
.cap-ico-img{width:1.25em;height:1.25em;object-fit:contain;margin-right:6px;vertical-align:middle}
.cap-item,.cap-tabs button,.cap-emoji button{font:inherit}
.cap-top{display:flex;gap:8px}
.cap-top #capSearch{flex:1;min-width:0}
.cap-top .cap-emo-in{flex:0 0 84px;width:84px;text-align:center;padding-left:8px;padding-right:8px}
.cap-sw{display:inline-block;width:17px;height:17px;border-radius:50%;margin:0 2px;vertical-align:-4px;box-shadow:inset 0 1px 1px rgba(255,255,255,.2)}
.cap-sheet{position:fixed;top:0;left:0;right:0;bottom:0;z-index:2000;display:flex;align-items:flex-end;justify-content:center}
.cap-sheet-bg{position:absolute;top:0;left:0;right:0;bottom:0;background:rgba(0,0,0,.55)}
.cap-sheet-body{position:relative;width:100%;max-width:560px;height:84vh;display:flex;flex-direction:column;background:var(--surface);color:var(--text);border-radius:24px 24px 0 0;padding:14px 14px calc(12px + env(safe-area-inset-bottom));box-shadow:0 -10px 40px rgba(0,0,0,.4)}
.cap-sheet-head{display:flex;align-items:center;justify-content:space-between;margin-bottom:10px;font-weight:800;font-size:16px}
.cap-sheet-head button{border:none;background:var(--field);color:var(--text);width:32px;height:32px;border-radius:50%;cursor:pointer}
.cap-emoji{display:flex;gap:4px;overflow-x:auto;padding:8px 0;margin:6px 0 0;-webkit-overflow-scrolling:touch;scrollbar-width:none}
.cap-emoji::-webkit-scrollbar{display:none}
.cap-emoji button{flex:0 0 auto;border:2px solid transparent;background:var(--field);border-radius:12px;width:40px;height:40px;font-size:21px;cursor:pointer;padding:0}
.cap-emoji button.on{border-color:var(--accent)}
.cap-tabs{display:flex;gap:6px;overflow-x:auto;padding:6px 0 8px;scrollbar-width:none}
.cap-tabs::-webkit-scrollbar{display:none}
.cap-tabs button{flex:0 0 auto;border:none;background:var(--field);color:var(--text2);font-family:inherit;font-weight:700;font-size:12.5px;padding:8px 13px;border-radius:999px;cursor:pointer;white-space:nowrap}
.cap-tabs button.on{background:var(--accent);color:var(--on-accent)}
.cap-grid{flex:1;overflow-y:auto;display:flex;flex-direction:row;flex-wrap:wrap;align-content:flex-start;align-items:flex-start;gap:10px;padding:6px 2px 8px;-webkit-overflow-scrolling:touch}
.cap-hint{flex:0 0 100%}
.cap-item{transition:transform .12s,filter .12s;background:#2b2724;border-radius:999px}
.cap-selbar .cap-static{background:#2b2724;border-radius:999px;padding:0;width:fit-content;max-width:100%}
@media (min-width:821px){
  .cap-sheet{align-items:center}
  .cap-sheet-body{height:min(78vh,720px);max-width:780px;border-radius:24px;padding:18px 18px 16px}
  .cap-emoji{flex-wrap:wrap;overflow-x:hidden;overflow-y:auto;max-height:100px}
  .cap-tabs{flex-wrap:wrap;overflow:visible}
  .cap-item:hover{transform:translateY(-1px);filter:brightness(1.08)}
  .cap-emoji button:hover,.cap-tabs button:hover{filter:brightness(1.15)}
}
.cap-item{border:none;background:none;padding:0;cursor:pointer;max-width:100%;text-align:left}
.cap-item .cap-pill{max-width:100%}
.cap-item:active{transform:scale(.97)}
.cap-empty{color:var(--text2);font-size:13px;padding:20px 4px}
.cap-hint{color:var(--text2);font-size:12px;margin:2px 4px 0}
.moment-caption{display:flex;flex-direction:column;align-items:center;gap:6px}
.moment-caption .cap-pill{max-width:100%}

.cap-pill{display:inline-block;max-width:100%;vertical-align:bottom;background:rgba(0,0,0,.5);border-radius:500px;
  -webkit-backdrop-filter:blur(8px);backdrop-filter:blur(8px)}
.cap-clip{overflow:hidden;margin:0 16px;padding:8px 0;white-space:nowrap;font-size:13px;font-weight:800;line-height:1.35;color:#fff;text-align:left}
.cap-in{display:inline-block}
.cap-clip.marq{-webkit-mask-image:linear-gradient(90deg,transparent 0,#000 12px,#000 calc(100% - 12px),transparent 100%);
  mask-image:linear-gradient(90deg,transparent 0,#000 12px,#000 calc(100% - 12px),transparent 100%)}
.cap-clip.marq .cap-in{padding-right:36px}
.cap-track{display:inline-block;white-space:nowrap;will-change:transform;-webkit-animation:capMarq 10s linear 1s infinite;animation:capMarq 10s linear 1s infinite}
@-webkit-keyframes capMarq{from{-webkit-transform:translate3d(0,0,0)}to{-webkit-transform:translate3d(-50%,0,0)}}
@keyframes capMarq{from{transform:translate3d(0,0,0)}to{transform:translate3d(-50%,0,0)}}
@media (prefers-reduced-motion:reduce){
  .cap-track{display:inline;-webkit-animation:none;animation:none}
  .cap-clip.marq{-webkit-mask-image:none;mask-image:none;text-overflow:ellipsis}
  .cap-clip.marq .cap-in{display:inline;padding:0}
  .cap-track .cap-in + .cap-in{display:none}
  .stk img,.lh-icon{animation:none}
}

/* ---------- Fullscreen viewer + side panel (always dark) ---------- */
.viewer{position:fixed;top:0;left:0;right:0;bottom:0;background:#000;z-index:10000;display:none;flex-direction:row}
.viewer.open,.viewer:not(.hidden){display:flex}
.viewer-main{position:relative;flex:1 1 auto;min-width:0;min-height:0;background:#000;overflow:hidden}
.viewer-media{position:absolute;top:0;left:0;width:100%;height:100%;object-fit:contain;background:#000}
.viewer-head{position:absolute;top:0;left:0;right:0;z-index:3;display:flex;align-items:center;
  padding:calc(16px + env(safe-area-inset-top)) 16px 30px;background:linear-gradient(180deg,rgba(0,0,0,.7),transparent);pointer-events:none}
.viewer-head > *{pointer-events:auto}
.viewer-close{margin-left:auto;width:40px;height:40px;border-radius:50%;background:rgba(255,255,255,.18);
  -webkit-backdrop-filter:blur(8px);backdrop-filter:blur(8px);border:none;color:#fff;font-size:18px;cursor:pointer;display:flex;align-items:center;justify-content:center}
.viewer-caption{position:absolute;bottom:24px;left:16px;right:16px;z-index:2;background:rgba(0,0,0,.55);
  -webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px);border-radius:22px;padding:13px 18px;font-size:15px;font-weight:800;
  text-align:center;white-space:normal;word-break:break-word;line-height:1.4;max-height:30vh;overflow-y:auto;color:#fff}
.viewer-error{position:absolute;top:50%;left:0;right:0;transform:translateY(-50%)}
.viewer-side{flex:0 0 360px;width:360px;max-width:42vw;display:flex;flex-direction:column;min-height:0;background:var(--surface);
  border-left:1px solid var(--border);padding-bottom:env(safe-area-inset-bottom);z-index:4}
.vs-head{display:flex;align-items:center;justify-content:space-between;flex-shrink:0;
  padding:calc(16px + env(safe-area-inset-top)) 18px 14px;border-bottom:1px solid var(--border);cursor:default}
.vs-title{display:flex;align-items:center;font-weight:800;font-size:17px;min-width:0;color:var(--text)}
.vs-title .bi{color:var(--accent);margin-right:8px;font-size:18px}
.vs-meta{display:flex;align-items:center;flex-shrink:0;margin-left:10px}
.vs-chip{background:rgba(255,255,255,.1);border-radius:500px;padding:3px 10px;font-size:12px;font-weight:800;margin-left:6px;color:var(--text)}
.vs-chev{display:none;margin-left:10px;font-size:16px;color:var(--text2);transition:transform .2s}
.viewer-side .viewer-list{flex:1 1 auto;min-height:0;overflow-y:auto;-webkit-overflow-scrolling:touch;padding:4px 18px 18px}
.viewer-side .viewer-reaction{font-size:20px}
.vs-retry{margin-top:8px;padding:8px 18px;border-radius:500px;border:none;background:var(--accent);color:var(--on-accent);
  font-family:inherit;font-weight:800;font-size:13px;cursor:pointer}
.viewer-list{overflow-y:auto;padding:4px 18px 18px}
.viewer-row{display:flex;align-items:center;padding:10px 0;border-bottom:1px solid var(--border)}
.viewer-row:last-child{border-bottom:none}
.viewer-row .avatar-wrap{margin-right:12px;flex:0 0 auto}
.viewer-info{flex:1 1 auto;min-width:0}
.viewer-name{font-weight:800;font-size:15px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;color:var(--text)}
.viewer-user{font-size:12px;color:var(--text2);font-weight:700}
.viewer-reaction{font-size:18px;margin-right:10px}
.viewer-time{font-size:12px;color:var(--text2);flex:0 0 auto;font-weight:700}
.viewer-time.mtime{margin-left:0}
@media (max-width:768px){
  .viewer{flex-direction:column}
  .viewer-side{flex:0 0 auto;width:100%;max-width:none;max-height:46vh;border-left:none;border-top:1px solid var(--border);
    border-radius:28px 28px 0 0;box-shadow:0 -8px 30px rgba(0,0,0,.5)}
  .vs-head{padding:16px 18px 12px;cursor:pointer;position:relative}
  .vs-head:before{content:'';position:absolute;top:6px;left:50%;margin-left:-18px;width:36px;height:4px;border-radius:4px;background:rgba(255,255,255,.22)}
  .vs-chev{display:inline-block}
  .viewer-side.collapsed .viewer-list{display:none}
  .viewer-side.collapsed .vs-chev{transform:rotate(180deg)}
}
@media (max-width:900px) and (orientation:landscape) and (min-width:769px){
  .viewer-side{flex-basis:300px;width:300px}
}

/* ---------- Friends ---------- */
.fa-card{background:var(--surface);border-radius:28px;padding:6px 16px 14px;margin:4px 0 14px}
.fa-tabs{display:flex;margin:8px 0 4px;background:rgba(var(--fg-rgb),.07);border-radius:500px;padding:3px}
.fa-tabs button{flex:1;background:none;border:none;border-radius:500px;color:var(--text2);
  font-family:inherit;font-weight:800;font-size:13px;padding:10px 4px;cursor:pointer;-webkit-appearance:none}
.fa-tabs button.active{background:var(--accent);color:var(--on-accent)}
.fa-count{display:inline-block;min-width:20px;margin-left:6px;padding:1px 7px;border-radius:500px;background:rgba(var(--fg-rgb),.12);font-size:11px;font-weight:800}
.fa-tabs button.active .fa-count{background:rgba(26,18,0,.18)}
.fa-sum{font-size:13px;color:var(--text2);font-weight:700;padding:12px 2px 2px}
.fa-sum b{color:var(--accent-ink)}
.fa-list{max-height:380px;overflow-y:auto;-webkit-overflow-scrolling:touch}
.fa-time{flex-shrink:0;margin-left:10px;font-size:12px;font-weight:800;color:var(--text2);text-align:right}
.fa-tag{display:inline-block;margin-left:6px;padding:2px 8px;border-radius:500px;font-size:10px;font-weight:800;background:rgba(var(--accent-rgb),.25);color:var(--text)}
.fa-empty{text-align:center;color:var(--muted);font-size:14px;font-weight:800;padding:24px 8px}
.fa-foot{font-size:11.5px;color:var(--muted);font-weight:700;line-height:1.5;padding:10px 2px 0}
.fa-foot a{color:var(--accent-ink)}
.friends-count{font-size:14px;color:var(--text2);font-weight:800;margin:2px 4px 12px}
.friends-count b{color:var(--accent-ink)}
#friendsList{background:var(--surface);border-radius:28px;padding:2px 16px}
#friendsList:empty{display:none}
.friend-row{display:flex;align-items:center;padding:13px 0;border-bottom:1px solid var(--border)}
.friend-row:last-child{border-bottom:none}
.friend-row .avatar-wrap{margin-right:14px}
.friend-info{min-width:0;flex:1}
.friend-name{font-weight:800;font-size:17px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;letter-spacing:-.01em}
.friend-user{font-size:13px;color:var(--text2);font-weight:700;margin-top:2px}
.friend-streak{margin-left:auto;flex-shrink:0;font-size:14px;font-weight:800;color:var(--accent-ink);display:flex;align-items:center}
.people-search{display:flex;margin:0 0 12px}
.people-search .input{flex:1 1 auto;min-width:0}
.people-go{width:52px;flex:0 0 52px;margin-left:8px;padding:0;display:flex;align-items:center;justify-content:center;font-size:19px;border-radius:50%;height:52px}
.people-msg{font-size:13px;color:var(--text2);padding:8px 4px;font-weight:700}
.people-msg a{color:var(--accent-ink)}
.person-card{display:flex;align-items:center;flex-wrap:wrap;padding:13px 14px;margin-bottom:10px;background:var(--surface);border-radius:26px}
.person-card .avatar-wrap{margin-right:12px;flex:0 0 auto}
.person-info{flex:1 1 120px;min-width:0}
.person-name{font-weight:800;font-size:16px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.person-user{font-size:12.5px;color:var(--text2);font-weight:700}
.person-actions{flex:0 0 auto;display:flex;flex-direction:column;align-items:flex-end;margin-left:8px}
.p-btn{border:none;border-radius:500px;padding:10px 17px;font-family:inherit;font-weight:800;font-size:13px;cursor:pointer;background:var(--accent);color:var(--on-accent)}
.p-btn.ghost{background:rgba(var(--fg-rgb),.1);color:var(--text)}
.p-btn:disabled{opacity:.5}
.p-row{display:flex;margin-top:6px}
.p-row .p-btn + .p-btn{margin-left:6px}
.p-share{font-size:12px;color:var(--text2);display:flex;align-items:center;font-weight:700}
.p-share input{margin-right:6px;accent-color:#FFB800}
.p-tag{font-size:12px;font-weight:800;color:var(--text2);padding:8px 4px}
.req-head{font-size:13px;font-weight:800;color:var(--text2);margin:16px 4px 8px}
.req-head b{color:var(--accent-ink)}
.person-slots{font-size:12px;font-weight:800;color:var(--accent-ink);margin-top:2px}
.person-slots.full{color:var(--danger)}
.p-adv{margin:10px 4px 6px;font-size:13px;color:var(--text2)}
.p-adv summary{cursor:pointer;font-weight:800}
.p-adv summary span{font-weight:700;margin-left:6px;color:var(--accent-ink)}
.p-adv-body{display:flex;margin-top:8px}
.p-adv-body .input{flex:1 1 auto;min-width:0;margin-right:8px}

/* ---------- Upload ---------- */
.preview-box{width:100%;height:0;padding-bottom:100%;background:var(--surface);border-radius:32px;overflow:hidden;position:relative;
  box-shadow:inset 0 0 0 2.5px rgba(var(--accent-rgb),.55);cursor:pointer}
.preview-box img,.preview-box video{position:absolute;top:0;left:0;width:100%;height:100%;object-fit:cover}
.preview-hint{position:absolute;top:50%;left:0;right:0;-webkit-transform:translateY(-50%);transform:translateY(-50%);
  text-align:center;color:var(--text2);font-weight:800;font-size:14px;padding:0 20px;line-height:1.5}
.preview-box .preview-hint .ph-img{position:static;top:auto;left:auto;width:84px;height:auto;object-fit:contain;display:block;margin:0 auto 10px;filter:drop-shadow(0 6px 10px rgba(122,74,0,.25))}
.preview-hint i{opacity:.6;margin-bottom:10px;display:inline-block}
.pb-queue-btn{position:absolute;top:12px;right:12px;z-index:5;width:38px;height:38px;border-radius:50%;
  background:rgba(0,0,0,.5);border:none;color:#fff;display:flex;align-items:center;justify-content:center;font-size:16px;cursor:pointer;
  -webkit-backdrop-filter:blur(6px);backdrop-filter:blur(6px)}
#fileInput,#cameraInput{position:absolute;width:1px;height:1px;opacity:0;overflow:hidden;clip:rect(0,0,0,0)}
.upload-actions{display:flex;flex-wrap:wrap;margin:12px -4px 0}
.upload-actions .btn-ghost{flex:1 1 auto;min-width:0;font-size:14px;padding:12px 8px;margin:0 4px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.upload-actions .btn-ghost.icon-only{flex:0 0 auto;width:50px;padding:12px 0;text-align:center}
.send-row{margin-top:16px}
.queue-box{margin-top:14px;border-radius:28px;background:var(--surface);overflow:hidden}
.queue-box .qb-head{display:flex;align-items:center;justify-content:space-between;padding:13px 18px;border-bottom:1px solid var(--border);
  font-size:12px;font-weight:800;color:var(--text2);text-transform:uppercase;letter-spacing:.6px}
.queue-item{display:flex;align-items:center;padding:12px 18px;border-bottom:1px solid var(--border)}
.queue-item:last-child{border-bottom:none}
.queue-item img{width:48px;height:48px;border-radius:14px;object-fit:cover;background:var(--surface2);flex-shrink:0;margin-right:12px}
.queue-item .qi-info{min-width:0;flex:1}
.queue-item .qi-title{font-size:14px;font-weight:800;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.queue-item .qi-status{font-size:12px;font-weight:800;color:var(--text2);margin-top:2px}
.queue-item .qi-status.pending{color:var(--accent-ink)}
.queue-item .qi-status.uploading{color:var(--info)}
.queue-item .qi-status.error{color:var(--danger)}
.queue-item .qi-status.done{color:var(--ok)}
.queue-item .qi-del{flex-shrink:0;margin-left:10px;width:34px;height:34px;border-radius:50%;border:none;background:rgba(var(--fg-rgb),.08);
  color:var(--text2);font-size:18px;line-height:1;display:flex;align-items:center;justify-content:center;cursor:pointer;padding:0}
.queue-item .qi-del:active{background:rgba(229,72,77,.2);color:var(--danger)}
.queue-item .qi-del:disabled{opacity:.4;pointer-events:none}

/* ---------- Live camera: dark capture panel ---------- */
.live-cam{width:100%;margin:0 0 4px;background:#0B0B0B;border-radius:32px;overflow:hidden;padding-bottom:14px;box-shadow:var(--shadow)}
.lc-frame{width:100%;position:relative;overflow:hidden;background:#0a0a0a;-webkit-transform:translateZ(0);transform:translateZ(0);height:0;padding-bottom:100%}
.lc-frame.sized{height:auto;padding-bottom:0}
.lc-frame video{position:absolute;top:0;left:0;right:0;bottom:0;width:100%;height:100%;max-width:none;max-height:none;
  object-fit:cover;-webkit-object-fit:cover;object-position:center center;display:block;background:#0a0a0a;-webkit-transform:translateZ(0)}
.lc-frame video.mirrored{-webkit-transform:scaleX(-1) translateZ(0);transform:scaleX(-1) translateZ(0)}
.lc-hint{position:absolute;top:50%;left:0;right:0;-webkit-transform:translateY(-50%);transform:translateY(-50%);text-align:center;color:rgba(255,255,255,.7);font-weight:800;font-size:14px;padding:0 20px;z-index:2}
.lc-hint .spinner{margin-bottom:8px}
.lc-flash-btn{position:absolute;top:14px;right:14px;z-index:3;width:40px;height:40px;border-radius:50%;background:rgba(0,0,0,.38);border:none;color:#fff;
  display:flex;align-items:center;justify-content:center;cursor:pointer;-webkit-appearance:none;-webkit-backdrop-filter:blur(8px);backdrop-filter:blur(8px);font-size:16px;
  transition:background .15s,color .15s,transform .1s}
.lc-flash-btn.on{color:#1A1200;background:var(--accent)}
.lc-flash-btn:active{-webkit-transform:scale(.92);transform:scale(.92)}
.lc-flash-btn.hidden{display:none}
.lc-flash-overlay{position:absolute;top:0;left:0;right:0;bottom:0;background:#fff;opacity:0;pointer-events:none;z-index:4}
.lc-flash-overlay.fire{opacity:.85;transition:opacity .12s ease-out}
.lc-zoom-row{position:absolute;left:0;right:0;bottom:14px;z-index:3;display:none;align-items:center;justify-content:center;pointer-events:none}
.lc-zoom-row.show{display:-webkit-box;display:-webkit-flex;display:flex}
.lc-zoom-row > * + *{margin-left:8px}
.lc-zoom-btn{pointer-events:auto;-webkit-appearance:none;border:none;cursor:pointer;background:rgba(0,0,0,.48);color:#fff;font-family:inherit;font-size:12px;font-weight:800;
  min-width:40px;height:32px;border-radius:500px;padding:0 12px;display:flex;align-items:center;justify-content:center;
  transition:background .15s,color .15s,transform .1s;-webkit-backdrop-filter:blur(8px);backdrop-filter:blur(8px)}
.lc-zoom-btn.active{background:var(--accent);color:#1A1200}
.lc-zoom-btn:active{-webkit-transform:scale(.92);transform:scale(.92)}
.lc-focus-ring{position:absolute;width:72px;height:72px;margin:-36px 0 0 -36px;z-index:5;border:2px solid #ffd60a;border-radius:6px;pointer-events:none;opacity:0;transform:scale(1.25);
  box-shadow:0 0 0 1px rgba(0,0,0,.35),0 0 12px rgba(255,214,10,.35)}
.lc-focus-ring.pulse{animation:lcFocusPulse .7s cubic-bezier(.2,.8,.3,1) forwards}
@keyframes lcFocusPulse{0%{opacity:0;transform:scale(1.25)}12%{opacity:1;transform:scale(1)}80%{opacity:1;transform:scale(1)}100%{opacity:0;transform:scale(1)}}
.lc-exposure-col{display:none !important}
.lc-bar{display:grid;grid-template-columns:1fr auto 1fr;align-items:center;padding:16px 20px 4px}
.lc-bar .lc-side:first-child{justify-self:start}
.lc-bar .lc-side:last-child,.lc-bar .lc-side.flip{justify-self:end}
.lc-side{width:46px;height:46px;border-radius:50%;background:rgba(255,255,255,.12);border:none;color:#fff;display:flex;align-items:center;justify-content:center;
  cursor:pointer;-webkit-appearance:none;flex-shrink:0;font-size:18px;transition:background .15s,transform .1s}
.lc-side:active{-webkit-transform:scale(.9);transform:scale(.9);background:rgba(255,255,255,.22)}
.lc-side.spacer{visibility:hidden;pointer-events:none}
.lc-shutter{width:78px;height:78px;border-radius:50%;border:4px solid #fff;background:transparent;padding:5px;cursor:pointer;-webkit-appearance:none;flex-shrink:0;justify-self:center;
  display:flex;align-items:center;justify-content:center;transition:transform .12s,opacity .12s;box-sizing:border-box}
.lc-shutter span{display:block;width:100%;height:100%;border-radius:50%;background:#fff;transition:background .15s,border-radius .18s,width .15s,height .15s}
.lc-shutter:active{-webkit-transform:scale(.92);transform:scale(.92)}
.lc-shutter:disabled{opacity:.45}
.lc-shutter.recording{border-color:#ff3b30}
.lc-shutter.recording span{border-radius:8px;width:42%;height:42%;background:#ff3b30}
.lc-mode-row{display:flex;align-items:center;justify-content:center;padding:12px 0 0}
.lc-mode-row > * + *{margin-left:24px}
.lc-mode-row.hidden{display:none}
.lc-mode-btn{background:none;border:none;cursor:pointer;color:rgba(255,255,255,.5);font-family:inherit;font-size:13px;font-weight:800;letter-spacing:.05em;text-transform:uppercase;
  padding:4px 2px;border-bottom:2px solid transparent;transition:color .15s,border-color .15s}
.lc-mode-btn.active{color:var(--accent);border-color:var(--accent)}
.lc-record-time{position:absolute;top:14px;left:50%;transform:translateX(-50%);z-index:4;display:none;align-items:center;background:rgba(0,0,0,.55);color:#fff;
  font-size:13px;font-weight:800;padding:5px 12px;border-radius:999px}
.lc-record-time.show{display:-webkit-box;display:-webkit-flex;display:flex}
.lc-record-dot{width:8px;height:8px;border-radius:50%;background:#ff3b30;margin-right:6px;animation:lcRecDot 1s infinite}
@keyframes lcRecDot{0%,100%{opacity:1}50%{opacity:.25}}

/* ---------- Crop stages (dark) ---------- */
.crop-stage{position:fixed !important;top:0;left:0;right:0;bottom:0;width:100%;height:100%;background:#000;z-index:9999;display:none;flex-direction:column}
.crop-stage.open{display:-webkit-flex !important;display:flex !important}
.crop-header{flex-shrink:0;padding:calc(18px + env(safe-area-inset-top)) 16px 12px;display:flex;align-items:center;justify-content:space-between;background:#000}
.crop-header span{font-weight:800;font-size:16px;color:#fff}
.crop-header button{background:none;border:none;color:var(--accent);font-family:inherit;font-weight:800;font-size:16px;cursor:pointer;padding:8px 10px}
.crop-header button.cancel{color:rgba(255,255,255,.62)}
.crop-area{flex:1;min-height:0;overflow:hidden;background:#000;position:relative}
.crop-area img{display:block;max-width:100%}
.cropper-container{max-height:100% !important}
.cropper-view-box,.cropper-face{border-radius:0}
.cropper-point{background:var(--accent);width:9px;height:9px}
.cropper-line{background:var(--accent)}
.fit-seg{display:flex;gap:6px;justify-content:center;margin-bottom:10px}
.fit-seg button{flex:1;max-width:130px;border:1px solid rgba(255,255,255,.18);background:rgba(255,255,255,.08);color:rgba(255,255,255,.78);font-family:inherit;font-weight:700;font-size:13px;padding:9px 6px;border-radius:12px;cursor:pointer}
.fit-seg button.on{background:var(--accent);border-color:var(--accent);color:#fff}
.fit-preview{display:none;position:absolute;top:0;bottom:0;left:0;right:0;margin:auto;border-radius:6px;box-shadow:0 0 0 1px rgba(255,255,255,.12)}
.crop-footer{flex-shrink:0;padding:12px 16px calc(20px + env(safe-area-inset-bottom));background:#000}
.vcrop-area{flex:1;min-height:0;position:relative;background:#000;display:flex;align-items:center;justify-content:center;overflow:hidden}
.vcrop-area video{position:absolute;top:0;left:0;width:100%;height:100%;max-width:none;max-height:none;object-fit:contain;background:#000;display:block}
.vcrop-box{position:absolute;border:2px solid var(--accent);border-radius:6px;box-shadow:0 0 0 9999px rgba(0,0,0,.62);touch-action:none;cursor:move;box-sizing:border-box}
.vcrop-box::before{content:'';position:absolute;top:0;left:0;right:0;bottom:0;border:1px solid rgba(255,255,255,.35);pointer-events:none}

/* ---------- Video speed ---------- */
.video-crop-row{margin-top:14px;background:var(--surface);border-radius:28px;padding:14px 18px 16px}
.speed-head{display:flex;align-items:center;justify-content:space-between;margin:0 0 10px}
.speed-head .label{margin:0}
.speed-value{font-size:16px;font-weight:800;color:var(--accent-ink);letter-spacing:.02em;min-width:3.2em;text-align:right}
.speed-seg{display:flex;width:100%;border-radius:500px;overflow:hidden;background:rgba(var(--fg-rgb),.07);padding:3px;margin-bottom:12px}
.speed-chip{flex:1 1 0;min-width:0;border:none;border-radius:500px;background:transparent;color:var(--text2);padding:10px 2px;font-size:13px;font-weight:800;
  font-family:inherit;cursor:pointer;-webkit-appearance:none;appearance:none;line-height:1.1}
.speed-chip.active{background:var(--accent);color:var(--on-accent)}
.speed-chip:active{opacity:.85}
.speed-range-wrap{padding:0 2px 2px}
.speed-range{-webkit-appearance:none;appearance:none;width:100%;height:30px;background:transparent;margin:0;padding:0;touch-action:none}
.speed-range:focus{outline:none}
.speed-range::-webkit-slider-runnable-track{height:8px;border-radius:500px;background:rgba(var(--fg-rgb),.14)}
.speed-range::-webkit-slider-thumb{-webkit-appearance:none;appearance:none;width:26px;height:26px;border-radius:50%;background:var(--accent);
  border:3px solid #fff;box-shadow:0 2px 8px rgba(0,0,0,.3);margin-top:-9px;cursor:pointer}
.speed-range::-moz-range-track{height:8px;border-radius:500px;background:rgba(var(--fg-rgb),.14);border:none}
.speed-range::-moz-range-thumb{width:22px;height:22px;border-radius:50%;background:var(--accent);border:3px solid #fff;box-shadow:0 2px 8px rgba(0,0,0,.3);cursor:pointer}
.speed-range-ends{display:flex;justify-content:space-between;font-size:11px;font-weight:800;color:var(--muted);margin-top:2px}
.speed-hint{font-size:12px;color:var(--text2);font-weight:700;margin:8px 2px 0;line-height:1.4}
.speed-busy{display:flex;align-items:center;margin-top:10px;padding:11px 14px;border-radius:18px;background:rgba(var(--accent-rgb),.2);font-size:13px;font-weight:800;color:var(--text)}
.speed-busy .spinner{margin-right:8px}
.speed-busy.hidden{display:none}
.noUi-target{background:rgba(var(--fg-rgb),.1);border-radius:500px;border:none;box-shadow:none;height:6px}
.noUi-connect{background:var(--accent)}
.noUi-handle{width:22px !important;height:22px !important;border-radius:50%;background:var(--accent);border:3px solid #fff;box-shadow:0 1px 4px rgba(0,0,0,.4);top:-9px !important;right:-11px !important;cursor:grab}
.noUi-handle::before,.noUi-handle::after{display:none}
.noUi-tooltip{background:var(--surface2);color:var(--text);border:none;font-size:12px;font-weight:800;border-radius:10px;padding:2px 8px}

/* ---------- Floating nav ---------- */
.nav{position:fixed;left:50%;bottom:calc(10px + env(safe-area-inset-bottom));-webkit-transform:translateX(-50%);transform:translateX(-50%);
  width:calc(100% - 24px);max-width:520px;background:var(--glass);
  -webkit-backdrop-filter:blur(22px) saturate(1.6);backdrop-filter:blur(22px) saturate(1.6);
  border-radius:500px;box-shadow:var(--shadow),inset 0 0 0 1px var(--border);
  display:flex;justify-content:space-between;padding:6px;z-index:60}
.nav button{flex:1 1 0;min-width:0;background:none;border:none;border-radius:500px;font-family:inherit;font-size:10.5px;font-weight:800;color:var(--muted);
  display:flex;flex-direction:column;align-items:center;cursor:pointer;padding:8px 2px 7px;transition:background .2s,color .2s}
.nav button i{font-size:20px;line-height:1;margin-bottom:4px}
.nav button.active{background:rgba(var(--accent-rgb),.24);color:var(--text)}
.nav button.active i{color:var(--accent-ink)}
.nav button:active{-webkit-transform:scale(.95);transform:scale(.95)}

/* ---------- Toast / spinner / skeleton / progress ---------- */
.toast{position:fixed;bottom:calc(var(--nav-h) + 30px + env(safe-area-inset-bottom));left:50%;transform:translateX(-50%) translateY(20px);
  background:var(--text);color:var(--bg);padding:12px 22px;border-radius:500px;font-size:14px;font-weight:800;opacity:0;
  transition:all .25s;z-index:300;white-space:nowrap;max-width:88vw;overflow:hidden;text-overflow:ellipsis;box-shadow:var(--shadow)}
.toast.show{opacity:1;transform:translateX(-50%) translateY(0)}
.spinner{width:18px;height:18px;border:2.5px solid rgba(26,18,0,.22);border-top-color:rgba(26,18,0,.8);border-radius:50%;animation:spin .7s linear infinite;display:inline-block;vertical-align:-3px}
.spinner.light{border:2.5px solid rgba(var(--fg-rgb),.14);border-top-color:var(--accent-ink)}
.lc-hint .spinner.light,.crop-header .spinner.light{border-color:rgba(255,255,255,.2);border-top-color:var(--accent)}
@keyframes spin{to{transform:rotate(360deg)}}
.skeleton{border-radius:20px;background:linear-gradient(90deg,rgba(var(--fg-rgb),.06) 25%,rgba(var(--fg-rgb),.12) 50%,rgba(var(--fg-rgb),.06) 75%);
  background-size:200% 100%;animation:shimmer 1.3s infinite}
@keyframes shimmer{0%{background-position:200% 0}100%{background-position:-200% 0}}
.progress-pill{position:fixed;left:50%;bottom:calc(var(--nav-h) + 26px + env(safe-area-inset-bottom));z-index:90;
  -webkit-transform:translateX(-50%) translateY(12px);transform:translateX(-50%) translateY(12px);
  background:var(--glass);-webkit-backdrop-filter:blur(18px);backdrop-filter:blur(18px);color:var(--text);
  border-radius:500px;padding:10px 18px 10px 14px;font-size:13px;font-weight:800;display:none;align-items:center;
  box-shadow:var(--shadow),inset 0 0 0 1px rgba(var(--accent-rgb),.5);max-width:92vw;white-space:nowrap;opacity:0;
  transition:opacity .2s,-webkit-transform .2s,transform .2s;pointer-events:none}
.progress-pill.show{display:-webkit-box;display:-webkit-flex;display:flex;opacity:1;-webkit-transform:translateX(-50%) translateY(0);transform:translateX(-50%) translateY(0)}
.progress-pill .pp-spin{width:15px;height:15px;border:2.5px solid rgba(var(--accent-rgb),.3);border-top-color:var(--accent);border-radius:50%;
  -webkit-animation:spin .7s linear infinite;animation:spin .7s linear infinite;margin-right:10px;flex-shrink:0}
.progress-pill .pp-text{overflow:hidden;text-overflow:ellipsis;min-width:0}
.progress-pill .pp-bar{display:block;height:4px;background:rgba(var(--fg-rgb),.12);border-radius:2px;margin-top:6px;overflow:hidden}
.progress-pill .pp-bar > i{display:block;height:100%;width:0%;background:var(--accent);border-radius:2px;-webkit-transition:width .25s ease;transition:width .25s ease}
@media (max-width:520px){ .progress-pill{font-size:12.5px;padding:9px 16px 9px 12px} }
@media (max-width:375px){
  .page.active{animation:none}
  .skeleton{animation:none}
  .stk img{animation:none}
}

/* ================= RESPONSIVE (desktop layout) + MOTION ================= */
.topbar.scrolled{box-shadow:0 8px 30px rgba(122,74,0,.12)}
.nav{overflow:visible}
.nav-ind{position:absolute;top:0;left:0;width:0;height:0;border-radius:500px;background:rgba(var(--accent-rgb),.28);opacity:0;z-index:0;pointer-events:none;
  transition:transform .5s cubic-bezier(.3,1.35,.5,1),width .5s cubic-bezier(.3,1.35,.5,1),height .3s,opacity .2s}
.nav.has-ind button{position:relative;z-index:1}
.nav.has-ind button.active{background:none}
.nav button i{transition:transform .4s cubic-bezier(.3,1.6,.5,1)}
.nav button.active i{-webkit-transform:translateY(-1px) scale(1.12);transform:translateY(-1px) scale(1.12)}

/* staggered spring entrance for page content */
#page-dash.active > *:not(.tiles),#page-upload.active > *,#page-friends.active > *,#page-login.active > *,
#page-dash.active .tile{animation:rise .7s cubic-bezier(.22,1,.36,1) backwards}
@keyframes rise{from{opacity:0;-webkit-transform:translateY(26px) scale(.98);transform:translateY(26px) scale(.98)}to{opacity:1;-webkit-transform:none;transform:none}}
.page.active > *:nth-child(2){animation-delay:.06s}.page.active > *:nth-child(3){animation-delay:.12s}
.page.active > *:nth-child(4){animation-delay:.18s}.page.active > *:nth-child(5){animation-delay:.24s}
.page.active > *:nth-child(6){animation-delay:.3s}.page.active > *:nth-child(n+7){animation-delay:.36s}
#page-dash.active .tile:nth-child(1){animation-delay:.2s}#page-dash.active .tile:nth-child(2){animation-delay:.28s}#page-dash.active .tile:nth-child(3){animation-delay:.36s}
/* cards pop in as they are rendered */
.moment-card,.feed-slide{animation:cardIn .6s cubic-bezier(.22,1,.36,1) backwards}
.friend-row,.person-card,.queue-item,.viewer-row,.fa-card{animation:cardIn .5s cubic-bezier(.22,1,.36,1) backwards}
.moments-grid > :nth-child(6n+2){animation-delay:.05s}.moments-grid > :nth-child(6n+3){animation-delay:.1s}
.moments-grid > :nth-child(6n+4){animation-delay:.15s}.moments-grid > :nth-child(6n+5){animation-delay:.2s}.moments-grid > :nth-child(6n){animation-delay:.25s}
@keyframes cardIn{from{opacity:0;-webkit-transform:translateY(20px) scale(.95);transform:translateY(20px) scale(.95)}to{opacity:1;-webkit-transform:none;transform:none}}
/* streak card: sheen sweep + heartbeat */
.streak-card:after{content:'';position:absolute;top:0;left:-60%;width:36%;height:100%;pointer-events:none;
  background:linear-gradient(100deg,transparent,rgba(255,255,255,.38),transparent);-webkit-transform:skewX(-20deg);transform:skewX(-20deg);
  animation:sheen 5s ease-in-out 1.2s infinite}
@keyframes sheen{0%{left:-60%}35%,100%{left:140%}}
.streak-card .sc-img{animation:beat 2.6s ease-in-out infinite}
@keyframes beat{0%,100%{transform:rotate(10deg) scale(1)}10%{transform:rotate(10deg) scale(1.14)}20%{transform:rotate(10deg) scale(1)}30%{transform:rotate(10deg) scale(1.09)}42%{transform:rotate(10deg) scale(1)}}
.tile img,.tile.tile-primary img{transition:transform .55s cubic-bezier(.3,1.6,.5,1)}
.btn,.p-btn,.pill,.icon-btn,.tile,.nav button{transition-timing-function:cubic-bezier(.3,1.5,.5,1)}
.toast{transition:opacity .25s,transform .45s cubic-bezier(.3,1.6,.5,1)}

@media (hover:hover){
  .tile:hover{-webkit-transform:translateY(-5px);transform:translateY(-5px);box-shadow:var(--shadow)}
  .tile:hover img{-webkit-transform:rotate(-9deg) scale(1.12);transform:rotate(-9deg) scale(1.12)}
  .tile.tile-primary:hover img{-webkit-transform:rotate(-4deg) scale(1.12);transform:rotate(-4deg) scale(1.12)}
  .moment-card:hover{-webkit-transform:translateY(-5px) scale(1.02);transform:translateY(-5px) scale(1.02);box-shadow:var(--shadow)}
  .btn:hover{-webkit-transform:translateY(-2px);transform:translateY(-2px)}
  .btn:active{-webkit-transform:scale(.97);transform:scale(.97)}
  .contact-link{transition:transform .3s cubic-bezier(.3,1.5,.5,1),background .2s}
  .contact-link:hover{-webkit-transform:translateX(4px);transform:translateX(4px);background:rgba(var(--fg-rgb),.09)}
  .pill:hover,.icon-btn:hover{background:rgba(var(--fg-rgb),.14)}
  .nav button:hover{color:var(--text)}
  .streak-card:hover .sc-img{-webkit-transform:rotate(-6deg) scale(1.15);transform:rotate(-6deg) scale(1.15)}
}

@media (min-width:768px){
  .page{padding:20px 28px 8px}
  .topbar{padding-left:28px;padding-right:28px}
  .moments-grid{grid-gap:14px;gap:14px}
}
@media (min-width:900px){
  .app{padding-bottom:48px}
  .page{max-width:1120px}
  #page-login{max-width:640px;padding-top:32px}
  #page-upload,#page-friends{max-width:640px}
  .topbar{padding-top:calc(14px + env(safe-area-inset-top));padding-bottom:22px;
    background:linear-gradient(180deg,var(--topbar-bg) 55%,rgba(var(--bg-rgb),0) 100%);-webkit-backdrop-filter:none;backdrop-filter:none}
  .topbar.scrolled{box-shadow:none}
  /* nav moves to the top, centred, like the web header */
  .nav{top:calc(14px + env(safe-area-inset-top));bottom:auto;width:auto;max-width:none;padding:5px}
  .nav button{flex:0 0 auto;flex-direction:row;align-items:center;padding:10px 18px;font-size:14px}
  .nav button i{font-size:17px;margin:0 8px 0 0}
  .toast{bottom:32px}
  .progress-pill{bottom:28px}
  .moments-top-btn{bottom:32px;right:28px}
  .moments-new-pill{top:calc(84px + env(safe-area-inset-top))}
  /* dashboard becomes a 4-column board */
  #page-dash.active{display:grid;grid-template-columns:repeat(4,1fr);grid-gap:18px;gap:18px;align-content:start}
  #page-dash .hello{grid-column:1 / -1;margin:0}
  #page-dash .streak-card{grid-column:span 2;margin:0;padding:26px 30px}
  #page-dash .streak-card .sc-num{font-size:72px}
  #page-dash .streak-card .sc-img{width:128px}
  #page-dash .tiles{display:contents}
  #page-dash .tile{grid-column:span 2;min-height:200px;padding:22px 24px}
  #page-dash .tile img{height:84px}
  #page-dash .tile.tile-primary{padding:24px 28px}
  #page-dash .tile.tile-primary img{height:120px}
  #page-dash .tile h3{font-size:21px}
  #page-dash .tile.tile-primary h3{font-size:26px}
  #page-dash .contact-card{grid-column:span 2;margin:0}
  #page-dash .dash-foot{grid-column:span 2;align-self:center;padding:0}
  #page-dash .app-version{grid-column:1 / -1}
  .dash-greet .name{font-size:36px}
  /* login hero scales up */
  .lh-stage{height:330px}
  .lh-icon{width:132px;height:132px;margin:-74px 0 0 -66px;border-radius:38px}
  .stk.s1{width:150px}.stk.s2{width:96px}.stk.s3{width:94px}.stk.s4{width:110px}.stk.s5{width:74px}.stk.s6{width:84px}.stk.s7{width:72px}
  .lh-word{font-size:60px}.lh-tag{font-size:21px;max-width:360px}
  .login-card{max-width:460px;margin-left:auto;margin-right:auto}
  .moments-head h2,.page-title{font-size:34px}
  .moments-head{padding:4px 0 18px}
  .moments-grid{padding:0}
}
@media (min-width:1120px){
  .topbar{padding-left:calc((100% - 1064px)/2);padding-right:calc((100% - 1064px)/2)}
}
@media (prefers-reduced-motion:reduce){
  *,*:before,*:after{animation-duration:.001s !important;animation-iteration-count:1 !important;transition-duration:.001s !important}
  .spinner,.pp-spin,.icon-spin{animation-duration:.7s !important;animation-iteration-count:infinite !important}
}
</style>
<style id="perf-boost">
/* Skip layout/paint work for cards that are off-screen */
.moment-card img,.feed-card img{transform:translateZ(0);image-rendering:auto}
/* Heavy blur on scrolling content is the #1 cause of jank on phones */
@media (max-width:820px){
  .moment-top,.moment-overlay,.moment-video-badge{-webkit-backdrop-filter:none!important;backdrop-filter:none!important}
}
@media (prefers-reduced-motion:reduce){
  *,*::before,*::after{animation-duration:.01ms!important;animation-iteration-count:1!important;transition-duration:.01ms!important;scroll-behavior:auto!important}
}
</style>
</head>
<body>
<div class="app">
  <header class="topbar">
    <div class="brand"><img src="{{ favicon_url }}" alt=""><span class="wordmark">Locket</span><span class="mini">Mini</span></div>
    <div class="top-actions">
      {% if logged_in %}<button type="button" class="pill" onclick="showPage('friends')" title="Bạn bè" aria-label="Bạn bè">
        <i class="bi bi-people-fill" style="font-size:15px"></i>
        <span id="friendCountPill">–</span>
      </button>{% endif %}
      <button type="button" class="icon-btn" id="themeBtn" onclick="toggleTheme()" title="Đổi giao diện sáng/tối" aria-label="Đổi giao diện"><i class="bi bi-moon-stars-fill"></i></button>
    </div>
  </header>

  {% if not logged_in %}
  <div class="page active" id="page-login">
    <div class="login-hero">
      <div class="lh-stage">
        <span class="stk s1"><span class="stk-r"><img src="/s/bff.webp" alt=""></span></span>
        <span class="stk s2"><span class="stk-r"><img src="/s/i_heart_locket.webp" alt=""></span></span>
        <span class="stk s3"><span class="stk-r"><img src="/s/megaphone.webp" alt=""></span></span>
        <span class="stk s4"><span class="stk-r"><img src="/s/locket_red.webp" alt=""></span></span>
        <span class="stk s5"><span class="stk-r"><img src="/s/hearts_duo.webp" alt=""></span></span>
        <span class="stk s6"><span class="stk-r"><img src="/s/heart_3d.webp" alt=""></span></span>
        <span class="stk s7"><span class="stk-r"><img src="/s/locket_tile.webp" alt=""></span></span>
        <img class="lh-icon" src="{{ favicon_url }}" alt="">
      </div>
      <h1 class="lh-word">Locket</h1>
      <p class="lh-tag">Best friends first.<br>Ảnh từ bạn thân, ngay trên web.</p>
    </div>
    <div class="card login-card">
      <label class="label">Email</label>
      <input class="input" id="loginEmail" type="email" placeholder="your@email.com" autocomplete="email" inputmode="email">
      <label class="label" style="margin-top:14px">Password</label>
      <input class="input" id="loginPass" type="password" placeholder="Password" autocomplete="current-password">
      <label class="remember-row"><input type="checkbox" id="loginRemember" checked> Ghi nhớ đăng nhập</label>
      <button class="btn" style="margin-top:18px" onclick="doLogin()" id="loginBtn">Log In</button>
    </div>
    <div class="login-note">Đăng nhập bằng tài khoản Locket của bạn.<br>Mật khẩu chỉ dùng để xác thực với Firebase.</div>
  </div>
  {% else %}

  <div class="page active" id="page-dash">
    <div class="hello">
      <div id="dashAvatar"></div>
      <div class="dash-greet">
        <p class="hi" id="greetLine">Xin chào</p>
        <p class="name" id="dashName">{{ boot_name or '…' }}</p>
      </div>
    </div>
    <div class="streak-card">
      <div class="sc-text">
        <div class="sc-label">Locket Streak</div>
        <div class="sc-num"><span id="streakNum">–</span><small>ngày</small></div>
      </div>
      <img class="sc-img" src="/s/heart_3d.webp" alt="">
    </div>
    <div class="tiles">
      <button type="button" class="tile tile-primary" onclick="showPage('upload')">
        <div>
          <h3>Đăng khoảnh khắc</h3>
          <p>Chụp hoặc chọn ảnh/video rồi gửi cho bạn bè.</p>
          <span class="tile-cta">Mở camera</span>
        </div>
        <img src="/s/career_2.webp" alt="">
      </button>
      <button type="button" class="tile" onclick="showPage('moments')">
        <img src="/s/hearts_duo.webp" alt="">
        <h3>Moments</h3>
        <p>Xem khoảnh khắc mới từ bạn bè.</p>
      </button>
      <button type="button" class="tile" onclick="showPage('friends')">
        <img src="/s/parent_2.webp" alt="">
        <h3>Bạn bè</h3>
        <p>Tìm bạn, lời mời &amp; hoạt động.</p>
      </button>
    </div>
    <div class="card contact-card">
      <div class="label-row">Liên hệ chủ web</div>
      <div class="contact-links">
        <a class="contact-link" href="https://www.threads.net/@anhztuan.1710" target="_blank" rel="noopener">
          <i class="bi bi-threads"></i>
          <span>Threads</span>
          <span class="cl-handle">@anhztuan.1710</span>
        </a>
        <a class="contact-link" href="https://www.instagram.com/anhztuan.1710" target="_blank" rel="noopener">
          <i class="bi bi-instagram"></i>
          <span>Instagram</span>
          <span class="cl-handle">@anhztuan.1710</span>
        </a>
      </div>
    </div>
    <div class="dash-foot"><span class="df-brand"><img src="{{ favicon_url }}" alt="">Locket</span></div>
    <div class="app-version">{{ app_version }}</div>
  </div>

  <div class="page" id="page-upload">
    <h2 class="page-title">Khoảnh khắc mới</h2>
    <div class="offline-banner" id="offlineBanner">
      <i class="bi bi-wifi-off" style="font-size:16px"></i>
      Đang offline — ảnh sẽ lưu máy và tự đăng khi có mạng
    </div>
    <div class="set-card">
      <div class="switch-row">
        <div>
          <div class="sw-text">Camera trực tiếp</div>
          <div class="sw-sub">Camera trong web — không lưu vào thư viện máy</div>
        </div>
        <label class="switch"><input type="checkbox" id="liveCameraSwitch" onchange="toggleLiveCamera(this.checked)"><span class="slider"></span></label>
      </div>
      <div class="switch-row">
        <div>
          <div class="sw-text">Tự mở camera khi vào web</div>
          <div class="sw-sub">Vào trang → tab Đăng → mở camera</div>
        </div>
        <label class="switch"><input type="checkbox" id="autoCameraSwitch" onchange="toggleAutoCamera(this.checked)"><span class="slider"></span></label>
      </div>
      <div class="switch-row">
        <div>
          <div class="sw-text">Chế độ máy yếu</div>
          <div class="sw-sub">Giảm độ phân giải camera &amp; ảnh — mượt hơn trên máy cũ</div>
        </div>
        <label class="switch"><input type="checkbox" id="lowPowerSwitch" onchange="toggleLowPower(this.checked)"><span class="slider"></span></label>
      </div>
    </div>
    <div class="preview-box" id="previewBox" onclick="openCapture()">
      <div class="preview-hint" id="uploadPlaceholder">
        <img class="ph-img" src="/s/megaphone.webp" alt="">
        Chạm để chọn ảnh/video<br><span style="opacity:.7;font-size:12px">hoặc dán ảnh (Ctrl+V)</span>
      </div>
      <img id="previewImg" class="hidden" alt="preview">
      <video id="previewVid" class="hidden" playsinline muted loop autoplay onloadedmetadata="onPreviewVidMeta.call(this)"></video>
      <button type="button" class="pb-queue-btn hidden" id="queueOnlyBtn" onclick="event.stopPropagation();doSaveQueueOnly()" title="Lưu vào hàng đợi, không gửi ngay" aria-label="Lưu vào hàng đợi"><i class="bi bi-inbox"></i></button>
    </div>
    <div class="video-crop-row hidden" id="videoCropRow">
      <div class="speed-head">
        <span class="label" style="margin:0">Tốc độ video</span>
        <span class="speed-value" id="videoSpeedLabel">1x</span>
      </div>
      <div class="speed-seg" id="speedPresets" role="group" aria-label="Tốc độ">
        <button type="button" class="speed-chip" data-speed="0.5" onclick="pickVideoSpeed(0.5)">0.5×</button>
        <button type="button" class="speed-chip active" data-speed="1" onclick="pickVideoSpeed(1)">1×</button>
        <button type="button" class="speed-chip" data-speed="2" onclick="pickVideoSpeed(2)">2×</button>
        <button type="button" class="speed-chip" data-speed="3" onclick="pickVideoSpeed(3)">3×</button>
        <button type="button" class="speed-chip" data-speed="4" onclick="pickVideoSpeed(4)">4×</button>
        <button type="button" class="speed-chip" data-speed="8" onclick="pickVideoSpeed(8)">8×</button>
      </div>
      <div class="speed-range-wrap">
        <input type="range" id="videoSpeedRange" class="speed-range" min="0.5" max="8" step="0.1" value="1"
          oninput="onSpeedRangeInput(this.value)" onchange="onSpeedRangeCommit(this.value)" aria-label="Tốc độ chi tiết">
        <div class="speed-range-ends"><span>0.5×</span><span>8×</span></div>
      </div>
      <div class="speed-hint" id="speedHint">Chạm preset hoặc kéo thanh để xem trước. Video đăng lên sẽ được xuất lại cho mượt.</div>
      <div class="speed-busy hidden" id="speedBusy"><span class="spinner light"></span> <span id="speedBusyText">Đang xuất…</span></div>
    </div>
    <div class="live-cam hidden" id="liveCam">
      <div class="lc-frame">
        <video id="lcVideo" playsinline webkit-playsinline muted autoplay></video>
        <div class="lc-hint hidden" id="lcHint"><span class="spinner light"></span><br>Đang mở camera…</div>
        <div class="lc-flash-overlay" id="lcFlashOverlay"></div>
        <button type="button" class="lc-flash-btn hidden" id="lcFlashBtn" onclick="toggleTorch(event)" aria-label="Đèn flash"><i class="bi bi-lightning-charge-fill"></i></button>
        <div class="lc-zoom-row" id="lcZoomRow"></div>
        <div class="lc-exposure-col" id="lcExposureCol">
          <i class="bi bi-brightness-high-fill"></i>
          <input type="range" class="lc-exposure-range" id="lcExposureRange" min="0" max="1" step="0.01" value="0.5" oninput="onLcExposureInput(this.value)" aria-label="Độ sáng">
          <i class="bi bi-brightness-low"></i>
        </div>
        <div class="lc-record-time" id="lcRecordTime"><span class="lc-record-dot"></span><span id="lcRecordTimeText">0:00</span></div>
      </div>
      <div class="lc-mode-row hidden" id="lcModeRow">
        <button type="button" class="lc-mode-btn active" data-mode="photo" onclick="setLcCaptureMode('photo')">Ảnh</button>
        <button type="button" class="lc-mode-btn" data-mode="video" onclick="setLcCaptureMode('video')">Video</button>
      </div>
      <div class="lc-bar">
        <div class="lc-side spacer" aria-hidden="true"></div>
        <button type="button" class="lc-shutter" id="lcShutterBtn" onclick="onLcShutterTap(event)" aria-label="Chụp"><span></span></button>
        <button type="button" class="lc-side flip" onclick="flipLiveCamera(event)" aria-label="Đổi camera"><i class="bi bi-arrow-repeat"></i></button>
      </div>
    </div>
    <div class="upload-actions hidden" id="uploadActions">
      <button class="btn-ghost btn" onclick="openCapture()">Đổi ảnh</button>
      <button class="btn-ghost btn icon-only" onclick="downloadCapturedMedia()" aria-label="Tải xuống"><i class="bi bi-download"></i></button>
      <button class="btn-ghost btn" onclick="clearUpload()">Xoá</button>
    </div>
    <input type="file" id="fileInput" accept="image/*,video/*" onchange="onFilePick(event)">
    <input type="file" id="cameraInput" accept="image/*" capture="environment" class="hidden" onchange="onFilePick(event)">
    <label class="label" style="margin-top:18px">Chú thích</label>
    <div class="cap-row"><input class="input" id="caption" placeholder="Viết gì đó..." maxlength="200" oninput="capSelRefresh()"><button type="button" class="cap-open" id="capOpen" onclick="openCapPicker()" aria-label="Caption mẫu và emoji">✨</button></div>
    <div class="cap-selbar hidden" id="capSelBar"></div>
    <div class="send-row"><button class="btn" onclick="doUpload()" id="uploadBtn">Gửi cho tất cả bạn bè</button></div>
    <div class="queue-box hidden" id="queueBox">
      <div class="qb-head"><span>Hàng đợi đăng</span><span id="queueCount">0</span></div>
      <div id="queueList"></div>
    </div>
  </div>

  <div class="page" id="page-moments">
    <div class="moments-head">
      <h2>Moments</h2>
      <div class="mv-seg" id="mvSeg" role="group" aria-label="Chế độ xem">
        <button type="button" data-mv="feed" title="Danh sách" aria-label="Danh sách"><i class="bi bi-view-stacked"></i></button>
        <button type="button" data-mv="2" title="2 cột" aria-label="2 cột">2</button>
        <button type="button" data-mv="3" title="3 cột" aria-label="3 cột">3</button>
        <button type="button" data-mv="4" title="4 cột" aria-label="4 cột">4</button>
      </div>
      <button type="button" class="moments-refresh-btn" id="momentsRefreshBtn" onclick="refreshMomentsNow();return false;" title="Làm mới Moments" aria-label="Làm mới Moments">
        <i class="bi bi-arrow-clockwise" id="momentsRefreshIcon"></i>
      </button>
    </div>
    <div class="mu-bar" id="muBar">
      <button type="button" class="mu-btn" id="muBtn" onclick="openUserPicker()" aria-haspopup="dialog"><i class="bi bi-people-fill"></i><span id="muBtnText">Tất cả bạn bè</span><i class="bi bi-chevron-down"></i></button>
      <span class="mu-stat" id="muStat"></span>
      <button type="button" class="mu-clear hidden" id="muClear" onclick="selectUser('','')" aria-label="Xem moments của tất cả bạn bè">✕</button>
    </div>
    <button type="button" class="moments-new-pill" id="momentsNewPill" onclick="applyPendingMoments();return false;"></button>
    <div class="moments-grid" id="momentsGrid"></div>
    <div class="moments-feed" id="momentsFeed"></div>
    <div id="momentsMoreSentinel" style="height:1px"></div>
    <div id="momentsMore" class="moments-more hidden">Đang tải thêm…</div>
    <div class="moments-empty hidden" id="momentsEmpty">
      <i class="bi bi-collection" style="font-size:48px" id="momentsEmptyIcon"></i>
      <div id="momentsEmptyText">Chưa có khoảnh khắc nào</div>
      <button type="button" class="moments-empty-retry hidden" id="momentsEmptyRetry" onclick="loadMoments(true);return false;">Thử lại</button>
    </div>
  </div>
  <button type="button" class="moments-top-btn" id="momentsTopBtn" onclick="scrollMomentsTop();return false;" ontouchend="scrollMomentsTop();return false;" title="Moments mới nhất" aria-label="Lên đầu">
    <i class="bi bi-chevron-up" style="font-size:22px"></i>
  </button>

  <div class="page" id="page-friends">
    <h2 class="page-title">Bạn bè</h2>
    <div class="people-search">
      <input class="input" id="peopleQuery" type="text" placeholder="Find @username, invite link or UID" autocapitalize="off" autocorrect="off" autocomplete="off" onkeydown="if(event.key==='Enter'){searchPeople();return false}">
      <button type="button" class="btn people-go" onclick="searchPeople();return false;" aria-label="Search"><i class="bi bi-search"></i></button>
    </div>
    <div id="myInvite" class="people-msg"></div>
    <div id="peopleMsg" class="people-msg"></div>
    <div id="peopleResult"></div>
    <div id="peopleRequests"></div>
    <details class="p-adv">
      <summary>App Check token <span id="appcheckState"></span></summary>
      <div class="p-adv-body">
        <input class="input" id="appcheckToken" type="text" placeholder="Paste X-Firebase-AppCheck value" autocapitalize="off" autocorrect="off" autocomplete="off">
        <button type="button" class="p-btn" onclick="saveAppCheck();return false;">Save</button>
      </div>
    </details>
    <div class="fa-card" id="friendActivity">
      <div class="fa-tabs">
        <button type="button" class="active" data-fa="new">Bạn mới<span class="fa-count" id="faNewCount">0</span></button>
        <button type="button" data-fa="gone">Đã xoá kết bạn<span class="fa-count" id="faGoneCount">0</span></button>
      </div>
      <div id="faBody"><div class="fa-empty">Đang tải…</div></div>
      <div class="fa-foot" id="faFoot"></div>
    </div>
    <div class="friends-count" id="friendsCountLine">Đang tải...</div>
    <div id="friendsList"></div>
    <div class="friends-empty hidden" id="friendsEmpty">
      <img src="/s/help_2.webp" alt="" style="width:90px;height:auto;display:block;margin:0 auto 10px">
      <div>Chưa có bạn bè</div>
    </div>
  </div>

  <nav class="nav">
    <button class="active" onclick="showPage('dash')" id="nav-dash"><i class="bi bi-house-door-fill"></i>Trang chủ</button>
    <button onclick="showPage('upload')" id="nav-upload"><i class="bi bi-camera-fill"></i>Đăng</button>
    <button onclick="showPage('moments')" id="nav-moments"><i class="bi bi-grid-3x3-gap-fill"></i>Moments</button>
    <button onclick="showPage('friends')" id="nav-friends"><i class="bi bi-people-fill"></i>Bạn bè</button>
    <button onclick="doLogout()"><i class="bi bi-box-arrow-right"></i>Thoát</button>
  </nav>

  <div class="crop-stage" id="cropStage">
    <div class="crop-header">
      <button class="cancel" onclick="cancelCrop()">Huỷ</button>
      <span>Crop ảnh 1:1</span>
      <button onclick="confirmCrop()">Xong</button>
    </div>
    <div class="crop-area" id="cropArea"><img id="cropImg" alt=""><canvas id="fitPreview" class="fit-preview" width="640" height="640"></canvas></div>
    <div class="crop-footer"><div class="fit-seg" id="fitSeg"><button type="button" data-m="crop" onclick="setCropMode('crop')">Cắt vuông</button><button type="button" data-m="black" onclick="setCropMode('black')">Giữ nguyên · đen</button><button type="button" data-m="blur" onclick="setCropMode('blur')">Giữ nguyên · mờ</button></div><div id="cropHint" style="text-align:center;color:rgba(255,255,255,.62);font-size:12px">Kéo, phóng to/nhỏ để căn ảnh vuông</div></div>
  </div>

  <div class="crop-stage" id="videoCropStage">
    <div class="crop-header">
      <button class="cancel" onclick="cancelVideoCrop()">Huỷ</button>
      <span>Crop video 1:1</span>
      <button onclick="confirmVideoCrop()">Xong</button>
    </div>
    <div class="vcrop-area" id="vcropArea">
      <video id="vcropVideo" playsinline muted loop autoplay></video>
      <div class="vcrop-box" id="vcropBox"></div>
    </div>
    <div class="crop-footer"><div style="text-align:center;color:rgba(255,255,255,.62);font-size:12px">Kéo khung vuông để chọn phần video muốn giữ</div></div>
  </div>

  <div class="viewer hidden" id="viewerStage"></div>

  {% endif %}
</div>
<div class="toast" id="toast"></div>
<div class="progress-pill" id="progressPill" aria-live="polite">
  <span class="pp-spin"></span>
  <div style="min-width:0;flex:1">
    <div class="pp-text" id="progressPillText">Đang tải…</div>
    <div class="pp-bar"><i id="progressPillBar"></i></div>
  </div>
</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/cropperjs/1.6.2/cropper.min.js"></script>
<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/noUiSlider/15.7.1/nouislider.min.css">
<script src="https://cdnjs.cloudflare.com/ajax/libs/noUiSlider/15.7.1/nouislider.min.js"></script>
<script>
const $=id=>document.getElementById(id);
const GOLD_BADGE="{{ gold_badge }}", CELEB_BADGE="{{ celeb_badge }}";
const BOOT_NAME={{ (boot_name or '')|tojson }};
const BOOT_UID={{ (boot_uid or '')|tojson }};
const BOOT_PHOTO={{ (boot_photo or '')|tojson }};
var VIDEO_BUDGET={{ video_budget|int }};
let croppedBlob=null, originalFile=null, isVideo=false, cropper=null;
let videoCropPayload=null, videoThumbBlob=null;
var videoCropOriginal='', _bestPng=true;
let originalVideoBlob=null, videoSpeedFactor=1, videoSpeedSliderObj=null;
var CAN_RENDER_VIDEO_SPEED = (typeof MediaRecorder!=='undefined' &&
  typeof document.createElement('canvas').captureStream==='function');
/* Crop metadata shape confirmed against a real captured request from
   binhake's own web client (HAR capture, Aug 2026): exactly {type, crop,
   video} — no extra "view" key. x/y/w/h are in the video's own native pixels
   (not CSS/displayed pixels) — the crop modal below does that conversion. */
function videoCropJson(vw, vh, x, y, side){
  side=Math.max(2, Math.min(Math.round(side), vw, vh)); side-=side%2;
  x=Math.max(0, Math.min(Math.round(x), vw-side)); x-=x%2;
  y=Math.max(0, Math.min(Math.round(y), vh-side)); y-=y%2;
  return JSON.stringify({type:'video', crop:{x:x,y:y,w:side,h:side}, video:{videoWidth:vw,videoHeight:vh}});
}
function cropFromJson(json, vw, vh){
  try{
    var o=JSON.parse(json), c=o&&o.crop;
    if(!c) return null;
    var ow=(o.video&&o.video.videoWidth)||vw, oh=(o.video&&o.video.videoHeight)||vh;
    var s=Math.max(2, Math.min(Math.round(c.w*vw/ow), vw, vh));
    var x=Math.max(0, Math.min(Math.round(c.x*vw/ow), vw-s));
    var y=Math.max(0, Math.min(Math.round(c.y*vh/oh), vh-s));
    return {x:x, y:y, s:s};
  }catch(e){ return null; }
}
/* Preview vuông dùng object-fit:cover -> phải dịch object-position theo vùng crop, nếu không luôn hiện giữa khung */
function applyPreviewCrop(json){
  var pv=$('previewVid'); if(!pv) return;
  var px=50, py=50;
  try{
    var o=JSON.parse(json), c=o.crop, vw=o.video.videoWidth, vh=o.video.videoHeight;
    if(vw>vh && vw-c.w>0) px=Math.max(0, Math.min(100, c.x/(vw-c.w)*100));
    else if(vh>vw && vh-c.h>0) py=Math.max(0, Math.min(100, c.y/(vh-c.h)*100));
  }catch(e){}
  pv.style.objectPosition=px+'% '+py+'%';
}
function fixVideoName(name, blob){
  var t=(blob&&blob.type)||'';
  var ext=t.indexOf('mp4')>=0?'mp4':(t.indexOf('webm')>=0?'webm':(t.indexOf('quicktime')>=0?'mov':''));
  if(!ext) return name||'video.mp4';
  var base=String(name||'video'), i=base.lastIndexOf('.');
  if(i>0) base=base.slice(0, i);
  return base+'.'+ext;
}
function centerVideoCropJson(vw, vh){
  var side=Math.min(vw, vh);
  return videoCropJson(vw, vh, (vw-side)/2, (vh-side)/2, side);
}
function onPreviewVidMeta(){
  // Some iOS versions leave a freshly-assigned <video src> paused on a black
  // frame until something explicitly calls play() — autoplay alone isn't
  // always enough right after a programmatic src change. This is the actual
  // fix for the preview going black.
  var v=this;
  var p=v.play();
  if(p && p.catch) p.catch(function(){});
  const speedRow=$('videoCropRow');
  if(speedRow) speedRow.classList.toggle('hidden', !(isVideo && CAN_RENDER_VIDEO_SPEED));
}

/* ===================== Video crop stage (custom — Cropper.js only handles
   <img>, there's no real off-the-shelf library for cropping a live <video>
   element, so this is a small hand-built drag-to-position overlay). ===== */
var _vcrop = {rect:null, dragging:false, startX:0, startY:0, boxLeft:0, boxTop:0, onDone:null, blob:null};
function getVideoContentRect(video){
  var cw=video.clientWidth, ch=video.clientHeight;
  var vw=video.videoWidth, vh=video.videoHeight;
  if(!cw||!ch||!vw||!vh) return null;
  var scale=Math.min(cw/vw, ch/vh);
  var rw=vw*scale, rh=vh*scale;
  return {left:(cw-rw)/2, top:(ch-rh)/2, width:rw, height:rh, scale:scale, vw:vw, vh:vh};
}
function openVideoCropStage(blob, onDone){
  _vcrop.blob=blob; _vcrop.onDone=onDone;
  const v=$('vcropVideo');
  v.src=URL.createObjectURL(blob);
  v.onloadedmetadata=function(){
    var p=v.play(); if(p&&p.catch) p.catch(function(){});
    if(v.videoWidth>0 && v.videoWidth===v.videoHeight){
      // Already square — skip the crop UI entirely, per request.
      finishVideoCropStage(centerVideoCropJson(v.videoWidth, v.videoHeight));
      return;
    }
    $('videoCropStage').classList.add('open');
    document.body.style.overflow='hidden';
    requestAnimationFrame(function(){ requestAnimationFrame(initVcropBox); });
  };
  v.onerror=function(){ toast('Không đọc được video'); if(_vcrop.onDone) _vcrop.onDone(centerVideoCropJson(1,1)); };
}
function initVcropBox(){
  const v=$('vcropVideo'), box=$('vcropBox');
  if(!v || !box) return;
  const cr=getVideoContentRect(v);
  if(!cr || cr.width < 8 || cr.height < 8){
    // Layout not ready (iOS) — retry once
    setTimeout(initVcropBox, 80);
    return;
  }
  const side=Math.min(cr.width, cr.height);
  box.style.width=side+'px';
  box.style.height=side+'px';
  box.style.left=(cr.left+(cr.width-side)/2)+'px';
  box.style.top=(cr.top+(cr.height-side)/2)+'px';
  bindVcropDrag();
}
function _vcropOnResize(){
  if(!$('videoCropStage') || !$('videoCropStage').classList.contains('open')) return;
  initVcropBox();
}
if(typeof window !== 'undefined'){
  window.addEventListener('resize', _vcropOnResize);
  window.addEventListener('orientationchange', function(){ setTimeout(_vcropOnResize, 200); });
}
function bindVcropDrag(){
  const box=$('vcropBox');
  if(box._bound) return;
  box._bound=true;
  function start(clientX, clientY){
    _vcrop.dragging=true;
    _vcrop.startX=clientX; _vcrop.startY=clientY;
    _vcrop.boxLeft=parseFloat(box.style.left)||0;
    _vcrop.boxTop=parseFloat(box.style.top)||0;
  }
  function move(clientX, clientY){
    if(!_vcrop.dragging) return;
    const v=$('vcropVideo');
    const cr=getVideoContentRect(v);
    if(!cr) return;
    const side=box.clientWidth;
    let left=_vcrop.boxLeft+(clientX-_vcrop.startX);
    let top=_vcrop.boxTop+(clientY-_vcrop.startY);
    left=Math.max(cr.left, Math.min(cr.left+cr.width-side, left));
    top=Math.max(cr.top, Math.min(cr.top+cr.height-side, top));
    box.style.left=left+'px';
    box.style.top=top+'px';
  }
  function end(){ _vcrop.dragging=false; }
  box.addEventListener('touchstart', function(e){ var t=e.touches[0]; start(t.clientX,t.clientY); e.preventDefault(); }, {passive:false});
  box.addEventListener('touchmove', function(e){ var t=e.touches[0]; move(t.clientX,t.clientY); e.preventDefault(); }, {passive:false});
  box.addEventListener('touchend', end, {passive:true});
  box.addEventListener('mousedown', function(e){ start(e.clientX,e.clientY); e.preventDefault(); });
  window.addEventListener('mousemove', function(e){ if(_vcrop.dragging) move(e.clientX,e.clientY); });
  window.addEventListener('mouseup', end);
}
function cancelVideoCrop(){
  $('videoCropStage').classList.remove('open');
  document.body.style.overflow='';
  try{ $('vcropVideo').pause(); }catch(e){}
  $('fileInput').value='';
  if($('cameraInput')) $('cameraInput').value='';
  _vcrop.blob=null; _vcrop.onDone=null;
}
function confirmVideoCrop(){
  const v=$('vcropVideo'), box=$('vcropBox');
  const cr=getVideoContentRect(v);
  let cropJson;
  if(cr){
    const boxLeft=parseFloat(box.style.left)||cr.left, boxTop=parseFloat(box.style.top)||cr.top;
    const nativeX=(boxLeft-cr.left)/cr.scale, nativeY=(boxTop-cr.top)/cr.scale;
    const nativeSide=box.clientWidth/cr.scale;
    cropJson=videoCropJson(v.videoWidth, v.videoHeight, nativeX, nativeY, nativeSide);
  }else{
    cropJson=centerVideoCropJson(v.videoWidth||1, v.videoHeight||1);
  }
  $('videoCropStage').classList.remove('open');
  document.body.style.overflow='';
  try{ v.pause(); }catch(e){}
  finishVideoCropStage(cropJson);
}
function finishVideoCropStage(cropJson){
  const blob=_vcrop.blob, cb=_vcrop.onDone;
  _vcrop.blob=null; _vcrop.onDone=null;
  if(cb) cb(cropJson, blob);
}

/* ===================== Video speed / time-lapse =====================
   Mobile-first:
   - Preview: HTMLVideoElement.playbackRate only (instant, no encode).
   - Bake for upload: continuous play at playbackRate + canvas captureStream.
     Seek-per-frame was dropped — on phones Safari snaps to keyframes so the
     result skipped chunks and looked broken.
   - Downscale on phone (max 720) so MediaRecorder keeps up without dropping.
*/
var _speedRenderToken = 0;
var _speedBaking = false;

function updateSpeedChipUI(x){
  var row = $('speedPresets');
  if(!row) return;
  var chips = row.querySelectorAll('.speed-chip');
  var best = null, bestDist = 1e9;
  for(var i=0;i<chips.length;i++){
    var s = parseFloat(chips[i].getAttribute('data-speed'));
    var d = Math.abs(s - x);
    if(d < bestDist){ bestDist = d; best = chips[i]; }
  }
  for(var j=0;j<chips.length;j++){
    // Strict match for discrete chips so 2x doesn't light up 3x
    var s2 = parseFloat(chips[j].getAttribute('data-speed'));
    chips[j].classList.toggle('active', Math.abs(s2 - x) < 0.05);
  }
}

function setSpeedLabel(x){
  var lbl = $('videoSpeedLabel');
  if(!lbl) return;
  var t = Math.round(x * 10) / 10;
  lbl.textContent = (Math.abs(t - Math.round(t)) < 0.05 ? Math.round(t) : t.toFixed(1)) + '×';
}

function setSpeedBusy(on, msg){
  var box = $('speedBusy');
  var txt = $('speedBusyText');
  if(txt && msg) txt.textContent = msg;
  if(box) box.classList.toggle('hidden', !on);
  _speedBaking = !!on;
}

function syncSpeedRange(x){
  var r = $('videoSpeedRange');
  if(r) r.value = String(x);
}

function applyPreviewSpeed(x){
  var pv = $('previewVid');
  if(!pv || !isVideo) return;
  try{
    pv.playbackRate = Math.min(Math.max(x, 0.0625), 16);
  }catch(e){}
  // Keep looping so user can judge the speed
  try{ if(pv.paused){ var p=pv.play(); if(p&&p.catch) p.catch(function(){}); } }catch(e){}
}

function onSpeedRangeInput(v){
  var x = parseFloat(v);
  if(!isFinite(x)) return;
  videoSpeedFactor = x;
  setSpeedLabel(x);
  updateSpeedChipUI(x);
  applyPreviewSpeed(x);
}

function onSpeedRangeCommit(v){
  setVideoSpeed(parseFloat(v));
}

function initVideoSpeedSlider(){
  // Native range — more reliable touch UI than noUiSlider on iOS
  syncSpeedRange(videoSpeedFactor || 1);
  setSpeedLabel(videoSpeedFactor || 1);
  updateSpeedChipUI(videoSpeedFactor || 1);
  // Keep legacy handle null so old noUi paths no-op
  videoSpeedSliderObj = null;
}

function pickVideoSpeed(x){
  x = Number(x);
  if(!isFinite(x) || x <= 0) return;
  syncSpeedRange(x);
  setSpeedLabel(x);
  updateSpeedChipUI(x);
  setVideoSpeed(x);
}

function setVideoSpeed(x){
  if(!isVideo || !originalVideoBlob) return;
  x = Math.min(Math.max(Number(x)||1, 0.5), 8);
  videoSpeedFactor = x;
  setSpeedLabel(x);
  updateSpeedChipUI(x);
  syncSpeedRange(x);
  applyPreviewSpeed(x);

  if(Math.abs(x - 1) < 0.05){
    // Restore pristine original for upload
    _speedRenderToken++;
    setSpeedBusy(false);
    croppedBlob = originalVideoBlob;
    videoCropPayload = videoCropOriginal;
    refreshVideoThumb();
    var pv = $('previewVid');
    if(pv){
      var cur = pv.currentTime || 0;
      // Only reset src if we previously swapped in a baked blob
      if(pv.dataset && pv.dataset.baked === '1'){
        pv.src = URL.createObjectURL(originalVideoBlob);
        pv.dataset.baked = '0';
        pv.onloadedmetadata = function(){
          try{ pv.currentTime = Math.min(cur, (pv.duration||0)*0.99); }catch(e){}
          applyPreviewSpeed(1);
        };
      } else {
        applyPreviewSpeed(1);
      }
    }
    return;
  }

  if(!CAN_RENDER_VIDEO_SPEED){
    toast('Máy này chỉ xem trước tốc độ — đăng lên vẫn là 1× (cần iOS 14.3+ / Chrome)');
    return;
  }
  // Preview stays live via playbackRate; bake in background for the upload blob
  renderVideoAtSpeed(x);
}

var _bakeSeq=0;
function evenInt(n){ n=Math.round(n); return n-(n%2); }
function pickBakeMime(){
  var c=['video/mp4;codecs=avc1','video/mp4'];
  if(!IS_PHONE) c.push('video/webm;codecs=vp9');
  c.push('video/webm;codecs=vp8','video/webm');
  for(var i=0;i<c.length;i++){ try{ if(MediaRecorder.isTypeSupported(c[i])) return c[i]; }catch(e){} }
  return '';
}
function recordOnce(v, cr, side, bps, rate, outDur, fps, cancelled){
  return new Promise(function(res, rej){
    var canvas=document.createElement('canvas'); canvas.width=side; canvas.height=side;
    var ctx=canvas.getContext('2d', {alpha:false});
    try{ ctx.imageSmoothingEnabled=true; ctx.imageSmoothingQuality='high'; }catch(e){}
    var stream, rec, chunks=[], mime=pickBakeMime();
    try{
      stream=canvas.captureStream(fps);
      var o={videoBitsPerSecond:bps}; if(mime) o.mimeType=mime;
      rec=new MediaRecorder(stream, o);
    }catch(e){ rej(new Error('Trình duyệt không hỗ trợ xuất video')); return; }
    var drawing=false, raf=0, vfc=0, settled=false, poll=null, kill=null;
    function paint(){ try{ ctx.drawImage(v, cr.x, cr.y, cr.s, cr.s, 0, 0, side, side); }catch(e){} }
    function loopRaf(){ if(!drawing) return; paint(); raf=requestAnimationFrame(loopRaf); }
    function loopVfc(){
      if(!drawing) return;
      paint();
      try{ vfc=v.requestVideoFrameCallback(loopVfc); }catch(e){ loopRaf(); }
    }
    function stop(){
      drawing=false;
      try{ if(raf) cancelAnimationFrame(raf); }catch(e){}
      try{ if(vfc && v.cancelVideoFrameCallback) v.cancelVideoFrameCallback(vfc); }catch(e){}
      try{ v.pause(); }catch(e){}
      try{ if(rec.state==='recording') rec.stop(); }catch(e){}
    }
    function clear(){ clearTimeout(kill); clearInterval(poll); v.onended=null; v.onplay=null; }
    rec.ondataavailable=function(ev){ if(ev.data && ev.data.size) chunks.push(ev.data); };
    rec.onerror=function(){ if(settled) return; settled=true; clear(); stop(); rej(new Error('Lỗi khi ghi video')); };
    rec.onstop=function(){
      try{ stream.getTracks().forEach(function(t){ t.stop(); }); }catch(e){}
      if(settled) return;
      settled=true; clear();
      var type=(mime && mime.indexOf('mp4')>=0)?'video/mp4':'video/webm';
      res(new Blob(chunks, {type:type}));
    };
    v.onended=function(){ paint(); setTimeout(stop, 60); };
    kill=setTimeout(stop, Math.min(60000, Math.ceil(outDur*1000)+4000));
    poll=setInterval(function(){
      if(cancelled && cancelled() && !settled){ settled=true; clear(); stop(); rej(new Error('cancelled')); }
    }, 300);
    v.onplay=function(){
      drawing=true;
      try{ rec.start(250); }catch(e){ if(!settled){ settled=true; clear(); rej(new Error('Không bắt đầu ghi được')); } return; }
      if(typeof v.requestVideoFrameCallback==='function'){ try{ vfc=v.requestVideoFrameCallback(loopVfc); }catch(e){ loopRaf(); } }
      else loopRaf();
    };
    try{ v.currentTime=0; }catch(e){}
    try{ v.playbackRate=rate; }catch(e){}
    var p=v.play();
    if(p && p.catch) p.catch(function(){ if(!settled){ settled=true; clear(); rej(new Error('Không phát được video để xuất')); } });
  });
}
/* Xuất video vuông: đúng vùng crop người dùng chọn + tốc độ + vừa ngân sách byte (thử lại tối đa 2 lần). */
function bakeVideo(blob, cropJson, speed, budget, cancelled){
  return new Promise(function(resolve, reject){
    var url=URL.createObjectURL(blob);
    var v=document.createElement('video');
    v.muted=true; v.playsInline=true; v.loop=false; v.preload='auto';
    v.setAttribute('playsinline',''); v.setAttribute('webkit-playsinline','');
    var finished=false;
    function cleanup(){
      try{ v.pause(); }catch(e){}
      try{ v.removeAttribute('src'); v.load(); }catch(e){}
      try{ URL.revokeObjectURL(url); }catch(e){}
    }
    function fail(msg){ if(finished) return; finished=true; cleanup(); reject(new Error(msg)); }
    function done(r){ if(finished) return; finished=true; cleanup(); resolve(r); }
    v.onerror=function(){ fail('Không đọc được video gốc'); };
    v.onloadedmetadata=function(){
      var vw=v.videoWidth, vh=v.videoHeight, dur=v.duration;
      if(!vw || !vh || !dur || !isFinite(dur)){ fail('Không đọc được video gốc'); return; }
      var cr=cropFromJson(cropJson, vw, vh);
      if(!cr){ var s0=Math.min(vw, vh); cr={x:(vw-s0)/2, y:(vh-s0)/2, s:s0}; }
      var rate=Math.min(Math.max(Number(speed)||1, 0.0625), 16);
      var outDur=Math.max(dur/rate, 0.5);
      var fps=IS_PHONE?24:30;
      var side=evenInt(Math.min(IS_PHONE?720:1080, cr.s));
      var bps=Math.min(Math.floor(budget*8*0.8/outDur), IS_PHONE?6000000:12000000);
      while(bps/(fps*side*side)<0.06 && side>480) side=evenInt(side*0.8);
      var attempt=0;
      (function next(){
        if(cancelled && cancelled()){ fail('cancelled'); return; }
        recordOnce(v, cr, side, bps, rate, outDur, fps, cancelled).then(function(o){
          if(o.size>budget && attempt<2){
            attempt++;
            bps=Math.floor(bps*budget/o.size*0.85);
            while(bps/(fps*side*side)<0.05 && side>480) side=evenInt(side*0.8);
            next(); return;
          }
          done({blob:o, cropJson:videoCropJson(side, side, 0, 0, side), over:o.size>budget});
        }).catch(function(err){ fail((err&&err.message)||'Không xuất được video'); });
      })();
    };
    v.src=url;
  });
}
function renderVideoAtSpeed(x){
  var token=++_speedRenderToken;
  setSpeedBusy(true, 'Đang xuất ' + (Math.round(x*10)/10) + '×…');
  bakeVideo(originalVideoBlob, videoCropOriginal, x, VIDEO_BUDGET, function(){ return token!==_speedRenderToken; })
    .then(function(r){
      if(token!==_speedRenderToken) return;
      setSpeedBusy(false);
      croppedBlob=r.blob; videoCropPayload=r.cropJson;
      refreshVideoThumb();
      applyPreviewSpeed(x);
      toast(r.over ? 'Đã xuất nhưng vẫn lớn hơn giới hạn gửi' : 'Đã xuất ' + (Math.round(x*10)/10) + '× — sẵn sàng đăng');
    }).catch(function(err){
      if(token!==_speedRenderToken) return;
      setSpeedBusy(false);
      if(err && err.message==='cancelled') return;
      toast((err&&err.message)||'Không xuất được video');
    });
}
/* Video lớn hơn ngân sách (Vercel chỉ nhận ~4.5MB/request): tự cắt đúng vùng + nén lại trước khi gửi. */
function ensureVideoFit(){
  if(!isVideo || !croppedBlob || !originalVideoBlob) return Promise.resolve();
  if(croppedBlob.size<=VIDEO_BUDGET) return Promise.resolve();
  if(!CAN_RENDER_VIDEO_SPEED){ toast('Video lớn hơn giới hạn gửi và máy này không nén được'); return Promise.resolve(); }
  var token=++_speedRenderToken;
  setSpeedBusy(true, 'Đang tối ưu video cho vừa giới hạn…');
  return bakeVideo(originalVideoBlob, videoCropOriginal, videoSpeedFactor||1, VIDEO_BUDGET, function(){ return token!==_speedRenderToken; })
    .then(function(r){
      setSpeedBusy(false);
      if(token!==_speedRenderToken) return;
      croppedBlob=r.blob; videoCropPayload=r.cropJson;
      refreshVideoThumb();
      if(r.over) toast('Video vẫn lớn hơn giới hạn, có thể bị từ chối');
    }).catch(function(err){
      setSpeedBusy(false);
      toast((err&&err.message)||'Không tối ưu được video');
    });
}

/* Locket's real API expects an actual JPEG still (a "thumb" field) alongside the
   video, matching binhake's own web client. Without a real image here the field
   silently fell back to the raw video bytes, which the real API rejects — this
   is what was actually breaking video posts, not a network issue. Captures a
   center-square frame from whichever <video> currently holds the footage. */
function captureVideoThumb(videoEl, cropJson){
  return new Promise(function(resolve){
    try{
      if(!videoEl){ resolve(null); return; }

      function paint(){
        try{
          var vw=videoEl.videoWidth, vh=videoEl.videoHeight;
          if(!vw || !vh){ resolve(null); return; }
          var side=Math.min(vw,vh), sx=(vw-side)/2, sy=(vh-side)/2;
          var cr=cropFromJson(cropJson, vw, vh);
          if(cr){ side=cr.s; sx=cr.x; sy=cr.y; }
          var c=document.createElement('canvas');
          c.width=CAPTURE_SIZE; c.height=CAPTURE_SIZE;
          var ctx=c.getContext('2d');
          ctx.imageSmoothingEnabled=true;
          try{ ctx.imageSmoothingQuality='high'; }catch(e){}
          ctx.drawImage(videoEl, sx, sy, side, side, 0, 0, CAPTURE_SIZE, CAPTURE_SIZE);
          c.toBlob(function(b){ resolve(b||null); }, 'image/jpeg', CAPTURE_JPEG_Q);
        }catch(e){ resolve(null); }
      }

      var ready = videoEl.readyState >= 2 && videoEl.videoWidth > 0;
      if(ready){
        var dur = videoEl.duration;
        // Avoid pure-black first frame: nudge slightly into the clip when at 0
        if((!videoEl.currentTime || videoEl.currentTime < 0.05) && isFinite(dur) && dur > 0.2){
          var target = Math.min(0.15, dur * 0.05);
          var done = false;
          var finish = function(){
            if(done) return;
            done = true;
            try{ videoEl.removeEventListener('seeked', onSeek); }catch(e){}
            paint();
          };
          var onSeek = function(){ finish(); };
          videoEl.addEventListener('seeked', onSeek);
          try{ videoEl.currentTime = target; }catch(e){ finish(); }
          setTimeout(finish, 450);
        } else {
          paint();
        }
        return;
      }

      var settled = false;
      var onReady = function(){
        if(settled) return;
        settled = true;
        try{ videoEl.removeEventListener('loadeddata', onReady); }catch(e){}
        try{ videoEl.removeEventListener('loadedmetadata', onReady); }catch(e){}
        paint();
      };
      videoEl.addEventListener('loadeddata', onReady);
      videoEl.addEventListener('loadedmetadata', onReady);
      setTimeout(onReady, 900);
    }catch(e){ resolve(null); }
  });
}

/** Re-grab JPEG still from the preview <video> after crop / speed bake / restore 1x. */
function refreshVideoThumb(){
  var pv = $('previewVid');
  if(!pv || !isVideo) return Promise.resolve(null);
  return captureVideoThumb(pv, videoCropOriginal).then(function(b){
    if(b) videoThumbBlob = b;
    return b;
  });
}

/** Ensure we have a real still before queue/upload (never ship null → 16x16 black server fallback). */
function ensureVideoThumb(){
  if(!isVideo) return Promise.resolve(null);
  if(videoThumbBlob) return Promise.resolve(videoThumbBlob);
  return refreshVideoThumb();
}
let friendsCache=null, momentsLoaded=false, meLoaded=false;
let momentsCache=[], momentsUpdatedAt=0, momentsPollTimer=null;

/* ---------- iPhone 6 friendly limits ---------- */
var IS_PHONE = (typeof window !== 'undefined' && window.innerWidth <= 520);
var IMG_CONCURRENCY = IS_PHONE ? 1 : 4;   // iPhone 6: 1 concurrent decode — avoid Safari kill
var MOMENT_BATCH = IS_PHONE ? 2 : 8;      // DOM nodes per paint wave
var PREFETCH_COUNT = IS_PHONE ? 2 : 10;   // eager Image() ahead of scroll
var THUMB_W = IS_PHONE ? 320 : 480;       // feed thumb max side (grid)
var FEED_THUMB_W = IS_PHONE ? 540 : 720;  // vertical feed card
var AVATAR_W = 96;
var LOCAL_MOMENTS_CAP = IS_PHONE ? 30 : 80;
var LOCAL_FRIENDS_CAP = 200;

/* ---------- Low-power mode: manual toggle + auto-detect old iOS ---------- */
var OLD_IOS = (function(){
  var m = navigator.userAgent.match(/OS (\d+)_/);
  return !!(m && parseInt(m[1],10) <= 12 && /iPhone|iPad|iPod/.test(navigator.userAgent));
})();
function isLowPower(){
  try{
    var v = localStorage.getItem('locket_low_power');
    if(v==='1') return true;
    if(v==='0') return false;
  }catch(e){}
  return OLD_IOS; // unset = auto, based on device
}
function setLowPower(on){
  try{ localStorage.setItem('locket_low_power', on?'1':'0'); }catch(e){}
  LOW_POWER = on;
}
var LOW_POWER = isLowPower();
var LC_WIDTH_IDEAL = LOW_POWER ? 960 : 1920;
var LC_HEIGHT_IDEAL = LOW_POWER ? 960 : 1080;
var LC_FRAMERATE_IDEAL = LOW_POWER ? 15 : 30;
var CAPTURE_SIZE = LOW_POWER ? 720 : 1080;
var CAPTURE_JPEG_Q = LOW_POWER ? 0.82 : 0.93;
/* WebP support detection — chỉ convert sang JPEG khi thực sự cần */
var WEBP_SUPPORTED = false;
(function(){
  var img = new Image();
  img.onload = function(){ WEBP_SUPPORTED = true; };
  img.onerror = function(){ WEBP_SUPPORTED = false; };
  img.src = 'data:image/webp;base64,UklGRi4AAABXRUJQVlA4TCEAAAAvAUAAEB8wAiMwAgSSNtse/cXjxyCCmrYNrpwmfXgJzU3f';
})();

/* Khi xây URL ảnh: nếu browser hỗ trợ WebP và ảnh gốc là WebP, 
   bỏ qua proxy JPEG để giữ chất lượng gốc + tiết kiệm CPU */
function mediaSrc(u, w){
  u=normalizeMediaUrl(u);
  if(!u)return'';
  if(u.indexOf('/api/img')===0||u.indexOf('blob:')===0||u.indexOf('data:')===0)return u;
  var isWebp = /\.webp$/i.test(u);
  // Nếu browser support WebP và ảnh là WebP → serve trực tiếp, không qua proxy JPEG
  if(WEBP_SUPPORTED && isWebp && (!w || w <= 1080)){
    return u;
  }
  var q='/api/img?u='+encodeURIComponent(u);
  if(w) q+='&w='+w;
  // Gửi flag cho server biết browser có hỗ trợ WebP không
  if(WEBP_SUPPORTED) q += '&webp=1';
  return q;
}
var TINY_PIXEL = 'data:image/gif;base64,R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7';

/* Image load queue — prevents Safari memory death on iPhone 6 */
var _imgQ = [];
var _imgActive = 0;
var _imgDone = 0;
var _imgTotal = 0;
var _imgProgTimer = null;

function toast(msg){const t=$('toast');t.textContent=msg;t.classList.add('show');clearTimeout(t._h);t._h=setTimeout(()=>t.classList.remove('show'),2600)}
function esc(s){const d=document.createElement('div');d.textContent=s==null?'':String(s);return d.innerHTML}

function showProgress(text, done, total){
  var pill = $('progressPill');
  if(!pill) return;
  var txt = $('progressPillText');
  var bar = $('progressPillBar');
  if(txt) txt.textContent = text || 'Đang tải…';
  if(bar && total > 0){
    var pct = Math.min(100, Math.round((done / total) * 100));
    bar.style.width = pct + '%';
  } else if(bar){
    bar.style.width = '0%';
  }
  pill.classList.add('show');
}
function hideProgress(delay){
  var pill = $('progressPill');
  if(!pill) return;
  clearTimeout(pill._hide);
  pill._hide = setTimeout(function(){ pill.classList.remove('show'); }, delay == null ? 400 : delay);
}
function bumpImgProgress(){
  _imgDone++;
  if(_imgTotal <= 0) return;
  showProgress('Đang tải ảnh ' + Math.min(_imgDone, _imgTotal) + '/' + _imgTotal, _imgDone, _imgTotal);
  if(_imgDone >= _imgTotal && _imgActive === 0 && _imgQ.length === 0){
    showProgress('Xong ' + _imgTotal + ' ảnh', _imgTotal, _imgTotal);
    hideProgress(900);
  }
}
function enqueueImg(imgEl, src){
  if(!imgEl || !src) return;
  // already has real src
  if(imgEl.getAttribute('data-src-loaded') === src) return;
  imgEl.setAttribute('data-src-pending', src);
  _imgQ.push({el: imgEl, src: src});
  _imgTotal++;
  pumpImgQueue();
}
function pumpImgQueue(){
  while(_imgActive < IMG_CONCURRENCY && _imgQ.length){
    var job = _imgQ.shift();
    if(!job || !job.el) continue;
    // element may have been removed / recycled
    if(!job.el.parentNode){ bumpImgProgress(); continue; }
    _imgActive++;
    (function(el, src){
      var done = function(){
        _imgActive = Math.max(0, _imgActive - 1);
        bumpImgProgress();
        pumpImgQueue();
      };
      var tmp = new Image();
      tmp.onload = function(){
        try{
          el.src = src;
          el.setAttribute('data-src-loaded', src);
          el.removeAttribute('data-src-pending');
        }catch(e){}
        done();
      };
      tmp.onerror = function(){
        try{ el.style.opacity = '0.3'; }catch(e){}
        done();
      };
      tmp.src = src;
    })(job.el, job.src);
  }
  if(_imgTotal > 0 && (_imgActive > 0 || _imgQ.length > 0)){
    showProgress('Đang tải ảnh ' + Math.min(_imgDone, _imgTotal) + '/' + _imgTotal, _imgDone, _imgTotal);
  }
}
function resetImgProgress(){
  _imgQ = [];
  _imgActive = 0;
  _imgDone = 0;
  _imgTotal = 0;
}

async function api(url,opts){
  try{
    const r=await fetch(url,opts);
    return await r.json();
  }catch(err){
    var name = err && err.name;
    var msg = (err && err.message) || '';
    if(name === 'AbortError' || /aborted|network changed|ERR_NETWORK/i.test(msg)){
      // Expected: timeout, navigation, or wifi hop — keep quiet
      throw err;
    }
    console.error('api',url,err);
    throw err;
  }
}
// Same as api(), but aborts after `ms` so a hung request can never permanently wedge a
// single-flight flag (was letting one dead request block every future reload silently).
function apiTimeout(url, opts, ms){
  var ctrl = (typeof AbortController!=='undefined') ? new AbortController() : null;
  var o = Object.assign({}, opts||{});
  if(ctrl) o.signal = ctrl.signal;
  var timer = ctrl ? setTimeout(function(){ try{ ctrl.abort(); }catch(e){} }, ms) : null;
  var p = api(url, o).catch(function(err){
    // AbortError from timeout / navigation / network switch is expected — don't spam console as a real failure.
    var name = err && err.name;
    var msg = (err && err.message) || '';
    if(name === 'AbortError' || /aborted|AbortError|network changed|ERR_NETWORK/i.test(msg)){
      return Promise.reject({ aborted: true, name: 'AbortError', message: msg || 'aborted' });
    }
    return Promise.reject(err);
  });
  if(timer && p.finally) p = p.finally(function(){ clearTimeout(timer); });
  return p;
}

{% if not logged_in %}
/* ===================== Login ===================== */
function doLogin(){
  const e=$('loginEmail').value.trim(),p=$('loginPass').value,btn=$('loginBtn');
  const remember=!!$('loginRemember')&&$('loginRemember').checked;
  if(!e||!p){toast('Nhập email và mật khẩu');return}
  btn.innerHTML='<span class="spinner"></span>';btn.disabled=true;
  apiTimeout('/api/login',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({email:e,password:p,remember:remember})}, 20000)
  .then(d=>{
    btn.innerHTML='Log In';btn.disabled=false;
    if(d.ok){location.reload()}else{toast(d.error||'Đăng nhập thất bại')}
  }).catch(()=>{btn.innerHTML='Log In';btn.disabled=false;toast('Lỗi mạng')})
}
{% else %}
/* ===================== Nav / paging ===================== */
var _curPage='dash';
function _showPage(name){
  _curPage=name;
  ['dash','upload','moments','friends'].forEach(p=>{
    $(`page-${p}`).classList.remove('active');
    const nb=$(`nav-${p}`); if(nb)nb.classList.remove('active');
  });
  $(`page-${name}`).classList.add('active');
  const nb=$(`nav-${name}`); if(nb)nb.classList.add('active');
  const topBtn=$('momentsTopBtn');
  if(topBtn) topBtn.classList.toggle('show', name==='moments');
  if(name==='dash'&&!meLoaded) loadMe();
  if(name==='moments'){
    _momentsBootLock = true;
    scrollMomentsTop();
    ensureMomentsFromCache();
    var age = (Date.now()/1000) - (momentsUpdatedAt || 0);
    // Online + cache older than 25s (or never refreshed after offline) → force network
    if(navigator.onLine && (age > 25 || !momentsUpdatedAt)){
      loadMoments(true);
    } else {
      loadMoments(false);
    }
    startMomentsPoll();
    setTimeout(function(){ _momentsBootLock = false; scrollMomentsTop(); }, 280);
  } else {
    stopMomentsPoll();
    if(name !== 'friends') hideProgress(0);
  }
  if(name==='friends'){ loadFriends(Date.now()-(friendsFetchedAt||0)>300000); loadPeopleRequests(); }
  if(name==='upload'){
    if(isLiveCamera() && !croppedBlob){
      $('previewBox').classList.add('hidden');
      $('uploadPlaceholder').classList.add('hidden');
      $('liveCam').classList.remove('hidden');
      startLiveCamera();
      // Scroll camera into comfortable view (switches sit above; user should not have to drag)
      setTimeout(function(){ scrollUploadCameraIntoView(); }, 60);
      setTimeout(function(){ scrollUploadCameraIntoView(); }, 280);
    } else {
      // still jump near top of upload form so preview is usable
      setTimeout(function(){
        try{
          var page=$('page-upload');
          if(page) page.scrollIntoView({block:'start'});
          window.scrollTo(0, Math.max(0, (page?page.offsetTop:0) - 8));
        }catch(e){}
      }, 40);
    }
  } else {
    stopLiveCamera();
  }
}

/* ===================== Avatar (ring + notch badge) ===================== */
function getInitials(name){
  if(!name)return'?';
  return name.trim().split(/\s+/).map(s=>s[0]).join('').toUpperCase().slice(0,2);
}
function stringToHsl(str,s,l){
  let hash=0;
  for(let i=0;i<str.length;i++)hash=str.charCodeAt(i)+((hash<<5)-hash);
  return `hsl(${Math.abs(hash%360)},${s}%,${l}%)`;
}
function renderAvatar(u,size=52){
  u=u||{};
  const uid=(u.uid||u.username||Math.random().toString(36).slice(2)).toString().replace(/[^a-zA-Z0-9]/g,'');
  const hasGold=(u.badge==='locket_gold'||u.badge==='Locket Gold');
  const isCeleb=!!u.celebrity;
  const showBadge=hasGold||isCeleb;
  const ring=showBadge?'#FFB800':'var(--ring)';
  const badgeSrc=hasGold?GOLD_BADGE:CELEB_BADGE;
  const inset=Math.max(2,Math.round(size*0.06));
  const r=size/2;
  const initials=getInitials(u.first_name||u.username||'?');
  const bg=stringToHsl(uid||initials,60,42);
  const pic=mediaSrc(u.profile_picture_url||'', 128);

  let inner;
  if(pic){
    inner=`<img src="${esc(pic)}" alt="" onerror="this.style.display='none';this.nextElementSibling.style.display='block'">
      <div style="display:none;width:100%;height:100%;line-height:${size-inset*2}px;text-align:center;background:${bg};color:#fff;font-weight:800;font-size:${Math.round(size*0.38)}px">${esc(initials)}</div>`;
  }else{
    inner=`<div style="width:100%;height:100%;line-height:${size-inset*2}px;text-align:center;background:${bg};color:#fff;font-weight:800;font-size:${Math.round(size*0.38)}px">${esc(initials)}</div>`;
  }

  return `<div class="avatar-wrap" style="width:${size}px;height:${size}px">
    <svg class="avatar-ring" viewBox="0 0 ${size} ${size}">
      <defs><mask id="m-${uid}-${size}">
        <rect width="${size}" height="${size}" fill="white"/>
        <circle cx="${size/2}" cy="${size/2}" r="${r-inset-2}" fill="black"/>
        ${showBadge?`<circle cx="${size*0.82}" cy="${size*0.82}" r="${size*0.16}" fill="black"/>`:''}
      </mask></defs>
      <circle cx="${size/2}" cy="${size/2}" r="${r-inset}" style="fill:${ring}" mask="url(#m-${uid}-${size})"/>
    </svg>
    <div class="avatar-img ${showBadge?'fm-contentPunch':''}" style="top:${inset}px;left:${inset}px;right:${inset}px;bottom:${inset}px">${inner}</div>
    ${showBadge?`<img class="avatar-badge" src="${badgeSrc}" style="width:${size*0.34}px;height:${size*0.34}px" alt="">`:''}
  </div>`;
}

/* ===================== Dash ===================== */
function greetingLine(){
  const h=new Date().getHours();
  if(h<11)return'Chào buổi sáng';
  if(h<14)return'Chào buổi trưa';
  if(h<18)return'Chào buổi chiều';
  return'Chào buổi tối';
}
function loadMe(){
  $('greetLine').textContent=greetingLine();
  // Paint immediately from session bootstrap (login already returned displayName + photo)
  if(BOOT_NAME) $('dashName').textContent=BOOT_NAME;
  if(BOOT_PHOTO||BOOT_NAME){
    $('dashAvatar').innerHTML=renderAvatar({first_name:BOOT_NAME,profile_picture_url:mediaSrc(BOOT_PHOTO,128)},56);
  }else{
    $('dashAvatar').innerHTML=renderAvatar({},56);
  }
  apiTimeout('/api/me', null, 15000).then(d=>{
    if(!d.ok){toast(d.error||'Không tải được thông tin');return}
    meLoaded=true;
    const me=d.me||{};
    const fullName=((me.first_name||'')+' '+(me.last_name||'')).trim()||me.username||BOOT_NAME||'Bạn';
    $('dashName').textContent=fullName;
    $('dashAvatar').innerHTML=renderAvatar(me,56);
    $('streakNum').textContent=(me.streak!=null&&me.streak!=='')?me.streak:'–';
  }).catch(()=>toast('Lỗi mạng khi tải trang chủ'));
}

/* ===================== Friends (progressive render) ===================== */
const FRIENDS_CACHE_KEY='locket_friends_cache_v2';
const FRIENDS_TTL_MS=6*60*60*1000; // 6 hours — avoid re-fetch every visit
const MOMENTS_LS_KEY='locket_moments_cache_v3';try{localStorage.removeItem('locket_moments_cache_v2')}catch(e){}
const MOMENTS_TTL_MS=45*1000; // 45s soft TTL — after offline, online handler zeros ts anyway
let friendsFetchedAt=0;
/* friends progressive render — smaller batches on weak devices */
const FRIENDS_BATCH = IS_PHONE ? 8 : 16;

function readFriendsLocal(){
  try{
    const raw=localStorage.getItem(FRIENDS_CACHE_KEY);
    if(!raw) return null;
    const obj=JSON.parse(raw);
    if(!obj||!Array.isArray(obj.friends)) return null;
    return obj;
  }catch(e){return null}
}
function writeFriendsLocal(friends,count){
  try{
    localStorage.setItem(FRIENDS_CACHE_KEY, JSON.stringify({friends,count,ts:Date.now()}));
  }catch(e){}
}
function paintFriends(friends,count){
  friendsCache=friends||[];
  try{ renderFriendActivity(); }catch(e){}
  const list=$('friendsList');
  if($('friendCountPill')) $('friendCountPill').textContent=count!=null?count:friendsCache.length;
  if($('friendsCountLine')) $('friendsCountLine').innerHTML=`Tổng cộng <b>${count!=null?count:friendsCache.length}</b> bạn bè`;
  if(!list) return;
  list.innerHTML='';
  if(!friendsCache.length){$('friendsEmpty').classList.remove('hidden');return}
  $('friendsEmpty').classList.add('hidden');
  if(friendsCache.length > 30){
    showProgress('Đang hiện bạn bè 0/' + friendsCache.length, 0, friendsCache.length);
  }
  renderFriendBatch(list,friendsCache,0,FRIENDS_BATCH);
}
function loadFriends(force){
  const list=$('friendsList');
  const local=readFriendsLocal();
  const fresh=local && (Date.now()-(local.ts||0)<FRIENDS_TTL_MS);
  // Instant paint from local cache
  if(local && local.friends && local.friends.length){
    paintFriends(local.friends, local.count);
    friendsFetchedAt=local.ts||0;
    if(!force && fresh) return; // still warm — skip network
  }else if(list){
    $('friendsCountLine').textContent='Đang tải...';
    $('friendsEmpty').classList.add('hidden');
    list.innerHTML=Array(5).fill('<div class="skeleton" style="height:68px;margin-bottom:10px"></div>').join('');
  }
  apiTimeout('/api/friends?check=1', null, 20000).then(d=>{
    if(!d.ok){
      if(!friendsCache||!friendsCache.length){
        toast(d.error||'Không tải được bạn bè');
        if(list) list.innerHTML='';
        $('friendsEmpty').classList.remove('hidden');
        $('friendsCountLine').textContent='';
      }
      return;
    }
    const friends=d.friends||[];
    const count=d.count!=null?d.count:friends.length;
    try{ trackFriends(friends, d.complete!==false); }catch(e){ console.warn(e); }
    // Smart skip re-paint if same size and not forced
    const same=friendsCache && friendsCache.length===friends.length && !force;
    writeFriendsLocal(friends, count);
    friendsFetchedAt=Date.now();
    if(!same) paintFriends(friends, count);
    else {
      friendsCache=friends;
      if($('friendCountPill')) $('friendCountPill').textContent=count;
    }
  }).catch(()=>{
    if(!friendsCache||!friendsCache.length){
      toast('Lỗi mạng khi tải bạn bè');
      if(list) list.innerHTML='';
      $('friendsCountLine').textContent='';
    }
  });
}
function preloadFriends(){
  // Background warm on app open — never blocks UI
  const local=readFriendsLocal();
  if(local && local.friends){
    friendsCache=local.friends;
    if($('friendCountPill')) $('friendCountPill').textContent=local.count!=null?local.count:local.friends.length;
  }
  const need=!(local && (Date.now()-(local.ts||0)<FRIENDS_TTL_MS));
  if(need) loadFriends(false);
}
/* ===== Hoạt động bạn bè: bạn mới + ai đã xoá kết bạn =====
   - "Bạn mới": lấy từ thời điểm tạo tài liệu bạn bè trên Firestore (added_at), có dự phòng theo lần phát hiện.
   - "Đã xoá": so sánh danh sách bạn bè với lần trước (lưu trong trình duyệt, theo từng tài khoản).
     Chỉ coi là xoá sau 2 lần kiểm tra cách nhau >= 5 phút để tránh báo nhầm khi API lỗi tạm thời. */
var FSNAP_KEY='locket_friends_snap_v1_'+BOOT_UID, FLOG_KEY='locket_unfriend_log_v1_'+BOOT_UID;
var FA_CONFIRM_GAP=300, FA_MAX_LOG=100;
var _faTab='new', _faFriends=null;
function jread(k, d){ try{ var r=localStorage.getItem(k); return r?JSON.parse(r):d; }catch(e){ return d; } }
function jwrite(k, v){ try{ localStorage.setItem(k, JSON.stringify(v)); }catch(e){} }
function slimUser(u){
  return {uid:u.uid, first_name:u.first_name||'', last_name:u.last_name||'', username:u.username||'',
          profile_picture_url:u.profile_picture_url||'', celebrity:!!u.celebrity, badge:u.badge||''};
}
function hasIdentity(u){ return !!(u && (u.first_name||u.last_name||u.username||u.profile_picture_url)); }
function trackFriends(friends, complete){
  _faFriends=friends||null;
  if(!friends || !friends.length || complete===false){ renderFriendActivity(); return; }
  var now=Math.floor(Date.now()/1000);
  var snap=jread(FSNAP_KEY, null), log=jread(FLOG_KEY, []);
  var cur={};
  friends.forEach(function(f){ if(f && f.uid) cur[f.uid]=slimUser(f); });
  if(!snap || !snap.profiles){
    snap={since:now, ts:now, profiles:cur, pend:{}, fresh:{}};
  } else {
    var prev=snap.profiles, pend=snap.pend||{}, fresh=snap.fresh||{};
    var prevCount=Object.keys(prev).length, curCount=Object.keys(cur).length;
    // Danh sách tụt bất thường (>40%) gần như chắc chắn là lỗi tải, không phải xoá thật
    if(prevCount>=10 && curCount<prevCount*0.6){ renderFriendActivity(); return; }
    var keep={};
    Object.keys(cur).forEach(function(uid){
      var p=cur[uid];
      if(!hasIdentity(p) && prev[uid] && hasIdentity(prev[uid])) p=prev[uid];
      keep[uid]=p;
      if(!prev[uid]) fresh[uid]=fresh[uid]||now;
      delete pend[uid];
    });
    Object.keys(prev).forEach(function(uid){
      if(cur[uid]) return;
      var pe=pend[uid]||{n:0, t:0};
      if(now-pe.t>=FA_CONFIRM_GAP) pe={n:pe.n+1, t:now};
      pend[uid]=pe;
      if(pe.n>=2){
        log.unshift({uid:uid, profile:prev[uid], at:now});
        delete pend[uid];
      } else keep[uid]=prev[uid];
    });
    Object.keys(fresh).forEach(function(uid){ if(!keep[uid] || now-fresh[uid]>60*86400) delete fresh[uid]; });
    snap={since:snap.since||now, ts:now, profiles:keep, pend:pend, fresh:fresh};
    log=log.slice(0, FA_MAX_LOG);
  }
  jwrite(FSNAP_KEY, snap);
  jwrite(FLOG_KEY, log);
  renderFriendActivity();
}
function faTimeLabel(sec){
  if(!sec) return '';
  var t=timeAgo(sec);
  return t==='vừa xong' ? t : (t+' trước');
}
function faDate(sec){
  try{ return new Date(sec*1000).toLocaleDateString('vi-VN'); }catch(e){ return ''; }
}
function faRow(u, right, tag, sub){
  var name=((u.first_name||'')+' '+(u.last_name||'')).trim()||u.username||u.uid||'';
  var line=(u.username?'@'+esc(u.username):'')+(sub?(u.username?' · ':'')+esc(sub):'');
  return '<div class="friend-row">'+renderAvatar(u, 48)+
    '<div class="friend-info"><div class="friend-name">'+esc(name)+(tag?'<span class="fa-tag">'+esc(tag)+'</span>':'')+'</div>'+
    '<div class="friend-user">'+line+'</div></div>'+
    (right?'<div class="fa-time">'+esc(right)+'</div>':'')+'</div>';
}
function renderFriendActivity(){
  var body=$('faBody'); if(!body) return;
  var friends=_faFriends||friendsCache||[];
  var snap=jread(FSNAP_KEY, null)||{}, log=jread(FLOG_KEY, []);
  var now=Math.floor(Date.now()/1000), cut30=now-30*86400, cut7=now-7*86400;
  var fresh=snap.fresh||{}, pend=snap.pend||{}, profiles=snap.profiles||{};
  var curSet={};
  friends.forEach(function(f){ if(f&&f.uid) curSet[f.uid]=1; });

  var recent=friends.map(function(f){ return {u:f, t:f.added_at||fresh[f.uid]||0}; })
    .filter(function(x){ return x.t && x.t>=cut30; })
    .sort(function(a,b){ return b.t-a.t; });
  var n7=recent.filter(function(x){ return x.t>=cut7; }).length;
  var pendList=Object.keys(pend).filter(function(uid){ return !curSet[uid] && profiles[uid]; });

  var cn=$('faNewCount'), cg=$('faGoneCount');
  if(cn) cn.textContent=recent.length;
  if(cg) cg.textContent=log.length;
  var tabs=document.querySelectorAll('#friendActivity [data-fa]');
  for(var i=0;i<tabs.length;i++) tabs[i].classList.toggle('active', tabs[i].getAttribute('data-fa')===_faTab);

  var html='';
  if(_faTab==='new'){
    if(!friends.length){ html='<div class="fa-empty">Đang tải…</div>'; }
    else if(!recent.length){ html='<div class="fa-empty">Chưa có bạn mới trong 30 ngày qua</div>'; }
    else {
      html='<div class="fa-sum">7 ngày qua: <b>'+n7+'</b> người · 30 ngày qua: <b>'+recent.length+'</b> người</div><div class="fa-list">'+
        recent.slice(0, 40).map(function(x){
          return faRow(x.u, faTimeLabel(x.t), x.t>=cut7?'Mới':'', faDate(x.t));
        }).join('')+'</div>';
    }
  } else {
    if(!log.length && !pendList.length){
      html='<div class="fa-empty">Chưa phát hiện ai xoá kết bạn</div>';
    } else {
      html='<div class="fa-sum">Đã xác nhận: <b>'+log.length+'</b> người'+(pendList.length?' · đang xác nhận: '+pendList.length:'')+'</div><div class="fa-list">'+
        log.slice(0, 50).map(function(g){
          var back=!!curSet[g.uid];
          return faRow(g.profile||{uid:g.uid}, faTimeLabel(g.at), back?'Đã kết bạn lại':'', 'phát hiện '+faDate(g.at));
        }).join('')+
        pendList.map(function(uid){
          return faRow(profiles[uid], '', 'Đang xác nhận…', '');
        }).join('')+'</div>';
    }
  }
  body.innerHTML=html;
  var foot=$('faFoot');
  if(foot){
    foot.innerHTML=(snap.since?'Theo dõi từ '+esc(faDate(snap.since))+'. ':'')+
      'So sánh danh sách bạn bè với lần mở trước; không phân biệt được ai xoá ai, chỉ biết người đó không còn trong danh sách. '+
      (log.length?'<a href="#" onclick="clearFriendLog();return false;">Xoá lịch sử</a>':'');
  }
}
function clearFriendLog(){
  jwrite(FLOG_KEY, []);
  var s=jread(FSNAP_KEY, null);
  if(s){ s.pend={}; jwrite(FSNAP_KEY, s); }
  renderFriendActivity();
}
document.addEventListener('click', function(ev){
  var b=ev.target&&ev.target.closest?ev.target.closest('#friendActivity [data-fa]'):null;
  if(!b) return;
  _faTab=b.getAttribute('data-fa')==='gone'?'gone':'new';
  renderFriendActivity();
});

function peoplePost(path, body){
  return apiTimeout(path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)},25000);
}
function personButtons(u,rel){
  var uid=esc(u.uid||'');
  if(rel==='self') return '<span class="p-tag">You</span>';
  if(rel==='friend') return '<span class="p-tag">'+(u.celebrity?'Following':'Friends')+'</span>';
  if(rel==='outgoing') return '<button type="button" class="p-btn ghost p-act" data-act="decline" data-dir="outgoing" data-uid="'+uid+'">Requested · Cancel</button>';
  if(rel==='incoming') return '<label class="p-share"><input type="checkbox" class="p-share-cb"> Share my history</label><div class="p-row"><button type="button" class="p-btn p-act" data-act="accept" data-uid="'+uid+'">Accept</button><button type="button" class="p-btn ghost p-act" data-act="decline" data-dir="incoming" data-uid="'+uid+'">Decline</button></div>';
  if(u.celebrity && celebFull(u)) return '<button type="button" class="p-btn ghost" disabled>Full</button>';
  return '<button type="button" class="p-btn p-act" data-act="add" data-uid="'+uid+'">'+(u.celebrity?'Follow':'Add friend')+'</button>';
}
function celebFull(u){
  var c=u&&u.celebrity_data;
  return !!(c&&c.max_friends&&(c.friend_count||0)>=c.max_friends);
}
function celebSlots(u){
  var c=u&&u.celebrity_data;
  if(!u||!u.celebrity) return '';
  if(!c||!c.max_friends) return '<div class="person-slots">Slots unknown</div>';
  var used=c.friend_count||0, left=c.max_friends-used;
  if(left<=0) return '<div class="person-slots full">Full · '+used+' / '+c.max_friends+'</div>';
  return '<div class="person-slots">'+used+' / '+c.max_friends+' · '+left+' slots left</div>';
}
function personCard(u,rel){
  var name=((u.first_name||'')+' '+(u.last_name||'')).trim()||u.username||u.uid||'';
  return '<div class="person-card" data-uid="'+esc(u.uid||'')+'">'+renderAvatar(u,48)+'<div class="person-info"><div class="person-name">'+esc(name)+'</div><div class="person-user">@'+esc(u.username||u.uid||'')+(u.celebrity?' · Celebrity':'')+'</div>'+celebSlots(u)+'</div><div class="person-actions">'+personButtons(u,rel)+'</div></div>';
}
function searchPeople(){
  var q=(($('peopleQuery')||{}).value||'').trim();
  if(!q) return;
  try{ if(_curPage==='friends') history.replaceState(history.state,'','/friends?q='+encodeURIComponent(q)); }catch(e){}
  var box=$('peopleResult');
  box.innerHTML='<div class="skeleton" style="height:68px"></div>';
  apiTimeout('/api/people/search?q='+encodeURIComponent(q),null,25000).then(function(d){
    if(!d.ok){ box.innerHTML='<div class="people-msg">'+esc(d.error||'Not found')+'</div>'; return; }
    box.innerHTML=personCard(d.user,d.relation);
  }).catch(function(){ box.innerHTML='<div class="people-msg">Network error</div>'; });
}
function loadPeopleRequests(){
  var box=$('peopleRequests');
  if(!box) return;
  loadAppCheckState();
  loadMyInvite();
  apiTimeout('/api/people/requests',null,25000).then(function(d){
    if(!d.ok){ box.innerHTML=''; return; }
    var inc=d.incoming||[], out=d.outgoing||[], h='';
    if(inc.length) h+='<div class="req-head">Friend requests <b>'+inc.length+'</b></div>'+inc.map(function(u){return personCard(u,'incoming')}).join('');
    if(out.length) h+='<div class="req-head">Sent <b>'+out.length+'</b></div>'+out.map(function(u){return personCard(u,'outgoing')}).join('');
    box.innerHTML=h;
  }).catch(function(){});
}
function personAfter(refreshFriends){
  loadPeopleRequests();
  if(refreshFriends) loadFriends(true);
  var q=(($('peopleQuery')||{}).value||'').trim();
  if(q && $('peopleResult') && $('peopleResult').innerHTML) searchPeople();
}
document.addEventListener('click',function(ev){
  var b=ev.target&&ev.target.closest?ev.target.closest('.p-act'):null;
  if(!b||b.disabled) return;
  var uid=b.getAttribute('data-uid'), act=b.getAttribute('data-act');
  b.disabled=true;
  var done=function(d,okMsg,refresh){
    b.disabled=false;
    var msg=$('peopleMsg');
    if(!d||!d.ok){ var em=(d&&d.error)||'Request failed'; toast(em.length>80?'Request rejected, see details below':em); if(msg) msg.textContent=em; return; }
    if(msg) msg.textContent='';
    toast(okMsg); personAfter(refresh);
  };
  var fail=function(){ b.disabled=false; toast('Network error'); };
  if(act==='add'){
    peoplePost('/api/people/add',{uid:uid}).then(function(d){
      done(d,(d&&d.kind==='follow')?'Follow request sent':'Friend request sent',false);
    }).catch(fail);
  }else if(act==='accept'){
    var card=b.closest('.person-card'), cb=card?card.querySelector('.p-share-cb'):null;
    peoplePost('/api/people/accept',{uid:uid,share_history:!!(cb&&cb.checked)}).then(function(d){
      done(d,(d&&d.share_history)?'Accepted, history shared':'Accepted',true);
    }).catch(fail);
  }else if(act==='decline'){
    peoplePost('/api/people/decline',{uid:uid,direction:b.getAttribute('data-dir')||'incoming'}).then(function(d){
      done(d,'Request removed',false);
    }).catch(fail);
  }
});
function loadAppCheckState(){
  var el=$('appcheckState');
  if(!el) return;
  apiTimeout('/api/people/appcheck',null,15000).then(function(d){
    if(!d||!d.ok){ el.textContent=''; return; }
    if(!d.has){ el.textContent=d.provider?'Auto (fetched on demand)':'Not set'; return; }
    if(d.expired){ el.textContent=d.provider?'Auto (refreshing)':'Expired'; return; }
    el.textContent=d.expires_in==null?'Set':('Valid for '+Math.max(1,Math.round(d.expires_in/60))+' min');
  }).catch(function(){});
}
function saveAppCheck(){
  var input=$('appcheckToken');
  if(!input) return;
  peoplePost('/api/people/appcheck',{token:(input.value||'').trim()}).then(function(d){
    if(!d||!d.ok){ toast((d&&d.error)||'Could not save'); return; }
    input.value='';
    toast('App Check token saved');
    loadAppCheckState();
  }).catch(function(){ toast('Network error'); });
}
function loadMyInvite(){
  var el=$('myInvite');
  if(!el) return;
  apiTimeout('/api/people/invite',null,20000).then(function(d){
    if(!d||!d.ok||!d.link){ el.innerHTML=''; return; }
    el.innerHTML='Your link: <a href="#" id="myInviteCopy">'+esc(d.link)+'</a>';
    var a=$('myInviteCopy');
    if(a) a.onclick=function(ev){
      ev.preventDefault();
      try{ navigator.clipboard.writeText(d.link); toast('Link copied'); }catch(e){ toast(d.link); }
    };
  }).catch(function(){});
}
function renderFriendBatch(container,friends,start,batch){
  const end=Math.min(start+batch,friends.length);
  var frag=document.createDocumentFragment();
  for(let i=start;i<end;i++){
    const u=friends[i];
    const row=document.createElement('div');
    row.className='friend-row';
    const streak=(u.streak&&u.streak>0)?`<div class="friend-streak">${u.streak}<i class="bi bi-fire" style="margin-left:3px;color:#FFB800;font-size:14px"></i></div>`:'';
    row.innerHTML=`${renderAvatar(u,60)}<div class="friend-info"><div class="friend-name">${esc(u.first_name||'')} ${esc(u.last_name||'')}</div><div class="friend-user">@${esc(u.username||u.uid||'')}</div></div>${streak}`;
    frag.appendChild(row);
  }
  container.appendChild(frag);
  if(friends.length > 30){
    showProgress('Đang hiện bạn bè ' + end + '/' + friends.length, end, friends.length);
  }
  if(end<friends.length){
    // yield to keep scroll responsive on iPhone 6
    setTimeout(function(){ renderFriendBatch(container,friends,end,batch); }, IS_PHONE ? 32 : 16);
  } else {
    hideProgress(600);
  }
}
/* ===================== Moments (cache + live poll + mobile feed) ===================== */
function normalizeMediaUrl(u){
  if(!u)return'';
  return String(u).replace('firebasestorage.googleapis.com:443','firebasestorage.googleapis.com');
}
/* mediaSrc defined once above with WebP-aware path */
function isPhone(){return window.innerWidth<=520 || IS_PHONE}
function extractCaption(m){
  try{
  if(m.caption)return m.caption;
  if(m.overlays&&m.overlays.length){
    const cap=m.overlays.find(o=>o.overlay_id==='caption:standard')
      || m.overlays.find(o=>o.overlay_type==='caption'||(o.overlay_id&&String(o.overlay_id).startsWith('caption:')));
    if(cap)return(cap.data&&cap.data.text)||cap.alt_text||'';
  }
  return'';
  }catch(e){ return (typeof m.caption==='string'?m.caption:'') || ''; }
}
function timeAgo(seconds){
  if(!seconds)return'';
  const diff=Math.max(0,Math.floor(Date.now()/1000-seconds));
  if(diff<60)return'vừa xong';
  if(diff<3600)return Math.floor(diff/60)+' phút';
  if(diff<86400)return Math.floor(diff/3600)+' giờ';
  return Math.floor(diff/86400)+' ngày';
}
function momentProf(m,friendMap){
  const uidRaw=(typeof m.user==='string')?m.user:((m.user||{}).uid||m.user_id||'');
  const prof=friendMap[uidRaw]||{};
  return {
    uid:uidRaw,
    first_name:m.first_name||prof.first_name||'',
    last_name:m.last_name||prof.last_name||'',
    username:prof.username||'',
    profile_picture_url:mediaSrc(m.profile_picture_url||prof.profile_picture_url||'', 128),
    celebrity:!!(m.from_celebrity||prof.celebrity),
    badge:prof.badge||'',
  };
}
let momentsRendered=0;
var _momentsBootLock = false; // true while opening tab — block scroll-triggered append
var _momentsHiddenAt = 0;
function momentsBatchSize(){ return MOMENTS_GRID_MODE ? Math.max(MOMENT_BATCH, momentsCols()*2) : MOMENT_BATCH; }
// The grid (desktop) and feed (phone) are mutually exclusive per the @media(max-width:520px)
// breakpoint in the CSS — only one is ever visible. Previously both were always built for every
// moment, silently doubling DOM nodes, image decodes and network requests on every device,
// which is a big part of why Moments felt heavy on iPhone 6. IS_PHONE mirrors that same 520px
// cutoff, so we now build only the node that will actually be shown.
var MV_KEY='locket_moments_view_v1';
function readMomentsView(){
  try{ var v=localStorage.getItem(MV_KEY); if(v==='feed'||v==='2'||v==='3'||v==='4') return v; }catch(e){}
  return IS_PHONE?'feed':'3';
}
var MOMENTS_VIEW=readMomentsView();
var MOMENTS_GRID_MODE = MOMENTS_VIEW!=='feed';
function momentsCols(){ return MOMENTS_VIEW==='feed'?1:(parseInt(MOMENTS_VIEW,10)||3); }
function applyMomentsView(){
  var b=document.body;
  b.className=(b.className||'').split(' ').filter(function(c){return c&&c.indexOf('mv-')!==0;})
    .concat([MOMENTS_GRID_MODE?'mv-grid':'mv-feed']).join(' ');
  var g=$('momentsGrid');
  if(g){
    var n=momentsCols();
    g.className='moments-grid cols-'+n;
  }
  var seg=$('mvSeg');
  if(seg){
    var bs=seg.querySelectorAll('button');
    for(var i=0;i<bs.length;i++) bs[i].classList.toggle('active', bs[i].getAttribute('data-mv')===MOMENTS_VIEW);
  }
}
function setMomentsView(v){
  if(v!=='feed'&&v!=='2'&&v!=='3'&&v!=='4') return;
  if(v===MOMENTS_VIEW) return;
  MOMENTS_VIEW=v; MOMENTS_GRID_MODE=(v!=='feed');
  try{ localStorage.setItem(MV_KEY, v); }catch(e){}
  applyMomentsView();
  var items=window._momentItems||momentsCache||[];
  if(items.length) renderMomentsUI(items, true);
}
function initMomentsView(){
  applyMomentsView();
  var seg=$('mvSeg');
  if(seg) seg.addEventListener('click',function(e){
    var b=e.target.closest?e.target.closest('button[data-mv]'):null;
    if(b) setMomentsView(b.getAttribute('data-mv'));
  });
  var rt=null;
  window.addEventListener('resize',function(){ clearTimeout(rt); rt=setTimeout(applyMomentsView,200); });
}
function buildMomentNode(m, idx, friendMap, eager){
  return MOMENTS_GRID_MODE ? buildMomentCard(m, idx, friendMap, eager) : buildFeedSlide(m, idx, friendMap, eager);
}
function momentsActiveContainer(){
  return $(MOMENTS_GRID_MODE ? 'momentsGrid' : 'momentsFeed');
}
function momentKey(m){ return (m&&(m.name||m.thumbnail_url||m.url||m.video_url))||''; }
function bindMomentsClickDelegation(){
  var grid=$('momentsGrid'), feed=$('momentsFeed');
  function onClick(e){
    var el = e.target.closest ? e.target.closest('[data-idx]') : null;
    if(!el) return;
    var idx = parseInt(el.getAttribute('data-idx'), 10);
    if(!isNaN(idx)) openViewer(idx);
  }
  if(grid) grid.addEventListener('click', onClick);
  if(feed) feed.addEventListener('click', onClick);
}

function buildMomentCard(m, idx, friendMap, eager){
  const displayProf=momentProf(m,friendMap);
  const imgUrl=mediaSrc(m.thumbnail_url||m.url||'', THUMB_W);
  const cap=extractCaption(m);
  const t=(m.date&&m.date._seconds)||m.timestamp||m.created_at||0;
  const fullName=((displayProf.first_name||'')+' '+(displayProf.last_name||'')).trim()||displayProf.username||'?';
  const isVid=!!m.video_url;
  const card=document.createElement('div');
  card.className='moment-card';
  card.setAttribute('data-idx', String(idx));
  // placeholder first — real src goes through concurrency queue
  card.innerHTML=
    '<img src="'+TINY_PIXEL+'" data-real="'+esc(imgUrl)+'" alt="" style="background:var(--surface2)">'+
    '<div class="moment-overlay"></div>'+
    (isVid?'<div class="moment-video-badge"><i class="bi bi-play-fill"></i></div>':'')+
    '<div class="moment-top">'+renderAvatar(displayProf,20)+'<span class="mname">'+esc(fullName)+'</span><span class="mtime" data-ts="'+t+'">'+timeAgo(t)+'</span></div>'+
    captionHtml(cap,m);
  var imgEl = card.querySelector('img');
  if(imgEl){ imgEl.decoding='async'; }
  if(imgEl && imgUrl){
    if(eager) enqueueImg(imgEl, imgUrl);
    else imgEl.setAttribute('data-lazy', imgUrl);
  }
  return card;
}
function buildFeedSlide(m, idx, friendMap, eager){
  const displayProf=momentProf(m,friendMap);
  const imgUrl=mediaSrc(m.thumbnail_url||m.url||'', FEED_THUMB_W);
  const cap=extractCaption(m);
  const t=(m.date&&m.date._seconds)||m.timestamp||m.created_at||0;
  const name=((displayProf.first_name||'')+' '+(displayProf.last_name||'')).trim()||displayProf.username||'?';
  const isVid=!!m.video_url;
  const slide=document.createElement('div');
  slide.className='feed-slide';
  slide.setAttribute('data-idx', String(idx));
  slide.innerHTML=
    '<div class="feed-card">'+
      '<img src="'+TINY_PIXEL+'" data-real="'+esc(imgUrl)+'" alt="" style="background:var(--surface2)">'+
      '<div class="moment-overlay"></div>'+
      (isVid?'<div class="moment-video-badge"><i class="bi bi-play-fill"></i></div>':'')+
      captionHtml(cap,m)+
    '</div>'+
    '<div class="feed-meta">'+
      '<div class="feed-name">'+renderAvatar(displayProf,28)+'<span>'+esc(name)+'</span><span class="mtime" data-ts="'+t+'" style="margin-left:auto;color:var(--muted);font-size:12px;font-weight:700">'+timeAgo(t)+'</span></div>'+
    '</div>';
  var imgEl = slide.querySelector('img');
  if(imgEl){ imgEl.decoding='async'; }
  if(imgEl && imgUrl){
    if(eager) enqueueImg(imgEl, imgUrl);
    else imgEl.setAttribute('data-lazy', imgUrl);
  }
  return slide;
}
/* ===== Caption pill: tự chạy chữ khi dài hơn khung ===== */
/* ===== Caption: render đủ loại (standard, static_content gradient + emoji, time, location, weather, music, streak, icon SF Symbol...) ===== */
var CAP_DEFAULT_ICON={location:'location.fill',weather:'cloud.sun.fill',time:'clock.fill',music:'music.note',streak:'flame.fill',review:'star.fill',star_sign:'✨',poll:'📊',color_palette:'🎨',colors:'🎨',locket_count:'🔢'};
/* giao diện mặc định khi overlay không kèm màu (trích từ mẫu của Binhake) */
var CAP_TYPE_STYLE={
  weather:{colors:['#2D9AFF','#6BDCFF'],color:'#FFFFFF'},
  streak:{colors:['#FFD25F','#EAA900'],color:'#00000099'},
  poll:{colors:['#685AF7','#685AF7'],color:'#FFFFFF'},
  music:{colors:['#60514E3D'],color:'#FFFFFFD9'}
};
var CAP_UTILS=[
  {key:'time',label:'Giờ',icon:'🕒',hint:'Giờ hiện tại'},
  {key:'location',label:'Vị trí',icon:'📍',hint:'Bạn đang ở đâu?'},
  {key:'weather',label:'Trưa nắng',icon:'☀',colors:['#2D9AFF','#6BDCFF'],tcolor:'#FFFFFF',hint:'VD: 31°C'},
  {key:'weather',label:'Sáng sớm',icon:'🌅',colors:['#AE88FF','#FFC1AD'],tcolor:'#FFFFFF',hint:'VD: 24°C'},
  {key:'weather',label:'Nhiều mây',icon:'☁',colors:['#7790A6','#AAAAAA'],tcolor:'#FFFFFF',hint:'VD: 27°C'},
  {key:'weather',label:'Chiều',icon:'🌤',colors:['#6C77DA','#FFC896'],tcolor:'#FFFFFF',hint:'VD: 29°C'},
  {key:'weather',label:'Tối',icon:'🌆',colors:['#370C6F','#575CD4'],tcolor:'#FFFFFF',hint:'VD: 26°C'},
  {key:'weather',label:'Khuya',icon:'🌙',colors:['#370C6F','#575CD4'],tcolor:'#FFFFFF',hint:'VD: 23°C'},
  {key:'music',label:'Đang phát',icon:'🎵',colors:['#60514E3D'],tcolor:'#FFFFFFD9',hint:'Tên bài - ca sĩ'},
  {key:'streak',label:'Chuỗi',icon:'🔥',colors:['#FFD25F','#EAA900'],tcolor:'#00000099',hint:'VD: 7'},
  {key:'review',label:'Đánh giá',icon:'⭐',hint:'VD: 5/5 ngon xỉu'},
  {key:'star_sign',label:'Cung hoàng đạo',icon:'✨',hint:'VD: Mùa Song Tử'},
  {key:'poll',label:'Bình chọn',icon:'👍',colors:['#685AF7','#685AF7'],tcolor:'#FFFFFF',hint:'Câu hỏi bình chọn'}
];
var CAP_EMOJIS=['😀','😂','🥹','😍','🥰','😎','🤩','😭','😤','🥱','😴','🤪','🙃','😇','🤔','🫠','🔥','✨','💖','💜','🖤','💀','👀','🙌','👏','🙏','💪','🎉','🎂','🍕','🍜','☕','🧋','🍺','🌈','🌙','☀','⭐','🌸','🌊','🏖','✈','📍','🎵','🎧','📸','💼','📚','🛵','🐶','🐱'];
var CAP_IMG_HOSTS=['storage.googleapis.com','firebasestorage.googleapis.com','flagcdn.com'];
document.addEventListener('error',function(e){
  var t=e.target; if(t&&t.classList&&t.classList.contains('cap-ico-img')) t.style.display='none';
},true);

/* ---- Vẽ icon SF Symbol (sun.max.fill, cloud.rain, clock.fill, location.fill...) bằng SVG, không cần tải file ---- */
function sfSvg(name){
  var n=String(name||'').toLowerCase(), t=n.split('.'), b=t[0];
  function has(k){ return t.indexOf(k)>=0; }
  var f=has('fill');
  function P(d,fl,tr,ev){ return '<path d="'+d+'" fill="'+(fl?'currentColor':'none')+'"'+(ev?' fill-rule="evenodd"':'')+(tr?' transform="'+tr+'"':'')+'/>'; }
  function L(x1,y1,x2,y2){ return '<path d="M'+x1+' '+y1+'L'+x2+' '+y2+'" fill="none"/>'; }
  function Ci(cx,cy,r,fl){ return '<circle cx="'+cx+'" cy="'+cy+'" r="'+r+'" fill="'+(fl?'currentColor':'none')+'"/>'; }
  function sunAt(cx,cy,r,fl,angs){
    var out=Ci(cx,cy,r,fl), i, a, c1, s1;
    for(i=0;i<angs.length;i++){
      a=angs[i]*Math.PI/180; c1=Math.cos(a); s1=Math.sin(a);
      out+=L((cx+(r+1.7)*c1).toFixed(1),(cy+(r+1.7)*s1).toFixed(1),(cx+(r+3.5)*c1).toFixed(1),(cy+(r+3.5)*s1).toFixed(1));
    }
    return out;
  }
  var ALL=[0,45,90,135,180,225,270,315], UL=[135,180,225,270,315], TOP=[180,225,270,315,0];
  var CLOUD='M7 19h10.2a4.3 4.3 0 0 0 .8-8.5A6 6 0 0 0 6.3 9.6 4.7 4.7 0 0 0 7 19z';
  var MOON='M20.5 14.2A8.6 8.6 0 0 1 9.8 3.5a8.6 8.6 0 1 0 10.7 10.7z';
  var BOLT='M13 3 6 13.5h5L10 21l7-10.5h-5z';
  var STAR4='M12 3l2.4 6.6L21 12l-6.6 2.4L12 21l-2.4-6.6L3 12l6.6-2.4z';
  var body='', i;
  if(b==='sun'){
    body = has('haze') ? sunAt(12,8.5,3.4,f,TOP)+L(4,17.5,20,17.5)+L(7,21,17,21) : sunAt(12,12,4.2,f,ALL);
  } else if(b==='moon'){
    if(has('stars')) body=P(MOON,f,'translate(-1.2 1.2) scale(.86)')+P('M18.2 2.8l.9 2.1 2.1.9-2.1.9-.9 2.1-.9-2.1-2.1-.9 2.1-.9z',true);
    else if(has('haze')) body=P(MOON,f,'translate(2 -1.5) scale(.75)')+L(4,17.5,20,17.5)+L(7,21,17,21);
    else body=P(MOON,f);
  } else if(b==='cloud'){
    var precip=has('rain')||has('heavyrain')||has('drizzle')||has('snow')||has('hail')||has('sleet')||has('bolt')||has('fog');
    var acc=has('sun')?'sun':(has('moon')?'moon':'');
    var tr='';
    if(precip) tr=acc?'translate(3.4 -1.4) scale(.78)':'translate(2 -3.4) scale(.84)';
    else if(acc) tr='translate(3.2 2) scale(.8)';
    if(acc==='sun') body+=sunAt(7.5,7.5,2.8,f,UL);
    if(acc==='moon') body+=P(MOON,f,'translate(1 1) scale(.5)');
    body+=P(CLOUD,f,tr);
    if(precip){
      var y0=15.2, mid=!has('bolt');
      if(has('rain')||has('heavyrain')){
        var yl=has('heavyrain')?22:19;
        body+=L(8,y0,7,yl)+L(16,y0,15,yl)+(mid?L(12,y0,11,yl):'');
      }
      if(has('drizzle')) body+=L(8,y0+.4,7.6,y0+2.6)+L(12,y0+.4,11.6,y0+2.6)+L(16,y0+.4,15.6,y0+2.6)+L(10,y0+4.2,9.6,y0+6.4)+L(14,y0+4.2,13.6,y0+6.4);
      if(has('snow')) body+=Ci(8,17,1,true)+Ci(12,19.6,1,true)+Ci(16,17,1,true);
      if(has('hail')) body+=Ci(8,17,1.1,false)+Ci(12,19.6,1.1,false)+Ci(16,17,1.1,false);
      if(has('sleet')) body+=L(8,y0,7,19)+Ci(12,18.6,1,true)+L(16,y0,15,19);
      if(has('fog')) body+=L(6,16.6,18,16.6)+L(8,19.9,16,19.9);
      if(has('bolt')) body+=P('M12.8 14.2 9.6 19.2h3L11.6 23l4.2-5.6h-3.2z',true);
    }
  } else if(b==='snowflake'){
    body=L(12,3,12,21)+L(4.2,7.5,19.8,16.5)+L(4.2,16.5,19.8,7.5);
  } else if(b==='wind'){
    body=P('M3 9h10.5a2.7 2.7 0 1 0-2.7-2.7')+P('M3 13h14.5a3 3 0 1 1-3 3')+L(3,17,9,17);
    if(has('snow')) body+=Ci(19,5,.9,true)+Ci(20.5,9,.9,true);
  } else if(b==='thermometer'){
    body=P('M9.5 14.3V5.2a2.5 2.5 0 0 1 5 0v9.1a4.2 4.2 0 1 1-5 0z',f,'translate(-3 1) scale(.92)');
    if(has('snowflake')) body+=L(18,3.5,18,10.5)+L(14.97,5.25,21.03,8.75)+L(14.97,8.75,21.03,5.25);
    else body+=sunAt(18,7,2,f,ALL);
  } else if(b==='tornado'){
    body=L(4,5,20,5)+L(6,9,18,9)+L(8,13,16,13)+L(10,17,14,17)+L(11.5,21,12.5,21);
  } else if(b==='hurricane'){
    body=Ci(12,12,2,true)+P('M5 9.5A8 8 0 0 1 12 4a6 6 0 0 1 5 2.5')+P('M19 14.5A8 8 0 0 1 12 20a6 6 0 0 1-5-2.5');
  } else if(b==='exclamationmark'){
    body=P('M12 3.5 21 19.5H3z',f&&false)+L(12,10,12,14.5)+Ci(12,17.2,.9,true);
  } else if(b==='smoke'){
    body=P('M4 7c2-2 3 2 5 0s3 2 5 0 3 2 6 0')+P('M4 12.5c2-2 3 2 5 0s3 2 5 0 3 2 6 0')+P('M4 18c2-2 3 2 5 0s3 2 5 0 3 2 6 0');
  } else if(b==='clock'||b==='timer'){
    body=Ci(12,12,9,false)+L(12,7,12,12)+L(12,12,15.5,14);
  } else if(b==='location'){
    body=P('M20.5 3.5 3.5 10.8l6.4 2.4 2.4 6.5z',f);
  } else if(b==='mappin'||b==='mappin.and.ellipse'){
    body=P('M12 21s-6.5-5.6-6.5-11a6.5 6.5 0 1 1 13 0c0 5.4-6.5 11-6.5 11zM12 12.3a2.3 2.3 0 1 0 0-4.6 2.3 2.3 0 0 0 0 4.6z',f,'',true);
  } else if(b==='music'){
    body=P('M9 18V5l11-2v13')+Ci(6.5,18,2.5,true)+Ci(17.5,16,2.5,true);
  } else if(b==='star'){
    body=P('M12 3l2.7 5.6 6.1.9-4.4 4.3 1 6.1L12 17l-5.4 2.9 1-6.1L3.2 9.5l6.1-.9z',f);
  } else if(b==='sparkle'||b==='sparkles'){
    body=P(STAR4,f);
  } else if(b==='flame'){
    body=P('M12 21c-4 0-6.5-2.7-6.5-6.2 0-3.3 2.4-5 3.4-8 .3-.9.5-1.8.4-2.8 3 1.4 4.9 4 5.1 6.3.7-.6 1.2-1.5 1.4-2.5 1.4 1.7 2.7 3.5 2.7 6.1C18.5 18.3 16 21 12 21z',f);
  } else if(b==='heart'){
    body=P('M12 20s-8-4.9-8-10.6A4.4 4.4 0 0 1 12 7a4.4 4.4 0 0 1 8 2.4C20 15.1 12 20 12 20z',f);
  } else if(b==='bolt'){
    body=P(BOLT,f);
  } else if(b==='play'){
    body=P('M8 5v14l11-7z',f);
  } else if(b==='battery'){
    var lv=0; for(i=1;i<t.length;i++){ if(!isNaN(parseInt(t[i],10))) lv=parseInt(t[i],10); }
    body=P('M4 7.5h13a2 2 0 0 1 2 2v5a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2v-5a2 2 0 0 1 2-2z')+L(21.5,10.5,21.5,13.5);
    if(lv>0) body+='<rect x="4" y="9.5" width="'+(lv*13/100).toFixed(1)+'" height="5" rx="1" fill="currentColor" stroke="none"/>';
  }
  if(!body) return '';
  if(has('circle') && (b==='cloud'||b==='snowflake')){
    body='<circle cx="12" cy="12" r="10.5" fill="none"/><g transform="translate(12 12) scale(.58) translate(-12 -12)">'+body+'</g>';
  }
  return '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+body+'</svg>';
}
function capFlagCode(s){
  var a=Array.from(s); if(a.length!==2) return '';
  var c1=a[0].codePointAt(0), c2=a[1].codePointAt(0);
  if(c1<127462||c1>127487||c2<127462||c2>127487) return '';
  return String.fromCharCode(c1-127462+97, c2-127462+97);
}
/* icon có thể là: emoji, tên SF Symbol, URL ảnh (ngôi sao, cờ...). Không bao giờ in thẳng tên symbol ra màn hình. */
function capIconHtml(ic){
  if(!ic) return '';
  var s=String(ic);
  if(s.indexOf('https://')===0){
    var zm=/star_signs[/]([A-Za-z]+)[.]png/.exec(s);
    if(zm && CAP_ZODIAC[zm[1].toLowerCase()]) return '<span class="cap-ico">'+CAP_ZODIAC[zm[1].toLowerCase()]+String.fromCharCode(65038)+'</span>';
    try{
      var u=new URL(s);
      if(CAP_IMG_HOSTS.indexOf(u.hostname)>=0) return '<img class="cap-ico-img" src="'+esc(s)+'" alt="" referrerpolicy="no-referrer" decoding="async">';
    }catch(e){}
    return '';
  }
  if(/^[a-z][a-z0-9]*([.][a-z0-9]+)*$/i.test(s)){
    var svg=sfSvg(s);
    return svg?'<span class="cap-ico">'+svg+'</span>':'';
  }
  var cc=capFlagCode(s);
  if(cc) return '<img class="cap-ico-img" src="https://flagcdn.com/w40/'+cc+'.png" alt="'+esc(s)+'" referrerpolicy="no-referrer">';
  return '<span class="cap-ico">'+esc(s)+'</span>';
}
function capSafeColor(c){ return (typeof c==='string' && /^#[0-9a-fA-F]{3,8}$/.test(c)) ? c : ''; }
/* Bảng màu: gom mọi mã màu hex nằm trong overlay (colors, background, values, alt_text...) */
function capIsHex6(t){ return /^#?[0-9a-fA-F]{6}$/.test(t); }
function capCollectHex(o, out, depth){
  if(o==null || depth>6 || out.length>=12) return;
  if(typeof o==='string'){
    var whole=o.trim();
    if(capIsHex6(whole)){ out.push('#'+whole.replace('#','').toUpperCase()); return; }
    var toks=o.replace(/[^#0-9a-fA-F]+/g,' ').split(' '), i;
    for(i=0;i<toks.length;i++){
      var t=toks[i];
      if(t.charAt(0)==='#' && capIsHex6(t)) out.push(t.toUpperCase());
    }
    return;
  }
  if(Array.isArray(o)){ for(var a=0;a<o.length;a++) capCollectHex(o[a], out, depth+1); return; }
  if(typeof o==='object'){
    for(var k in o){
      if(!Object.prototype.hasOwnProperty.call(o,k)) continue;
      if(k==='text_color'||k==='overlay_id'||k==='icon') continue;
      capCollectHex(o[k], out, depth+1);
    }
  }
}
function capPaletteColors(ov){
  var raw=[]; capCollectHex(ov, raw, 0);
  var seen={}, res=[];
  raw.forEach(function(c){ if(!seen[c]){ seen[c]=1; res.push(c); } });
  return res.slice(0,5);
}
function capIsPalette(ov, type){
  if(type==='color_palette'||type==='colors') return true;
  var probe=((ov&&ov.overlay_id)||'')+' '+((ov&&ov.alt_text)||'')+' '+capIconOf(ov)+' '+(((ov&&ov.data)||{}).text||'');
  return /palette/i.test(probe);
}
var CAP_ZODIAC={aries:'♈',taurus:'♉',gemini:'♊',cancer:'♋',leo:'♌',virgo:'♍',libra:'♎',scorpio:'♏',sagittarius:'♐',capricorn:'♑',aquarius:'♒',pisces:'♓'};
function capIconOf(ov){
  var d=ov&&ov.data||{}, ic=d.icon;
  if(ic && typeof ic==='object') ic=ic.data||ic.emoji||ic.text||ic.name||'';
  return (typeof ic==='string')?ic.slice(0,160):'';
}
function capOverlay(m){
  try{
    var ovs=m&&m.overlays; if(!Array.isArray(ovs)) return null;
    var pick=null, i, o;
    for(i=0;i<ovs.length;i++){
      o=ovs[i]; if(!o||typeof o!=='object') continue;
      var id=String(o.overlay_id||'');
      if(o.overlay_type==='caption'||id.indexOf('caption')===0){
        if(id==='caption:standard') return o;
        if(!pick) pick=o;
      }
    }
    return pick;
  }catch(e){ return null; }
}
function capSpecFromMoment(m, cap){
  var ov=capOverlay(m), d=(ov&&typeof ov.data==='object'&&ov.data)||{};
  var type=String(d.type||'standard');
  var colors=[], bg=d.background&&typeof d.background==='object'?d.background.colors:null;
  if(Array.isArray(bg)) for(var i=0;i<bg.length&&i<4;i++){ var c=capSafeColor(bg[i]); if(c) colors.push(c); }
  var st=CAP_TYPE_STYLE[type];
  if(!colors.length && st) colors=st.colors.slice();
  var text=cap||d.text||'';
  if(!text && type==='time'){
    var t=(m.date&&m.date._seconds)||m.timestamp||m.created_at||0;
    if(t){ var dt=new Date(t*1000); text=('0'+dt.getHours()).slice(-2)+':'+('0'+dt.getMinutes()).slice(-2); }
  }
  var icon=capIconOf(ov);
  if(!icon && type!=='standard' && type!=='static_content') icon=CAP_DEFAULT_ICON[type]||'';
  if(ov && capIsPalette(ov, type)){
    var pal=capPaletteColors(ov);
    if(pal.length) return {text:'', icon:'', colors:[], color:'#FFFFFF', type:'color_palette', swatches:pal};
  }
  return {text:text, icon:icon, colors:colors, color:capSafeColor(d.text_color)||(st&&st.color)||'', type:type, swatches:[]};
}
function capPillHtml(sp){
  var bgcss='', rich=false;
  if(sp.colors.length>=2){ bgcss='background:linear-gradient(135deg,'+sp.colors.join(',')+');'; rich=true; }
  else if(sp.colors.length===1 && !sp.swatches.length){ bgcss='background:'+sp.colors[0]+';'; rich=true; }
  var sw='';
  if(sp.swatches.length){ for(var i=0;i<sp.swatches.length;i++) sw+='<span class="cap-sw" style="background:'+sp.swatches[i]+'"></span>'; bgcss=''; rich=false; }
  var ico=capIconHtml(sp.icon);
  var col=sp.color?'color:'+sp.color+';':'';
  return '<div class="cap-pill'+(rich?' rich':'')+'" style="'+bgcss+'"><div class="cap-clip" style="'+col+'"><span class="cap-in">'+sw+ico+esc(sp.text)+'</span></div></div>';
}
function captionHtml(cap, m){
  var sp;
  try{ sp=capSpecFromMoment(m||{}, cap); }
  catch(e){ sp={text:String(cap||''), icon:'', colors:[], color:'', type:'standard', swatches:[]}; }
  if(!sp || (!sp.text && !sp.swatches.length)) return '';
  try{ return '<div class="moment-caption">'+capPillHtml(sp)+'</div>'; }
  catch(e){ return sp.text ? '<div class="moment-caption"><div class="cap-pill"><div class="cap-clip"><span class="cap-in">'+esc(sp.text)+'</span></div></div></div>' : ''; }
}

var _capRaf=0, _capForce=false, _capResizeT=null;
function fitCaptionsSoon(force){
  if(force) _capForce=true;
  if(_capRaf) return;
  _capRaf=requestAnimationFrame(function(){
    _capRaf=0;
    var f=_capForce; _capForce=false;
    fitCaptions(f);
  });
}

/* ===== Bộ chọn caption mẫu + emoji ===== */
var capSel={key:'',icon:'',colors:null,tcolor:'',auto:false}, CAP_DATA=null, capTab='', capSheetEl=null, capLoading=false;
function resetCapSel(){ capSel={key:'',icon:'',colors:null,tcolor:'',auto:false}; capSelRefresh(); }
function capPresetSpec(key, icon, text, ov){
  var p=(CAP_DATA&&CAP_DATA.presets&&CAP_DATA.presets[key])||null;
  var type=p?p.type:'standard';
  var colors=[], src=(ov&&ov.colors)||(p&&p.colors)||[];
  src.forEach(function(c){ c=capSafeColor(c); if(c) colors.push(c); });
  var st=CAP_TYPE_STYLE[type];
  if(!colors.length && st) colors=st.colors.slice();
  var ic=icon||(p&&p.icon)||CAP_DEFAULT_ICON[type]||'';
  return {text:text, icon:ic, colors:colors, color:capSafeColor((ov&&ov.tcolor)||(p&&p.text_color))||(st&&st.color)||'', type:type, swatches:[]};
}
function capSelRefresh(){
  var bar=$('capSelBar'); if(!bar) return;
  var txt=($('caption')&&$('caption').value||'').trim();
  if(!capSel.key && !capSel.icon){ bar.classList.add('hidden'); bar.innerHTML=''; return; }
  var p=capSel.key&&CAP_DATA&&CAP_DATA.presets[capSel.key];
  var sp=capPresetSpec(capSel.key, capSel.icon, txt||(p&&p.text)||'Xem trước caption', capSel);
  bar.innerHTML='<div class="cap-static">'+capPillHtml(sp)+'</div><button type="button" onclick="resetCapSel()" aria-label="Bỏ caption mẫu">✕</button>';
  bar.classList.remove('hidden');
}
function capLoadData(cb){
  if(CAP_DATA) return cb();
  if(capLoading) return;
  capLoading=true;
  fetch('/api/caption-presets').then(function(r){return r.json()}).then(function(j){
    CAP_DATA=j; capLoading=false; cb();
  },function(){ capLoading=false; toast('Không tải được caption mẫu'); });
}
function ensureCapSheet(){
  if(capSheetEl) return capSheetEl;
  var el=document.createElement('div'); el.className='cap-sheet hidden'; el.id='capSheet';
  el.innerHTML='<div class="cap-sheet-bg" onclick="closeCapPicker()"></div>'+
    '<div class="cap-sheet-body" role="dialog" aria-label="Caption mẫu và emoji">'+
      '<div class="cap-sheet-head"><span>Caption mẫu &amp; emoji</span><button type="button" onclick="closeCapPicker()" aria-label="Đóng">✕</button></div>'+
      '<div class="cap-top"><input class="input" id="capSearch" placeholder="Tìm caption..." oninput="renderCapGrid()" autocomplete="off">'+
      '<input class="input cap-emo-in" id="capEmojiIn" placeholder="😀" maxlength="12" oninput="capSetEmojiInput(this.value)" autocomplete="off" aria-label="Emoji tuỳ chọn"></div>'+
      '<div class="cap-emoji" id="capEmoji"></div>'+
      '<div class="cap-tabs" id="capTabs"></div>'+
      '<div class="cap-grid" id="capGrid"></div>'+
    '</div>';
  document.body.appendChild(el); capSheetEl=el;
  document.addEventListener('keydown',function(e){
    if(!capSheetEl||capSheetEl.classList.contains('hidden')) return;
    if(e.key==='Escape'){ closeCapPicker(); }
    else if(e.key==='Enter' && e.target&&e.target.id==='capSearch'){
      var first=$('capGrid')&&$('capGrid').querySelector('.cap-item'); if(first){ e.preventDefault(); first.click(); }
    }
  });
  return el;
}
function openCapPicker(){
  capLoadData(function(){
    ensureCapSheet().classList.remove('hidden');
    if(!capTab) capTab='__utils';
    renderCapEmoji(); renderCapTabs(); renderCapGrid();
    if(window.matchMedia && matchMedia('(hover:hover) and (pointer:fine)').matches){
      setTimeout(function(){ var q=$('capSearch'); if(q) q.focus(); },60);
    }
  });
}
function closeCapPicker(){ if(capSheetEl) capSheetEl.classList.add('hidden'); }
function capHasNonAscii(v){ for(var i=0;i<v.length;i++){ if(v.charCodeAt(i)>127) return true; } return false; }
function capSetEmojiInput(v){
  v=(v||'').trim();
  capSel.icon=(v && capHasNonAscii(v)) ? Array.from(v).slice(0,8).join('') : '';
  capSel.auto=false;
  renderCapEmoji(); capSelRefresh(); renderCapGrid();
}
function renderCapEmoji(){
  var box=$('capEmoji'); if(!box) return;
  var h='<button type="button" data-e="" class="'+(!capSel.icon?'on':'')+'" title="Dùng icon mặc định của mẫu" aria-label="Dùng icon mặc định của mẫu">🚫</button>';
  CAP_EMOJIS.forEach(function(e){ h+='<button type="button" data-e="'+e+'" class="'+(capSel.icon===e?'on':'')+'">'+e+'</button>'; });
  box.innerHTML=h;
  box.onclick=function(ev){
    var b=ev.target.closest&&ev.target.closest('button'); if(!b) return;
    capSel.icon=b.getAttribute('data-e')||''; capSel.auto=false;
    var ei=$('capEmojiIn'); if(ei) ei.value='';
    renderCapEmoji(); capSelRefresh(); renderCapGrid();
  };
}
function renderCapTabs(){
  var box=$('capTabs'); if(!box||!CAP_DATA) return;
  var h='<button type="button" data-t="__utils" class="'+(capTab==='__utils'?'on':'')+'">Tiện ích</button>';
  CAP_DATA.sections.forEach(function(sec,i){
    if(sec==null) return;
    h+='<button type="button" data-t="'+i+'" class="'+(capTab===String(i)?'on':'')+'">'+esc(sec)+'</button>';
  });
  box.innerHTML=h;
  box.onclick=function(ev){
    var b=ev.target.closest&&ev.target.closest('button'); if(!b) return;
    capTab=b.getAttribute('data-t'); renderCapTabs(); renderCapGrid();
    var g=$('capGrid'); if(g) g.scrollTop=0;
  };
}
function capNorm(t){ try{ return String(t||'').normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/đ/g,'d').toLowerCase(); }catch(e){ return String(t||'').toLowerCase(); } }
function renderCapGrid(){
  var grid=$('capGrid'); if(!grid||!CAP_DATA) return;
  var q=capNorm((($('capSearch')&&$('capSearch').value)||'').trim());
  var h='', n=0, i;
  if(capTab==='__utils' && !q){
    h+='<div class="cap-hint">Chọn loại rồi gõ nội dung vào ô chú thích (VD: nhiệt độ, tên bài hát...).</div>';
    for(i=0;i<CAP_UTILS.length;i++){
      var u=CAP_UTILS[i];
      var sp=capPresetSpec(u.key, capSel.icon||u.icon, u.label, u);
      h+='<button type="button" class="cap-item" data-u="'+i+'">'+capPillHtml(sp)+'</button>'; n++;
    }
  } else {
    var secName=(capTab&&capTab!=='__utils')?CAP_DATA.sections[parseInt(capTab,10)]:null;
    var keys=Object.keys(CAP_DATA.presets);
    for(i=0;i<keys.length && n<200;i++){
      var k=keys[i], p=CAP_DATA.presets[k];
      if(p.type!=='static_content') continue;
      if(q){ if(capNorm(p.text).indexOf(q)<0 && capNorm(p.section).indexOf(q)<0) continue; }
      else if(secName!=null && p.section!==secName) continue;
      var sp2=capPresetSpec(k, capSel.icon||p.icon||'', p.text||'');
      h+='<button type="button" class="cap-item" data-k="'+esc(k)+'">'+capPillHtml(sp2)+'</button>'; n++;
    }
  }
  grid.innerHTML = n ? h : '<div class="cap-empty">Không có caption phù hợp.</div>';
  grid.onclick=function(ev){
    var b=ev.target.closest&&ev.target.closest('.cap-item'); if(!b) return;
    var ui=b.getAttribute('data-u');
    if(ui!==null) pickCapUtil(parseInt(ui,10)); else pickCapPreset(b.getAttribute('data-k'));
  };
}
function pickCapPreset(key){
  var p=CAP_DATA.presets[key]; if(!p) return;
  var inp=$('caption');
  if(capSel.auto) capSel.icon='';
  capSel.key=key; capSel.colors=null; capSel.tcolor=''; capSel.auto=false;
  if(inp){ inp.value=p.text||''; inp.placeholder='Viết gì đó...'; }
  closeCapPicker(); capSelRefresh();
}
function pickCapUtil(i){
  var u=CAP_UTILS[i]; if(!u) return;
  var inp=$('caption');
  if(capSel.auto) capSel.icon='';
  capSel.key=u.key; capSel.colors=u.colors||null; capSel.tcolor=u.tcolor||'';
  if(!capSel.icon){ capSel.icon=u.icon; capSel.auto=true; }
  if(inp){
    if(u.key==='time'){ var d=new Date(); inp.value=('0'+d.getHours()).slice(-2)+':'+('0'+d.getMinutes()).slice(-2); }
    else { inp.value=''; inp.placeholder=u.hint||'Nhập nội dung...'; }
  }
  closeCapPicker(); capSelRefresh();
  if(inp && u.key!=='time'){ try{ inp.focus(); }catch(e){} }
}
function fitCaptions(force){
  var clips=document.querySelectorAll('#momentsGrid .cap-clip, #momentsFeed .cap-clip');
  var todo=[], i, c;
  for(i=0;i<clips.length;i++){
    c=clips[i];
    if(!force && c._fitW && c._fitW===c.clientWidth) continue;
    todo.push(c);
  }
  if(!todo.length) return;
  for(i=0;i<todo.length;i++){
    c=todo[i];
    var tr=c.querySelector('.cap-track');
    if(tr){
      var first=tr.querySelector('.cap-in');
      c.innerHTML=''; c.appendChild(first); c.classList.remove('marq');
    }
  }
  var info=[];
  for(i=0;i<todo.length;i++){
    c=todo[i];
    var inn=c.querySelector('.cap-in');
    info.push({c:c, inn:inn, cw:c.clientWidth, sw:inn?inn.offsetWidth:0, dist:0});
  }
  for(i=0;i<info.length;i++){
    var o=info[i];
    if(!o.cw || !o.inn) continue;
    if(o.sw>o.cw+1){
      var track=document.createElement('span'); track.className='cap-track';
      var b=o.inn.cloneNode(true); b.setAttribute('aria-hidden','true');
      o.c.classList.add('marq');
      o.c.appendChild(track); track.appendChild(o.inn); track.appendChild(b);
      o.dist=o.sw+36;
    }
    o.c._fitW=o.cw;
  }
  for(i=0;i<info.length;i++){
    if(!info[i].dist) continue;
    var t=info[i].c.querySelector('.cap-track');
    if(t) t.style.animationDuration=Math.max(6, info[i].dist/36)+'s';
  }
}
window.addEventListener('resize', function(){
  clearTimeout(_capResizeT);
  _capResizeT=setTimeout(function(){ fitCaptionsSoon(false); }, 250);
});
if(document.fonts && document.fonts.ready){
  document.fonts.ready.then(function(){ fitCaptionsSoon(true); });
}
function appendMomentsBatch(){
  const items=window._momentItems||[];
  if(momentsRendered>=items.length){
    updateMoreLabel();
    if(items.length){
      showProgress('Moments ' + items.length + '/' + items.length, items.length, items.length);
      hideProgress(800);
    }
    return;
  }
  const friendMap={};
  if(friendsCache)friendsCache.forEach(function(f){ friendMap[f.uid]=f; });
  const target=momentsActiveContainer();
  const batch=momentsBatchSize();
  const end=Math.min(momentsRendered+batch, items.length);
  var frag = target ? document.createDocumentFragment() : null;
  for(let idx=momentsRendered; idx<end; idx++){
    // first few: eager so newest shows immediately
    const eager = idx < (IS_PHONE ? 2 : 4);
    try{
      if(frag) frag.appendChild(buildMomentNode(items[idx], idx, friendMap, eager));
    }catch(e){
      console.error('buildMomentNode failed for item', idx, e);
      if(frag){ var ph=document.createElement('div'); ph.className='moment-card'; ph.style.cssText='display:flex;align-items:center;justify-content:center;color:var(--text2);font-size:12px;min-height:120px'; ph.textContent='Không hiển thị được'; frag.appendChild(ph); }
    }
  }
  if(target && frag) target.appendChild(frag);
  fitCaptionsSoon(false);
  momentsRendered=end;
  showProgress('Moments ' + momentsRendered + '/' + items.length, momentsRendered, items.length);
  updateMoreLabel();
  // kick lazy load for newly painted nodes near viewport
  scheduleLazyLoad();
}
function showMomentsEmpty(isError){
  var box=$('momentsEmpty'); if(!box) return;
  box.classList.remove('hidden');
  var icon=$('momentsEmptyIcon'), text=$('momentsEmptyText'), retry=$('momentsEmptyRetry');
  if(icon) icon.className='bi '+(isError?'bi-wifi-off':'bi-collection');
  if(text) text.textContent=isError?'Không tải được Moments':'Chưa có khoảnh khắc nào';
  if(retry) retry.classList.toggle('hidden', !isError);
}
function renderMomentsUI(items, reset){
  const grid=$('momentsGrid'), feed=$('momentsFeed');
  window._momentItems=items;
  if(reset!==false){
    hideNewMomentsPill();
    if(grid) grid.innerHTML='';
    if(feed) feed.innerHTML='';
    momentsRendered=0;
    resetImgProgress();
    // Force top — clearing content must not keep old scroll position
    _momentsBootLock = true;
    try{
      var page=$('page-moments');
      if(page) page.scrollTop = 0;
      if(feed) feed.scrollTop = 0;
    }catch(e){}
  }
  if(!items.length){showMomentsEmpty(false); hideProgress(0); return}
  $('momentsEmpty').classList.add('hidden');
  showProgress('Moments 0/' + items.length, 0, items.length);
  // Paint ONLY the first batch on open — more loads when user scrolls
  appendMomentsBatch();
  bindMomentsScroll();
  startRelativeTimeTicker();
  // One small follow-up batch for smoother first screen (still at top)
  if(momentsRendered<items.length){
    setTimeout(function(){
      appendMomentsBatch();
      scrollMomentsTop();
      setTimeout(function(){ _momentsBootLock = false; }, 180);
    }, IS_PHONE ? 100 : 50);
  } else {
    hideProgress(700);
    setTimeout(function(){ _momentsBootLock = false; }, 180);
  }
}

/* Count fresh items ahead of the currently-rendered top (contiguous new run) */
function countNewMoments(freshItems){
  var oldItems=window._momentItems||[];
  var oldKeys={};
  for(var i=0;i<oldItems.length;i++) oldKeys[momentKey(oldItems[i])]=true;
  var n=0;
  for(var j=0;j<freshItems.length;j++){
    if(oldKeys[momentKey(freshItems[j])]) break;
    n++;
  }
  return n;
}
/* Insert only the new cards at the top instead of tearing down the whole
   grid/feed — avoids re-decoding already-painted images and keeps scroll
   position untouched. Falls back to caller doing a full render if nothing
   new is found. */
function prependNewMoments(freshItems){
  var n=countNewMoments(freshItems);
  if(n<=0){ window._momentItems=freshItems; return false; }
  var newOnes=freshItems.slice(0, n);
  var friendMap={};
  if(friendsCache)friendsCache.forEach(function(f){ friendMap[f.uid]=f; });
  var target=momentsActiveContainer();
  var nodes=target?target.querySelectorAll('[data-idx]'):[];
  for(var x=0;x<nodes.length;x++){
    var old=parseInt(nodes[x].getAttribute('data-idx'),10);
    nodes[x].setAttribute('data-idx', String(old+n));
  }
  var frag=target?document.createDocumentFragment():null;
  for(var idx=0; idx<n; idx++){
    if(frag) frag.appendChild(buildMomentNode(newOnes[idx], idx, friendMap, true));
  }
  if(target && frag) target.insertBefore(frag, target.firstChild);
  fitCaptionsSoon(false);
  window._momentItems=freshItems;
  momentsRendered+=n;
  scheduleLazyLoad();
  return true;
}
var _pendingMoments=null;
/* ===== Moments của riêng 1 người bạn (dropdown) ===== */
window._mu = window._mu || {uid:'', name:'', items:[], hasMore:false, busy:false, gen:0, rounds:0, started:false, saved:null, friends:null, sheet:null};
function muActive(){ return !!(window._mu && window._mu.uid); }
function muName(f){ return ((f.first_name||'')+' '+(f.last_name||'')).trim() || f.username || 'Bạn bè'; }
function updateUserBtn(){
  var btn=$('muBtn'), txt=$('muBtnText'), clr=$('muClear'); if(!btn) return;
  var on=muActive();
  btn.classList.toggle('on', on);
  if(txt) txt.textContent = on ? window._mu.name : 'Tất cả bạn bè';
  if(clr) clr.classList.toggle('hidden', !on);
}
function ensureUserSheet(){
  var M=window._mu; if(M.sheet) return M.sheet;
  var el=document.createElement('div'); el.className='cap-sheet hidden'; el.id='muSheet';
  el.innerHTML='<div class="cap-sheet-bg" onclick="closeUserPicker()"></div>'+
    '<div class="cap-sheet-body" role="dialog" aria-label="Chọn bạn bè">'+
      '<div class="cap-sheet-head"><span>Xem moments của…</span><button type="button" onclick="closeUserPicker()" aria-label="Đóng">✕</button></div>'+
      '<input class="input" id="muSearch" placeholder="Tìm bạn bè..." oninput="renderUserList()" autocomplete="off">'+
      '<div class="mu-list" id="muList"></div>'+
    '</div>';
  document.body.appendChild(el); M.sheet=el;
  document.addEventListener('keydown',function(e){
    if(!M.sheet||M.sheet.classList.contains('hidden')) return;
    if(e.key==='Escape') closeUserPicker();
    else if(e.key==='Enter' && e.target&&e.target.id==='muSearch'){
      var first=$('muList')&&$('muList').querySelector('.mu-row[data-u]:not([data-u=""])'); if(first){ e.preventDefault(); first.click(); }
    }
  });
  return el;
}
function openUserPicker(){
  var M=window._mu;
  ensureUserSheet().classList.remove('hidden');
  var q=$('muSearch'); if(q) q.value='';
  renderUserList();
  if(window.matchMedia && matchMedia('(hover:hover) and (pointer:fine)').matches) setTimeout(function(){ if(q) q.focus(); },60);
  if(!M.friends){
    apiTimeout('/api/friends', null, 30000).then(function(d){
      if(d&&d.ok){ M.friends=(d.friends||[]).slice().sort(function(a,b){ return capNorm(muName(a)).localeCompare(capNorm(muName(b))); }); renderUserList(); }
      else { var l=$('muList'); if(l&&!M.friends) l.innerHTML+='<div class="cap-empty">Không tải được danh sách bạn bè.</div>'; }
    }).catch(function(){});
  }
}
function closeUserPicker(){ var M=window._mu; if(M.sheet) M.sheet.classList.add('hidden'); }
function renderUserList(){
  var M=window._mu, box=$('muList'); if(!box) return;
  var q=capNorm((($('muSearch')&&$('muSearch').value)||'').trim());
  var h='';
  function row(uid,name,sub,avatar){
    return '<button type="button" class="mu-row'+(M.uid===uid?' on':'')+'" data-u="'+esc(uid)+'" data-n="'+esc(name)+'">'+avatar+
      '<div><div class="nm">'+esc(name)+'</div>'+(sub?'<div class="un">'+esc(sub)+'</div>':'')+'</div></button>';
  }
  if(!q){
    h+=row('', 'Tất cả bạn bè', 'Dòng thời gian chung', '<div class="ic">👥</div>');
    h+=row('me','Moments của tôi','Những gì bạn đã đăng','<div class="ic">🙂</div>');
  }
  var list=M.friends||[], n=0;
  for(var i=0;i<list.length;i++){
    var f=list[i], nm=muName(f), un=f.username?('@'+f.username):'';
    if(q && capNorm(nm+' '+un).indexOf(q)<0) continue;
    var av=renderAvatar({first_name:f.first_name||f.username||'?', profile_picture_url:mediaSrc(f.profile_picture_url||'',96), badge:f.badge, celebrity:f.celebrity}, 38);
    h+=row(String(f.uid||''), nm, un, av); n++;
  }
  if(M.friends===null && !q) h+='<div class="cap-empty">Đang tải danh sách bạn bè…</div>';
  else if(!n && q) h='<div class="cap-empty">Không tìm thấy bạn nào.</div>';
  box.innerHTML=h;
  box.onclick=function(ev){
    var b=ev.target.closest&&ev.target.closest('.mu-row'); if(!b) return;
    selectUser(b.getAttribute('data-u')||'', b.getAttribute('data-n')||'');
  };
}
function selectUser(uid, name){
  closeUserPicker();
  if(!uid){ clearUserFilter(); return; }
  startUserMoments(uid, name, false);
}
function startUserMoments(uid, name, fresh){
  var M=window._mu;
  if(!M.uid) M.saved={hasMore:_momentsHasMore, streak:_momentsEmptyStreak};
  M.uid=uid; M.name=name; M.gen++; M.items=[]; M.hasMore=true; M.busy=false; M.rounds=0; M.started=!!fresh&&false;
  updateUserBtn(); hideNewMomentsPill();
  _momentsHasMore=true; _momentsEmptyStreak=0;
  renderMomentsUI([], true);
  var emp=$('momentsEmpty'); if(emp) emp.classList.add('hidden');
  showProgress('Đang tải moments của '+name+'…', 0, 1);
  var st1=$('muStat'); if(st1) st1.textContent='Đang tải…';
  fetchUserMoments(false, !!fresh);
}
function fetchUserMoments(auto, fresh){
  var M=window._mu; if(!M.uid||M.busy) return;
  M.busy=true; var gen=M.gen; updateMoreLabel();
  var url='/api/moments/user?uid='+encodeURIComponent(M.uid)+((M.started||fresh)?'&more=1':'')+(fresh?'&fresh=1':'');
  apiTimeout(url, null, 45000).then(function(d){
    if(gen!==M.gen) return;
    M.busy=false;
    if(!d||!d.ok){ hideProgress(0); toast((d&&d.error)||'Không tải được moments của bạn này'); updateMoreLabel(); return; }
    M.started=true; M.hasMore=d.has_more!==false; _momentsHasMore=M.hasMore;
    var items=(d.moments||[]).filter(function(m){return m&&(m.thumbnail_url||m.video_url||m.url)});
    var prev=window._momentItems||[];
    if(!prev.length){
      M.items=items;
      if(items.length) renderMomentsUI(items, true);
    } else {
      var seen={}; prev.forEach(function(m){ seen[momentKey(m)]=1; });
      var fresh2=items.filter(function(m){ return !seen[momentKey(m)]; });
      if(fresh2.length){ window._momentItems=prev.concat(fresh2); M.items=window._momentItems; appendMomentsBatch(); }
    }
    if(!(window._momentItems||[]).length){
      if(M.hasMore){ showProgress('Đang quét lịch sử… ('+(d.scanned||0)+' moments)', 0, 1); }
      else { hideProgress(0); showMomentsEmpty(false); var t=$('momentsEmptyText'); if(t) t.textContent=M.name+' chưa có khoảnh khắc nào mà bạn xem được'; }
    }
    updateMoreLabel(); pumpMore();
    // keep scanning on its own until the first screen is reasonably full
    var cnt=(window._momentItems||[]).length, stat=$('muStat');
    if(stat) stat.textContent = M.hasMore ? ('Đang tìm thêm… '+cnt+' ảnh') : (cnt+' ảnh');
    // keep paging in the background until the whole history is in (older ones are appended silently)
    if(M.hasMore && ++M.rounds<120){
      setTimeout(function(){ fetchUserMoments(true); }, 120);
    }
  }).catch(function(){ if(gen===M.gen){ M.busy=false; hideProgress(0); updateMoreLabel(); } });
}
function clearUserFilter(){
  var M=window._mu; if(!M.uid) return;
  M.uid=''; M.name=''; M.gen++; M.items=[]; M.busy=false; M.started=false;
  var st0=$('muStat'); if(st0) st0.textContent='';
  updateUserBtn();
  _momentsHasMore=M.saved?M.saved.hasMore:true; _momentsEmptyStreak=0; M.saved=null;
  var all=momentsCache||[];
  if(all.length){ renderMomentsUI(all, true); setTimeout(pollMomentsOnce, 400); }
  else loadMoments(true);
}

function showNewMomentsPill(freshItems){
  if(muActive()){ hideNewMomentsPill(); return; }
  var n=countNewMoments(freshItems);
  var pill=$('momentsNewPill');
  if(n<=0 || !pill){ hideNewMomentsPill(); return; }
  _pendingMoments=freshItems;
  pill.textContent=(n===1?'1 khoảnh khắc mới':n+' khoảnh khắc mới')+' \u2191';
  pill.classList.add('show');
}
function hideNewMomentsPill(){
  _pendingMoments=null;
  var pill=$('momentsNewPill');
  if(pill) pill.classList.remove('show');
}
function applyPendingMoments(){
  if(!_pendingMoments) return;
  var items=_pendingMoments;
  hideNewMomentsPill();
  scrollMomentsTop();
  if(!prependNewMoments(items)) renderMomentsUI(items);
}
function refreshMomentsNow(){
  if(muActive()){ startUserMoments(window._mu.uid, window._mu.name, true); return; }
  var icon=$('momentsRefreshIcon');
  if(icon) icon.classList.add('icon-spin');
  apiTimeout('/api/moments?force=1', null, 20000).then(function(d){
    if(icon) icon.classList.remove('icon-spin');
    if(!d.ok){ toast(d.error||'Không làm mới được Moments'); return; }
    notifyMomentsWarning(d);
    var items=(d.moments||[]).filter(function(m){return m&&(m.thumbnail_url||m.video_url||m.url)});
    if(!items.length && momentsCache.length){
      toast('Không có Moments mới');
      return;
    }
    hideNewMomentsPill();
    scrollMomentsTop();
    applyMomentsNetworkResult(items, d.updated_at, false, {notifyIfNoChange:true});
  }).catch(function(){
    if(icon) icon.classList.remove('icon-spin');
    toast('Lỗi mạng khi làm mới Moments');
  });
}

/* Lazy-load images only when near viewport; unload far ones to free RAM */
function scheduleLazyLoad(){
  if(window._lazyT) return;
  window._lazyT = setTimeout(function(){
    window._lazyT = null;
    runLazyLoad();
  }, 60);
}
function runLazyLoad(){
  pumpMore();
  var root = momentsScrollEl() || document;
  var viewH = (root === document || root === window) ? window.innerHeight : root.clientHeight;
  var scrollTop = (root === document || root === window) ? (window.pageYOffset || document.documentElement.scrollTop) : root.scrollTop;
  var margin = viewH * 1.5;
  var nodes = document.querySelectorAll('#momentsGrid img[data-lazy], #momentsFeed img[data-lazy], #momentsGrid img[data-src-loaded], #momentsFeed img[data-src-loaded]');
  for(var i=0; i<nodes.length; i++){
    var img = nodes[i];
    var card = img.closest ? (img.closest('.moment-card') || img.closest('.feed-slide')) : img.parentNode;
    if(!card) continue;
    var rect = card.getBoundingClientRect ? card.getBoundingClientRect() : {top:0,bottom:0};
    // relative to viewport is fine even inside fixed page
    var near = rect.bottom > -margin && rect.top < viewH + margin;
    var lazy = img.getAttribute('data-lazy');
    var loaded = img.getAttribute('data-src-loaded');
    if(near){
      if(lazy && !loaded){
        img.removeAttribute('data-lazy');
        enqueueImg(img, lazy);
      }
    } else if(loaded && IS_PHONE){
      // unload far images on weak devices (LinkedIn technique)
      img.src = TINY_PIXEL;
      img.setAttribute('data-lazy', loaded);
      img.removeAttribute('data-src-loaded');
    }
  }
}
function momentsScrollEl(){
  // On phone the fixed #page-moments is the scroller; elsewhere feed or window
  const page=$('page-moments');
  if(page && page.classList.contains('active') && isPhone()) return page;
  const feed=$('momentsFeed');
  if(feed && feed.scrollHeight>feed.clientHeight+20) return feed;
  return null;
}
function bindMomentsScroll(){
  // scroll listeners here only drive lazy-load of images near the viewport — kept
  // per-container since that math only needs "is this near visible", not "at the end".
  const page=$('page-moments');
  if(page && !page._boundScroll){
    page._boundScroll=true;
    page.addEventListener('scroll',function(){
      if(!page.classList.contains('active'))return;
      scheduleLazyLoad();
    },false);
  }
  const feed=$('momentsFeed');
  if(feed && !feed._boundScroll){
    feed._boundScroll=true;
    feed.addEventListener('scroll',function(){ scheduleLazyLoad(); },false);
  }
  if(!window._momentsWinScroll){
    window._momentsWinScroll=true;
    window.addEventListener('scroll',function(){
      const p=$('page-moments');
      if(!p||!p.classList.contains('active'))return;
      scheduleLazyLoad();
    },false);
  }
  // "Load more" trigger: one IntersectionObserver watching a 1px sentinel right above
  // the "Đang tải thêm…" label. IntersectionObserver measures against the real browser
  // viewport regardless of *which* ancestor actually scrolls (window on desktop/tablet,
  // the fixed full-screen #page-moments on phone), so this works everywhere without the
  // scrollHeight/clientHeight/scrollTop bookkeeping above ever getting out of sync —
  // that per-container math was the reason "more" could get stuck forever on non-phone
  // layouts where window, not #page-moments, is the actual scroller.
  const sentinel=$('momentsMoreSentinel');
  if(sentinel){
    if(window._momentsMoreObserver && window._momentsMoreObserver.disconnect){
      window._momentsMoreObserver.disconnect();
    }
    window._momentsMoreObserver=null;
    const tryLoadMore=function(){ pumpMore(); };
    if(window.IntersectionObserver){
      window._momentsMoreObserver=new IntersectionObserver(function(entries){
        if(entries.some(function(e){return e.isIntersecting})) tryLoadMore();
      },{root:null, rootMargin:'600px 0px', threshold:0});
      window._momentsMoreObserver.observe(sentinel);
    } else {
      // Very old browsers without IntersectionObserver (pre-iOS 12.2 Safari): fall back
      // to a plain rect check driven off the same scroll listeners already bound above.
      window._momentsMoreObserver = true; // marker so we don't bind this twice
      const rectCheck=function(){
        const r=sentinel.getBoundingClientRect();
        if(r.top < (window.innerHeight || 800) + 600) tryLoadMore();
      };
      if(page) page.addEventListener('scroll', rectCheck, false);
      if(feed) feed.addEventListener('scroll', rectCheck, false);
      window.addEventListener('scroll', rectCheck, false);
    }
  }
}
function scrollMomentsTop(){
  // iOS 12 does not support scrollTo({behavior:'smooth'}) — use scrollTop=0
  function jump(el){
    if(!el) return;
    try{ el.scrollTop=0; }catch(e){}
    try{ if(el.scrollTo) el.scrollTo(0,0); }catch(e){}
  }
  jump(momentsScrollEl());
  jump($('page-moments'));
  jump($('momentsFeed'));
  jump(document.documentElement);
  jump(document.body);
  try{ window.scrollTo(0,0); }catch(e){}
}
let _timeTicker=null;
function startRelativeTimeTicker(){
  if(_timeTicker)return;
  _timeTicker=setInterval(()=>{
    if(document.hidden) return;
    document.querySelectorAll('.mtime[data-ts]').forEach(el=>{
      const ts=Number(el.getAttribute('data-ts'));
      if(ts) el.textContent=timeAgo(ts);
    });
  },30000);
}
function readMomentsLocal(){
  try{
    const raw=localStorage.getItem(MOMENTS_LS_KEY);
    if(!raw) return null;
    const obj=JSON.parse(raw);
    if(!obj||!Array.isArray(obj.moments)) return null;
    return obj;
  }catch(e){return null}
}
function writeMomentsLocal(moments, updatedAt){
  function leanMap(list, cap){
    return (list||[]).slice(0, cap).map(function(m){
      return {
        name:m.name, user:m.user, user_id:m.user_id, thumbnail_url:m.thumbnail_url, url:m.url, video_url:m.video_url,
        date:m.date, timestamp:m.timestamp, created_at:m.created_at, caption:m.caption, overlays:m.overlays,
        first_name:m.first_name, last_name:m.last_name, profile_picture_url:m.profile_picture_url,
        from_celebrity:m.from_celebrity
      };
    });
  }
  var caps = [LOCAL_MOMENTS_CAP, 24, 12, 6];
  for(var i=0;i<caps.length;i++){
    try{
      localStorage.setItem(MOMENTS_LS_KEY, JSON.stringify({
        moments: leanMap(moments, caps[i]),
        updated_at: updatedAt||(Date.now()/1000),
        ts: Date.now()
      }));
      return;
    }catch(e){
      try{ localStorage.removeItem(MOMENTS_LS_KEY); }catch(e2){}
    }
  }
  try{ console.warn('moments local cache unavailable'); }catch(e){}
}
function prefetchMomentImages(items, count){
  // Soft prefetch only a few URLs into the concurrency queue — never flood
  if(!items||!items.length) return;
  var n = Math.min(count || PREFETCH_COUNT, items.length, PREFETCH_COUNT);
  for(var i=0;i<n;i++){
    var m = items[i];
    var u = mediaSrc(m.thumbnail_url||m.url||'', FEED_THUMB_W);
    if(!u) continue;
    // warm browser HTTP cache without attaching to DOM
    var tmp = new Image();
    tmp.src = u;
  }
}
/* Paint memory or localStorage without network. Never clears existing DOM if we have data. */
function ensureMomentsFromCache(){
  if(momentsCache && momentsCache.length){
    // Already in memory — only re-paint if grid/feed is empty (tab was left and DOM wiped)
    var grid=$('momentsGrid'), feed=$('momentsFeed');
    var hasDom = (grid && grid.children.length) || (feed && feed.children.length);
    if(!hasDom){
      renderMomentsUI(momentsCache, true);
      prefetchMomentImages(momentsCache, PREFETCH_COUNT);
    }
    return true;
  }
  var local=readMomentsLocal();
  if(local && local.moments && local.moments.length){
    momentsCache=local.moments;
    momentsUpdatedAt=local.updated_at||(local.ts/1000)||0;
    momentsLoaded=true;
    renderMomentsUI(momentsCache, true);
    prefetchMomentImages(momentsCache, PREFETCH_COUNT);
    return true;
  }
  return false;
}

var _momentsFetchInFlight = false;
var _momentsFetchQueued = false;

function applyMomentsNetworkResult(items, updatedAt, preferPrepend, opts){
  if(muActive()){ return; }
  opts = opts || {};
  if(!items || !items.length){
    // Empty network response must NEVER wipe a healthy local cache (binhake glitch / timeout)
    if(momentsCache && momentsCache.length){
      loggerSoft('Moments network returned empty — keeping local cache of ' + momentsCache.length);
      if(opts.notifyIfNoChange) toast('Không có Moments mới');
      return;
    }
    showMomentsEmpty(false);
    hideProgress(0);
    return;
  }
  var hadCache = momentsCache && momentsCache.length > 0;
  momentsCache = items;
  momentsUpdatedAt = updatedAt || (Date.now()/1000);
  momentsLoaded = true;
  writeMomentsLocal(items, momentsUpdatedAt);

  var onMomentsPage = $('page-moments') && $('page-moments').classList.contains('active');
  if(!onMomentsPage){
    prefetchMomentImages(items, PREFETCH_COUNT);
    return;
  }

  // Compare against what's ACTUALLY painted on screen (window._momentItems), not momentsCache —
  // momentsCache can get silently advanced by pollMomentsOnce() while the user is scrolled down
  // (it shows a tappable pill instead of repainting), which used to leave momentsCache pointing
  // at newer data than the DOM. Comparing against momentsCache made this function think "nothing
  // changed" and bail out, so opening the tab again or pressing Reload appeared to do nothing even
  // though a real update was sitting unpainted. window._momentItems is only ever updated when
  // something was actually painted, so it's the correct baseline.
  var painted = window._momentItems || [];
  var prevTop = painted[0] && momentKey(painted[0]);
  var newTop = items[0] && momentKey(items[0]);
  var fullyPainted = momentsRendered >= painted.length;

  if(hadCache && fullyPainted && prevTop && prevTop === newTop && Math.abs(painted.length - items.length) <= 2){
    // Genuinely nothing new and everything visible is already on screen.
    window._momentItems = items;
    prefetchMomentImages(items, PREFETCH_COUNT);
    if(opts.notifyIfNoChange) toast('Đã là Moments mới nhất');
    return;
  }

  // The feed paints lazily in batches, so "fullyPainted" is almost never true while the user is
  // browsing. Falling through to renderMomentsUI(items,true) used to reset the list to the top
  // on every refresh (tab focus, resume, background sync). While scrolled down, keep the DOM and
  // offer the tappable "new moments" pill instead.
  var _sy=0;
  try{ var _sc=momentsScrollEl(); _sy=(_sc&&_sc.scrollTop)||window.pageYOffset||document.documentElement.scrollTop||0; }catch(e){}
  if(hadCache && painted.length && _sy>250){
    showNewMomentsPill(items);
    prefetchMomentImages(items, PREFETCH_COUNT);
    return;
  }
  if(preferPrepend && hadCache && prependNewMoments(items)){
    prefetchMomentImages(items, PREFETCH_COUNT);
    return;
  }
  // Full paint only when structure actually changed or first load
  renderMomentsUI(items, true);
  prefetchMomentImages(items, PREFETCH_COUNT);
}

function loggerSoft(msg){ try{ console.log('[moments]', msg); }catch(e){} }
var _lastMomentsWarn='';
function notifyMomentsWarning(d){
  try{
    var w=d&&d.warnings&&d.warnings[0];
    if(w&&w!==_lastMomentsWarn){ _lastMomentsWarn=w; toast(String(w)); }
  }catch(e){}
}


var _momentsMoreBusy=false, _momentsHasMore=true, _momentsAutoRounds=2;
function momentTs(m){ return (m&&(m.timestamp||(m.date&&m.date._seconds)))||0; }
var _momentsEmptyStreak=0;
function fetchMoreMoments(auto){
  if(muActive()){ fetchUserMoments(auto); return; }
  if(_momentsMoreBusy||!_momentsHasMore||navigator.onLine===false){ updateMoreLabel(); return; }
  _momentsMoreBusy=true; updateMoreLabel();
  var have=(window._momentItems||[]).length;
  apiTimeout('/api/moments/more?have='+have, null, 45000).then(function(d){
    _momentsMoreBusy=false;
    if(!d||!d.ok){ updateMoreLabel(); return; }
    _momentsHasMore=d.has_more!==false;
    var items=(d.moments||[]).filter(function(m){return m&&(m.thumbnail_url||m.video_url||m.url)});
    var cur=window._momentItems||[];
    if(items.length<=cur.length){
      if(++_momentsEmptyStreak>=2) _momentsHasMore=false;
      updateMoreLabel(); return;
    }
    momentsCache=items;
    momentsUpdatedAt=d.updated_at||momentsUpdatedAt;
    writeMomentsLocal(items, momentsUpdatedAt);
    var scroller=momentsScrollEl();
    var top=(scroller&&scroller.scrollTop)||window.pageYOffset||0;
    var gotNew=true;
    if(top<250){
      renderMomentsUI(items, true);
    } else {
      var lastTs=cur.length?momentTs(cur[cur.length-1]):0;
      var seen={};
      cur.forEach(function(m){ seen[momentKey(m)]=1; });
      var older=items.filter(function(m){ return momentTs(m)<lastTs && !seen[momentKey(m)]; });
      gotNew=older.length>0;
      if(gotNew){ window._momentItems=cur.concat(older); appendMomentsBatch(); }
    }
    if(gotNew) _momentsEmptyStreak=0;
    else if(++_momentsEmptyStreak>=2) _momentsHasMore=false;
    updateMoreLabel();
    if(gotNew) pumpMore();
    if(auto && _momentsAutoRounds>0 && _momentsHasMore){
      _momentsAutoRounds--;
      setTimeout(function(){ fetchMoreMoments(true); }, 300);
    }
  }).catch(function(){ _momentsMoreBusy=false; updateMoreLabel(); });
}

function loadMoments(force){
  if(muActive()){ return; }
  // 1) Always try to show something immediately
  var painted = ensureMomentsFromCache();

  // Skeleton ONLY when we truly have nothing
  if(!painted && !(momentsCache && momentsCache.length)){
    $('momentsEmpty').classList.add('hidden');
    showProgress('Đang tải Moments…', 0, 1);
    var grid=$('momentsGrid'), feed=$('momentsFeed');
    if(grid && !grid.children.length){
      grid.innerHTML=Array(IS_PHONE?2:4).fill('<div class="skeleton" style="width:100%;height:0;padding-bottom:100%;border-radius:14px"></div>').join('');
    }
    if(feed && !feed.children.length){
      feed.innerHTML='<div class="feed-skel"><div class="skeleton"></div><div class="skeleton" style="height:18px;width:60%;border-radius:8px;padding-bottom:0"></div></div>';
    }
  }

  // Soft memory is fresh (<25s) and caller didn't force → skip network
  if(!force && momentsCache.length && (Date.now()/1000 - (momentsUpdatedAt||0)) < 25){
    return;
  }

  // Single-flight: don't stack parallel force fetches on slow iPhone 6
  if(_momentsFetchInFlight){
    _momentsFetchQueued = true;
    return;
  }
  _momentsFetchInFlight = true;

  var q = '?force=1';
  apiTimeout('/api/moments'+q, null, 65000).then(function(d){
    _momentsFetchInFlight = false;
    var queued = _momentsFetchQueued;
    _momentsFetchQueued = false;
    if(!d.ok){
      if(!momentsCache.length){
        toast(d.error||'Không tải được moments');
        showMomentsEmpty(true);
        hideProgress(0);
      } else {
        // Keep old UI — never clear
        toast(d.error||'Không làm mới được Moments');
      }
      if(queued) loadMoments(true);
      return;
    }
    notifyMomentsWarning(d);
    var items=(d.moments||[]).filter(function(m){return m&&(m.thumbnail_url||m.video_url||m.url)});
    applyMomentsNetworkResult(items, d.updated_at, true);
    _momentsHasMore=d.has_more!==false;
    _momentsEmptyStreak=0;
    _momentsAutoRounds=2;
    setTimeout(function(){ fetchMoreMoments(true); }, 500);
    if(queued) loadMoments(true);
  }).catch(function(err){
    _momentsFetchInFlight = false;
    var queued = _momentsFetchQueued;
    _momentsFetchQueued = false;
    if(err && err.aborted){
      // Timeout / tab switch / wifi hop — silent if we already have cache
      if(!momentsCache.length){
        showMomentsEmpty(true);
        hideProgress(0);
      }
      if(queued) setTimeout(function(){ loadMoments(true); }, 1500);
      return;
    }
    if(!momentsCache.length){
      toast('Lỗi mạng khi tải moments');
      showMomentsEmpty(true);
      hideProgress(0);
    } else {
      toast('Lỗi mạng — đang hiện Moments đã lưu');
    }
    if(queued) setTimeout(function(){ loadMoments(true); }, 1200);
  });
}
function preloadMoments(){
  ensureMomentsFromCache();
  var local=readMomentsLocal();
  var need=!(local && (Date.now()-(local.ts||0)<MOMENTS_TTL_MS) && local.moments && local.moments.length);
  var run = function(){
    if(_momentsFetchInFlight) return;
    apiTimeout('/api/moments?force=1', null, 20000).then(function(d){
      if(!d.ok) return;
      var items=(d.moments||[]).filter(function(m){return m&&(m.thumbnail_url||m.video_url||m.url)});
      // Silent: only update memory/localStorage; do not force full UI re-render unless on page
      if(!items.length && momentsCache.length) return;
      momentsCache=items.length ? items : momentsCache;
      if(items.length){
        momentsUpdatedAt=d.updated_at||(Date.now()/1000);
        momentsLoaded=true;
        writeMomentsLocal(items, momentsUpdatedAt);
        prefetchMomentImages(items, PREFETCH_COUNT);
        if($('page-moments') && $('page-moments').classList.contains('active')){
          applyMomentsNetworkResult(items, momentsUpdatedAt, true);
        }
      }
    }).catch(function(){});
  };
  if(need || !local){
    run();
  }else{
    setTimeout(run, 2800);
  }
}
var _pollBusy=false;
function pollMomentsOnce(){
  if(document.hidden||_pollBusy||muActive()) return;            // don't poll in background tabs / overlap requests
  _pollBusy=true; setTimeout(function(){_pollBusy=false},1500);
  try{ pumpMore(); updateMoreLabel(); }catch(e){}
  apiTimeout('/api/moments/poll?since='+encodeURIComponent(momentsUpdatedAt||0), null, 20000).then(function(d){
    if(!d.ok||!d.changed)return;
    const items=(d.moments||[]).filter(function(m){return m&&(m.thumbnail_url||m.video_url||m.url)});
    if(!items.length)return;
    // Never accept empty wipe from poll
    momentsCache=items;
    momentsUpdatedAt=d.updated_at||momentsUpdatedAt;
    try{ writeMomentsLocal(items, momentsUpdatedAt); }catch(e){}
    if(!($('page-moments')&&$('page-moments').classList.contains('active'))) return;
    // Near the top: splice the new cards in without tearing down the grid —
    // cheap and doesn't disturb scroll. Scrolled down browsing older moments:
    // surface a tappable pill instead of silently swallowing the update (the
    // old behaviour — user had to reload the page to ever see them).
    var nearTop=true;
    try{
      nearTop = isPhone()
        ? (!$('page-moments') || $('page-moments').scrollTop < 200)
        : ((window.pageYOffset||document.documentElement.scrollTop||0) < 200);
    }catch(e){}
    if(nearTop) prependNewMoments(items);
    else showNewMomentsPill(items);
  }).catch(function(){});
}
function startMomentsPoll(){
  stopMomentsPoll();
  momentsPollTimer=setInterval(pollMomentsOnce, 8000); // 8s — pairs with server poll that refreshes when cache >40s old
}
function stopMomentsPoll(){
  if(momentsPollTimer){clearInterval(momentsPollTimer);momentsPollTimer=null}
  hideNewMomentsPill();
}
function viewerMediaError(el, msg){
  try{
    el.style.display='none';
    if(!el.parentNode.querySelector('.viewer-error')){
      el.insertAdjacentHTML('afterend',
        '<div class="viewer-error moments-empty" style="position:static">'+
        '<i class="bi bi-exclamation-triangle" style="font-size:36px"></i><div>'+esc(msg)+'</div></div>');
    }
  }catch(e){}
}
/* ===== Viewer + Views realtime (single-flight, tạm dừng khi ẩn tab, không rò rỉ) ===== */
var _viewsToken=0, _viewsTimer=null, _viewsAbort=null, _viewsBusy=false;
var _viewsCache={}, _viewsCacheKeys=[], _viewsActive=null, _viewsSig='';
var _viewsIdle=0, _viewsFail=0, _viewsLastHtml='', _viewsPending=null;
var VIEWS_FAST_MS=4000, VIEWS_SLOW_MS=12000, VIEWS_MAX_CACHE=20;

function viewsDelay(){
  var base=_viewsIdle>=6?VIEWS_SLOW_MS:VIEWS_FAST_MS;
  if(_viewsFail>0) base=Math.min(60000, base*Math.pow(2,_viewsFail));
  return base;
}
function viewsCachePut(mid,d){
  if(!_viewsCache[mid]) _viewsCacheKeys.push(mid);
  _viewsCache[mid]=d;
  while(_viewsCacheKeys.length>VIEWS_MAX_CACHE) delete _viewsCache[_viewsCacheKeys.shift()];
}
function stopViews(){
  _viewsToken++;
  if(_viewsTimer){ clearTimeout(_viewsTimer); _viewsTimer=null; }
  if(_viewsAbort){ try{ _viewsAbort.abort(); }catch(e){} _viewsAbort=null; }
  _viewsBusy=false; _viewsActive=null; _viewsSig=''; _viewsIdle=0; _viewsFail=0;
  _viewsLastHtml=''; _viewsPending=null;
}
function startViews(mid){
  stopViews();
  _viewsActive={mid:mid, token:_viewsToken};
  var c=_viewsCache[mid];
  if(c){ _viewsSig=c.sig||''; renderViews(c); }
  loadViews(!!c);
}
function scheduleViews(){
  if(!_viewsActive||_viewsTimer) return;
  _viewsTimer=setTimeout(function(){ _viewsTimer=null; loadViews(true); }, viewsDelay());
}
function loadViews(silent){
  var act=_viewsActive; if(!act) return;
  if(_viewsTimer){ clearTimeout(_viewsTimer); _viewsTimer=null; }
  if(document.hidden || navigator.onLine===false || _viewsBusy) return;
  var token=act.token, mid=act.mid;
  var ctrl=(typeof AbortController!=='undefined')?new AbortController():null;
  _viewsAbort=ctrl; _viewsBusy=true;
  var killer=setTimeout(function(){ if(ctrl){ try{ ctrl.abort(); }catch(e){} } }, 20000);
  var url='/api/moments/views?uid='+encodeURIComponent(mid)+(_viewsSig?'&sig='+encodeURIComponent(_viewsSig):'');
  var opts={credentials:'same-origin'}; if(ctrl) opts.signal=ctrl.signal;
  fetch(url, opts).then(function(r){ return r.json(); }).then(function(d){
    clearTimeout(killer);
    if(token!==_viewsToken) return;
    _viewsBusy=false; _viewsAbort=null;
    if(!d||!d.ok){
      if(d && d.error==='Not logged in') return;
      _viewsFail++;
      if(!_viewsCache[mid]) renderViewsError((d&&d.error)||'Không tải được lượt xem', mid);
      scheduleViews(); return;
    }
    _viewsFail=0;
    if(d.unchanged){ _viewsIdle++; scheduleViews(); return; }
    _viewsIdle=0; _viewsSig=d.sig||'';
    viewsCachePut(mid, d);
    renderViews(d);
    scheduleViews();
  }).catch(function(){
    clearTimeout(killer);
    if(token!==_viewsToken) return;
    _viewsBusy=false; _viewsAbort=null; _viewsFail++;
    if(!_viewsCache[mid]) renderViewsError('Lỗi mạng', mid);
    scheduleViews();
  });
}
function renderViewsError(msg, mid){
  var list=$('viewerList'); if(!list) return;
  _viewsLastHtml='';
  list.innerHTML=`<div class="people-msg">${esc(msg)}<br><button type="button" class="vs-retry" data-mid="${esc(mid)}" onclick="startViews(this.getAttribute('data-mid'))">Thử lại</button></div>`;
}
function renderViews(d){
  var list=$('viewerList'); if(!list) return;
  var viewers=d.viewers||[], count=d.count||viewers.length;
  var c=$('vsCount'); if(c) c.textContent='Lượt xem · '+count;
  var tally={};
  viewers.forEach(function(v){ if(v.reaction) tally[v.reaction]=(tally[v.reaction]||0)+1; });
  var r=$('vsReact');
  if(r) r.innerHTML=Object.keys(tally).map(function(e){
    return '<span class="vs-chip">'+esc(e)+' '+tally[e]+'</span>';
  }).join('');
  var side=$('viewerSide');
  if(side && side.classList.contains('collapsed')){ _viewsPending=d; return; }
  _viewsPending=null;
  var html=viewers.length
    ? viewers.map(viewerRow).join('')
    : '<div class="people-msg" style="text-align:center;padding:28px 0">Chưa có ai xem</div>';
  if(html===_viewsLastHtml) return;
  _viewsLastHtml=html;
  var keep=list.scrollTop;
  list.innerHTML=html;
  list.scrollTop=keep;
}
function toggleViewsSide(){
  var s=$('viewerSide'); if(!s) return;
  s.classList.toggle('collapsed');
  if(!s.classList.contains('collapsed') && _viewsPending) renderViews(_viewsPending);
}
if(!window._viewsListeners){
  window._viewsListeners=true;
  document.addEventListener('visibilitychange',function(){
    if(!_viewsActive) return;
    if(document.hidden){ if(_viewsTimer){ clearTimeout(_viewsTimer); _viewsTimer=null; } }
    else { _viewsIdle=0; loadViews(true); }
  });
  window.addEventListener('online',function(){ if(_viewsActive){ _viewsFail=0; loadViews(true); } });
}

var _viewerOpenId=null;
function openViewer(idx, fromRoute){
  const m=(window._momentItems||[])[idx]; if(!m)return;
  const v=$('viewerStage');
  const isVid=!!m.video_url;
  const raw=normalizeMediaUrl(m.video_url||m.thumbnail_url||m.url);
  const src=isVid?raw:mediaSrc(raw, 1080);
  const poster=(isVid&&m.thumbnail_url)?mediaSrc(m.thumbnail_url,1080):'';
  const cap=extractCaption(m);
  const mid=m.canonical_uid||m.id||'';
  const showSide=!!(BOOT_UID && m.user===BOOT_UID && mid);
  stopViews();

  const media=isVid
    ? `<video class="viewer-media" src="${esc(src)}" ${poster?`poster="${esc(poster)}"`:''} controls autoplay playsinline onerror="viewerMediaError(this,'Không phát được video')"></video>`
    : `<img class="viewer-media" src="${esc(src)}" alt="" onerror="viewerMediaError(this,'Không tải được ảnh')">`;

  const side=showSide?`
    <aside class="viewer-side" id="viewerSide">
      <div class="vs-head" onclick="toggleViewsSide()">
        <div class="vs-title"><i class="bi bi-eye-fill"></i><span id="vsCount">Lượt xem</span></div>
        <div class="vs-meta"><span id="vsReact"></span><i class="bi bi-chevron-down vs-chev"></i></div>
      </div>
      <div class="viewer-list" id="viewerList">
        <div class="skeleton" style="height:48px;margin:8px 0"></div>
        <div class="skeleton" style="height:48px;margin:8px 0"></div>
        <div class="skeleton" style="height:48px;margin:8px 0"></div>
      </div>
    </aside>`:'';

  v.innerHTML=`
    <div class="viewer-main">
      <div class="viewer-head"><button type="button" class="viewer-close" onclick="closeViewer()" aria-label="Đóng">✕</button></div>
      ${media}
      ${cap?`<div class="viewer-caption">${esc(cap)}</div>`:''}
    </div>${side}`;
  v.classList.remove('hidden');
  document.body.style.overflow='hidden';
  _viewerOpenId=mid||('i'+idx);
  if(!fromRoute && mid) pushRoute('/moments/'+encodeURIComponent(mid), {page:'moments', viewer:1});
  if(showSide) startViews(mid);
}
function closeViewer(fromPop){
  stopViews();
  const v=$('viewerStage');
  if(v){ v.classList.add('hidden'); v.innerHTML=''; }
  document.body.style.overflow='';
  _viewerOpenId=null;
  if(fromPop!==true){
    try{
      if(history.state && history.state.viewer) history.back();
      else if(location.pathname.indexOf('/moments/')===0) history.replaceState({page:'moments'},'','/moments');
    }catch(e){}
  }
}
document.addEventListener('keydown',function(e){
  var v=$('viewerStage');
  if(e.key==='Escape' && v && !v.classList.contains('hidden')) closeViewer();
});

/* ===== Router: mỗi tab / ảnh có địa chỉ riêng ===== */
var ROUTES={dash:'/',upload:'/upload',moments:'/moments',friends:'/friends'};
var PAGE_TITLES={dash:'Locket Mini',upload:'Đăng khoảnh khắc · Locket Mini',moments:'Moments · Locket Mini',friends:'Bạn bè · Locket Mini'};
function routeFromPath(path){
  path=String(path||'/');
  while(path.length>1 && path.charAt(path.length-1)==='/') path=path.slice(0,-1);
  if(path==='/upload') return {page:'upload'};
  if(path==='/friends') return {page:'friends'};
  if(path==='/moments') return {page:'moments'};
  if(path.indexOf('/moments/')===0){
    var id=''; try{ id=decodeURIComponent(path.slice(9)); }catch(e){}
    if(/^[A-Za-z0-9_-]{1,64}$/.test(id)) return {page:'moments', moment:id};
    return {page:'moments'};
  }
  return {page:'dash'};
}
function setRouteTitle(name){ try{ document.title=PAGE_TITLES[name]||'Locket Mini'; }catch(e){} }
function pushRoute(path, state){
  try{
    if(location.pathname+location.search===path) return;
    history.pushState(state||{}, '', path);
  }catch(e){}
}
function showPage(name, opts){
  if(!ROUTES[name]) name='dash';
  var vs=$('viewerStage');
  if(vs && !vs.classList.contains('hidden')) closeViewer(true);
  _showPage(name);
  setRouteTitle(name);
  if(!(opts&&opts.noPush)) pushRoute(ROUTES[name], {page:name});
}
function openMomentById(id, tries){
  if(routeFromPath(location.pathname).moment!==id) return;
  var items=window._momentItems||[];
  for(var i=0;i<items.length;i++){
    if((items[i].canonical_uid||items[i].id)===id){ openViewer(i, true); return; }
  }
  tries=tries||0;
  if(tries<24) setTimeout(function(){ openMomentById(id, tries+1); }, 500);
  else { try{ history.replaceState({page:'moments'},'','/moments'); }catch(e){} }
}
function onPop(){
  var r=routeFromPath(location.pathname);
  var vs=$('viewerStage'), open=!!(vs && !vs.classList.contains('hidden'));
  if(r.page!==_curPage){ if(open){ closeViewer(true); open=false; } _showPage(r.page); setRouteTitle(r.page); }
  if(r.moment) openMomentById(r.moment, 0);
  else if(open) closeViewer(true);
}
function initRouter(){
  var r=routeFromPath(location.pathname);
  var canon=r.moment?('/moments/'+encodeURIComponent(r.moment)):ROUTES[r.page];
  var search=(r.page==='friends')?location.search:'';
  try{ history.replaceState({page:r.page}, '', canon+search); }catch(e){}
  if(r.page!=='dash') _showPage(r.page);
  setRouteTitle(r.page);
  if(r.moment) openMomentById(r.moment, 0);
  if(r.page==='friends' && search){
    try{
      var q=new URLSearchParams(search).get('q');
      if(q && $('peopleQuery')){ $('peopleQuery').value=q; searchPeople(); }
    }catch(e){}
  }
  window.addEventListener('popstate', onPop);
}

/* ===== Load-more không bao giờ đứng: bơm theo vị trí thật của sentinel ===== */
var _pumpRaf=0;
function pumpMore(){
  if(_pumpRaf) return;
  _pumpRaf=requestAnimationFrame(function(){ _pumpRaf=0; pumpMoreNow(); });
}
function sentinelNear(){
  var p=$('page-moments'), s=$('momentsMoreSentinel');
  if(!p||!s||!p.classList.contains('active')) return false;
  return s.getBoundingClientRect().top < (window.innerHeight||800)+600;
}
function pumpMoreNow(){
  if(_momentsBootLock){ setTimeout(pumpMore, 150); return; }
  if(!sentinelNear()) return;
  var items=window._momentItems||[];
  if(momentsRendered<items.length){ appendMomentsBatch(); return; }
  fetchMoreMoments(false);
}
function updateMoreLabel(){
  var more=$('momentsMore'); if(!more) return;
  var items=window._momentItems||[];
  if(!items.length){ more.classList.add('hidden'); return; }
  if(momentsRendered<items.length || _momentsMoreBusy){
    if(more.getAttribute('data-s')!=='busy'){ more.textContent='Đang tải thêm…'; more.setAttribute('data-s','busy'); }
    more.classList.remove('hidden'); return;
  }
  if(_momentsHasMore){
    if(more.getAttribute('data-s')!=='tap'){
      more.innerHTML='<button type="button" class="moments-empty-retry" onclick="forceMore();return false;">Tải thêm</button>';
      more.setAttribute('data-s','tap');
    }
    more.classList.remove('hidden'); return;
  }
  more.classList.add('hidden');
}
function forceMore(){
  _momentsHasMore=true; _momentsEmptyStreak=0;
  var items=window._momentItems||[];
  if(momentsRendered<items.length) appendMomentsBatch(); else fetchMoreMoments(false);
  pumpMore();
}
window.addEventListener('resize', function(){ pumpMore(); });
document.addEventListener('visibilitychange', function(){ if(!document.hidden) pumpMore(); });
function timeAgoShort(sec){
  if(!sec) return '';
  var d=Math.max(0, Math.floor(Date.now()/1000 - sec));
  if(d<60) return 'now';
  if(d<3600) return Math.floor(d/60)+'m';
  if(d<86400) return Math.floor(d/3600)+'h';
  if(d<2592000) return Math.floor(d/86400)+'d';
  return Math.floor(d/2592000)+'mo';
}
function viewerRow(v){
  var name=((v.first_name||'')+' '+(v.last_name||'')).trim()||v.username||v.uid||'';
  return '<div class="viewer-row">'+renderAvatar(v,36)+
    '<div class="viewer-info"><div class="viewer-name">'+esc(name)+'</div>'+
    (v.username?'<div class="viewer-user">@'+esc(v.username)+'</div>':'')+'</div>'+
    (v.reaction?'<span class="viewer-reaction">'+esc(v.reaction)+'</span>':'')+
    '<span class="viewer-time mtime"'+(v.viewed_at?' data-ts="'+v.viewed_at+'"':'')+'>'+(v.viewed_at?timeAgo(v.viewed_at):'')+'</span></div>';
}
/* ===================== Upload: pick / paste / crop ===================== */
function triggerFilePick(){$('fileInput').click()}
function triggerCamera(){const c=$('cameraInput'); if(c) c.click(); else triggerFilePick()}
function onFilePick(e){const f=e.target.files[0];if(f)handleIncomingFile(f); e.target.value=''}
document.addEventListener('paste',(e)=>{
  if(!$('page-upload')||!$('page-upload').classList.contains('active'))return;
  const items=(e.clipboardData||{}).items||[];
  for(const it of items){
    if(it.type&&it.type.startsWith('image/')){
      const f=it.getAsFile(); if(f){handleIncomingFile(f);e.preventDefault();break}
    }
  }
});
/* ===== Ảnh: thu nhỏ từng bước (sắc nét) + encode một lần, tốt nhất trong ngân sách ===== */
function drawSquareHQ(src, sx, sy, sw, sh, size){
  var cur=src, cx=sx, cy=sy, cs=Math.min(sw, sh);
  if(!LOW_POWER){
    while(cs>=size*2){
      var half=Math.max(size, Math.floor(cs/2));
      var t=document.createElement('canvas'); t.width=half; t.height=half;
      var tc=t.getContext('2d');
      tc.imageSmoothingEnabled=true;
      try{ tc.imageSmoothingQuality='high'; }catch(e){}
      tc.drawImage(cur, cx, cy, cs, cs, 0, 0, half, half);
      cur=t; cx=0; cy=0; cs=half;
    }
  }
  var out=document.createElement('canvas'); out.width=size; out.height=size;
  var oc=out.getContext('2d');
  oc.imageSmoothingEnabled=true;
  try{ oc.imageSmoothingQuality='high'; }catch(e){}
  oc.drawImage(cur, cx, cy, cs, cs, 0, 0, size, size);
  return out;
}
function encChain(canvas, type, qs, budget, cb){
  var i=0;
  (function step(){
    canvas.toBlob(function(b){
      if(!b || b.type!==type){ cb(null, false); return; }
      if(b.size<=budget){ cb(b, false); return; }
      if(++i>=qs.length){ cb(b, true); return; }
      step();
    }, type, qs[i]);
  })();
}
/* PNG (lossless) cho ảnh chụp màn hình nếu đủ nhỏ -> WebP 0.96+ -> JPEG. Server không encode lại ảnh đã đẹp. */
function bestBlob(canvas, cb){
  var BUDGET=2800000;
  function viaJpeg(){ encChain(canvas, 'image/jpeg', [0.95,0.9,0.85,0.8], BUDGET, function(b){ cb(b); }); }
  function viaWebp(){
    encChain(canvas, 'image/webp', [0.96,0.92,0.88,0.84], BUDGET, function(b, over){
      if(b && !over) cb(b); else viaJpeg();
    });
  }
  if(LOW_POWER){ canvas.toBlob(cb, 'image/jpeg', CAPTURE_JPEG_Q); return; }
  if(_bestPng){
    canvas.toBlob(function(p){
      if(p && p.type==='image/png' && p.size<=BUDGET) cb(p); else viaWebp();
    }, 'image/png');
  } else viaWebp();
}

function handleIncomingFile(f){
  _bestPng=/png/i.test((f&&f.type)||'');
  originalFile=f; isVideo=f.type.startsWith('video');
  const url=URL.createObjectURL(f);
  if(isVideo){
    openVideoCropStage(f, function(cropJson, blob){ finalizeVideoSelection(blob, cropJson, f.name); });
    return;
  }
  // If the picked photo is already a perfect square, skip the crop step
  // entirely — just resize/compress it to CAPTURE_SIZE and go straight to
  // caption. Cropper.js still runs for anything that actually needs cropping.
  const probe=new Image();
  probe.onload=function(){
    if(probe.naturalWidth>0 && probe.naturalWidth===probe.naturalHeight){
      const c=drawSquareHQ(probe, 0, 0, probe.naturalWidth, probe.naturalHeight, CAPTURE_SIZE);
      bestBlob(c, function(b){
        croppedBlob=b;
        $('previewImg').src=URL.createObjectURL(b);
        $('previewImg').classList.remove('hidden');
        $('previewVid').classList.add('hidden');
        $('uploadPlaceholder').classList.add('hidden');
        $('uploadActions').classList.remove('hidden');
        if($('queueOnlyBtn')) $('queueOnlyBtn').classList.remove('hidden');
      }, 'image/jpeg', CAPTURE_JPEG_Q);
      return;
    }
    openCropStage(url);
  };
  probe.onerror=function(){ openCropStage(url); };
  probe.src=url;
}
function finalizeVideoSelection(blob, cropJson, filename){
  isVideo=true;
  if(!originalFile) originalFile={name: filename || ('video_'+Date.now()+'.mp4')};
  croppedBlob=blob;
  originalVideoBlob=blob;
  videoSpeedFactor=1;
  videoCropPayload=cropJson; videoCropOriginal=cropJson; videoThumbBlob=null;
  // Keep prior thumb if caller already captured one (live record); else null until loadeddata/refresh
  if(!videoThumbBlob) videoThumbBlob=null;
  _speedRenderToken++;
  setSpeedBusy(false);
  $('previewImg').classList.add('hidden');
  $('previewVid').classList.remove('hidden');
  var pv=$('previewVid');
  if(pv._u){ try{ URL.revokeObjectURL(pv._u); }catch(e){} }
  pv._u=URL.createObjectURL(blob);
  pv.src=pv._u;
  applyPreviewCrop(cropJson);
  try{ pv.dataset.baked = '0'; }catch(e){}
  try{ pv.playbackRate = 1; }catch(e){}
  $('uploadPlaceholder').classList.add('hidden');
  $('uploadActions').classList.remove('hidden');
  if($('queueOnlyBtn')) $('queueOnlyBtn').classList.remove('hidden');
  initVideoSpeedSlider();
  setSpeedLabel(1);
  updateSpeedChipUI(1);
  syncSpeedRange(1);
  // Always grab a still from the finalized clip (full square, not black)
  refreshVideoThumb();
}

/* ---- Đăng không crop: giữ nguyên ảnh, lấp khung 1:1 bằng nền đen hoặc nền mờ ---- */
var cropMode='crop';
try{ var _cm=localStorage.getItem('lm_cropmode'); if(_cm==='black'||_cm==='blur') cropMode=_cm; }catch(e){}
function composeFit(img, mode, S){
  var w=img.naturalWidth||img.width, h=img.naturalHeight||img.height;
  var f=Math.min(S/w, S/h);
  var dw=Math.max(1,Math.round(w*f)), dh=Math.max(1,Math.round(h*f));
  // 1) thu nhỏ ảnh về đúng kích thước hiển thị (giảm nửa nhiều bước cho nét)
  var cur=img, cw=w, ch=h;
  while(!LOW_POWER && cw/2>=dw && ch/2>=dh){
    var nw=Math.floor(cw/2), nh=Math.floor(ch/2);
    var t=document.createElement('canvas'); t.width=nw; t.height=nh;
    var tc=t.getContext('2d'); tc.imageSmoothingEnabled=true;
    try{ tc.imageSmoothingQuality='high'; }catch(e){}
    tc.drawImage(cur,0,0,cw,ch,0,0,nw,nh);
    cur=t; cw=nw; ch=nh;
  }
  var small=document.createElement('canvas'); small.width=dw; small.height=dh;
  var sc=small.getContext('2d'); sc.imageSmoothingEnabled=true;
  try{ sc.imageSmoothingQuality='high'; }catch(e){}
  sc.drawImage(cur,0,0,cw,ch,0,0,dw,dh);
  // 2) khung vuông
  var out=document.createElement('canvas'); out.width=S; out.height=S;
  var c=out.getContext('2d');
  c.fillStyle='#000'; c.fillRect(0,0,S,S);
  if(mode==='blur' && (dw<S || dh<S)){
    // nền mờ dạng gradient: lấy vùng giữa ảnh, thu cực nhỏ rồi phóng to mượt (chạy được cả Safari)
    var side=Math.min(dw,dh), sx=Math.floor((dw-side)/2), sy=Math.floor((dh-side)/2);
    var tiny=document.createElement('canvas'); tiny.width=tiny.height=16;
    var tn=tiny.getContext('2d'); tn.imageSmoothingEnabled=true;
    try{ tn.imageSmoothingQuality='high'; }catch(e){}
    tn.drawImage(small,sx,sy,side,side,0,0,16,16);
    var mid=document.createElement('canvas'); mid.width=mid.height=Math.max(64,Math.round(S/8));
    var md=mid.getContext('2d'); md.imageSmoothingEnabled=true;
    try{ md.imageSmoothingQuality='high'; }catch(e){}
    md.drawImage(tiny,0,0,mid.width,mid.height);
    c.imageSmoothingEnabled=true;
    try{ c.imageSmoothingQuality='high'; }catch(e){}
    c.drawImage(mid,0,0,S,S);
    c.fillStyle='rgba(0,0,0,.30)'; c.fillRect(0,0,S,S);
  }
  c.drawImage(small,Math.round((S-dw)/2),Math.round((S-dh)/2));
  return out;
}
function setCropMode(m){
  cropMode=m;
  try{ localStorage.setItem('lm_cropmode', m); }catch(e){}
  var seg=$('fitSeg');
  if(seg) Array.prototype.forEach.call(seg.querySelectorAll('button'), function(b){
    b.classList.toggle('on', b.getAttribute('data-m')===m);
  });
  var cont=document.querySelector('#cropStage .cropper-container');
  var pv=$('fitPreview'), area=$('cropArea'), hint=$('cropHint');
  if(m==='crop'){
    if(pv) pv.style.display='none';
    if(cont) cont.style.display='';
    try{ if(cropper) cropper.resize(); }catch(e){}
    if(hint) hint.textContent='Kéo, phóng to/nhỏ để căn ảnh vuông';
    return;
  }
  if(cont) cont.style.display='none';
  if(hint) hint.textContent = m==='black' ? 'Giữ nguyên toàn bộ ảnh, phần thừa tô đen' : 'Giữ nguyên toàn bộ ảnh, phần thừa là nền mờ cùng màu ảnh';
  if(!pv || !area) return;
  var side=Math.max(120, Math.min(area.clientWidth, area.clientHeight));
  pv.style.width=side+'px'; pv.style.height=side+'px';
  pv.style.display='block';
  var src=composeFit($('cropImg'), m, 640);
  pv.getContext('2d').drawImage(src,0,0,640,640);
}

function openCropStage(url){
  $('cropImg').src=url;
  const stage=$('cropStage');
  stage.classList.add('open');
  document.body.style.overflow='hidden';
  if(cropper){cropper.destroy()}
  // delay init so layout is fullscreen first (iOS)
  setTimeout(()=>{
    cropper=new Cropper($('cropImg'),{
      aspectRatio:1,viewMode:1,autoCropArea:1,dragMode:'move',
      guides:true,center:true,highlight:false,background:false,responsive:true,toggleDragModeOnDblclick:false,
      ready:function(){ setCropMode(cropMode); },
    });
  },50);
}
function cancelCrop(){
  $('cropStage').classList.remove('open');
  document.body.style.overflow='';
  $('fileInput').value='';
  if($('cameraInput')) $('cameraInput').value='';
  if(!croppedBlob){$('uploadActions').classList.add('hidden')}
  if(cropper){cropper.destroy();cropper=null}
}
function confirmCrop(){
  if(!cropper)return;
  const btn=document.querySelector('#cropStage .crop-header button:last-child');
  if(btn){btn.disabled=true;btn.innerHTML='<span class="spinner light"></span>'}
  let canvas;
  if(cropMode!=='crop'){
    canvas=composeFit($('cropImg'), cropMode, CAPTURE_SIZE);
  } else {
    const rawCv=cropper.getCroppedCanvas(LOW_POWER?{width:CAPTURE_SIZE,height:CAPTURE_SIZE,imageSmoothingQuality:'high'}:{maxWidth:4096,maxHeight:4096,imageSmoothingQuality:'high'});
    canvas=LOW_POWER?rawCv:drawSquareHQ(rawCv, 0, 0, rawCv.width, rawCv.height, CAPTURE_SIZE);
  }
  bestBlob(canvas, b=>{
    croppedBlob=b;
    $('previewImg').src=URL.createObjectURL(b);
    $('previewImg').classList.remove('hidden');
    $('previewVid').classList.add('hidden');
    $('uploadPlaceholder').classList.add('hidden');
    $('uploadActions').classList.remove('hidden');
    if($('queueOnlyBtn')) $('queueOnlyBtn').classList.remove('hidden');
    $('cropStage').classList.remove('open');
    document.body.style.overflow='';
    if(btn){btn.disabled=false;btn.textContent='Xong'}
    cropper.destroy();cropper=null;
  },'image/jpeg',CAPTURE_JPEG_Q);
}
function clearUpload(){
  try{ resetCapSel(); }catch(e){}
  croppedBlob=null;originalFile=null;isVideo=false;videoCropPayload=null;videoThumbBlob=null;
  originalVideoBlob=null;videoSpeedFactor=1;
  $('fileInput').value='';
  if($('cameraInput')) $('cameraInput').value='';
  $('previewImg').classList.add('hidden');$('previewVid').classList.add('hidden');
  if($('videoCropRow')) $('videoCropRow').classList.add('hidden');
  if($('queueOnlyBtn')) $('queueOnlyBtn').classList.add('hidden');
  if(videoSpeedSliderObj) videoSpeedSliderObj.set(1);
  $('uploadActions').classList.add('hidden');
  openCapture();
}

/* ===================== Live camera (in-page, giống Locket gốc) ===================== */
let lcStream=null, lcTrack=null, lcFacing='environment', lcTorchOn=false, lcWantActive=false, lcStarting=false;
let lcZoomCaps=null, lcZoomCurrent=1, lcPinchStartDist=0, lcPinchStartZoom=1;
let lcExposureCaps=null;
var _lcTouchStartPt=null, _lcTouchMoved=false, _lcLastTouchTime=0;
let lcCaptureMode='photo', lcRecorder=null, lcRecordedChunks=[], lcRecordTimer=null, lcRecordStartTs=0;
const LC_MAX_RECORD_MS=15000;

function isLiveCamera(){
  try{
    var v = localStorage.getItem('locket_live_camera');
    // Default ON: in-page camera stays in memory (no Gallery save from system Camera app)
    if(v === null || v === undefined || v === '') return true;
    return v === '1';
  }catch(e){ return true; }
}
function toggleLiveCamera(on){
  try{ localStorage.setItem('locket_live_camera', on?'1':'0'); }catch(e){}
  if(!croppedBlob) openCapture();
  if(on) setTimeout(function(){ scrollUploadCameraIntoView(); }, 80);
}
/** Force .lc-frame to true 1:1 at full parent width — iPhone 6 / iOS 12 safe.
 *  Always measure #liveCam (parent), NEVER the frame itself — after the first
 *  shrink, frame.clientWidth would be the shrunk value and lock us at ~220px.
 */
function _sizeLcFrame(){
  try{
    var cam = $('liveCam');
    var frame = cam && cam.querySelector ? cam.querySelector('.lc-frame') : document.querySelector('#liveCam .lc-frame');
    if(!frame || !cam || cam.classList.contains('hidden')) return;
    // The square shape itself comes ONLY from CSS (.lc-frame's padding-bottom:100%
    // trick — width:100%, height:0, padding-bottom:100% always makes height equal
    // width, no JS needed, works on every browser back to IE6). This used to also
    // force explicit pixel width/height here and disable that CSS rule via a
    // '.sized' class, but on at least one iPhone 6 that pixel math produced a
    // portrait (not square) box — the CSS-only version doesn't have that failure
    // mode, so this function now only re-runs the video cover-crop below.
    _coverLcVideo();
  }catch(e){}
}
/** Manually crop-to-cover the live video into its (always-square, CSS-sized)
 *  frame using explicit pixel geometry instead of CSS object-fit. Old WebKit
 *  (iOS 12 / iPhone 6) has a history of getting object-fit:cover wrong on
 *  <video> inside a transformed/absolutely-positioned ancestor — the frame
 *  itself stays square (that part is CSS, not this function's job), but the
 *  video paints at its native aspect, making the picture look letterboxed
 *  rather than a true square crop. Computing width/height/left/top by hand
 *  sidesteps that: this works identically on every browser, old or new.
 */
function _coverLcVideo(){
  try{
    var v=$('lcVideo');
    var frame=document.querySelector('#liveCam .lc-frame');
    if(!v || !frame) return;
    var vw=v.videoWidth, vh=v.videoHeight;
    var fw=frame.clientWidth||frame.offsetWidth||0, fh=frame.clientHeight||frame.offsetHeight||0;
    if(!vw || !vh || !fw || !fh) return;
    var scale=Math.max(fw/vw, fh/vh);
    var w=Math.ceil(vw*scale), h=Math.ceil(vh*scale);
    v.style.position='absolute';
    v.style.width=w+'px';
    v.style.height=h+'px';
    v.style.left=Math.round((fw-w)/2)+'px';
    v.style.top=Math.round((fh-h)/2)+'px';
    v.style.right='auto';
    v.style.bottom='auto';
  }catch(e){}
}
function scrollUploadCameraIntoView(){
  try{
    _sizeLcFrame();
    var target = $('liveCam');
    if(!target || target.classList.contains('hidden')) target = $('previewBox');
    if(!target) return;
    // Prefer centering the square in the visible area above the bottom nav
    var rect = target.getBoundingClientRect();
    var navH = 64 + 8;
    var viewH = (window.innerHeight || document.documentElement.clientHeight) - navH;
    var idealTop = Math.max(0, (viewH - rect.height) / 2);
    var delta = rect.top - idealTop;
    if(Math.abs(delta) > 12){
      var y = (window.pageYOffset || document.documentElement.scrollTop || 0) + delta;
      try{ window.scrollTo(0, Math.max(0, y)); }catch(e){}
      try{ document.documentElement.scrollTop = Math.max(0, y); }catch(e){}
      try{ document.body.scrollTop = Math.max(0, y); }catch(e){}
    }
  }catch(e){}
}
// Decide what the "upload spot" should show right now: live camera, file-pick box, or leave the
// existing preview/caption alone (a photo is already captured and waiting to be sent).
function openCapture(){
  if(croppedBlob){
    $('previewImg').classList.add('hidden');$('previewVid').classList.add('hidden');
    if($('videoCropRow')) $('videoCropRow').classList.add('hidden');
    if($('queueOnlyBtn')) $('queueOnlyBtn').classList.add('hidden');
    $('uploadActions').classList.add('hidden');
    croppedBlob=null;originalFile=null;isVideo=false;videoThumbBlob=null;videoCropPayload=null;
    originalVideoBlob=null;videoSpeedFactor=1;
    if(videoSpeedSliderObj) videoSpeedSliderObj.set(1);
  }
  if(isLiveCamera()){
    $('previewBox').classList.add('hidden');
    $('uploadPlaceholder').classList.add('hidden');
    $('liveCam').classList.remove('hidden');
    startLiveCamera();
    setTimeout(function(){ scrollUploadCameraIntoView(); }, 60);
  } else {
    stopLiveCamera();
    $('liveCam').classList.add('hidden');
    $('previewBox').classList.remove('hidden');
    $('uploadPlaceholder').classList.remove('hidden');
    triggerFilePick();
  }
}
function stopLiveCamera(){
  lcWantActive=false;
  if(lcStream){ lcStream.getTracks().forEach(t=>t.stop()); lcStream=null; }
  lcTrack=null; lcTorchOn=false; lcZoomCaps=null; lcZoomCurrent=1; lcExposureCaps=null;
  lcStopRecording(true);
  lcCaptureMode='photo';
  const fb=$('lcFlashBtn'); if(fb){ fb.classList.remove('on'); fb.classList.add('hidden'); }
  const zr=$('lcZoomRow'); if(zr){ zr.classList.remove('show'); zr.innerHTML=''; }
  const ec=$('lcExposureCol'); if(ec) ec.classList.remove('show');
  const mr=$('lcModeRow'); if(mr) mr.classList.add('hidden');
  const v=$('lcVideo'); if(v) v.srcObject=null;
}
function startLiveCamera(){
  if(lcStarting) return;
  stopLiveCamera();
  lcWantActive=true; lcStarting=true;
  const hint=$('lcHint'); if(hint) hint.classList.remove('hidden');
  _sizeLcFrame();

  // Prefer exact facing + highest practical resolution. Many mobile browsers
  // still downscale the preview track — we re-apply max from capabilities after open.
  var constraints = {
    audio:false,
    video:{
      facingMode: { exact: lcFacing },
      width: { ideal: LC_WIDTH_IDEAL },
      height: { ideal: LC_HEIGHT_IDEAL },
      frameRate: { ideal: LC_FRAMERATE_IDEAL }
    }
  };

  function openCam(c){
    return navigator.mediaDevices.getUserMedia(c);
  }

  openCam(constraints).catch(function(){
    // exact facingMode often fails on desktop / some Android — fall back to ideal
    return openCam({
      audio:false,
      video:{
        facingMode: { ideal: lcFacing },
        width: { ideal: LC_WIDTH_IDEAL },
        height: { ideal: LC_HEIGHT_IDEAL },
        frameRate: { ideal: LC_FRAMERATE_IDEAL }
      }
    });
  }).catch(function(){
    return openCam({
      audio:false,
      video:{ facingMode: lcFacing, width: { ideal: LOW_POWER ? 640 : 1280 }, height: { ideal: LOW_POWER ? 640 : 720 } }
    });
  }).then(function(s){
    lcStarting=false;
    if(!lcWantActive){ s.getTracks().forEach(function(t){t.stop()}); return; }
    lcStream=s; lcTrack=s.getVideoTracks()[0];
    const v=$('lcVideo');
    try{ v.setAttribute('playsinline',''); v.setAttribute('webkit-playsinline',''); v.muted=true; v.playsInline=true; }catch(e){}
    v.srcObject=s;
    v.classList.toggle('mirrored', lcFacing==='user');
    var tryPlay = function(){ try{ var p=v.play(); if(p&&p.catch) p.catch(function(){}); }catch(e){} };
    tryPlay();
    v.onloadedmetadata = function(){ tryPlay(); _sizeLcFrame(); _coverLcVideo(); scrollUploadCameraIntoView(); };
    if(hint) hint.classList.add('hidden');
    _sizeLcFrame();
    setTimeout(function(){ _sizeLcFrame(); _coverLcVideo(); scrollUploadCameraIntoView(); }, 120);

    try{
      const caps=lcTrack.getCapabilities && lcTrack.getCapabilities();
      const settings=lcTrack.getSettings && lcTrack.getSettings();
      const fb=$('lcFlashBtn');
      if(fb) fb.classList.toggle('hidden', !(caps && caps.torch));

      // Push track to sensor max when browser allows (reduces soft upscale on front cam).
      // Skipped entirely in low-power mode — the smaller ideal size above is the point.
      if(!LOW_POWER && caps && caps.width && caps.height && typeof caps.width.max==='number'){
        var wantW = Math.min(caps.width.max, 1920);
        var wantH = Math.min(caps.height.max, 1080);
        var curW = (settings && settings.width) || 0;
        var curH = (settings && settings.height) || 0;
        if(wantW > curW || wantH > curH){
          lcTrack.applyConstraints({
            width: { ideal: wantW },
            height: { ideal: wantH }
          }).catch(function(){});
        }
      }

      // Continuous AF when available (Chrome/Android). iOS WebKit ignores this — OS AF stays on.
      if(caps && caps.focusMode){
        var modes = Array.isArray(caps.focusMode) ? caps.focusMode : [caps.focusMode];
        var want = modes.indexOf('continuous') >= 0 ? 'continuous'
                  : modes.indexOf('single-shot') >= 0 ? 'single-shot' : null;
        if(want){
          lcTrack.applyConstraints({ advanced: [{ focusMode: want }] }).catch(function(){
            try{ lcTrack.applyConstraints({ focusMode: want }); }catch(e2){}
          });
        }
      }

      setupLcZoom(caps);
      setupLcExposure(caps);
      setupLcModeSwitch();
    }catch(e){}
  }).catch(function(err){
    lcStarting=false;
    if(hint) hint.classList.add('hidden');
    toast('Không mở được camera: '+(err&&err.message?err.message:'bị từ chối quyền'));
    $('liveCameraSwitch').checked=false;
    toggleLiveCamera(false);
  });
}
function flipLiveCamera(e){
  if(e)e.preventDefault();
  if(lcRecorder && lcRecorder.state==='recording'){ toast('Không đổi camera được khi đang quay'); return; }
  lcFacing = lcFacing==='environment' ? 'user' : 'environment';
  startLiveCamera();
}
function toggleTorch(e){
  if(e)e.preventDefault();
  if(!lcTrack) return;
  lcTorchOn=!lcTorchOn;
  $('lcFlashBtn').classList.toggle('on', lcTorchOn);
  try{ lcTrack.applyConstraints({advanced:[{torch:lcTorchOn}]}); }catch(err){}
}
/* Zoom: browser zoom units = FOV relative to main lens on most Android Chrome builds
   (0.5 ultrawide, 1.0 main, 2.0 tele). We ALWAYS snap open to main (1.0) and verify
   via getSettings() — otherwise the stream stays on ultrawide while UI says "1x". */
function setupLcZoom(caps){
  const row=$('lcZoomRow');
  lcZoomCaps=null; lcZoomCurrent=1;
  if(row){ row.classList.remove('show'); row.innerHTML=''; }
  if(!caps || typeof caps.zoom!=='object' || caps.zoom===null) return;
  const min=caps.zoom.min, max=caps.zoom.max, step=caps.zoom.step||0.1;
  if(typeof min!=='number' || typeof max!=='number' || max<=min) return;
  // Front camera zoom is usually digital-only and misleading — skip picker
  if(lcFacing==='user') return;

  lcZoomCaps={min:min,max:max,step:step};

  // Main lens = zoom 1.0 when in range; else device default mid/min
  var main = (min <= 1 && max >= 1) ? 1 : (min <= 1.0 ? Math.min(max, Math.max(min, 1)) : min);

  // Discrete levels that match native Camera labels
  var levels=[];
  function addLevel(z){
    z = Math.min(max, Math.max(min, z));
    // snap to step grid lightly
    if(step > 0) z = Math.round(z / step) * step;
    z = Number(z.toFixed(2));
    if(levels.indexOf(z) === -1) levels.push(z);
  }
  if(min < 0.95) addLevel(min);          // ultrawide (0.5x)
  addLevel(main);                         // main (1x)
  if(max >= 1.8) addLevel(Math.min(max, 2));
  if(max >= 2.8) addLevel(Math.min(max, 3));

  if(row && levels.length >= 2){
    row.innerHTML = levels.map(function(z){
      var label;
      if(Math.abs(z - main) < 0.05) label = '1x';
      else if(z < main) label = (Math.round((z / main) * 10) / 10) + 'x';
      else label = (Math.abs(z - Math.round(z)) < 0.05 ? Math.round(z) : z) + 'x';
      // For ultrawide show 0.5x not 0.5 when main is 1
      if(z < main && min < 0.95 && Math.abs(z - min) < 0.08) label = '0.5x';
      return '<button type="button" class="lc-zoom-btn" data-z="'+z+'" onclick="setLcZoom('+z+');return false;">'+label+'</button>';
    }).join('');
    row.classList.add('show');
  }

  // Force main lens, then re-read actual zoom (apply can fail silently)
  applyLcZoom(main, true);
  setTimeout(function(){ syncLcZoomFromTrack(); }, 120);
  setTimeout(function(){ syncLcZoomFromTrack(); }, 400);
}
function syncLcZoomFromTrack(){
  if(!lcTrack || !lcTrack.getSettings) return;
  try{
    var st = lcTrack.getSettings();
    if(typeof st.zoom === 'number'){
      lcZoomCurrent = st.zoom;
      updateLcZoomButtons(st.zoom);
    }
  }catch(e){}
}
function updateLcZoomButtons(actual){
  const row=$('lcZoomRow');
  if(!row) return;
  var btns=row.querySelectorAll('.lc-zoom-btn');
  var best=-1, bestDist=1e9;
  for(var i=0;i<btns.length;i++){
    var z=parseFloat(btns[i].getAttribute('data-z'));
    var d=Math.abs(z-actual);
    if(d<bestDist){ bestDist=d; best=i; }
  }
  for(var j=0;j<btns.length;j++) btns[j].classList.toggle('active', j===best);
}
function applyLcZoom(z, updateUI){
  if(!lcTrack || !lcZoomCaps) return;
  const clamped=Math.min(Math.max(Number(z), lcZoomCaps.min), lcZoomCaps.max);
  lcZoomCurrent=clamped;
  // Prefer plain constraint (Chrome); fall back to advanced (older)
  var applied=false;
  try{
    var p = lcTrack.applyConstraints({ zoom: clamped });
    if(p && p.then){
      p.then(function(){ applied=true; syncLcZoomFromTrack(); })
       .catch(function(){
         lcTrack.applyConstraints({ advanced: [{ zoom: clamped }] })
           .then(function(){ syncLcZoomFromTrack(); })
           .catch(function(){ syncLcZoomFromTrack(); });
       });
    } else {
      applied=true;
    }
  }catch(err){
    try{ lcTrack.applyConstraints({ advanced: [{ zoom: clamped }] }); }catch(e2){}
  }
  if(updateUI!==false) updateLcZoomButtons(clamped);
  // Verify after hardware settles
  setTimeout(function(){ syncLcZoomFromTrack(); }, 180);
}
function setLcZoom(z){ applyLcZoom(z, true); }
function setupLcExposure(caps){
  // Intentionally disabled — vertical range control looked broken and rarely worked on iOS/WebKit.
  lcExposureCaps=null;
  var col=$('lcExposureCol');
  if(col) col.classList.remove('show');
}
function onLcExposureInput(v){ /* no-op */ }
/* Tap-to-focus — shows the same focus square/pulse as a native camera app on every tap,
   and additionally nudges the real focus point when the browser exposes that control
   (mainly Chrome/Android; WebKit doesn't support it, so on iPhone this is visual-only,
   same as iOS's own camera already auto-focusing continuously in the background). */
function lcDoFocusAt(clientX, clientY){
  var frame=document.querySelector('#liveCam .lc-frame');
  if(!frame) return;
  var rect=frame.getBoundingClientRect();
  if(!rect.width || !rect.height) return;
  var relX=Math.min(Math.max((clientX-rect.left)/rect.width,0),1);
  var relY=Math.min(Math.max((clientY-rect.top)/rect.height,0),1);
  showLcFocusRing(clientX-rect.left, clientY-rect.top);

  if(!lcTrack) return;
  try{
    var caps=lcTrack.getCapabilities && lcTrack.getCapabilities();
    if(!caps) return;

    var advanced=[];
    // Ưu tiên: focusMode + pointsOfInterest (Chrome/Android)
    if(caps.focusMode){
      var modes=Array.isArray(caps.focusMode)?caps.focusMode:[caps.focusMode];
      var mode = modes.indexOf('single-shot')>=0 ? 'single-shot'
               : modes.indexOf('continuous')>=0 ? 'continuous' : null;
      if(mode) advanced.push({focusMode: mode});
    }
    if(caps.pointsOfInterest){
      advanced.push({pointsOfInterest: [{x:relX, y:relY}]} );
    }
    // Fallback: exposure compensation theo vùng chạm (nếu có)
    if(caps.exposureCompensation){
      advanced.push({exposureCompensation: 0});
    }

    if(advanced.length){
      lcTrack.applyConstraints({advanced: advanced}).catch(function(){});
    }
  }catch(e){}
}
function showLcFocusRing(x,y){
  var frame=document.querySelector('#liveCam .lc-frame');
  if(!frame) return;
  var ring=frame.querySelector('.lc-focus-ring');
  if(!ring){
    ring=document.createElement('div');
    ring.className='lc-focus-ring';
    frame.appendChild(ring);
  }
  ring.style.left=x+'px'; ring.style.top=y+'px';
  ring.classList.remove('pulse');
  void ring.offsetWidth; // restart the CSS animation
  ring.classList.add('pulse');
}
/* Pinch-to-zoom (two fingers) and tap-to-focus (one finger, minimal movement) share the
   same touch sequence, so they're disambiguated here by touch count + movement threshold.
   Both branches bail out cheaply when the device doesn't support the underlying capability. */
function lcTouchDist(t){
  var dx=t[0].clientX-t[1].clientX, dy=t[0].clientY-t[1].clientY;
  return Math.sqrt(dx*dx+dy*dy);
}
function lcPinchStart(e){
  if(!e.touches) return;
  if(e.touches.length===2 && lcZoomCaps){
    lcPinchStartDist=lcTouchDist(e.touches);
    lcPinchStartZoom=lcZoomCurrent;
    _lcTouchStartPt=null;
  } else if(e.touches.length===1){
    var t=e.target;
    if(t.closest && t.closest('button,input,.lc-zoom-row,.lc-exposure-col')){
      _lcTouchStartPt=null;
      return;
    }
    _lcTouchStartPt={x:e.touches[0].clientX, y:e.touches[0].clientY};
    _lcTouchMoved=false;
  }
}
function lcPinchMove(e){
  if(!e.touches) return;
  if(e.touches.length===2 && lcZoomCaps && lcPinchStartDist){
    e.preventDefault();
    var ratio=lcTouchDist(e.touches)/lcPinchStartDist;
    applyLcZoom(lcPinchStartZoom*ratio, true);
    return;
  }
  if(e.touches.length===1 && _lcTouchStartPt){
    var dx=e.touches[0].clientX-_lcTouchStartPt.x, dy=e.touches[0].clientY-_lcTouchStartPt.y;
    if(Math.sqrt(dx*dx+dy*dy) > 12) _lcTouchMoved=true;
  }
}
function lcPinchEnd(e){
  lcPinchStartDist=0;
  _lcLastTouchTime=Date.now();
  if(_lcTouchStartPt && !_lcTouchMoved){
    lcDoFocusAt(_lcTouchStartPt.x, _lcTouchStartPt.y);
  }
  _lcTouchStartPt=null; _lcTouchMoved=false;
}
function lcFrameClick(e){
  // Ignore the synthetic click that follows a touch tap — already handled in lcPinchEnd.
  if(Date.now() - _lcLastTouchTime < 600) return;
  // Ignore taps on the flash/zoom/exposure controls that live inside the frame —
  // those already have their own handlers and shouldn't also trigger a focus tap.
  if(e.target.closest && e.target.closest('button,input,.lc-zoom-row,.lc-exposure-col')) return;
  lcDoFocusAt(e.clientX, e.clientY);
}
function finishLiveStill(blob){
  var btn=$('lcShutterBtn'); if(btn) btn.disabled=false;
  if(!blob){ toast('Không chụp được ảnh, thử lại'); return; }
  croppedBlob=blob; isVideo=false; originalFile=null;
  $('previewImg').src=URL.createObjectURL(blob);
  $('previewImg').classList.remove('hidden');
  $('previewVid').classList.add('hidden');
  $('uploadActions').classList.remove('hidden');
  if($('queueOnlyBtn')) $('queueOnlyBtn').classList.remove('hidden');
  stopLiveCamera();
  $('liveCam').classList.add('hidden');
  $('previewBox').classList.remove('hidden');
}
function canvasCaptureFromVideo(v){
  /* Crop the SAME region object-fit:cover shows in the square frame — WYSIWYG.
     Square frame + cover ⇒ center crop of the shorter video axis. */
  var vw=v.videoWidth, vh=v.videoHeight;
  if(!vw || !vh) return null;
  var size=Math.min(vw,vh);
  var sx=(vw-size)/2, sy=(vh-size)/2;
  var out=document.createElement('canvas');
  out.width=CAPTURE_SIZE; out.height=CAPTURE_SIZE;
  var ctx=out.getContext('2d');
  if(lcFacing==='user'){ ctx.translate(CAPTURE_SIZE,0); ctx.scale(-1,1); }
  ctx.imageSmoothingEnabled=true;
  try{ ctx.imageSmoothingQuality='high'; }catch(e){}
  ctx.drawImage(v, sx, sy, size, size, 0, 0, CAPTURE_SIZE, CAPTURE_SIZE);
  return out;
}
function captureLivePhoto(e){
  if(e)e.preventDefault();
  _bestPng=false;
  const v=$('lcVideo');
  if(!v || !v.videoWidth) return;
  const btn=$('lcShutterBtn'); btn.disabled=true;
  const overlay=$('lcFlashOverlay');
  if(overlay){ overlay.classList.add('fire'); setTimeout(function(){ overlay.classList.remove('fire'); },120); }

  if(lcTrack && lcTrack.applyConstraints){
    try{
      lcTrack.applyConstraints({ advanced: [{ focusMode: 'single-shot' }] }).catch(function(){
        try{ lcTrack.applyConstraints({ focusMode: 'single-shot' }); }catch(e2){}
      });
    }catch(e){}
  }

  // Always capture from the live video element so the photo matches what the user sees.
  // ImageCapture.takePhoto() often returns a different FOV/lens than the preview track
  // (especially with multi-cam zoom), which caused "preview one way, photo another".
  var settleMs = 160;
  setTimeout(function(){
    try{
      // Prefer grabFrame when available — same track frames as preview, full res
      if(window.ImageCapture && lcTrack){
        try{
          var ic = new ImageCapture(lcTrack);
          if(ic.grabFrame){
            ic.grabFrame().then(function(bmp){
              var side=Math.min(bmp.width, bmp.height);
              var sx=(bmp.width-side)/2, sy=(bmp.height-side)/2;
              var c=document.createElement('canvas');
              c.width=CAPTURE_SIZE; c.height=CAPTURE_SIZE;
              var ctx=c.getContext('2d');
              ctx.imageSmoothingEnabled=true;
              try{ ctx.imageSmoothingQuality='high'; }catch(e){}
              if(lcFacing==='user'){ ctx.translate(CAPTURE_SIZE,0); ctx.scale(-1,1); }
              ctx.drawImage(bmp, sx, sy, side, side, 0, 0, CAPTURE_SIZE, CAPTURE_SIZE);
              try{ bmp.close(); }catch(e){}
              bestBlob(c, function(b){ finishLiveStill(b); });
            }).catch(function(){ fromVideoEl(); });
            return;
          }
        }catch(e){}
      }
      fromVideoEl();
    }catch(err){
      btn.disabled=false;
      toast('Không chụp được ảnh');
    }
  }, settleMs);

  function fromVideoEl(){
    try{
      var canvas=canvasCaptureFromVideo(v);
      if(!canvas){ btn.disabled=false; toast('Camera chưa sẵn sàng'); return; }
      bestBlob(canvas, function(b){ finishLiveStill(b); });
    }catch(err){
      btn.disabled=false;
      toast('Không chụp được ảnh');
    }
  }
}

/* ===================== Live camera: Photo/Video mode switch ===================== */
// MediaRecorder only exists on Safari 14.3+/iOS 14.3+ — iPhone 6 tops out at iOS 12.5.7,
// so it never has it. Hide the Video mode entirely there instead of showing a button that
// would just fail — same "only offer what the device can actually do" approach as zoom/focus.
function setupLcModeSwitch(){
  const row=$('lcModeRow');
  if(!row) return;
  const supported = (typeof MediaRecorder!=='undefined');
  row.classList.toggle('hidden', !supported);
  setLcCaptureMode('photo');
}
function setLcCaptureMode(mode){
  if(lcRecorder && lcRecorder.state==='recording') return; // don't switch mid-recording
  lcCaptureMode = mode;
  const row=$('lcModeRow');
  if(row){
    var btns=row.querySelectorAll('.lc-mode-btn');
    for(var i=0;i<btns.length;i++) btns[i].classList.toggle('active', btns[i].getAttribute('data-mode')===mode);
  }
  const shutter=$('lcShutterBtn');
  if(shutter) shutter.setAttribute('aria-label', mode==='video' ? 'Quay video' : 'Chụp');
}
function onLcShutterTap(e){
  if(e)e.preventDefault();
  if(lcCaptureMode==='video'){
    if(lcRecorder && lcRecorder.state==='recording') lcStopRecording(false);
    else lcStartRecording();
  } else {
    captureLivePhoto(e);
  }
}
function pickLcMimeType(){
  var candidates=['video/mp4;codecs=avc1,mp4a', 'video/mp4', 'video/webm;codecs=vp9,opus', 'video/webm;codecs=vp8,opus', 'video/webm'];
  for(var i=0;i<candidates.length;i++){
    try{ if(MediaRecorder.isTypeSupported(candidates[i])) return candidates[i]; }catch(e){}
  }
  return '';
}
function lcStartRecording(){
  if(!lcStream || lcRecorder) return;
  var mime=pickLcMimeType();
  try{
    var _bps=LOW_POWER?1500000:4000000;
    lcRecorder = mime ? new MediaRecorder(lcStream, {mimeType:mime, videoBitsPerSecond:_bps}) : new MediaRecorder(lcStream, {videoBitsPerSecond:_bps});
  }catch(e){
    toast('Trình duyệt không hỗ trợ quay video'); return;
  }
  lcRecordedChunks=[];
  lcRecorder.ondataavailable=function(ev){ if(ev.data && ev.data.size) lcRecordedChunks.push(ev.data); };
  lcRecorder.onstop=function(){ finishVideoCapture(); };
  lcRecorder.start(250);
  lcRecordStartTs=Date.now();
  const shutter=$('lcShutterBtn'); if(shutter) shutter.classList.add('recording');
  const rt=$('lcRecordTime'); if(rt) rt.classList.add('show');
  lcRecordTimer=setInterval(lcTickRecordTimer, 200);
  lcTickRecordTimer();
}
function lcTickRecordTimer(){
  var ms=Date.now()-lcRecordStartTs;
  var s=Math.floor(ms/1000);
  var txt=$('lcRecordTimeText');
  if(txt) txt.textContent='0:'+(s<10?'0':'')+s;
  if(ms>=LC_MAX_RECORD_MS) lcStopRecording(false);
}
function lcStopRecording(discard){
  if(lcRecordTimer){ clearInterval(lcRecordTimer); lcRecordTimer=null; }
  const shutter=$('lcShutterBtn'); if(shutter) shutter.classList.remove('recording');
  const rt=$('lcRecordTime'); if(rt) rt.classList.remove('show');
  if(!lcRecorder) return;
  if(discard){
    try{ if(lcRecorder.state!=='inactive') lcRecorder.stop(); }catch(e){}
    lcRecordedChunks=[];
    lcRecorder=null;
    return;
  }
  try{
    if(lcRecorder.state!=='inactive') lcRecorder.stop();
  }catch(e){ lcRecorder=null; }
}
function finishVideoCapture(){
  var mime=(lcRecorder && lcRecorder.mimeType) || 'video/webm';
  var blob=new Blob(lcRecordedChunks, {type:mime});
  lcRecordedChunks=[];
  lcRecorder=null;
  if(!blob.size){ toast('Không quay được video, thử lại nhé'); return; }
  const ext = mime.indexOf('mp4')>=0 ? 'mp4' : 'webm';
  const filename='lc_video_'+Date.now()+'.'+ext;
  // Grab the thumb frame from the still-live feed before stopLiveCamera() tears
  // down the stream — drawImage() below captures synchronously, so this is safe
  // even though the actual JPEG encode (toBlob) finishes asynchronously after.
  stopLiveCamera();
  $('liveCam').classList.add('hidden');
  $('previewBox').classList.remove('hidden');
  originalFile={name:filename};
  openVideoCropStage(blob, function(cropJson, croppedBlobOut){
    finalizeVideoSelection(croppedBlobOut, cropJson, filename);
  });
}
/* ===================== Offline upload queue (IndexedDB) ===================== */
const QDB_NAME='locket_upload_queue_v1', QDB_STORE='jobs';
let _qdb=null, _queueFlushing=false;
function openQdb(){
  return new Promise((resolve,reject)=>{
    if(_qdb){resolve(_qdb);return}
    const req=indexedDB.open(QDB_NAME,1);
    req.onupgradeneeded=()=>{const db=req.result; if(!db.objectStoreNames.contains(QDB_STORE)) db.createObjectStore(QDB_STORE,{keyPath:'id'});};
    req.onsuccess=()=>{
      _qdb=req.result;
      _qdb.onclose=function(){ _qdb=null; };
      _qdb.onversionchange=function(){ try{ _qdb.close(); }catch(e){} _qdb=null; };
      resolve(_qdb);
    };
    req.onerror=()=>reject(req.error);
  });
}
function qWithRetry(run){
  return run().catch(err=>{
    // Safari/WKWebView can force-close an idle IndexedDB connection while the
    // tab is backgrounded; the cached handle then throws on the next use.
    // Drop it and reopen once instead of failing the whole upload.
    _qdb=null;
    return run();
  });
}
function qAll(){
  return qWithRetry(()=>openQdb().then(db=>new Promise((resolve,reject)=>{
    const tx=db.transaction(QDB_STORE,'readonly');
    const req=tx.objectStore(QDB_STORE).getAll();
    req.onsuccess=()=>resolve((req.result||[]).sort((a,b)=>a.created-b.created));
    req.onerror=()=>reject(req.error);
  })));
}
function qPut(job){
  return qWithRetry(()=>openQdb().then(db=>new Promise((resolve,reject)=>{
    const tx=db.transaction(QDB_STORE,'readwrite');
    tx.objectStore(QDB_STORE).put(job);
    tx.oncomplete=()=>resolve();
    tx.onerror=()=>reject(tx.error);
  })));
}
function qDel(id){
  return qWithRetry(()=>openQdb().then(db=>new Promise((resolve,reject)=>{
    const tx=db.transaction(QDB_STORE,'readwrite');
    tx.objectStore(QDB_STORE).delete(id);
    tx.oncomplete=()=>resolve();
    tx.onerror=()=>reject(tx.error);
  })));
}
function blobToDataUrl(blob){
  return new Promise((resolve,reject)=>{
    const r=new FileReader();
    r.onload=()=>resolve(r.result);
    r.onerror=()=>reject(r.error);
    r.readAsDataURL(blob);
  });
}
function dataUrlToBlob(dataUrl){
  const parts=String(dataUrl).split(',');
  const mime=(parts[0].match(/:(.*?);/)||[])[1]||'image/jpeg';
  const bin=atob(parts[1]);
  const arr=new Uint8Array(bin.length);
  for(let i=0;i<bin.length;i++) arr[i]=bin.charCodeAt(i);
  return new Blob([arr],{type:mime});
}
function statusLabel(st){
  if(st==='pending') return 'Chờ mạng…';
  if(st==='uploading') return 'Đang đăng…';
  if(st==='error') return 'Lỗi — sẽ thử lại';
  if(st==='done') return 'Đã đăng';
  return st||'';
}
async function renderQueue(){
  const box=$('queueBox'), list=$('queueList'), count=$('queueCount');
  if(!box) return;
  let jobs=[];
  try{ jobs=await qAll(); }catch(e){ console.warn(e); }
  // hide completed after a while conceptually — we delete on success
  if(!jobs.length){ box.classList.add('hidden'); return; }
  box.classList.remove('hidden');
  if(count) count.textContent=jobs.length;
  list.innerHTML='';
  jobs.forEach(j=>{
    const row=document.createElement('div');
    row.className='queue-item';
    const thumb=j.preview||j.thumbDataUrl||'';
    const busy = j.status==='uploading';
    row.innerHTML=`
      ${thumb?`<img src="${esc(thumb)}" alt="">`:`<div style="width:44px;height:44px;border-radius:10px;background:#222"></div>`}
      <div class="qi-info">
        <div class="qi-title">${esc(j.caption||'(không chú thích)')}</div>
        <div class="qi-status ${esc(j.status)}">${esc(statusLabel(j.status))}${j.error?': '+esc(j.error):''}</div>
      </div>
      <button type="button" class="qi-del" data-qid="${esc(j.id)}" title="Xóa khỏi hàng đợi" aria-label="Xóa khỏi hàng đợi" ${busy?'disabled':''}>×</button>`;
    list.appendChild(row);
  });
  // One delegated listener — avoid rebinding on every re-render
  if(!list._qiDelBound){
    list._qiDelBound=true;
    list.addEventListener('click', function(ev){
      var btn=ev.target.closest && ev.target.closest('.qi-del');
      if(!btn) return;
      ev.preventDefault();
      var id=btn.getAttribute('data-qid');
      if(!id) return;
      btn.disabled=true;
      removeQueueJob(id);
    });
  }
}
async function removeQueueJob(id){
  try{
    // Cancel in-flight mark so flushQueue will not restart it mid-delete
    _inFlightJobs.delete(id);
    await qDel(id);
    toast('Đã xóa khỏi hàng đợi');
    await renderQueue();
  }catch(e){
    console.warn(e);
    toast('Không xóa được');
    await renderQueue();
  }
}
async function enqueueUpload(blob, caption, filename, contentType){
  const id='j_'+Date.now()+'_'+Math.random().toString(36).slice(2,8);
  let preview='';
  try{ if(blob.type&&blob.type.startsWith('image')) preview=await blobToDataUrl(blob); }catch(e){}
  let dataUrl='';
  try{ dataUrl=await blobToDataUrl(blob); }catch(e){ toast('Không lưu được ảnh offline'); throw e; }
  const job={id, kind:'photo', created:Date.now(), caption:caption||'', capPreset:capSel.key||'', capIcon:capSel.icon||'', capColors:(capSel.colors||[]).join(','), capTcolor:capSel.tcolor||'', filename, contentType, dataUrl, preview, status:'pending', error:''};
  await qPut(job);
  await renderQueue();
  return job;
}
/* Videos skip the base64 round trip entirely — IndexedDB's structured clone can
   store a Blob natively, so there's no atob() memory spike here the way there
   would be if this went through blobToDataUrl() like photos do. Only the (tiny)
   JPEG thumb gets base64'd, since that's cheap regardless. Old iOS (<14) has a
   history of silently corrupting Blobs stored this way, so this is skipped
   entirely in that case — caller falls back to direct-send-only. */
async function enqueueVideoUpload(blob, caption, filename, contentType, cropPayload, thumbBlob){
  if(OLD_IOS) throw new Error('blob-store-unsupported');
  filename=fixVideoName(filename, blob); contentType=(blob&&blob.type)||contentType;
  const id='j_'+Date.now()+'_'+Math.random().toString(36).slice(2,8);
  let thumbDataUrl='';
  if(thumbBlob){ try{ thumbDataUrl=await blobToDataUrl(thumbBlob); }catch(e){} }
  const job={id, kind:'video', created:Date.now(), caption:caption||'', capPreset:capSel.key||'', capIcon:capSel.icon||'', capColors:(capSel.colors||[]).join(','), capTcolor:capSel.tcolor||'', filename, contentType,
             videoBlob:blob, cropPayload:cropPayload||'', thumbDataUrl, status:'pending', error:''};
  await qPut(job);
  await renderQueue();
  return job;
}
var QUEUE_BACKOFF_MS = [5000, 15000, 30000, 60000, 120000, 300000];
var _inFlightJobs = new Set();
async function postJob(job){
  if(_inFlightJobs.has(job.id)) return false;
  _inFlightJobs.add(job.id);
  try{
    if(navigator.locks && navigator.locks.request){
      return await navigator.locks.request('locket-job-'+job.id, {ifAvailable:true}, async lock=>{
        if(!lock) return false; // another tab already holds this job's lock
        return await postJobInner(job);
      });
    }
    return await postJobInner(job);
  }finally{
    _inFlightJobs.delete(job.id);
  }
}
async function postJobInner(job){
    job.status='uploading'; job.error='';
    await qPut(job); await renderQueue();
    const isVideoJob = job.kind==='video';
    const blob = isVideoJob ? job.videoBlob : dataUrlToBlob(job.dataUrl);
    const fd=new FormData();
    fd.append('file', blob, job.filename||(isVideoJob?'video.mp4':'moment.jpg'));
    fd.append('caption', job.caption||'');
    if(job.capPreset) fd.append('cap_preset', job.capPreset);
    if(job.capIcon) fd.append('cap_icon', job.capIcon);
    if(job.capColors) fd.append('cap_colors', job.capColors);
    if(job.capTcolor) fd.append('cap_tcolor', job.capTcolor);
    fd.append('client_id', job.id);
    if(isVideoJob && job.cropPayload) fd.append('cropPayload', job.cropPayload);
    if(isVideoJob && job.thumbDataUrl){
      try{ fd.append('thumb', dataUrlToBlob(job.thumbDataUrl), 'thumb.jpg'); }catch(e){}
    }
    try{
      const d=await apiTimeout('/api/upload',{method:'POST',body:fd}, isVideoJob?60000:25000);
      if(d&&d.ok){
        await qDel(job.id);
        momentsUpdatedAt=0;
        momentsLoaded=false;
        await renderQueue();
        return true;
      }
      job.attempts=(job.attempts||0)+1;
      job.status='error'; job.error=(d&&d.error)||'Đăng thất bại';
      job.nextTry=Date.now()+QUEUE_BACKOFF_MS[Math.min(job.attempts-1, QUEUE_BACKOFF_MS.length-1)];
      await qPut(job); await renderQueue();
      return false;
    }catch(err){
      job.status='pending'; job.error=''; job.nextTry=0;
      await qPut(job); await renderQueue();
      return false;
    }
}
async function flushQueue(){
  if(_queueFlushing) return;
  _queueFlushing=true;
  try{
    const jobs=await qAll();
    const now=Date.now();
    for(const j of jobs){
      if(j.status==='done'){ await qDel(j.id); continue; }
      if(_inFlightJobs.has(j.id)) continue;
      if(j.nextTry && j.nextTry>now) continue;
      const ok=await postJob(j);
      if(!ok && j.status==='error') continue;
    }
  }finally{
    _queueFlushing=false;
    await renderQueue();
  }
}
var _queueTicker=null;
function startQueueTicker(){
  if(_queueTicker) return;
  _queueTicker=setInterval(function(){
    if(document.visibilityState==='visible') flushQueue();
  }, 20000);
}
function updateOnlineUI(){
  const b=$('offlineBanner');
  if(b) b.classList.toggle('show', !navigator.onLine);
}
function toggleAutoCamera(on){
  try{ localStorage.setItem('locket_auto_camera', on?'1':'0'); }catch(e){}
  // If user turns it on while already on the site, jump to camera now
  if(on){
    setTimeout(function(){
      showPage('upload');
      if(!isLiveCamera()) setTimeout(function(){ triggerCamera(); }, 280);
      else setTimeout(function(){ scrollUploadCameraIntoView(); }, 200);
    }, 50);
  }
}
function isAutoCamera(){
  try{ return localStorage.getItem('locket_auto_camera')==='1'; }catch(e){ return false; }
}
function toggleLowPower(on){
  setLowPower(on);
  LC_WIDTH_IDEAL = on ? 960 : 1920;
  LC_HEIGHT_IDEAL = on ? 960 : 1080;
  LC_FRAMERATE_IDEAL = on ? 15 : 30;
  CAPTURE_SIZE = on ? 720 : 1080;
  CAPTURE_JPEG_Q = on ? 0.82 : 0.93;
  toast(on ? 'Đã bật chế độ máy yếu' : 'Đã tắt chế độ máy yếu');
  // Re-open the live camera with the new constraints if it's currently running
  if(lcStream) startLiveCamera();
}
function maybeAutoCamera(){
  if(!isAutoCamera()) return;
  if(location.pathname!=='/' && location.pathname!=='') return;
  // Always switch to Đăng. Live camera mode opens in-page stream;
  // otherwise open the system camera picker (capture=environment).
  setTimeout(function(){
    showPage('upload');
    if(!isLiveCamera()){
      setTimeout(function(){ triggerCamera(); }, 350);
    } else {
      setTimeout(function(){ scrollUploadCameraIntoView(); }, 200);
      setTimeout(function(){ scrollUploadCameraIntoView(); }, 500);
    }
  }, 350);
}

/* ===================== Upload: send ===================== */
function downloadCapturedMedia(){
  if(!croppedBlob){toast('Chưa có ảnh/video để tải');return}
  try{
    const ext = isVideo ? ((croppedBlob.type||'').indexOf('mp4')>=0?'mp4':'webm') : 'jpg';
    const a=document.createElement('a');
    a.href=URL.createObjectURL(croppedBlob);
    a.download='locket_'+Date.now()+'.'+ext;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    setTimeout(()=>URL.revokeObjectURL(a.href), 4000);
  }catch(e){ toast('Không tải xuống được'); }
}
/* Save-only: writes the job to the offline queue and stops there — no
   flushQueue() call, so this never touches the network at all. Meant for
   rapid back-to-back captures (chụp nhiều liên tục) where waiting on a send
   attempt between shots would slow things down; everything queued this way
   still goes out automatically via the ticker/focus/online listeners the next
   time the tab is open and connected. */
function doSaveQueueOnly(){
  if(_speedBaking){toast('Đang xuất tốc độ video, đợi xong rồi lưu');return}
  if(!croppedBlob){toast('Chọn ảnh hoặc video trước đã');return}
  const cap=$('caption').value;
  const filename=isVideo?(originalFile?originalFile.name:'video.mp4'):'moment.jpg';
  const ct=(croppedBlob.type)||(isVideo?'video/mp4':'image/jpeg');
  const btn=$('queueOnlyBtn');
  if(btn) btn.disabled=true;
  const afterThumb = function(){
    const p = isVideo
      ? enqueueVideoUpload(croppedBlob, cap, filename, ct, videoCropPayload, videoThumbBlob)
      : enqueueUpload(croppedBlob, cap, filename, ct);
    p.then(job=>{
      if(btn) btn.disabled=false;
      toast('Đã lưu vào hàng đợi');
      $('caption').value=''; clearUpload();
    }).catch(err=>{
      console.error(err);
      if(btn) btn.disabled=false;
      toast('Không lưu được vào hàng đợi');
    });
  };
  if(isVideo){
    ensureVideoFit().then(function(){ return ensureVideoThumb(); }).then(afterThumb, afterThumb);
  } else {
    afterThumb();
  }
}
function doUpload(){
  if(_speedBaking){toast('Đang xuất tốc độ video, đợi xong rồi đăng');return}
  if(!croppedBlob){toast('Chọn ảnh hoặc video trước đã');return}
  const cap=$('caption').value,btn=$('uploadBtn');
  const filename=isVideo?(originalFile?originalFile.name:'video.mp4'):'moment.jpg';
  const ct=(croppedBlob.type)||(isVideo?'video/mp4':'image/jpeg');

  const finishFail=(msg)=>{
    btn.innerHTML='Gửi cho tất cả bạn bè';btn.disabled=false;
    toast(msg||'Đăng thất bại');
  };

  const directVideoUpload=()=>{
    // Fallback path only: old iOS (Blob-in-IndexedDB is unreliable there) or the
    // queue write itself failed. Goes straight over the network, so a dropped
    // connection here does lose the video — that's the honest tradeoff on
    // devices too old to safely persist it locally.
    btn.innerHTML='<span class="spinner"></span> Đang xử lý...';btn.disabled=true;
    const sendDirect=function(){
    const fd=new FormData();
    fd.append('file',croppedBlob,fixVideoName(filename, croppedBlob));
    fd.append('caption',cap);
    if(capSel.key) fd.append('cap_preset', capSel.key);
    if(capSel.icon) fd.append('cap_icon', capSel.icon);
    if(capSel.colors&&capSel.colors.length) fd.append('cap_colors', capSel.colors.join(','));
    if(capSel.tcolor) fd.append('cap_tcolor', capSel.tcolor);
    fd.append('client_id', 'd_'+Date.now()+'_'+Math.random().toString(36).slice(2,8));
    if(videoCropPayload) fd.append('cropPayload', videoCropPayload);
    if(videoThumbBlob) fd.append('thumb', videoThumbBlob, 'thumb.jpg');
    apiTimeout('/api/upload',{method:'POST',body:fd}, 60000).then(d=>{
      if(d&&d.ok){
        btn.innerHTML='Gửi cho tất cả bạn bè';btn.disabled=false;
        toast('Đã đăng!');
        momentsLoaded=false; momentsUpdatedAt=0;
        $('caption').value=''; clearUpload();
      }else{
        finishFail(d&&d.error||'Đăng thất bại');
      }
    }).catch(()=>finishFail(navigator.onLine?'Lỗi mạng khi đăng, thử lại':'Mất mạng — video này không lưu được offline trên máy này, thử lại khi có mạng'));
    };
    ensureVideoFit().then(function(){ return ensureVideoThumb(); }).then(sendDirect, sendDirect);
  };

  if(isVideo){
    // Same as photos: save first, send in the background. A dropped connection
    // (or no connection at all) no longer loses the video or shows a bare error —
    // it sits in the queue and the ticker/focus/online listeners retry it.
    btn.disabled=true;
    ensureVideoFit().then(function(){ return ensureVideoThumb(); }).then(function(){
      return enqueueVideoUpload(croppedBlob, cap, filename, ct, videoCropPayload, videoThumbBlob);
    }).then(job=>{
      btn.innerHTML='Gửi cho tất cả bạn bè';btn.disabled=false;
      toast('Đã lưu — đang gửi...');
      $('caption').value=''; clearUpload();
      flushQueue();
    }).catch(err=>{
      console.error(err);
      directVideoUpload();
    });
    return;
  }

  // Photos: hand straight to the offline queue and give the button back
  // immediately — no spinner, no waiting on the network round trip. Sending
  // now happens in the background via flushQueue() (kicked off right below,
  // plus the ticker and the focus/visibility/online listeners as backup), and
  // actual delivery status shows up in the queue list, not on this button.
  btn.disabled=true;
  enqueueUpload(croppedBlob, cap, filename, ct).then(job=>{
    btn.innerHTML='Gửi cho tất cả bạn bè';btn.disabled=false;
    toast('Đã lưu — đang gửi...');
    $('caption').value=''; clearUpload();
    flushQueue();
  }).catch(err=>{
    console.error(err);
    finishFail('Không lưu được, thử lại');
  });
}

function wipeLocalData(){
  try{ localStorage.removeItem(MOMENTS_LS_KEY); localStorage.removeItem(FRIENDS_CACHE_KEY); }catch(e){}
  try{
    if(window.caches) caches.keys().then(function(ks){
      ks.forEach(function(k){ if(k.indexOf('locket-mini')===0) caches.delete(k); });
    });
  }catch(e){}
}
function doLogout(){
  stopViews();
  var go=function(){ wipeLocalData(); location.href='/'; };
  apiTimeout('/api/logout', null, 10000).then(go).catch(go);
}

/* boot */
loadMe();
preloadFriends();
preloadMoments();
bindMomentsClickDelegation();
initMomentsView();
initRouter();
(function bindPreviewVidThumb(){
  var pv=$('previewVid');
  if(!pv) return;
  pv.addEventListener('loadeddata', function(){
    if(isVideo && !videoThumbBlob){
      captureVideoThumb(pv, videoCropOriginal).then(function(b){ videoThumbBlob=b; });
    }
  });
})();
(function bindLcPinchZoom(){
  var frame=document.querySelector('#liveCam .lc-frame');
  if(!frame) return;
  frame.addEventListener('touchstart', lcPinchStart, {passive:true});
  frame.addEventListener('touchmove', lcPinchMove, {passive:false});
  frame.addEventListener('touchend', lcPinchEnd, {passive:true});
  frame.addEventListener('touchcancel', lcPinchEnd, {passive:true});
  frame.addEventListener('click', lcFrameClick);
})();
updateOnlineUI();
renderQueue().then(()=>flushQueue());
startQueueTicker();
window.addEventListener('focus',function(){ flushQueue(); });
window.addEventListener('online',function(){
  updateOnlineUI();
  toast('Đã có mạng — đang đăng hàng đợi');
  flushQueue();
  // Coming back online: soft cache is untrusted (may be hours old while offline).
  // Invalidate timers and force a real fetch so Moments are not stuck on stale local data.
  momentsUpdatedAt = 0;
  try{
    var ml0=readMomentsLocal();
    if(ml0){
      ml0.ts = 0;
      // keep items for instant paint, but mark age expired
      localStorage.setItem(MOMENTS_LS_KEY, JSON.stringify({
        moments: ml0.moments||[],
        updated_at: 0,
        ts: 0
      }));
    }
  }catch(e){}
  preloadMoments();
  if($('page-moments') && $('page-moments').classList.contains('active')){
    ensureMomentsFromCache();
    loadMoments(true);
  }
});
window.addEventListener('offline',function(){ updateOnlineUI(); toast('Mất mạng — ảnh mới sẽ lưu máy'); });
document.addEventListener('visibilitychange',function(){
  if(document.visibilityState==='visible'){
    flushQueue();
    const gap = _momentsHiddenAt ? (Date.now() - _momentsHiddenAt) : 0;
    const local=readFriendsLocal();
    if(!local || Date.now()-(local.ts||0)>FRIENDS_TTL_MS) loadFriends(false);

    var ml=readMomentsLocal();
    var cacheAge = ml ? (Date.now()-(ml.ts||0)) : 999999;
    // After long background / offline stretch → force network; keep painting local meanwhile
    if(navigator.onLine && (cacheAge > 30000 || gap > 60000)){
      momentsUpdatedAt = 0;
      preloadMoments();
    } else if(!ml || Date.now()-(ml.ts||0)>MOMENTS_TTL_MS) {
      preloadMoments();
    }

    const momentsActive = $('page-moments') && $('page-moments').classList.contains('active');
    if(momentsActive){
      ensureMomentsFromCache();
      var grid=$('momentsGrid'), feed=$('momentsFeed');
      var hasDom = (grid && grid.children.length) || (feed && feed.children.length);
      if(gap > 15000 || !hasDom || cacheAge > 30000){
        loadMoments(true);
        bindMomentsScroll();
      } else {
        pollMomentsOnce();
      }
    }
    if($('page-upload') && $('page-upload').classList.contains('active') && isLiveCamera() && !croppedBlob && !lcStream){
      startLiveCamera();
    }
  } else {
    _momentsHiddenAt = Date.now();
    stopLiveCamera();
  }
});
window.addEventListener('pageshow', function(e){
  if(e.persisted){
    flushQueue();
    // BFCache restore: luôn force fetch moments nếu online
    if(navigator.onLine){
      momentsUpdatedAt = 0; // invalidate soft cache
    }
    const momentsActive = $('page-moments') && $('page-moments').classList.contains('active');
    if(momentsActive){
      ensureMomentsFromCache();
      loadMoments(true); // force
      bindMomentsScroll();
    } else {
      ensureMomentsFromCache();
    }
  }
});
window.addEventListener('pagehide', stopLiveCamera);
window.addEventListener('resize', function(){
  if($('liveCam') && !$('liveCam').classList.contains('hidden')) _sizeLcFrame();
});
window.addEventListener('orientationchange', function(){
  setTimeout(function(){
    if($('liveCam') && !$('liveCam').classList.contains('hidden')){
      _sizeLcFrame();
      scrollUploadCameraIntoView();
    }
  }, 200);
});
(function initAutoCamera(){
  const sw=$('autoCameraSwitch');
  if(sw) sw.checked=isAutoCamera();
  maybeAutoCamera();
})();
(function initLiveCamera(){
  const sw=$('liveCameraSwitch');
  if(sw) sw.checked=isLiveCamera();
})();
(function initLowPower(){
  const sw=$('lowPowerSwitch');
  if(sw) sw.checked=isLowPower();
})();
if('serviceWorker' in navigator){
  setTimeout(function(){
    navigator.serviceWorker.register('/sw.js').catch(function(){});
  }, 1500);
}
{% endif %}
</script>
<script>
/* LUMEN-MOTION */
(function(){
  try{
    var tb=document.querySelector('.topbar');
    function onS(){var y=window.pageYOffset||document.documentElement.scrollTop||0;if(tb)tb.classList.toggle('scrolled',y>6)}
    window.addEventListener('scroll',onS,{passive:true});onS();

    var nav=document.querySelector('.nav');
    if(nav){
      var ind=document.createElement('span');ind.className='nav-ind';
      nav.insertBefore(ind,nav.firstChild);nav.classList.add('has-ind');
      var place=function(){
        var a=nav.querySelector('button.active');
        if(!a){ind.style.opacity=0;return}
        ind.style.opacity=1;ind.style.width=a.offsetWidth+'px';ind.style.height=a.offsetHeight+'px';
        var tr='translate('+a.offsetLeft+'px,'+a.offsetTop+'px)';
        ind.style.webkitTransform=tr;ind.style.transform=tr;
      };
      if(window.MutationObserver)new MutationObserver(place).observe(nav,{attributes:true,subtree:true,attributeFilter:['class']});
      window.addEventListener('resize',place);
      setTimeout(place,60);setTimeout(place,450);
      if(document.fonts&&document.fonts.ready)document.fonts.ready.then(place);
    }

    var sn=document.getElementById('streakNum');
    if(sn&&window.MutationObserver&&!(window.matchMedia&&matchMedia('(prefers-reduced-motion: reduce)').matches)){
      var busy=false,mo=new MutationObserver(function(){
        if(busy)return;
        var v=parseInt(sn.textContent,10);
        if(isNaN(v)||v<2)return;
        busy=true;var t0=null,dur=1000;
        var step=function(ts){
          if(t0===null)t0=ts;
          var p=Math.min(1,(ts-t0)/dur),e=1-Math.pow(1-p,3);
          sn.textContent=String(Math.round(v*e));
          if(p<1)requestAnimationFrame(step);else mo.disconnect();
        };
        sn.textContent='0';requestAnimationFrame(step);
      });
      mo.observe(sn,{childList:true,characterData:true,subtree:true});
    }

    var st=document.querySelector('.lh-stage');
    if(st&&window.matchMedia&&matchMedia('(hover:hover)').matches){
      var items=st.querySelectorAll('.stk');
      document.addEventListener('pointermove',function(e){
        var x=e.clientX/window.innerWidth-.5,y=e.clientY/window.innerHeight-.5;
        for(var i=0;i<items.length;i++){
          var d=(i%3+1)*14,tr='translate('+(-x*d)+'px,'+(-y*d)+'px)';
          items[i].style.webkitTransform=tr;items[i].style.transform=tr;
        }
      });
    }
  }catch(e){}
})();
</script>
</body>
</html>
"""


# ============================================================
# Flask app + routes
# ============================================================

from datetime import timedelta

app = Flask(__name__)
def _load_secret() -> str:
    # Secret ổn định giữa các lần khởi động để không bị đăng xuất hàng loạt.
    env = os.environ.get("SECRET_KEY")
    if env:
        return env
    path = os.path.join(FEED_HISTORY_DIR, "locket_secret.key")
    try:
        with open(path, encoding="utf-8") as f:
            val = f.read().strip()
        if len(val) >= 32:
            return val
    except Exception:
        pass
    val = os.urandom(32).hex()
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(val)
    except Exception as e:
        logger.warning("cannot persist secret key: %s", e)
    return val


app.secret_key = _load_secret()
app.config["MAX_CONTENT_LENGTH"] = 60 * 1024 * 1024
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["SESSION_COOKIE_SECURE"] = os.environ.get("LOCKET_HTTPS", "0") == "1"

_CSP_ON = os.environ.get("LOCKET_CSP", "1") != "0"
_CSP_CONNECT_EXTRA = "".join(" " + h for h in os.environ.get("LOCKET_CSP_CONNECT", "").split()
                             if h.startswith("https://") or h.startswith("wss://"))
_CSP = ("default-src 'self'; "
        "script-src 'self' 'unsafe-inline' https://cdnjs.cloudflare.com; "
        "style-src 'self' 'unsafe-inline' https://cdnjs.cloudflare.com https://cdn.jsdelivr.net; "
        "font-src 'self' data: https://raw.githubusercontent.com https://cdn.jsdelivr.net; "
        "img-src 'self' data: blob: https:; media-src 'self' blob: https:; "
        "connect-src 'self'" + _CSP_CONNECT_EXTRA + "; worker-src 'self'; manifest-src 'self'; "
        "object-src 'none'; base-uri 'self'; form-action 'self'; frame-ancestors 'none'")
_EXTRA_HOSTS = {h.strip().lower() for h in os.environ.get("LOCKET_ALLOWED_HOSTS", "").split(",") if h.strip()}
_TRUST_PROXY = os.environ.get("LOCKET_TRUST_PROXY", "0") == "1"

_LOGIN_FAILS: Dict[str, List[float]] = {}
_LOGIN_LOCK = threading.Lock()
_LOGIN_MAX_FAILS = 8
_LOGIN_WINDOW_SEC = 600


def _client_ip() -> str:
    if _TRUST_PROXY:
        fwd = (request.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
        if fwd:
            return fwd
    return request.remote_addr or "?"


def _login_blocked() -> bool:
    ip, now = _client_ip(), time.time()
    with _LOGIN_LOCK:
        hits = [t for t in _LOGIN_FAILS.get(ip, []) if now - t < _LOGIN_WINDOW_SEC]
        if hits:
            _LOGIN_FAILS[ip] = hits
        else:
            _LOGIN_FAILS.pop(ip, None)
        return len(hits) >= _LOGIN_MAX_FAILS


def _login_fail() -> None:
    ip, now = _client_ip(), time.time()
    with _LOGIN_LOCK:
        if len(_LOGIN_FAILS) > 500:
            for k in [k for k, v in _LOGIN_FAILS.items() if not v or now - v[-1] > _LOGIN_WINDOW_SEC]:
                _LOGIN_FAILS.pop(k, None)
        _LOGIN_FAILS.setdefault(ip, []).append(now)


def _login_clear() -> None:
    with _LOGIN_LOCK:
        _LOGIN_FAILS.pop(_client_ip(), None)


@app.before_request
def _csrf_origin_check():
    # Chặn POST cross-site tới /api/* (bổ sung cho SameSite=Lax).
    if request.method in ("POST", "PUT", "PATCH", "DELETE") and request.path.startswith("/api/"):
        origin = request.headers.get("Origin") or request.headers.get("Referer")
        if origin:
            from urllib.parse import urlsplit
            host = (urlsplit(origin).netloc or "").lower()
            ok = {(request.host or "").lower(),
                  (request.headers.get("X-Forwarded-Host") or "").split(",")[0].strip().lower()} | _EXTRA_HOSTS
            if host not in ok:
                return jsonify({"ok": False, "error": "Forbidden origin"}), 403
    return None


@app.after_request
def _security_headers(resp):
    h = resp.headers
    h.setdefault("X-Content-Type-Options", "nosniff")
    h.setdefault("X-Frame-Options", "DENY")
    h.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    h.setdefault("Permissions-Policy", "camera=(self), microphone=(), geolocation=()")
    if request.path.startswith("/api/") and "Cache-Control" not in h:
        h["Cache-Control"] = "no-store"
    if (resp.mimetype or "") == "text/html":
        h.setdefault("Cache-Control", "no-cache, private")
        if _CSP_ON:
            h.setdefault("Content-Security-Policy", _CSP)
    return resp


def get_session() -> Optional[LocketSession]:
    tok = session.get("token")
    lid = session.get("local_id")
    if not tok or not lid:
        return None
    return LocketSession(
        id_token=tok, refresh_token=session.get("refresh_token"), local_id=lid,
        email=session.get("email", ""), display_name=session.get("display_name", ""),
        photo_url=session.get("photo_url", ""), ua=session.get("ua") or WEB_UA_POOL[0],
    )


# ---- performance layer -------------------------------------------------------
import gzip as _gzip
import hashlib as _hashlib
from flask import Response as _Response

try:                                   # Flask >= 2.2
    app.json.sort_keys = False         # sorting 1500 moments per response is wasted CPU
    app.json.compact = True
    app.json.ensure_ascii = False      # smaller payload for Vietnamese text
except Exception:
    app.config["JSON_SORT_KEYS"] = False
app.config["TEMPLATES_AUTO_RELOAD"] = False
app.jinja_env.auto_reload = False
app.jinja_env.cache_size = 0

# render_template_string() re-parses + re-compiles the whole 230 KB template on EVERY
# request. Compile once at import time instead.
_HTML_TPL = app.jinja_env.from_string(HTML)
_PAGE_CACHE: "_OD[str, Tuple[str, bytes, str]]" = _OD()   # key -> (etag, gzip bytes, raw html)
_PAGE_CACHE_LOCK = threading.Lock()
_GZIP_TYPES = ("text/", "application/json", "application/javascript",
               "application/manifest+json", "image/svg+xml")


@app.after_request
def _compress(resp):
    try:
        if (resp.status_code != 200 or resp.direct_passthrough or "Content-Encoding" in resp.headers
                or "gzip" not in (request.headers.get("Accept-Encoding") or "")):
            return resp
        ctype = (resp.mimetype or "")
        if not ctype.startswith(_GZIP_TYPES):
            return resp
        body = resp.get_data()
        if len(body) < 700:
            return resp
        resp.set_data(_gzip.compress(body, compresslevel=4))
        resp.headers["Content-Encoding"] = "gzip"
        resp.headers["Content-Length"] = str(len(resp.get_data()))
        resp.headers.add("Vary", "Accept-Encoding")
    except Exception:
        pass
    return resp


@app.route("/")
@app.route("/login")
@app.route("/upload")
@app.route("/moments")
@app.route("/moments/<mid>")
@app.route("/friends")
def index(mid=None):
    s = get_session()
    ctx = dict(
        logged_in=bool(s),
        gold_badge=GOLD_BADGE, celeb_badge=CELEB_BADGE,
        font_url=FONT_URL, favicon_url=FAVICON_URL,
        boot_name=(s.display_name if s else ""),
        boot_uid=(s.local_id if s else ""),
        boot_photo=(s.photo_url if s else ""),
        boot_email=(s.email if s else ""),
        app_version=APP_VERSION_STRING,
        video_budget=_VIDEO_MAX_BYTES,
    )
    key = repr(sorted(ctx.items()))
    with _PAGE_CACHE_LOCK:
        hit = _PAGE_CACHE.get(key)
        if hit:
            _PAGE_CACHE.move_to_end(key)
    if not hit:
        html = _HTML_TPL.render(**ctx)
        etag = '"%s"' % _hashlib.md5(html.encode("utf-8")).hexdigest()[:16]
        hit = (etag, html.encode("utf-8"))
        with _PAGE_CACHE_LOCK:
            _PAGE_CACHE[key] = hit
            while len(_PAGE_CACHE) > 64:
                _PAGE_CACHE.popitem(last=False)
    etag, body = hit
    if request.headers.get("If-None-Match") == etag:
        r = _Response(status=304)
    else:
        r = _Response(body, mimetype="text/html")
    r.headers["ETag"] = etag
    r.headers["Cache-Control"] = "private, no-cache"
    return r


@app.route("/api/caption-presets")
def api_caption_presets():
    resp = jsonify({"presets": CAPTION_PRESETS, "sections": _CAP_SECTION_ORDER})
    resp.headers["Cache-Control"] = "public, max-age=3600"
    return resp


@app.route("/manifest.webmanifest")
def web_manifest():
    from flask import Response
    import json as _json
    data = {
        "name": "Locket Mini",
        "short_name": "Locket Mini",
        "description": "Xem và đăng khoảnh khắc với bạn bè",
        "start_url": "/",
        "display": "standalone",
        "background_color": "#000000",
        "theme_color": "#000000",
        "orientation": "portrait",
        "icons": [
            {"src": FAVICON_URL, "sizes": "180x180", "type": "image/png", "purpose": "any maskable"},
        ],
    }
    return Response(_json.dumps(data), mimetype="application/manifest+json")


@app.route("/sw.js")
def service_worker():
    from flask import Response
    # Offline shell + cache API images / static CDN for repeat visits
    js = r"""
const CACHE='locket-mini-v1';
const PRE=[
  '/',
  'https://cdn.jsdelivr.net/npm/bootstrap-icons@1.11.3/font/bootstrap-icons.min.css',
  'https://cdnjs.cloudflare.com/ajax/libs/cropperjs/1.6.2/cropper.min.css',
  'https://cdnjs.cloudflare.com/ajax/libs/cropperjs/1.6.2/cropper.min.js',
  'https://cdnjs.cloudflare.com/ajax/libs/noUiSlider/15.7.1/nouislider.min.css',
  'https://cdnjs.cloudflare.com/ajax/libs/noUiSlider/15.7.1/nouislider.min.js'
];
self.addEventListener('install',e=>{
  e.waitUntil(caches.open(CACHE).then(c=>c.addAll(PRE)).then(()=>self.skipWaiting()));
});
self.addEventListener('activate',e=>{
  e.waitUntil(caches.keys().then(keys=>Promise.all(keys.filter(k=>k!==CACHE).map(k=>caches.delete(k)))).then(()=>self.clients.claim()));
});
self.addEventListener('fetch',e=>{
  const req=e.request;
  const url=new URL(req.url);
  if(req.method!=='GET') return;
  // Cache-first for proxied images (offline-friendly after first view)
  if(url.pathname==='/api/img'){
    e.respondWith(
      caches.open(CACHE).then(async c=>{
        const hit=await c.match(req);
        if(hit) return hit;
        try{
          const res=await fetch(req);
          if(res && res.ok){ c.put(req, res.clone()); c.keys().then(function(ks){ var im=ks.filter(function(k){return k.url.indexOf('/api/img')>-1}); if(im.length>220) c.delete(im[0]); }); }
          return res;
        }catch(err){
          return hit || Response.error();
        }
      })
    );
    return;
  }
  // Network-first for app shell / API JSON; fall back to cache offline
  if(url.origin===self.location.origin){
    e.respondWith(
      fetch(req).then(res=>{
        if(res && res.ok && (url.pathname==='/' || url.pathname.endsWith('.css') || url.pathname.endsWith('.js'))){
          const copy=res.clone();
          caches.open(CACHE).then(c=>c.put(req, copy));
        }
        return res;
      }).catch(()=>caches.match(req).then(r=>r||caches.match('/')))
    );
  }
});
"""
    # Tie the cache name to the app version/build so a deploy automatically
    # evicts everything an old tab had cached, instead of silently serving
    # stale JS to a returning visitor (this bit the video/camera fixes above —
    # same-origin fetches are network-first already, but cached CDN libs and
    # the pre-cache list itself were still keyed to a name that never changed).
    js = js.replace("const CACHE='locket-mini-v1';", "const CACHE='locket-mini-%s-%s';" % (APP_VERSION, APP_BUILD))
    resp = Response(js, mimetype="application/javascript")
    resp.headers["Service-Worker-Allowed"] = "/"
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/api/login", methods=["POST"])
def api_login():
    data = request.get_json(force=True) or {}
    email = (data.get("email") or "").strip()
    password = data.get("password") or ""
    remember = bool(data.get("remember"))
    if not email or not password:
        return jsonify({"ok": False, "error": "Nhập email và mật khẩu"})
    if _login_blocked():
        return jsonify({"ok": False, "error": "Thử đăng nhập quá nhiều lần, đợi vài phút rồi thử lại."}), 429
    try:
        s, _dbg = login(email, password)
        _login_clear()
        session.clear()
        session.permanent = remember
        session["token"] = s.id_token
        session["local_id"] = s.local_id
        session["refresh_token"] = s.refresh_token
        session["email"] = s.email
        session["display_name"] = s.display_name
        session["photo_url"] = s.photo_url
        session["ua"] = s.ua
        session["token_issued_at"] = time.time()
        session["remember"] = remember
        return jsonify({
            "ok": True,
            "me": {
                "display_name": s.display_name,
                "photo_url": s.photo_url,
                "email": s.email,
                "local_id": s.local_id,
            },
        })
    except LoginError as e:
        _login_fail()
        logger.error("LOGIN failed: %s", e.friendly)
        return jsonify({"ok": False, "error": e.friendly})
    except Exception as e:
        logger.error("LOGIN unexpected error: %s", e)
        return jsonify({"ok": False, "error": f"Lỗi không xác định: {e}"})


@app.route("/api/logout", methods=["GET", "POST"])
def api_logout():
    lid = session.get("local_id")
    if lid:
        stop_moments_live(lid)
    session.clear()
    return jsonify({"ok": True})


@app.route("/api/me")
def api_me():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        info, _dbg = get_self_info(s)
        info["email"] = s.email
        # Prefer the richer display name we already got at login when getInfo is sparse
        if not info.get("first_name") and s.display_name:
            info["first_name"] = s.display_name
        if not info.get("profile_picture_url") and s.photo_url:
            info["profile_picture_url"] = s.photo_url
        return jsonify({"ok": True, "me": info})
    except Exception as e:
        logger.error("ME error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


_UID_RE = re.compile(r"^[A-Za-z0-9]{28}$")


def _fs_list_uids(s: LocketSession, collection: str, timeout: int = 20) -> List[str]:
    url = (f"https://firestore.googleapis.com/v1/projects/locket-4252a/databases/(default)/"
           f"documents/users/{s.local_id}/{collection}?pageSize=300")
    headers = {"Authorization": f"Bearer {s.id_token}", "Accept": "application/json",
               "User-Agent": "okhttp/4.12.0"}
    r = requests.get(url, headers=headers, timeout=timeout)
    if r.status_code in (403, 404):
        return []
    r.raise_for_status()
    uids: List[str] = []
    for doc in (r.json() or {}).get("documents") or []:
        name = str(doc.get("name") or "")
        uid = name.rsplit("/", 1)[-1]
        if uid and uid not in uids:
            uids.append(uid)
    return uids


def _invite_token_for_username(username: str) -> Optional[str]:
    r = requests.get(f"https://locket.cam/{username}", timeout=12,
                     headers={"User-Agent": "com.locket.Locket/2.68.0 iPhone/27.0"})
    for pattern in (r"locket\.camera%2Finvites%2F([A-Za-z0-9]+)", r"locket\.camera/invites/([A-Za-z0-9]+)"):
        m = re.search(pattern, r.text)
        if m:
            return m.group(1)
    return None


def resolve_person(s: LocketSession, query: str) -> Dict[str, Any]:
    q = (query or "").strip()
    if not q:
        raise LocketError("Enter a username, invite link or UID")
    token: Optional[str] = None
    m = re.search(r"locket\.camera(?:%2F|/)invites(?:%2F|/)([A-Za-z0-9]+)", q)
    if m:
        token = m.group(1)
    else:
        m = re.search(r"locket\.cam/([A-Za-z0-9_.\-]+)", q)
        handle = (m.group(1) if m else q).lstrip("@").strip()
        if _UID_RE.match(handle):
            try:
                profile, _ = fetch_user_v2(s, handle)
                if profile.get("uid"):
                    return profile
            except Exception as e:
                logger.debug("uid lookup failed, trying username: %s", e)
        token = _invite_token_for_username(handle)
    if not token:
        raise LocketError(f"No Locket user found for '{q}'")
    res = _locket_post_api(s, "fetchUserForInviteToken", {"invite_token": token},
                           timeout=20, quiet=True, analytics=False)
    data = res.get("data", res) if isinstance(res, dict) else {}
    user = data.get("user") if isinstance(data, dict) and isinstance(data.get("user"), dict) else data
    raw = user if isinstance(user, dict) else {}
    profile = _normalize_user(raw)
    if not profile.get("uid"):
        raise LocketError(f"No Locket user found for '{q}'")
    profile["friendship_status"] = str(raw.get("friendship_status") or "")
    return _enrich_person(s, profile)


def _enrich_person(s: LocketSession, profile: Dict[str, Any]) -> Dict[str, Any]:
    status = profile.get("friendship_status", "")
    try:
        full, _ = fetch_user_v2(s, profile["uid"])
    except Exception as e:
        logger.debug("profile enrich failed: %s", e)
        full = {}
    merged = {**profile, **{k: v for k, v in full.items() if v not in (None, "", 0)}}
    merged["celebrity"] = bool(profile.get("celebrity") or full.get("celebrity"))
    merged["friendship_status"] = status
    if merged["celebrity"] and not merged.get("celebrity_data"):
        try:
            doc = fetch_user_doc_firestore(s, merged["uid"])
            merged["celebrity_data"] = _norm_celeb_data(doc.get("celebrity_data"))
        except Exception as e:
            logger.debug("celebrity slots lookup failed: %s", e)
    return merged


def _relation_from_status(status: str) -> str:
    value = (status or "").strip().lower()
    if not value:
        return ""
    if "outgoing" in value:
        return "outgoing"
    if "incoming" in value:
        return "incoming"
    if value in ("friend", "friends", "accepted"):
        return "friend"
    return ""


def _norm_celeb_data(raw: Any) -> Optional[Dict[str, int]]:
    if not isinstance(raw, dict):
        return None
    out: Dict[str, int] = {}
    for key in ("friend_count", "max_friends"):
        value = raw.get(key)
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            continue
        out[key] = int(value)
    return out or None


def _relationship(s: LocketSession, uid: str) -> str:
    if uid == s.local_id:
        return "self"

    def load(kind: str) -> set:
        try:
            if kind == "friends":
                return set(list_friend_uids_firestore(s)[0])
            return set(_fs_list_uids(s, kind))
        except Exception as e:
            logger.debug("relationship %s failed: %s", kind, e)
            return set()

    kinds = ("friends", "incoming_friend_requests", "outgoing_friend_requests")
    with ThreadPoolExecutor(max_workers=3) as pool:
        friends, incoming, outgoing = list(pool.map(load, kinds))
    if uid in friends:
        return "friend"
    if uid in incoming:
        return "incoming"
    if uid in outgoing:
        return "outgoing"
    return "none"


def list_friend_requests(s: LocketSession) -> Dict[str, List[Dict[str, Any]]]:
    result: Dict[str, List[Dict[str, Any]]] = {"incoming": [], "outgoing": []}
    for key, collection in (("incoming", "incoming_friend_requests"), ("outgoing", "outgoing_friend_requests")):
        try:
            uids = _fs_list_uids(s, collection)[:60]
        except Exception as e:
            logger.warning("%s list failed: %s", collection, e)
            continue

        def load(uid: str) -> Dict[str, Any]:
            try:
                profile, _ = fetch_user_v2(s, uid)
                profile["uid"] = profile.get("uid") or uid
                return profile
            except Exception:
                return {"uid": uid}

        if uids:
            with ThreadPoolExecutor(max_workers=min(8, len(uids))) as pool:
                result[key] = list(pool.map(load, uids))
    return result


def _invalidate_social_caches(s: LocketSession) -> None:
    st = _profile_state(s.local_id)
    with _PROFILE_LOCK:
        st["friends_at"] = 0
    moments = _MOMENTS_CACHE.get(s.local_id)
    if moments:
        with moments["lock"]:
            moments["uids_at"] = 0.0
            moments["last_crawl_at"] = 0.0


def _write_api(s: LocketSession, endpoint: str, payload: Dict[str, Any],
               needs_appcheck: bool = False) -> Dict[str, Any]:
    if needs_appcheck:
        ensure_appcheck(s)
    try:
        return _locket_post_api(s, endpoint, payload, timeout=25, quiet=False, retries=0,
                                analytics=False)
    except LocketError as e:
        if getattr(e, "status", None) not in (401, 403):
            raise
        state = appcheck_status(s.local_id)
        if state["has"] and state["expired"]:
            hint = "The App Check token has expired."
        elif state["has"]:
            hint = "The App Check token was rejected."
        elif state["provider"]:
            hint = "The App Check provider did not return a token."
        else:
            hint = "No App Check token is set."
        raise LocketError(
            f"Locket rejected {endpoint} (HTTP {e.status}). {hint} Sending a friend request needs a valid "
            "X-Firebase-AppCheck token: set LOCKET_APPCHECK_PROVIDER_URL and LOCKET_APPCHECK_PROVIDER_KEY "
            "for automatic tokens, or paste one under 'App Check token' (it lasts about 1 hour).") from e


def add_person(s: LocketSession, uid: str) -> Dict[str, Any]:
    profile: Dict[str, Any] = {"uid": uid}
    try:
        profile, _ = fetch_user_v2(s, uid)
        profile["uid"] = profile.get("uid") or uid
    except Exception as e:
        logger.debug("profile before add failed: %s", e)
    payload = {"source": "inviteCardPopup", "user_uid": uid}
    res = _write_api(s, "sendFriendRequest", payload, needs_appcheck=True)
    _invalidate_social_caches(s)
    return {"kind": "follow" if profile.get("celebrity") else "friend", "user": profile, "result": res}


def accept_person(s: LocketSession, uid: str, share_history: bool) -> Dict[str, Any]:
    payload = {
        "user_uid": uid,
        "during_signup": False,
        "ios_version": f"{LOCKET_IOS_APP_VERSION}.{LOCKET_IOS_BUILD}",
        "share_history": bool(share_history),
    }
    res = _write_api(s, "acceptFriendRequest", payload)
    _invalidate_social_caches(s)
    return {"uid": uid, "share_history": bool(share_history), "result": res}


def decline_person(s: LocketSession, uid: str, direction: str) -> Dict[str, Any]:
    direction = "outgoing" if direction == "outgoing" else "incoming"
    res = _write_api(s, "deleteFriendRequest", {"user_uid": uid, "direction": direction})
    _invalidate_social_caches(s)
    return {"uid": uid, "direction": direction, "result": res}


def _people_call(fn):
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        return jsonify({"ok": True, **fn(s)})
    except Exception as e:
        logger.error("PEOPLE error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


def _uid_arg(data: Dict[str, Any]) -> str:
    uid = str(data.get("uid") or "").strip()
    if not _UID_RE.match(uid):
        raise LocketError("Invalid user id")
    return uid


@app.route("/api/people/search")
def api_people_search():
    q = request.args.get("q", "")

    def run(s):
        profile = resolve_person(s, q)
        relation = "self" if profile["uid"] == s.local_id else _relation_from_status(profile.get("friendship_status", ""))
        return {"user": profile, "relation": relation or _relationship(s, profile["uid"])}
    return _people_call(run)


@app.route("/api/people/requests")
def api_people_requests():
    return _people_call(lambda s: list_friend_requests(s))


@app.route("/api/people/add", methods=["POST"])
def api_people_add():
    data = request.get_json(force=True) or {}
    return _people_call(lambda s: add_person(s, _uid_arg(data)))


@app.route("/api/people/accept", methods=["POST"])
def api_people_accept():
    data = request.get_json(force=True) or {}
    return _people_call(lambda s: accept_person(s, _uid_arg(data), bool(data.get("share_history"))))


@app.route("/api/people/decline", methods=["POST"])
def api_people_decline():
    data = request.get_json(force=True) or {}
    return _people_call(lambda s: decline_person(s, _uid_arg(data), str(data.get("direction") or "incoming")))


@app.route("/api/people/appcheck", methods=["GET", "POST"])
def api_people_appcheck():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    if request.method == "POST":
        token = str((request.get_json(force=True) or {}).get("token") or "").strip()
        if token and token.count(".") != 2:
            return jsonify({"ok": False, "error": "That does not look like an App Check token"})
        set_appcheck_token(s.local_id, token)
    return jsonify({"ok": True, **appcheck_status(s.local_id)})


@app.route("/api/people/invite")
def api_people_invite():
    def run(s):
        info, _ = get_self_info(s)
        username = str(info.get("username") or "")
        return {"username": username, "link": f"https://locket.cam/{username}" if username else ""}
    return _people_call(run)


def _normalize_viewer_entry(raw: Any) -> Optional[Dict[str, Any]]:
    if isinstance(raw, str):
        return {"uid": raw, "viewed_at": None}
    if not isinstance(raw, dict):
        return None
    uid = raw.get("uid") or raw.get("user") or raw.get("user_uid") or raw.get("viewer_uid")
    if not uid:
        return None
    ts = raw.get("viewed_at") or raw.get("date") or raw.get("created_at")
    seconds = None
    if isinstance(ts, dict):
        seconds = ts.get("_seconds") or ts.get("seconds")
    elif isinstance(ts, (int, float)):
        seconds = ts if ts < 1e12 else ts / 1000.0
    return {"uid": str(uid), "viewed_at": seconds}


def fetch_moment_reactions(s: LocketSession, moment_uid: str, timeout: int = 10) -> List[Dict[str, Any]]:
    url = (f"https://firestore.googleapis.com/v1/projects/locket-4252a/databases/(default)/"
           f"documents/moments/{moment_uid}/reactions")
    r = requests.get(url, headers={"Authorization": f"Bearer {s.id_token}",
                                    "Accept": "application/json"}, timeout=timeout)
    if r.status_code in (403, 404):
        return []
    r.raise_for_status()
    out: List[Dict[str, Any]] = []
    for doc in (r.json() or {}).get("documents") or []:
        f = flatten_firestore(doc) or {}
        emoji = f.get("string") or f.get("reaction") or f.get("emoji") or ""
        uid = f.get("user") or f.get("user_uid") or ""
        if emoji and uid:
            out.append({"uid": str(uid), "emoji": str(emoji)})
    return out


def _cached_profile(s: LocketSession, uid: str) -> Dict[str, Any]:
    st = _profile_state(s.local_id)
    with _PROFILE_LOCK:
        p = st["profiles"].get(uid)
    if p and (p.get("first_name") or p.get("username") or p.get("profile_picture_url")):
        return dict(p)
    prof, _ = fetch_user_v2(s, uid)
    prof["uid"] = prof.get("uid") or uid
    with _PROFILE_LOCK:
        if len(st["profiles"]) < 2000:
            st["profiles"][uid] = prof
    return dict(prof)


def _get_moment_views_raw(s: LocketSession, moment_uid: str) -> Dict[str, Any]:
    res = _locket_post_api(s, "getMomentViews", {"moment_uid": moment_uid}, timeout=20, quiet=True)
    data = res.get("data", res) if isinstance(res, dict) else {}
    if not isinstance(data, dict):
        data = {}
    raw_viewers = data.get("moment_views") or data.get("viewers") or data.get("views") or []
    viewers: List[Dict[str, Any]] = []
    seen: set = set()
    for entry in raw_viewers if isinstance(raw_viewers, list) else []:
        norm = _normalize_viewer_entry(entry)
        if norm and norm["uid"] not in seen:
            seen.add(norm["uid"])
            viewers.append(norm)

    try:
        reactions = fetch_moment_reactions(s, moment_uid)
    except Exception as e:
        logger.debug("reactions fetch failed for %s: %s", moment_uid[:8], e)
        reactions = []
    reaction_by_uid = {r["uid"]: r["emoji"] for r in reactions}

    total_views = len(viewers)
    viewers = viewers[:150]
    uids = [v["uid"] for v in viewers if v["uid"] != s.local_id]
    profiles: Dict[str, Dict[str, Any]] = {}
    if uids:
        def load(uid: str):
            try:
                prof = _cached_profile(s, uid)
                return uid, prof
            except Exception:
                return uid, {"uid": uid}
        with ThreadPoolExecutor(max_workers=min(8, len(uids))) as pool:
            for uid, prof in pool.map(load, uids):
                profiles[uid] = prof

    out_viewers: List[Dict[str, Any]] = []
    for v in viewers:
        prof = profiles.get(v["uid"], {"uid": v["uid"]})
        out_viewers.append({**prof, "viewed_at": v["viewed_at"], "reaction": reaction_by_uid.get(v["uid"], "")})
    out_viewers.sort(key=lambda x: x.get("viewed_at") or 0, reverse=True)

    count = data.get("views_count") or data.get("count") or total_views
    return {"count": int(count) if isinstance(count, (int, float)) else len(out_viewers),
            "viewers": out_viewers,
            "reaction_count": len(reactions)}


_VIEWS_LOCK = threading.Lock()
_VIEWS_CACHE: Dict[Tuple[str, str], Tuple[float, Dict[str, Any]]] = {}
_VIEWS_INFLIGHT: Dict[Tuple[str, str], threading.Event] = {}
_VIEWS_TTL_SEC = 3.0
_VIEWS_CACHE_MAX = 120


def get_moment_views(s: LocketSession, moment_uid: str) -> Dict[str, Any]:
    # Cache 3s + single-flight: nhiều tab/poll cùng lúc chỉ tốn 1 lần gọi upstream.
    key = (s.local_id, moment_uid)
    now = time.time()
    with _VIEWS_LOCK:
        hit = _VIEWS_CACHE.get(key)
        if hit and now - hit[0] < _VIEWS_TTL_SEC:
            return hit[1]
        ev = _VIEWS_INFLIGHT.get(key)
        leader = ev is None
        if leader:
            ev = threading.Event()
            _VIEWS_INFLIGHT[key] = ev
    if not leader:
        ev.wait(25)
        with _VIEWS_LOCK:
            hit = _VIEWS_CACHE.get(key)
        if hit:
            return hit[1]
        raise LocketError("views busy")
    try:
        data = _get_moment_views_raw(s, moment_uid)
        sig_src = json.dumps([(v.get("uid"), v.get("viewed_at"), v.get("reaction"))
                              for v in data.get("viewers", [])], default=str)
        data["sig"] = hashlib.md5(sig_src.encode("utf-8")).hexdigest()[:16]
        with _VIEWS_LOCK:
            _VIEWS_CACHE[key] = (time.time(), data)
            if len(_VIEWS_CACHE) > _VIEWS_CACHE_MAX:
                for k, _ in sorted(_VIEWS_CACHE.items(), key=lambda kv: kv[1][0])[:_VIEWS_CACHE_MAX // 2]:
                    _VIEWS_CACHE.pop(k, None)
        return data
    finally:
        with _VIEWS_LOCK:
            _VIEWS_INFLIGHT.pop(key, None)
        ev.set()


@app.route("/api/moments/views")
def api_moment_views():
    uid = request.args.get("uid", "")

    def run(s):
        if not uid or not re.match(r"^[A-Za-z0-9_-]{1,64}$", uid):
            raise LocketError("Missing moment id")
        data = get_moment_views(s, uid)
        if request.args.get("sig") and request.args.get("sig") == data.get("sig"):
            return {"unchanged": True, "sig": data["sig"], "count": data.get("count")}
        return data
    return _people_call(run)


@app.route("/api/friends")
def api_friends():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        force = request.args.get("force") == "1"
        if request.args.get("check") == "1" and not force:
            # Rẻ: chỉ 1 request lấy danh sách UID; nếu khác bản cache mới tải lại profile.
            try:
                fresh_uids, _ = list_friend_uids_firestore(s)
                cached = {f.get("uid") for f in (_profile_state(s.local_id)["friends"] or [])}
                if cached and set(fresh_uids) != cached:
                    force = True
            except Exception as e:
                logger.debug("friends check skipped: %s", e)
        friends = get_friends_cached(s, force=force)
        meta = _FRIEND_META.get(s.local_id) or {}
        times = meta.get("items") or {}
        fresh_meta = bool(meta) and (time.time() - float(meta.get("at") or 0)) < 15 * 60
        out_friends = []
        for f in friends:
            item = dict(f)
            ts = times.get(item.get("uid"))
            if ts:
                item["added_at"] = ts
            out_friends.append(item)
        return jsonify({"ok": True, "friends": out_friends, "count": len(out_friends),
                        "complete": bool(fresh_meta and meta.get("complete", False))})
    except Exception as e:
        logger.error("FRIENDS error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


@app.route("/api/moments")
def api_moments():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        force = request.args.get("force") == "1"
        st = _ensure_moments_state(s.local_id)
        items = _enrich_moments(s, moments_window(st, get_moments_cached(s, force=force)))
        return jsonify({
            "has_more": feed_has_more(st),
            "ok": True,
            "moments": items,
            "count": len(items),
            "updated_at": st.get("updated_at") or time.time(),
            "cached": not force and bool(st.get("bootstrapped")),
            "force": force,
            "source": st.get("source") or "",
            "warnings": list(st.get("warnings") or []),
            "diag": dict(st.get("diag") or {}),
        })
    except Exception as e:
        logger.error("MOMENTS error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


# ---- Full history of ONE friend (dropdown in Moments) ---------------------------------------
_USER_FEEDS: Dict[Tuple[str, str], Dict[str, Any]] = {}
_USER_FEEDS_LOCK = threading.Lock()
_USER_FEED_TTL_SEC = 20 * 60
_USER_FEED_BUDGET_SEC = 2.5       # per request: short slices so the first photos show up fast
_USER_FEED_PAGE = 300             # Firestore max page size (history fallback)
_USER_FS_LIMIT = 300
_USER_FS = {"ok": None, "at": 0.0}
_UID_RE = re.compile(r"^[A-Za-z0-9_.\-]{6,128}$")


def _user_feed_state(local_id: str, uid: str, fresh: bool) -> Dict[str, Any]:
    now = time.time()
    key = (local_id, uid)
    with _USER_FEEDS_LOCK:
        st = _USER_FEEDS.get(key)
        if fresh or st is None or now - st["at"] > _USER_FEED_TTL_SEC:
            st = {"lock": threading.Lock(), "items": {}, "started": False, "done": False,
                  "scanned": 0, "at": now, "warn": "", "mode": "sync", "sync_token": None,
                  "sync_progress": False, "fs_complete": False, "hist_token": None, "phase": ""}
            _USER_FEEDS[key] = st
        if len(_USER_FEEDS) > 40:
            oldest = min(_USER_FEEDS.items(), key=lambda kv: kv[1]["at"])[0]
            _USER_FEEDS.pop(oldest, None)
    return st


_user_feed_state._logged = {}  # type: ignore[attr-defined]


def _user_feed_key(m: Dict[str, Any]) -> str:
    return _moment_id(m) or str(m.get("thumbnail_url") or m.get("video_url") or id(m))


def _entries_to_moments(raw: List[Any], uid: str) -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    for entry in raw or []:
        if not isinstance(entry, dict):
            continue
        author = _moment_author(entry)
        if author and author != uid:
            continue
        mm = _feed_entry_to_moment(entry)
        if mm is not None:
            out.append(mm)
    return out


def _user_oldest(ust: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    return min(ust["items"].values(), key=_moment_timestamp) if ust["items"] else None


def _scan_user_feed(s: LocketSession, main_st: Dict[str, Any], uid: str, ust: Dict[str, Any],
                    budget: float = _USER_FEED_BUDGET_SEC) -> None:
    """Fast path first (official per-friend feed + filtered Firestore query, in parallel);
    then keep paging per friend; scanning everybody's history is only the last resort."""
    t0 = time.time()
    with main_st["lock"]:
        dropped = set(main_st.get("deleted_ids") or ())
    try:
        others = [u for u in (_friend_uids(s, main_st) + [s.local_id]) if u and u != uid]
    except Exception:
        others = []

    def add(ms: List[Dict[str, Any]]) -> int:
        n = 0
        for m in ms:
            if _moment_id(m) in dropped:
                continue
            k = _user_feed_key(m)
            if k not in ust["items"]:
                ust["items"][k] = m
                n += 1
        return n

    # ---------- stage 1 (first request only): everything cheap, in parallel ----------
    if not ust["started"]:
        with main_st["lock"]:
            add([m for m in main_st["items"] if _moment_author(m) == uid])

        def official_latest():
            raw, _ = _official_feed_page(s, None, others, quiet=True, timeout=12)
            return _entries_to_moments(raw, uid)

        def fs_query():
            if not FEED_FIRESTORE_HISTORY:
                return None
            if _USER_FS["ok"] is False and time.time() - _USER_FS["at"] < 1800:
                return None
            try:
                res = fetch_user_history_firestore(s, uid, _USER_FS_LIMIT, timeout=12)
                _USER_FS.update(ok=True, at=time.time())
                return res
            except Exception as e:
                _USER_FS.update(ok=False, at=time.time())
                logger.debug("user firestore query unavailable: %s", e)
                return None

        with ThreadPoolExecutor(max_workers=2) as ex:
            fa, fb = ex.submit(official_latest), ex.submit(fs_query)
            try:
                add(fa.result())
            except Exception as e:
                ust["warn"] = str(e)[:160]
            fs_items = None
            try:
                fs_items = fb.result()
            except Exception:
                pass
        if fs_items is not None:
            add(fs_items)
            if len(fs_items) < _USER_FS_LIMIT:
                ust["fs_complete"] = True
                ust["done"] = True          # server-side filter returned everything there is
                ust["phase"] = "firestore"
        ust["started"] = True
        old = _user_oldest(ust)
        ust["sync_token"] = _moment_id(old) if old else None
        ust["scanned"] = len(ust["items"])
        return

    # ---------- later requests: keep paging ----------
    while not ust["done"] and time.time() - t0 < budget:
        if ust["mode"] == "sync":
            token = ust["sync_token"]
            if not token:
                ust["mode"] = "history"
                continue
            try:
                raw, _ = _official_feed_page(s, token, others, quiet=True, timeout=12)
            except Exception as e:
                ust["warn"] = str(e)[:160]
                ust["mode"] = "history"
                continue
            old = _user_oldest(ust)
            old_ts = _moment_timestamp(old) if old else 0
            fresh = [m for m in _entries_to_moments(raw, uid)
                     if _user_feed_key(m) not in ust["items"] and _moment_timestamp(m) < old_ts]
            if fresh:
                add(fresh)
                ust["sync_progress"] = True
                ust["phase"] = "sync"
                ust["scanned"] = len(ust["items"])
                ust["sync_token"] = _moment_id(_user_oldest(ust))
                continue
            if ust["sync_progress"] or ust["fs_complete"]:
                ust["done"] = True          # per-friend paging ran dry: that's the whole history
            else:
                ust["mode"] = "history"     # sync paging not supported here -> last resort
            continue
        # ---- last resort: walk the shared history, discarding other people's docs early ----
        try:
            page, nxt = fetch_history_page(s, ust["hist_token"], _USER_FEED_PAGE, timeout=15, only_user=uid)
        except Exception as e:
            ust["warn"] = str(e)[:160]
            ust["done"] = True
            break
        ust["phase"] = "history"
        ust["scanned"] += _USER_FEED_PAGE
        # Defensive: fetch_history_page already normalizes each entry via _feed_entry_to_moment,
        # but re-normalizing a dict that is already a moment is a cheap no-op, and it means this
        # branch keeps working even if that internal contract ever changes.
        safe_page = []
        for m in page:
            try:
                mm = m if m.get("canonical_uid") and isinstance(m.get("overlays"), list) else _feed_entry_to_moment(m)
                if mm is not None and _moment_author(mm) == uid:
                    safe_page.append(mm)
            except Exception:
                continue
        add(safe_page)
        ust["hist_token"] = nxt
        if not nxt:
            ust["done"] = True


@app.route("/api/moments/user")
def api_moments_user():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        uid = (request.args.get("uid") or "").strip()
        if uid == "me":
            uid = s.local_id
        if not _UID_RE.match(uid):
            return jsonify({"ok": False, "error": "Invalid uid"})
        fresh = request.args.get("fresh") == "1"
        advance = request.args.get("more") == "1" or fresh
        main_st = _ensure_moments_state(s.local_id)
        ust = _user_feed_state(s.local_id, uid, fresh)
        with ust["lock"]:
            if (not ust["started"]) or (advance and not ust["done"]):
                _scan_user_feed(s, main_st, uid, ust)
            ust["at"] = time.time()
            items = sorted(ust["items"].values(), key=_moment_timestamp, reverse=True)
            done, scanned, warn, phase = ust["done"], ust["scanned"], ust["warn"], ust["phase"]
        try:
            items = _enrich_moments(s, items)
        except Exception as e:
            logger.warning("MOMENTS USER enrich failed, returning unenriched items: %s", e)
            warn = (warn + " | enrich failed: " + str(e))[:240]
        # debug aid: surface the exact overlay shape for the first item of this friend once,
        # so a "caption missing" report can be diagnosed from server logs precisely.
        if items and not getattr(_user_feed_state, "_logged", {}).get(uid):
            try:
                getattr(_user_feed_state, "_logged", {}).setdefault(uid, True)
            except Exception:
                pass
            try:
                logger.info("user-feed sample moment [%s]: overlays=%s caption=%r",
                            uid, json.dumps(items[0].get("overlays"), ensure_ascii=False)[:600],
                            items[0].get("caption"))
            except Exception:
                pass
        return jsonify({"ok": True, "uid": uid, "moments": items, "count": len(items),
                        "has_more": not done, "scanned": scanned, "warning": warn, "phase": phase})
    except Exception as e:
        logger.error("MOMENTS USER error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


@app.route("/api/moments/more")
def api_moments_more():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        st = _ensure_moments_state(s.local_id)
        have = int(request.args.get("have") or 0)
        with st["lock"]:
            st["window"] = max(st["window"], have + FEED_WINDOW_STEP)
            empty = not st["items"]
        if empty:
            get_moments_cached(s, force=True)
        deepen_feed(s, st)
        with st["lock"]:
            items = moments_window(st, st["items"])
            updated = st.get("updated_at") or time.time()
        items = _enrich_moments(s, items)
        return jsonify({
            "ok": True,
            "moments": items,
            "count": len(items),
            "updated_at": updated,
            "has_more": feed_has_more(st),
            "diag": dict(st.get("diag") or {}),
        })
    except Exception as e:
        logger.error("MOMENTS MORE error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


@app.route("/api/moments/poll")
def api_moments_poll():
    """Lightweight live poll — returns full list only when cache was updated after `since`."""
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    try:
        s = ensure_fresh_token(s)
        since = float(request.args.get("since") or 0)
        items, updated = poll_new_moments(s, since=since)
        st = _ensure_moments_state(s.local_id)
        items = _enrich_moments(s, moments_window(st, items))
        return jsonify({
            "ok": True,
            "moments": items,
            "updated_at": updated,
            "changed": bool(items) and updated > since,
            "source": st.get("source") or "",
        })
    except Exception as e:
        logger.error("MOMENTS POLL error: %s", e)
        return jsonify({"ok": False, "error": str(e)})


@app.route("/api/img")
def api_img():
    from flask import Response
    from urllib.parse import unquote, urlsplit, urlunsplit, quote
    url = (request.args.get("u") or "").strip()
    if "%252F" in url or "%253F" in url or "%2526" in url:
        url = unquote(url)
    if not url.startswith("https://"):
        return jsonify({"ok": False, "error": "bad url"}), 400
    if not _img_host_ok(url):
        return jsonify({"ok": False, "error": "host not allowed"}), 403
    try:
        max_side = int(request.args.get("w") or 720)
    except Exception:
        max_side = 720
    max_side = max(64, min(max_side, 1280))
    try:
        parts = urlsplit(url)
        path = parts.path or ""
        marker = "/o/"
        if marker in path:
            pre, obj = path.split(marker, 1)
            if "/" in obj and "%2F" not in obj.upper():
                obj = quote(obj, safe="")
            path = pre + marker + obj
            url = urlunsplit((parts.scheme, parts.netloc, path, parts.query, parts.fragment))
    except Exception:
        pass
    
    # Smart convert: chỉ ép JPEG khi browser không hỗ trợ Webp HOẶC cần resize
    client_supports_webp = request.args.get("webp") == "1"
    needs_resize = max_side < 1080  # nếu xin thumb nhỏ thì vẫn resize
    try:
        if client_supports_webp and not needs_resize and (url.lower().endswith(".webp") or "image/webp" in (request.headers.get("Accept") or "")):
            # Pass-through: redirect hoặc proxy gốc
            _pk = (url, -1, False)
            _hit = _img_cache_get(_pk)
            if _hit:
                body, ctype = _hit[1], _hit[2]
            else:
                r = _http.get(url, timeout=15, headers={"User-Agent": IOS_UA, "Accept": "image/webp,image/*,*/*;q=0.8"})
                r.raise_for_status()
                body = r.content
                ctype = (r.headers.get("Content-Type") or "image/webp").split(";")[0].strip()
                _img_cache_put(_pk, body, ctype)
            resp = Response(body, mimetype=ctype)
            resp.headers["Cache-Control"] = "private, max-age=86400, immutable"
            return resp
    except Exception:
        pass

    try:
        force_convert = not client_supports_webp
        data, mime = fetch_image_as_jpeg(url, max_side=max_side, force_convert=force_convert)
        resp = Response(data, mimetype=mime)
        # A given storage URL never changes content -> let the browser keep it a day.
        resp.headers["Cache-Control"] = "private, max-age=86400, immutable"
        return resp
    except requests.HTTPError as e:
        code_up = getattr(getattr(e, "response", None), "status_code", 0) or 0
        logger.warning("IMG PROXY upstream %s for %s", code_up, url[:120])
        if 400 <= code_up < 500:
            miss = jsonify({"ok": False, "error": "image unavailable"})
            miss.status_code = 404
            miss.headers["Cache-Control"] = "private, max-age=300"
            return miss
        return jsonify({"ok": False, "error": str(e)}), 502
    except Exception as e:
        logger.warning("IMG PROXY fail %s: %s", url[:120], e)
        return jsonify({"ok": False, "error": str(e)}), 502

@app.route("/api/upload", methods=["POST"])
def api_upload():
    s = get_session()
    if not s:
        return jsonify({"ok": False, "error": "Not logged in"})
    if "file" not in request.files:
        return jsonify({"ok": False, "error": "No file"})
    f = request.files["file"]
    thumb_f = request.files.get("thumb")
    caption = request.form.get("caption", "")
    cap_preset = (request.form.get("cap_preset") or "").strip()[:60]
    cap_icon = (request.form.get("cap_icon") or "").strip()[:8]
    cap_colors = _clean_hex_list(request.form.get("cap_colors") or "")
    cap_tcolor = (request.form.get("cap_tcolor") or "").strip()
    cap_overlay = (_preset_overlay(cap_preset, caption, cap_icon, cap_colors, cap_tcolor)
                   if cap_preset else None)
    if cap_overlay:
        # plain-text fallback (video / binhake) keeps the icon + text
        caption = cap_overlay["alt_text"]
    elif cap_icon and caption.strip():
        caption = cap_icon + " " + caption.strip()
    crop_payload = request.form.get("cropPayload") or None
    client_id = request.form.get("client_id") or None
    if f.filename == "":
        return jsonify({"ok": False, "error": "Empty filename"})
    dedupe_key = f"{s.local_id}:{client_id}" if client_id else None
    if dedupe_key:
        with _UPLOAD_DEDUPE_LOCK:
            now = time.time()
            _dedupe_prune(now)
            hit = _UPLOAD_DEDUPE.get(dedupe_key)
            if hit:
                if hit.get("pending"):
                    return jsonify({"ok": False, "error": "Đang đăng ảnh này rồi, đợi chút", "retry": True})
                return jsonify({"ok": True, "result": hit["result"], "deduped": True})
            # Reserve the key for the whole duration of the upload — closes the
            # window where two requests for the same client_id (two tabs, or a
            # retry racing the original) both pass the check before either has
            # a result to dedupe against, and both end up posted to Locket.
            _UPLOAD_DEDUPE[dedupe_key] = {"at": now, "pending": True, "result": None}
    try:
        s = ensure_fresh_token(s)
        raw = f.read()
        ct = f.content_type or "application/octet-stream"
        is_video = "video" in ct
        if is_video:
            ext = f.filename.rsplit(".", 1)[-1] if "." in f.filename else "mp4"
            filename = f"{int(time.time()*1000)}_{uuid.uuid4().hex[:8]}.{ext}"
            # Locket's real client always sends a JPEG "thumb" alongside the video;
            # without one, upload_media() fell back to sending the raw video bytes
            # (with a video/* content-type) as the thumb field, which the real
            # binhake API silently rejects — that was the actual "video won't
            # post" bug, not a network/timeout issue. The client now captures a
            # real still frame before sending; use it when present.
            thumb_data = thumb_name = thumb_type = None
            if thumb_f and thumb_f.filename:
                thumb_data = thumb_f.read()
                thumb_name = "thumb.jpg"
                thumb_type = thumb_f.content_type or "image/jpeg"
            else:
                # Defensive fallback for an old cached page that hasn't picked up
                # the client-side thumb capture yet — still never send raw video
                # bytes as the thumb field.
                buf = io.BytesIO()
                Image.new("RGB", (16, 16), (10, 10, 10)).save(buf, format="JPEG", quality=70)
                thumb_data = buf.getvalue()
                thumb_name = "thumb.jpg"
                thumb_type = "image/jpeg"
            try:
                result, _dbg = upload_media(s, raw, filename, ct, caption=caption, crop_payload=crop_payload,
                                             thumb_data=thumb_data, thumb_name=thumb_name, thumb_type=thumb_type)
            except Exception as e_vid:
                logger.error("binhake video upload failed: %s", e_vid)
                # Official HAR only captured photo/webp posts; video needs a
                # separate media path we don't have yet. Surface a clear error.
                raise LocketError(
                    f"Đăng video qua binhake thất bại: {e_vid}. "
                    "API chính thức cho video chưa được bắt trong HAR — thử ảnh hoặc thử lại sau."
                ) from e_vid
        else:
            data, filename, ptype = prepare_photo(raw)
            # Official path primary (Firebase Storage + postMomentV2 from Android HAR).
            # binhake uploadMedia is broken upstream — keep as silent last-resort only.
            try:
                result, _dbg = upload_media_official(s, data, ptype, caption=caption, overlay=cap_overlay)
            except Exception as e_off:
                logger.warning("official postMomentV2 failed (%s) — last-resort binhake", e_off)
                try:
                    result, _dbg = upload_media(s, data, filename, ptype, caption=caption)
                except Exception as e_bh:
                    logger.error("binhake uploadMedia also failed: %s", e_bh)
                    raise LocketError(
                        f"Đăng ảnh thất bại (official: {e_off}; binhake: {e_bh})"
                    ) from e_bh
        if dedupe_key:
            with _UPLOAD_DEDUPE_LOCK:
                _UPLOAD_DEDUPE[dedupe_key] = {"at": time.time(), "pending": False, "result": result}
        # Mark cache stale but KEEP items — client paints old posts while force-fetch merges new one
        with _MOMENTS_LOCK:
            st = _MOMENTS_CACHE.get(s.local_id)
            if st:
                st["last_fetch_at"] = 0
                st["last_crawl_at"] = 0
                # bootstrapped stays True so soft path can still serve until force merge
        return jsonify({"ok": True, "result": result})
    except requests.HTTPError as e:
        logger.error("UPLOAD http error: %s", e)
        if dedupe_key:
            with _UPLOAD_DEDUPE_LOCK:
                _UPLOAD_DEDUPE.pop(dedupe_key, None)
        return jsonify({"ok": False, "error": f"Upload bị từ chối ({e})"})
    except Exception as e:
        logger.error("UPLOAD error: %s", e)
        if dedupe_key:
            with _UPLOAD_DEDUPE_LOCK:
                _UPLOAD_DEDUPE.pop(dedupe_key, None)
        return jsonify({"ok": False, "error": str(e)})


# LUMEN-STICKERS-BEGIN
_STICKERS_B64 = {}
# NOTE: the original deployment's /s/<name>.webp sticker images (decorative stickers
# used on the login screen and dashboard tiles) are static binary assets and are not
# reproduced in this chat-delivered copy. Copy the _STICKERS_B64 dict from your existing
# deployed app.py (the section between LUMEN-STICKERS-BEGIN and LUMEN-STICKERS-END) into
# this dict unchanged — nothing about those images needed to change for this update.


@app.route("/s/<name>.webp")
def lumen_sticker(name):
    from flask import Response
    data = _STICKERS_B64.get(name)
    if not data:
        return ("", 404)
    resp = Response(base64.b64decode(data), mimetype="image/webp")
    resp.headers["Cache-Control"] = "public, max-age=604800, immutable"
    return resp
# LUMEN-STICKERS-END


_CACHE_JANITOR_INTERVAL_SEC = 300
_CACHE_JANITOR_STALE_SEC = 3600
_PROFILE_STALE_SEC = 7200


def _cache_janitor_loop():
    while True:
        time.sleep(_CACHE_JANITOR_INTERVAL_SEC)
        now = time.time()
        try:
            with _MOMENTS_LOCK:
                stale = [k for k, v in _MOMENTS_CACHE.items()
                         if now - (v.get("last_fetch_at") or 0) > _CACHE_JANITOR_STALE_SEC]
                for k in stale:
                    st = _MOMENTS_CACHE.pop(k, None)
                    if st:
                        st["stop"].set()
            if stale:
                logger.info("cache janitor: evicted %d stale moments caches", len(stale))
        except Exception as e:
            logger.warning("cache janitor moments sweep failed: %s", e)
        try:
            with _PROFILE_LOCK:
                stale2 = [k for k, v in _PROFILE_CACHE.items()
                          if now - (v.get("friends_at") or 0) > _PROFILE_STALE_SEC]
                for k in stale2:
                    _PROFILE_CACHE.pop(k, None)
            if stale2:
                logger.info("cache janitor: evicted %d stale profile caches", len(stale2))
        except Exception as e:
            logger.warning("cache janitor profile sweep failed: %s", e)


threading.Thread(target=_cache_janitor_loop, daemon=True, name="cache-janitor").start()


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    logger.info("Starting Locket Mini (%s) on http://0.0.0.0:%d", APP_VERSION_STRING, port)
    try:
        from waitress import serve        # pip install waitress  (much faster than Werkzeug's dev server)
        logger.info("Serving with waitress (16 threads)")
        serve(app, host="0.0.0.0", port=port, threads=16, connection_limit=400,
              channel_timeout=120, ident="Lumen")
    except ImportError:
        logger.info("waitress not installed -> Werkzeug threaded server (pip install waitress for speed)")
        app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
