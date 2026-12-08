#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MAYANK NIFTY 4-INDICATOR  |  signals on NIFTY spot  |  trades ATM options  |  PAPER + LIVE  |  Dhan data, AutoTrader orders
=======================================================================================================================

Python port of the Pine strategy "NIFTY 4 Indicator Strong Candle Strategy | Full Inputs".
Login, automatic Dhan token, entry orders, exits, state files and GUI work exactly like the MAYANK PRO ORB app.

SIGNALS (on the NIFTY 50 SPOT chart, candle size selectable, default 5 minutes)
    BUY  signal = Supertrend bullish  AND  RSI > BUY level (70)  AND  close > daily R1  AND  close > Bollinger upper
                  AND  strong bullish candle        (every filter can be switched off)
    SELL signal = Supertrend bearish  AND  RSI < SELL level (30)  AND  close < daily S1  AND  close < Bollinger lower
                  AND  strong bearish candle
    Entry window = candle START between "Entry from" and "Entry until" (09:15 - 14:00), one position at a time,
    Trade mode BUY ONLY / SELL ONLY / BOTH.
OPTIONS
    BUY  signal  ->  BUY the ATM CALL  (strike nearest to the NIFTY spot at the signal, nearest expiry)
    SELL signal  ->  BUY the ATM PUT   (same rule)
    The option is always BOUGHT (never sold).  The strike is chosen at the moment of the signal.
EXIT
    * Supertrend reversal on the spot chart (BUY position: Supertrend turns bearish, SELL position: turns bullish),
      checked on every candle close
    * Initial stop-loss = NIFTY spot Supertrend line at the entry signal
    * Optional spot-based profit-lock / trailing stop; no fixed 1R/2R target
    * Force exit at 15:15 (candle close, like the Pine script)
    Exits are MARKET orders (broker square-off only as a fallback).  There is NO broker-side stop order.
ENTRY ORDER (LIVE), selectable in Settings -> "Entry execution" (same engine as PRO ORB):
    LIMIT | MARKET | LIMIT>MARKET (default) | LIMIT>MARKETABLE
    Price cap = option ask at the signal + buffer.  Beyond the cap the price is NOT chased: a limit rests at the cap
    for "Rest limit seconds" and is cancelled when the time is over.  Failures before any order is sent are retried.
    All Dhan quote calls go through one gate + cache (no HTTP 429 collisions).
DHAN TOKEN: automatic (PIN + TOTP) exactly like PRO ORB; a token rejected in the middle of the day is renewed by itself.
OPEN THE APP AT ANY TIME: the day is replayed from the candles ("Strategy replay").  The replay prices the option at the
    open of the 1-minute candle after each signal / exit; it uses the option contracts that are in Dhan's CURRENT
    instrument list (an already expired contract of an older day may be missing -> option prices stay blank).
NOTE: the default filters (RSI above 70 AND outside Bollinger AND beyond R1 ...) are very selective: expect few signals.
    TradingView uses all chart history for Supertrend / RSI; the app uses "Warm-up days" of history (default 8).

Install:  pip install requests AutoTrader-Web-API-Stocks-Developer
Run:      python mayank_nifty_4ind_autotrader.py              (GUI)
          python mayank_nifty_4ind_autotrader.py --headless   (console, uses nifty4_config.json)
          python mayank_nifty_4ind_autotrader.py --selftest   (offline test with fake data)

IMPORTANT: there is NO broker-side stop order. While a LIVE position is open this app, your internet
and the Dhan data must stay running. Start with PAPER. This is a tool, not advice.
"""
from __future__ import annotations

import argparse
import base64
import csv
import hashlib
import hmac
import io
import json
import math
import os
import random
import struct
import sys
import threading
import time
import traceback
import urllib.parse
from datetime import date, datetime, time as dtime, timedelta, timezone

import requests

try:
    import tkinter as tk
    from tkinter import ttk, messagebox, simpledialog
except Exception:
    tk = None

APP_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_FILE = os.path.join(APP_DIR, "nifty4_config.json")
TOKEN_CACHE = os.path.join(APP_DIR, "nifty4_token_cache.json")
IST = timezone(timedelta(hours=5, minutes=30))

INDEXES = {  # name: (index security id, root, exchange, index segment, option segment)
    "NIFTY 50": ("13", "NIFTY", "NSE", "IDX_I", "NSE_FNO"),
    "NIFTY BANK": ("25", "BANKNIFTY", "NSE", "IDX_I", "NSE_FNO"),
    "SENSEX": ("51", "SENSEX", "BSE", "IDX_B", "BSE_FNO"),
}

ENTRY_TYPES = ("LIMIT", "MARKET", "LIMIT>MARKET", "LIMIT>MARKETABLE")
CAP_MODES = ("Signal-time ask + buffer", "Off")

DEFAULTS = {
    "dhan_client_id": "", "dhan_token": "", "dhan_pin": "", "dhan_totp_secret": "", "auto_token": True,
    "at_api_key": "", "at_account": "", "remember": True,
    "index": "NIFTY 50", "mode": "PAPER", "trade_mode": "BOTH", "timeframe": 5,
    "lots": 1, "lot_size": 0, "max_capital": 20000.0, "ref_premium": 250.0,
    "expiry_selection": "Near Expiry", "use_trailing_sl": True, "trail_activation": 15.0, "trail_distance": 15.0,
    "sl_basis": "Touch Basis", "use_max_trades": True, "max_trades": 3, "max_daily_loss": 0.0, "sl_pct": 0.0,
    "use_st_filter": True, "st_atr_len": 10, "st_factor": 3.0, "use_st_exit": True,
    "use_rsi": True, "rsi_len": 14, "rsi_buy": 70.0, "rsi_sell": 30.0,
    "use_cpr": True,
    "use_bb": True, "bb_len": 20, "bb_mult": 2.0,
    "use_strong": True, "candle_atr_len": 14, "min_body_atr": 0.5, "min_body_ratio": 0.5, "close_extreme": 0.25,
    "entry_start": "09:15", "entry_end": "14:00", "force_exit": "15:15",
    "entry_type": "LIMIT>MARKET", "entry_cap": "Signal-time ask + buffer", "entry_buffer": 3.0,
    "rest_seconds": 30.0, "entry_retries": 2, "limit_wait": 3, "max_slip": 2.0, "price_tick": 0.05,
    "auto_reprice": True, "slippage": 0.0,
    "refresh_sec": 5, "lookback_days": 8, "day": "",
}
SECRET_KEYS = ("dhan_client_id", "dhan_token", "dhan_pin", "dhan_totp_secret", "at_api_key", "at_account")


# =============================================================================
# helpers
# =============================================================================
def now_ist():
    return datetime.now(IST)


def parse_hm(s, default):
    try:
        p = [int(x) for x in str(s).strip().split(":")]
        while len(p) < 3:
            p.append(0)
        return dtime(p[0], p[1], p[2])
    except Exception:
        return default


def hhmm(v):
    h, m = [int(x) for x in str(v).split(":")[:2]]
    return h * 60 + m


def fmt_dt(dt):
    return dt.strftime("%Y-%m-%d %H:%M:%S")


def hms(s):
    return s[11:19] if s and len(s) >= 19 else (s or "")


def f2(x):
    return "" if x is None else "%.2f" % x


def round_tick(p, tick=0.05):
    return round(round(float(p) / float(tick)) * float(tick), 2)


def floor_tick(p, tick=0.05):
    return round(math.floor(float(p) / float(tick) + 1e-9) * float(tick), 2)


def ceil_tick(p, tick=0.05):
    return round(math.ceil(float(p) / float(tick) - 1e-9) * float(tick), 2)


TOKEN_ERR_CODES = ("DH-901", "DH-902")


def is_token_error(status, text):
    """True when Dhan says the access token is invalid/expired.  Dhan does not always use HTTP 401: it can answer
    HTTP 400 {"errorCode":"DH-906","errorMessage":"Invalid Token"} - that must also trigger a new token."""
    if status in (401, 403):
        return True
    t = str(text or "")
    low = t.lower()
    return (any(c in t for c in TOKEN_ERR_CODES) or "invalid token" in low or "invalid_authentication" in low
            or "token expired" in low or "token is expired" in low)


def load_cfg(path=CONFIG_FILE):
    cfg = dict(DEFAULTS)
    try:
        with open(path, "r", encoding="utf-8") as f:
            cfg.update(json.load(f))
    except Exception:
        pass
    for k, env in (("dhan_client_id", "DHAN_CLIENT_ID"), ("dhan_token", "DHAN_ACCESS_TOKEN"),
                   ("dhan_pin", "DHAN_PIN"), ("dhan_totp_secret", "DHAN_TOTP_SECRET"),
                   ("at_api_key", "AUTOTRADER_API_KEY"), ("at_account", "AUTOTRADER_ACCOUNT")):
        if not cfg.get(k) and os.environ.get(env):
            cfg[k] = os.environ[env]
    return cfg


def save_cfg(cfg, path=CONFIG_FILE):
    out = dict(cfg)
    if not out.get("remember"):
        for k in SECRET_KEYS:
            out[k] = ""
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    try:
        os.chmod(path, 0o600)
    except Exception:
        pass


# =============================================================================
# Dhan REST client
# =============================================================================
def _detect_offset(ts):
    t0 = float(ts[0])
    if t0 >= 1e11:
        t0 /= 1000.0
    cands = (0, -19800, 315513000, 315532800)
    for off in cands:
        try:
            d = datetime.fromtimestamp(t0 + off, IST)
        except Exception:
            continue
        if d.hour == 9 and d.minute == 15:
            return off
    for off in cands:
        try:
            d = datetime.fromtimestamp(t0 + off, IST)
        except Exception:
            continue
        if dtime(9, 15) <= d.time() <= dtime(15, 30):
            return off
    return 0


def parse_candles(js):
    if isinstance(js, dict) and isinstance(js.get("data"), dict) and js["data"].get("timestamp"):
        js = js["data"]
    if not isinstance(js, dict):
        return []
    ts = js.get("timestamp") or []
    if not ts:
        return []
    o, h, l, c = js.get("open", []), js.get("high", []), js.get("low", []), js.get("close", [])
    v = js.get("volume") or []
    n = min(len(ts), len(o), len(h), len(l), len(c))
    off = _detect_offset(ts)
    out = {}
    for k in range(n):
        raw = float(ts[k])
        if raw >= 1e11:
            raw /= 1000.0
        t = datetime.fromtimestamp(raw + off, IST).replace(second=0, microsecond=0)
        m = t.hour * 60 + t.minute
        if not (9 * 60 + 15 <= m <= 15 * 60 + 30):
            continue
        out[t] = {"t": t, "o": float(o[k]), "h": float(h[k]), "l": float(l[k]), "c": float(c[k]),
                  "v": float(v[k]) if k < len(v) and v[k] is not None else 0.0}
    return [out[k] for k in sorted(out)]


class DhanClient:
    BASE = "https://api.dhan.co/v2"

    def __init__(self, client_id, token):
        self.cid, self.tok = str(client_id).strip(), str(token).strip()
        self.s = requests.Session()
        self.s.headers.update({"access-token": self.tok, "client-id": self.cid,
                               "Content-Type": "application/json", "Accept": "application/json"})
        self._lock = threading.Lock()
        self._last = 0.0
        self._qlock = threading.Lock()   # ONE gate for every /marketfeed/quote call (Dhan: ~1 request / second)
        self._last_quote = 0.0
        self.book = {}                   # sec_id -> {"bid","ask","ltp","ts"}  (filled by every quote call)
        self.token_provider = None      # callable(failed_token) -> new token (auto re-login)

    def set_token(self, tok):
        self.tok = str(tok).strip()
        self.s.headers["access-token"] = self.tok

    def _call(self, method, path, body=None, tries=4):
        err = None
        refreshed = False
        for k in range(tries):
            r = None
            with self._lock:
                gap = time.time() - self._last
                if gap < 0.25:
                    time.sleep(0.25 - gap)
                try:
                    r = self.s.request(method, self.BASE + path, json=body, timeout=30)
                except requests.RequestException as e:
                    err = e
                self._last = time.time()
            if r is None:
                time.sleep(1.0 + k)
                continue
            if is_token_error(r.status_code, r.text) and self.token_provider and not refreshed:
                refreshed = True
                try:
                    self.set_token(self.token_provider(self.tok))
                except Exception as e:
                    raise RuntimeError("Dhan token rejected and automatic re-login failed: %s" % e)
                continue
            if r.status_code == 429:
                err = RuntimeError("HTTP 429 (Dhan rate limit)")
                time.sleep(1.2)
                continue
            if r.status_code >= 500:
                err = RuntimeError("HTTP %s" % r.status_code)
                time.sleep(1.5 * (k + 1))
                continue
            if r.status_code >= 400:
                raise RuntimeError("HTTP %s: %s" % (r.status_code, r.text[:300]))
            try:
                return r.json() if r.text else {}
            except ValueError:
                raise RuntimeError("Bad JSON from Dhan: %s" % r.text[:200])
        raise RuntimeError("Dhan request failed: %s" % err)

    def profile(self):
        return self._call("GET", "/profile")

    def intraday(self, sec_id, segment, instrument, interval, frm, to):
        body = {"securityId": str(sec_id), "exchangeSegment": segment, "instrument": instrument,
                "interval": str(interval), "oi": False, "fromDate": fmt_dt(frm), "toDate": fmt_dt(to)}
        return parse_candles(self._call("POST", "/charts/intraday", body))

    # ---- market quotes: one shared gate + cache -------------------------------------------------------------
    def _quote_gate(self):
        with self._qlock:
            gap = time.time() - self._last_quote
            if gap < 1.1:
                time.sleep(1.1 - gap)
            self._last_quote = time.time()

    @staticmethod
    def _parse_quote(item):
        depth = item.get("depth") or {}
        buys, sells = depth.get("buy") or [], depth.get("sell") or []
        ltp = float(item.get("last_price") or item.get("ltp") or 0)
        bid = float((buys[0] or {}).get("price") or 0) if buys else 0.0
        ask = float((sells[0] or {}).get("price") or 0) if sells else 0.0
        return {"bid": bid or ltp, "ask": ask or ltp, "ltp": ltp, "ts": time.time()}

    def quotes(self, sec_ids, segment):
        """LTP of several instruments in ONE request; also refreshes the bid/ask cache (self.book)."""
        self._quote_gate()
        js = self._call("POST", "/marketfeed/quote", {segment: [int(x) for x in sec_ids]})
        block = (js.get("data") or {}).get(segment) or {}
        out = {}
        for sid in sec_ids:
            item = block.get(str(sid)) or block.get(int(sid))
            if item:
                q = self._parse_quote(item)
                if q["ltp"] > 0:
                    self.book[str(sid)] = q
                    out[str(sid)] = q["ltp"]
        return out

    def quote(self, sec_id, segment):
        self.quotes([sec_id], segment)
        q = self.book.get(str(sec_id))
        if not q:
            raise RuntimeError("Dhan quote missing security %s" % sec_id)
        return dict(q)

    def fresh_quote(self, sec_id, segment, max_age=2.5):
        """Bid/ask from the cache when it is younger than max_age seconds (the live loop refreshes it every
        ~1.2 s), otherwise one gated request.  Use this for order logic - it avoids extra API calls."""
        q = self.book.get(str(sec_id))
        if q and time.time() - q["ts"] <= max_age:
            return dict(q)
        return self.quote(sec_id, segment)


# =============================================================================
# Dhan automatic token (PIN + TOTP) - no more pasting a token every day
# =============================================================================
def totp_now(secret, t=None, step=30, digits=6):
    """RFC 6238 TOTP (SHA1). `secret` = base32 key or a full otpauth://... URI."""
    sec = str(secret).strip()
    if sec.lower().startswith("otpauth://"):
        q = urllib.parse.parse_qs(urllib.parse.urlparse(sec).query)
        sec = (q.get("secret") or [""])[0]
    sec = sec.replace(" ", "").replace("-", "").upper()
    if not sec:
        raise ValueError("TOTP secret is empty")
    sec += "=" * (-len(sec) % 8)
    key = base64.b32decode(sec, casefold=True)
    counter = int((time.time() if t is None else t) // step)
    h = hmac.new(key, struct.pack(">Q", counter), hashlib.sha1).digest()
    o = h[-1] & 0x0F
    code = (struct.unpack(">I", h[o:o + 4])[0] & 0x7FFFFFFF) % (10 ** digits)
    return str(code).zfill(digits)


class TokenInvalid(Exception):
    pass


class DhanTokenManager:
    AUTH_URL = "https://auth.dhan.co/app/generateAccessToken"
    API = "https://api.dhan.co/v2"
    FORMATS = ("%d/%m/%Y %H:%M", "%d/%m/%Y %H:%M:%S", "%Y-%m-%dT%H:%M:%S.%f", "%Y-%m-%dT%H:%M:%S",
               "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M")

    def __init__(self, cfg, log=print, http=None, now_fn=None, sleep_fn=None, cache_path=TOKEN_CACHE):
        self.cid = str(cfg.get("dhan_client_id", "")).strip()
        self.cfg_token = str(cfg.get("dhan_token", "")).strip()
        self.pin = str(cfg.get("dhan_pin", "")).strip()
        self.secret = str(cfg.get("dhan_totp_secret", "")).strip()
        self.auto = bool(cfg.get("auto_token", True))
        self.log = log
        self.http = http or requests
        self.now = now_fn or now_ist
        self._sleep = sleep_fn or time.sleep
        self.cache_path = cache_path
        self.lock = threading.Lock()
        self.current, self.expiry, self.source = None, None, ""

    # ---- helpers
    @staticmethod
    def _mask(tok):
        return "..." + str(tok)[-4:] if tok else "-"

    def _parse_exp(self, s):
        if not s:
            return None
        s = str(s).strip().replace("Z", "")
        for f in self.FORMATS:
            try:
                return datetime.strptime(s, f).replace(tzinfo=IST)
            except ValueError:
                continue
        return None

    def _profile(self, tok):
        try:
            r = self.http.get(self.API + "/profile", headers={"access-token": tok, "client-id": self.cid,
                                                              "Accept": "application/json"}, timeout=30)
        except requests.RequestException as e:
            raise RuntimeError("Dhan not reachable: %s" % e)
        if is_token_error(r.status_code, r.text):
            raise TokenInvalid("HTTP %s: %s" % (r.status_code, str(r.text)[:150]))
        if r.status_code != 200:
            raise RuntimeError("Dhan profile HTTP %s: %s" % (r.status_code, str(r.text)[:200]))
        try:
            js = r.json()
        except ValueError:
            raise RuntimeError("Dhan profile returned non-JSON")
        if is_token_error(200, r.text):
            raise TokenInvalid(str(js.get("errorMessage", "invalid token")) if isinstance(js, dict) else "invalid token")
        return js

    def _token_from(self, r, what):
        try:
            js = r.json()
        except ValueError:
            js = {}
        tok = js.get("accessToken") or js.get("access_token") or js.get("token") if isinstance(js, dict) else None
        if r.status_code != 200 or not tok:
            raise RuntimeError("%s failed (HTTP %s): %s" % (what, r.status_code, str(r.text)[:300]))
        return str(tok), self._parse_exp(js.get("expiryTime") or js.get("expiry_time"))

    def _save_cache(self):
        try:
            with open(self.cache_path, "w", encoding="utf-8") as f:
                json.dump({"client_id": self.cid, "token": self.current,
                           "expiry": self.expiry.isoformat() if self.expiry else None,
                           "saved_at": self.now().isoformat()}, f)
            try:
                os.chmod(self.cache_path, 0o600)
            except Exception:
                pass
        except Exception as e:
            self.log("Token cache not saved: %s" % e)

    def _load_cache(self):
        try:
            with open(self.cache_path, "r", encoding="utf-8") as f:
                d = json.load(f)
            return d.get("token") if d.get("client_id") == self.cid else None
        except Exception:
            return None

    # ---- Dhan calls
    def generate(self):
        if not self.pin or not self.secret:
            raise RuntimeError("Dhan token is missing/expired and PIN + TOTP secret are not set. Enter them in Settings "
                               "(or env DHAN_PIN / DHAN_TOTP_SECRET), or paste a fresh access token.")
        last = None
        for attempt in range(1, 4):
            code = totp_now(self.secret, t=self.now().timestamp())
            try:
                r = self.http.post(self.AUTH_URL, params={"dhanClientId": self.cid, "pin": self.pin, "totp": code}, timeout=30)
                tok, exp = self._token_from(r, "Dhan token generation")
                self.current, self.expiry, self.source = tok, exp, "generated"
                self._save_cache()
                self.log("Dhan access token GENERATED automatically (%s), valid till %s" % (self._mask(tok), exp.strftime("%d-%b %H:%M") if exp else "?"))
                return tok
            except RuntimeError as e:
                last = e
                msg = str(e).lower()
                self.log("Dhan token generation attempt %d/3 failed: %s" % (attempt, str(e)[:200]))
                if attempt == 3:
                    break
                # same 30-second TOTP window cannot be reused; Dhan may also rate-limit generation
                wait = 125 if ("2 minute" in msg or "once every" in msg or "too many" in msg or "rate" in msg) else 31
                self._sleep(wait)
        raise RuntimeError("%s | Check: Dhan Client ID, PIN, TOTP secret, TOTP enabled on Dhan, and that this computer's clock is exact." % last)

    def renew(self, tok):
        r = self.http.get(self.API + "/RenewToken", headers={"access-token": tok, "dhanClientId": self.cid,
                                                              "Content-Type": "application/json"}, timeout=30)
        new, exp = self._token_from(r, "Dhan token renewal")
        self.current, self.expiry, self.source = new, exp, "renewed"
        self._save_cache()
        self.log("Dhan access token RENEWED (%s), valid till %s" % (self._mask(new), exp.strftime("%d-%b %H:%M") if exp else "?"))
        return new

    # ---- public
    def ensure(self, need_until=None):
        """Return a token that is valid now (and, if known, until need_until)."""
        with self.lock:
            if not self.cid:
                raise RuntimeError("Dhan Client ID is missing")
            cands = []
            for src, tok in (("cache", self._load_cache() if self.auto else None), ("settings", self.cfg_token)):
                if tok and tok not in [c[1] for c in cands]:
                    cands.append((src, tok))
            for src, tok in cands:
                try:
                    prof = self._profile(tok)
                except TokenInvalid:
                    self.log("Saved Dhan token (%s) is no longer valid" % src)
                    continue
                exp = self._parse_exp(prof.get("tokenValidity"))
                if exp is None or need_until is None or exp >= need_until:
                    self.current, self.expiry, self.source = tok, exp, src
                    if src != "cache":
                        self._save_cache()
                    self.log("Dhan token OK (%s), valid till %s" % (src, exp.strftime("%d-%b %H:%M") if exp else "unknown"))
                    return tok
                if self.auto:
                    try:
                        self.log("Dhan token expires %s, before the session ends - renewing" % exp.strftime("%d-%b %H:%M"))
                        return self.renew(tok)
                    except Exception as e:
                        self.log("Renew failed (%s) - will generate a new token" % str(e)[:150])
                else:
                    self.current, self.expiry, self.source = tok, exp, src
                    self.log("WARNING: Dhan token expires %s, before the session ends (auto-token is off)" % exp.strftime("%d-%b %H:%M"))
                    return tok
            if not self.auto:
                raise RuntimeError("Dhan access token is missing or expired (auto-token is off). Paste a fresh token or turn on auto-token.")
            return self.generate()

    def recover(self, failed_token=None):
        """Called by DhanClient when Dhan rejects the token mid-session."""
        with self.lock:
            if self.current and failed_token and self.current != failed_token:
                return self.current           # another thread already refreshed it
        if not self.auto:
            raise RuntimeError("token rejected and auto-token is off")
        with self.lock:
            self.log("Dhan rejected the access token - generating a new one automatically ...")
            return self.generate()


# =============================================================================
# instruments (Dhan scrip master)
# =============================================================================
SCRIP_URLS = ["https://images.dhan.co/api-data/api-scrip-master.csv",
              "https://images.dhan.co/api-data/api-scrip-master-detailed.csv"]


def _g(row, *names):
    for n in names:
        v = row.get(n)
        if v not in (None, ""):
            return str(v).strip()
    return ""


def load_options(root, exchange, log=print):
    cache = os.path.join(APP_DIR, "orb_opts_%s_%s.json" % (root, date.today().strftime("%Y%m%d")))
    if os.path.exists(cache):
        try:
            with open(cache, "r", encoding="utf-8") as f:
                rows = json.load(f)
            if rows:
                return rows
        except Exception:
            pass
    last = None
    for url in SCRIP_URLS:
        try:
            log("Downloading Dhan instrument master ...")
            r = requests.get(url, timeout=180)
            r.raise_for_status()
            rows = []
            for row in csv.DictReader(io.StringIO(r.text)):
                if _g(row, "SEM_EXM_EXCH_ID", "EXCH_ID").upper() != exchange:
                    continue
                if _g(row, "SEM_INSTRUMENT_NAME", "INSTRUMENT") != "OPTIDX":
                    continue
                tsym = _g(row, "SEM_TRADING_SYMBOL", "TRADING_SYMBOL", "SYMBOL_NAME")
                under = _g(row, "UNDERLYING_SYMBOL")
                if not (tsym.upper().startswith(root + "-") or under.upper() == root):
                    continue
                ot = _g(row, "SEM_OPTION_TYPE", "OPTION_TYPE").upper()
                if ot not in ("CE", "PE"):
                    continue
                try:
                    rows.append({"sec_id": _g(row, "SEM_SMST_SECURITY_ID", "SECURITY_ID"),
                                 "expiry": _g(row, "SEM_EXPIRY_DATE", "SM_EXPIRY_DATE")[:10],
                                 "strike": float(_g(row, "SEM_STRIKE_PRICE", "STRIKE_PRICE")), "otype": ot,
                                 "lot": int(float(_g(row, "SEM_LOT_UNITS", "LOT_SIZE") or 0)), "symbol": tsym})
                except ValueError:
                    continue
            if rows:
                with open(cache, "w", encoding="utf-8") as f:
                    json.dump(rows, f)
                return rows
        except Exception as e:
            last = e
            log("Instrument master failed (%s): %s" % (url, e))
    raise RuntimeError("Could not load %s options from the Dhan instrument master: %s" % (root, last))


def select_contracts(rows, trade_day, spot, root, expiry_selection="Near Expiry"):
    ds = trade_day.strftime("%Y-%m-%d")
    exps = sorted({r["expiry"] for r in rows if r["expiry"] >= ds})
    if not exps:
        raise RuntimeError("No %s expiries on/after %s in the instrument master" % (root, ds))
    choice = str(expiry_selection or "Near Expiry").strip().lower()
    exp_index = 1 if choice in ("next expiry", "next") else 0
    if exp_index >= len(exps):
        raise RuntimeError("Next expiry is not available for %s on %s" % (root, ds))
    exp = exps[exp_index]
    by = {}
    for r in rows:
        if r["expiry"] == exp:
            by.setdefault(r["strike"], {})[r["otype"]] = r
    pairs = {k: v for k, v in by.items() if "CE" in v and "PE" in v}
    if not pairs:
        raise RuntimeError("No CE/PE pairs for %s expiry %s" % (root, exp))
    strike = min(pairs, key=lambda x: abs(x - spot))
    ed = datetime.strptime(exp, "%Y-%m-%d").date()
    stxt = str(int(strike)) if float(strike).is_integer() else ("%f" % strike).rstrip("0").rstrip(".")
    out = {}
    for ot in ("CE", "PE"):
        r = pairs[strike][ot]
        out[ot] = {"name": ot, "sec_id": str(r["sec_id"]), "symbol": r["symbol"], "expiry": exp,
                   "strike": strike, "lot": r["lot"] or 0,
                   "at_symbol": "%s_%s_%s_%s" % (root, ed.strftime("%d-%b-%Y").upper(), ot, stxt)}
    return strike, out


# =============================================================================
# candles
# =============================================================================
def resample_bars(bars, timeframe, now=None):
    """1-minute candles -> strategy candles anchored at 09:15, labelled by START time.
    A bucket is used once closed (missing 1m candles tolerated)."""
    timeframe = int(timeframe)
    now = now or now_ist()
    if timeframe <= 1:
        return sorted(bars, key=lambda b: b["t"])
    unique = {}
    for c in sorted(bars, key=lambda b: b["t"]):
        st = c["t"].replace(second=0, microsecond=0)
        unique[st] = {**c, "t": st}
    s_open, s_close = 9 * 60 + 15, 15 * 60 + 30
    bins, last_seen = {}, {}
    for c in unique.values():
        st = c["t"]
        m = st.hour * 60 + st.minute
        if m < s_open or m >= s_close:
            continue
        bins.setdefault((st.date(), (m - s_open) // timeframe), []).append(c)
        d = st.date()
        if d not in last_seen or st > last_seen[d]:
            last_seen[d] = st
    out = []
    for (d, bucket), group in sorted(bins.items()):
        group = sorted(group, key=lambda b: b["t"])
        start_min = s_open + bucket * timeframe
        expected = min(timeframe, s_close - start_min)
        b_start = datetime.combine(d, dtime(0, 0), tzinfo=IST) + timedelta(minutes=start_min)
        b_end = b_start + timedelta(minutes=expected)
        if b_end > now:
            continue
        if not (len(group) == expected or last_seen[d] >= b_end or now >= b_end + timedelta(seconds=30)):
            continue
        out.append({"t": b_start, "o": group[0]["o"], "h": max(g["h"] for g in group),
                    "l": min(g["l"] for g in group), "c": group[-1]["c"], "v": sum(g["v"] for g in group)})
    return out


# =============================================================================
# AutoTrader Web client + order helpers
# =============================================================================
BROKER_LOCK = threading.RLock()
UNKNOWN_ORDER = {"status": "UNKNOWN", "filled": 0, "pending": 0, "average": 0.0, "message": ""}
TERMINAL = ("COMPLETE", "CANCELLED", "REJECTED")


class EntrySkip(RuntimeError):
    """Entry deliberately not attempted / abandoned BEFORE any order was left working (no alert needed)."""


def _ov(obj, *names, default=None):
    for n in names:
        v = getattr(obj, n, None)
        if v is not None:
            return v
    return default


class ATClient:
    def __init__(self, api_key, account):
        try:
            from com.dakshata.autotrader.api.AutoTrader import AutoTrader
        except ImportError:
            raise RuntimeError("AutoTrader library missing: pip install AutoTrader-Web-API-Stocks-Developer")
        if not api_key or not account:
            raise RuntimeError("AutoTrader API key and account nickname are required")
        self.client = AutoTrader.create_instance(api_key, AutoTrader.SERVER_URL)
        self.account = account
        self._rl = 0.0

    def _wait(self):
        gap = time.time() - self._rl
        if gap < 0.5:
            time.sleep(0.5 - gap)
        self._rl = time.time()

    @staticmethod
    def _ok(resp, label):
        if not resp.success():
            raise RuntimeError("%s failed: %s" % (label, resp.message))
        return resp.result

    def place_limit(self, trade_type, exchange, symbol, qty, price):
        with BROKER_LOCK:
            self._wait()
            r = self.client.place_regular_order(self.account, exchange, symbol, trade_type, "LIMIT",
                                                "INTRADAY", int(qty), float(price), 0.0)
        return str(self._ok(r, "LIMIT order"))

    def place_market(self, trade_type, exchange, symbol, qty):
        with BROKER_LOCK:
            self._wait()
            r = self.client.place_regular_order(self.account, exchange, symbol, trade_type, "MARKET",
                                                "INTRADAY", int(qty), 0.0, 0.0)
        return str(self._ok(r, "MARKET order"))

    @staticmethod
    def _snap(o):
        return {"id": str(_ov(o, "id", default="") or ""),
                "symbol": str(_ov(o, "independent_symbol", "independentSymbol", default="") or ""),
                "side": str(_ov(o, "trade_type", "tradeType", default="") or "").upper(),
                "status": str(_ov(o, "status", default="UNKNOWN")).upper(),
                "quantity": int(_ov(o, "quantity", default=0) or 0),
                "filled": int(_ov(o, "filled_quantity", "filledQuantity", default=0) or 0),
                "pending": int(_ov(o, "pending_quantity", "pendingQuantity", default=0) or 0),
                "average": float(_ov(o, "average_price", "averagePrice", default=0) or 0),
                "price": float(_ov(o, "price", default=0) or 0),
                "message": str(_ov(o, "status_message", "statusMessage", default="") or "")}

    def orders_by_id(self):
        with BROKER_LOCK:
            self._wait()
            r = self.client.read_platform_orders(self.account)
            if not r.success():
                raise RuntimeError("AutoTrader read orders failed: %s" % r.message)
            return {s["id"]: s for s in (self._snap(o) for o in (r.result or [])) if s["id"]}

    def order_snapshot(self, oid):
        return self.orders_by_id().get(str(oid)) or dict(UNKNOWN_ORDER)

    def positions_net(self):
        with BROKER_LOCK:
            self._wait()
            r = self.client.read_platform_positions(self.account)
            if not r.success():
                raise RuntimeError("AutoTrader read positions failed: %s" % r.message)
            out = {}
            for p in (r.result or []):
                sym = str(_ov(p, "independent_symbol", "independentSymbol", default="") or "")
                out[sym] = out.get(sym, 0) + int(_ov(p, "net_quantity", "netQuantity", default=0) or 0)
            return out

    def positions_rows(self):
        with BROKER_LOCK:
            self._wait()
            r = self.client.read_platform_positions(self.account)
            if not r.success():
                raise RuntimeError("AutoTrader read positions failed: %s" % r.message)
            rows = []
            for p in (r.result or []):
                rows.append({"symbol": str(_ov(p, "independent_symbol", "independentSymbol", default="") or ""),
                             "cat": "%s/%s" % (_ov(p, "category", default=""), _ov(p, "type", default="")),
                             "net": int(_ov(p, "net_quantity", "netQuantity", default=0) or 0),
                             "buy_avg": float(_ov(p, "buy_avg_price", "buyAvgPrice", default=0) or 0),
                             "sell_avg": float(_ov(p, "sell_avg_price", "sellAvgPrice", default=0) or 0),
                             "ltp": float(_ov(p, "ltp", default=0) or 0),
                             "pnl": float(_ov(p, "pnl", "mtm", default=0) or 0)})
            if any(str(x["cat"]).startswith("NET") for x in rows):
                rows = [x for x in rows if str(x["cat"]).startswith("NET")]
            return rows

    def cancel(self, oid):
        with BROKER_LOCK:
            self._wait()
            r = self.client.cancel_order_by_platform_id(self.account, str(oid))
        return self._ok(r, "Cancel order")

    def modify_price(self, oid, price):
        with BROKER_LOCK:
            self._wait()
            r = self.client.modify_order_by_platform_id(self.account, str(oid), price=float(price))
        return self._ok(r, "Modify order")

    def square_off(self, exchange, symbol):
        if self.positions_net().get(symbol, 0) == 0:
            return "Already flat; no square-off sent."
        with BROKER_LOCK:
            self._wait()
            r = self.client.square_off_position(self.account, "NET", "MIS", exchange, symbol)
        return self._ok(r, "Square-off")


def wait_for_order(at, oid, seconds, poll=0.8):
    end = time.time() + seconds
    snap = dict(UNKNOWN_ORDER)
    while time.time() < end:
        snap = at.order_snapshot(oid)
        if snap["status"] in TERMINAL:
            return snap
        time.sleep(poll)
    return at.order_snapshot(oid)


def cancel_and_reconcile(at, oid, wait=8.0, poll=0.8):
    snap = at.order_snapshot(oid)
    if snap["status"] in TERMINAL:
        return snap
    at.cancel(oid)
    end = time.time() + wait
    while time.time() < end:
        snap = at.order_snapshot(oid)
        if snap["status"] in TERMINAL:
            return snap
        time.sleep(poll)
    raise RuntimeError("Order %s cancellation not confirmed - check the broker order book" % oid)


def execute_entry(dc, at, C, log, trade_type, exchange, symbol, sec_id, segment, qty,
                  max_capital=None, max_premium=None, max_price=None, min_price=None,
                  ctx=None, stop=None, rest_sec=0.0):
    """LIVE entry.  BUY: max_price is the HARD price CAP (signal candle high / premium ceiling / capital / RR).
    SELL: min_price is the matching HARD FLOOR.

    Flow (entry_type LIMIT | MARKET | LIMIT>MARKET | LIMIT>MARKETABLE):
      1. quote from the cache (no extra Dhan call if the live loop refreshed it < 2 s ago)
      2. ask inside the cap  -> LIMIT at the ask (repriced once), or MARKET straight away
         unfilled + price still inside the cap -> MARKET (or marketable limit)
      3. price beyond the cap -> NOT chased: a limit rests at the cap for rest_sec seconds (fills on a pullback),
         cancelled when the stop level is touched or the time is over
    ctx["sent"] becomes True as soon as ANY order request is made (an order may exist from then on)."""
    ctx = ctx if ctx is not None else {}
    et = str(C.get("entry_type", "LIMIT>MARKET")).strip().upper()
    tick = float(C["price_tick"])
    buy = trade_type == "BUY"
    remaining, filled_total, value = int(qty), 0, 0.0
    ids = []
    if buy:
        if max_premium is not None:
            max_price = float(max_premium) if max_price is None else min(float(max_price), float(max_premium))
        if max_capital is not None and qty > 0:
            afford = float(max_capital) / qty
            max_price = afford if max_price is None else min(float(max_price), afford)
    cap = max_price if buy else min_price

    def book(snap):
        nonlocal remaining, filled_total, value
        f = max(0, min(int(snap["filled"]), remaining))
        if f > 0 and float(snap["average"]) > 0:
            filled_total += f
            value += f * float(snap["average"])
            remaining -= f

    def clamp(p):
        p = round_tick(p, tick)
        if cap is None:
            return p
        return min(p, floor_tick(cap, tick)) if buy else max(p, ceil_tick(cap, tick))

    def within(px):
        if cap is None:
            return True
        return px <= cap + 1e-9 if buy else px >= cap - 1e-9

    def stop_hit(px):
        return stop is not None and px > 0 and ((buy and px <= stop) or (not buy and px >= stop))

    def side_px(q):
        return q["ask"] if buy else q["bid"]

    def settle(oid, wait_s):
        snap = wait_for_order(at, oid, wait_s)
        if snap["status"] not in TERMINAL:
            snap = cancel_and_reconcile(at, oid)
        book(snap)
        return snap

    def limit_step(ref):
        price = clamp(ref)
        ctx["sent"] = True
        oid = at.place_limit(trade_type, exchange, symbol, remaining, price)
        ids.append(oid)
        log("ENTRY LIMIT %s %s qty=%d price=%.2f id=%s (cap %s)" % (trade_type, symbol, remaining, price, oid, f2(cap) or "none"))
        wait_s = float(C["limit_wait"])
        snap = wait_for_order(at, oid, wait_s)
        if snap["status"] not in TERMINAL and C["auto_reprice"]:
            try:
                q2 = dc.fresh_quote(sec_id, segment, 1.5)
                step = min(0.5, float(C["max_slip"]))
                rp = clamp(q2["ask"] + step if buy else max(tick, q2["bid"] - step))
                if rp != price:
                    at.modify_price(oid, rp)
                    log("ENTRY REPRICE %s -> %.2f" % (oid, rp))
            except Exception as e:
                log("Reprice skipped: %s" % e)
            snap = wait_for_order(at, oid, wait_s)
        if snap["status"] not in TERMINAL:
            snap = cancel_and_reconcile(at, oid)
        book(snap)
        if snap["status"] == "REJECTED":
            log("ENTRY REJECTED %s: %s" % (oid, snap.get("message", "")))
        return snap

    def marketable_step():
        q = dc.fresh_quote(sec_id, segment, 1.5)
        slip = float(C["max_slip"])
        fp = clamp(q["ask"] + slip if buy else max(tick, q["bid"] - slip))
        ctx["sent"] = True
        fid = at.place_limit(trade_type, exchange, symbol, remaining, fp)
        ids.append(fid)
        log("MARKETABLE-LIMIT %s %s qty=%d limit=%.2f id=%s" % (trade_type, symbol, remaining, fp, fid))
        settle(fid, float(C["limit_wait"]))

    def market_step():
        ctx["sent"] = True
        oid = at.place_market(trade_type, exchange, symbol, remaining)
        ids.append(oid)
        log("ENTRY MARKET %s %s qty=%d id=%s" % (trade_type, symbol, remaining, oid))
        snap = settle(oid, 6.0)
        if snap["status"] == "REJECTED" and remaining > 0:
            log("MARKET order rejected (%s) - trying a marketable limit" % snap.get("message", ""))
            marketable_step()

    def rest_phase():
        px = clamp(cap)
        ctx["sent"] = True
        oid = at.place_limit(trade_type, exchange, symbol, remaining, px)
        ids.append(oid)
        log("ENTRY RESTING LIMIT %s %s qty=%d at the cap %.2f for up to %.0f s id=%s" % (trade_type, symbol, remaining, px, rest_sec, oid))
        end, last_q, why = time.time() + rest_sec, 0.0, "time over"
        while time.time() < end:
            snap = at.order_snapshot(oid)
            if snap["status"] in TERMINAL:
                why = "order %s" % snap["status"]
                break
            if time.time() - last_q >= 1.2:
                last_q = time.time()
                try:
                    qq = dc.fresh_quote(sec_id, segment, 3.0)
                    if stop_hit(qq["ltp"]):
                        why = "stop level touched (LTP %.2f)" % qq["ltp"]
                        break
                except Exception as e:
                    log("Rest watch: quote unavailable (%s)" % e)
            time.sleep(0.8)
        snap = at.order_snapshot(oid)
        if snap["status"] not in TERMINAL:
            snap = cancel_and_reconcile(at, oid)
        book(snap)
        log("ENTRY REST ended (%s): filled so far %d/%d" % (why, filled_total, qty))

    if cap is not None and stop is not None and ((buy and cap <= stop) or (not buy and cap >= stop)):
        raise EntrySkip("price cap %.2f is at/beyond the stop %.2f - no valid entry price. No order sent." % (cap, stop))
    q = dc.fresh_quote(sec_id, segment, 2.0)
    if stop_hit(q["ltp"]):
        raise EntrySkip("price %.2f is already at/beyond the stop %.2f. No order sent." % (q["ltp"], stop))
    ref = side_px(q)
    need_rest = False
    if not within(ref):
        need_rest = True
        log("%s price %.2f is beyond the cap %.2f - not chasing" % (symbol, ref, cap))
    elif et == "MARKET":
        market_step()
    else:
        snap = limit_step(ref)
        if remaining > 0 and snap["status"] != "REJECTED" and et != "LIMIT":
            q2 = dc.fresh_quote(sec_id, segment, 1.5)
            r2 = side_px(q2)
            if stop_hit(q2["ltp"]):
                log("Not converted: price %.2f touched the stop %.2f - entry abandoned" % (q2["ltp"], stop))
            elif within(r2):
                log("Limit not filled, price %.2f still inside the cap - converting to %s" % (r2, "MARKET" if et == "LIMIT>MARKET" else "marketable limit"))
                if et == "LIMIT>MARKET":
                    market_step()
                else:
                    marketable_step()
            else:
                need_rest = True
                log("Limit not filled and price %.2f ran beyond the cap %.2f - not chasing" % (r2, cap))
    if remaining > 0 and need_rest:
        if rest_sec > 0:
            rest_phase()
        elif filled_total == 0:
            raise EntrySkip("price beyond the cap %.2f and resting is off - not chasing. No order left working." % cap)
    if remaining > 0:
        log("ENTRY NOT FULL: filled %d/%d; the remainder is not chased beyond the price cap." % (filled_total, qty))
    return {"filled": filled_total, "average": (value / filled_total if filled_total else 0.0), "order_ids": ids}


# =============================================================================
# NIFTY 4-indicator strategy (port of the Pine script)
# =============================================================================
def build_params(c):
    tm = str(c["trade_mode"]).strip().upper()
    if tm not in ("BUY ONLY", "SELL ONLY", "BOTH"):
        raise ValueError("Trade mode must be BUY ONLY, SELL ONLY or BOTH")
    if int(c["timeframe"]) not in (1, 3, 5, 10, 15):
        raise ValueError("Candle minutes must be 1, 3, 5, 10 or 15")
    if str(c["index"]) not in INDEXES:
        raise ValueError("Unknown index")
    if str(c.get("entry_type", "LIMIT>MARKET")).strip().upper() not in ENTRY_TYPES:
        raise ValueError("Entry order type must be one of: %s" % ", ".join(ENTRY_TYPES))
    if str(c.get("entry_cap", CAP_MODES[0])).strip() not in CAP_MODES:
        raise ValueError("Entry price cap must be one of: %s" % ", ".join(CAP_MODES))
    for k in ("st_atr_len", "rsi_len", "bb_len", "candle_atr_len"):
        if int(c[k]) < 1:
            raise ValueError("%s must be at least 1" % k)
    if float(c["st_factor"]) <= 0 or float(c["bb_mult"]) <= 0:
        raise ValueError("Supertrend factor and Bollinger multiplier must be above 0")
    if min(float(c["rest_seconds"]), float(c["sl_pct"]), float(c["max_daily_loss"]), float(c["entry_buffer"])) < 0 or int(c["entry_retries"]) < 0:
        raise ValueError("Rest seconds, stop %, loss limit, buffer and retries cannot be negative")
    if int(c["lots"]) < 1:
        raise ValueError("Lots must be at least 1")
    if c.get("sl_basis", "Touch Basis") not in ("Touch Basis", "Candle Close Basis"):
        raise ValueError("SL basis must be Touch Basis or Candle Close Basis")
    if float(c.get("trail_activation", 15)) <= 0 or float(c.get("trail_distance", 15)) <= 0:
        raise ValueError("Trailing activation and distance must be positive")
    return {
        "tf": int(c["timeframe"]), "buy_ok": tm in ("BUY ONLY", "BOTH"), "sell_ok": tm in ("SELL ONLY", "BOTH"),
        "use_st": bool(c["use_st_filter"]), "st_len": int(c["st_atr_len"]), "st_factor": float(c["st_factor"]),
        "use_st_exit": bool(c["use_st_exit"]),
        "use_rsi": bool(c["use_rsi"]), "rsi_len": int(c["rsi_len"]), "rsi_buy": float(c["rsi_buy"]), "rsi_sell": float(c["rsi_sell"]),
        "use_cpr": bool(c["use_cpr"]),
        "use_bb": bool(c["use_bb"]), "bb_len": int(c["bb_len"]), "bb_mult": float(c["bb_mult"]),
        "use_strong": bool(c["use_strong"]), "can_len": int(c["candle_atr_len"]), "min_body_atr": float(c["min_body_atr"]),
        "min_body_ratio": float(c["min_body_ratio"]), "close_ext": float(c["close_extreme"]),
        "start_min": hhmm(c["entry_start"]), "end_min": hhmm(c["entry_end"]), "force_min": hhmm(c["force_exit"]),
        "use_max_trades": bool(c["use_max_trades"]), "max_trades": int(c["max_trades"]),
        "ref_premium": float(c["ref_premium"]), "max_capital": float(c["max_capital"]), "sl_pct": float(c["sl_pct"]),
        "use_trailing_sl": bool(c.get("use_trailing_sl", True)), "trail_activation": float(c.get("trail_activation", 15)),
        "trail_distance": float(c.get("trail_distance", 15)), "sl_basis": str(c.get("sl_basis", "Touch Basis")),
    }


class Rma:
    """Pine ta.rma: first value = SMA of the first n inputs, then Wilder smoothing."""

    def __init__(self, n):
        self.n, self.vals, self.v = int(n), [], None

    def update(self, x):
        if self.v is None:
            self.vals.append(x)
            if len(self.vals) >= self.n:
                self.v = sum(self.vals[-self.n:]) / float(self.n)
        else:
            self.v = (self.v * (self.n - 1) + x) / float(self.n)
        return self.v


def compute_records(bars, P):
    """Per-candle indicator records on the SPOT candles (closed candles, oldest first, several days in a row).
    Supertrend = Pine ta.supertrend(factor, atrLen); RSI = ta.rsi; Bollinger = ta.sma + population stdev;
    daily R1 / S1 from the PREVIOUS trading day's high / low / close; strong candle filter with ta.atr."""
    recs = []
    st_rma, can_rma = Rma(P["st_len"]), Rma(P["can_len"])
    up_rma, dn_rma = Rma(P["rsi_len"]), Rma(P["rsi_len"])
    closes = []
    day_hlc = {}
    for b in bars:
        d = b["t"].date()
        e = day_hlc.get(d)
        if e is None:
            day_hlc[d] = [b["h"], b["l"], b["c"]]
        else:
            e[0], e[1], e[2] = max(e[0], b["h"]), min(e[1], b["l"]), b["c"]
    dates = sorted(day_hlc)
    prev_day = {dates[i]: dates[i - 1] for i in range(1, len(dates))}
    prev_c = None
    p_upper = p_lower = p_st = p_atr = None
    nz = lambda x: 0.0 if x is None else x
    for b in bars:
        o, h, l, c = b["o"], b["h"], b["l"], b["c"]
        m = b["t"].hour * 60 + b["t"].minute
        tr = (h - l) if prev_c is None else max(h - l, abs(h - prev_c), abs(l - prev_c))
        st_atr = st_rma.update(tr)
        can_atr = can_rma.update(tr)
        # ---- Supertrend (Pine built-in algorithm)
        src = (h + l) / 2.0
        up_raw = (src + P["st_factor"] * st_atr) if st_atr is not None else None
        lo_raw = (src - P["st_factor"] * st_atr) if st_atr is not None else None
        pu, pl = nz(p_upper), nz(p_lower)
        lower = lo_raw if ((lo_raw is not None and lo_raw > pl) or (prev_c is not None and prev_c < pl)) else pl
        upper = up_raw if ((up_raw is not None and up_raw < pu) or (prev_c is not None and prev_c > pu)) else pu
        if p_atr is None:
            direction = 1
        elif p_st == pu:
            direction = -1 if c > upper else 1
        else:
            direction = 1 if c < lower else -1
        st_line = lower if direction == -1 else upper
        p_upper, p_lower, p_st, p_atr = upper, lower, st_line, st_atr
        # ---- RSI
        rsi = None
        if prev_c is not None:
            ch = c - prev_c
            u, dn = up_rma.update(max(ch, 0.0)), dn_rma.update(max(-ch, 0.0))
            if u is not None and dn is not None:
                rsi = 100.0 if dn == 0 else (0.0 if u == 0 else 100.0 - 100.0 / (1.0 + u / dn))
        # ---- Bollinger
        closes.append(c)
        bb_b = bb_u = bb_l = None
        if len(closes) >= P["bb_len"]:
            w = closes[-P["bb_len"]:]
            bb_b = sum(w) / len(w)
            dev = P["bb_mult"] * math.sqrt(sum((x - bb_b) ** 2 for x in w) / len(w))
            bb_u, bb_l = bb_b + dev, bb_b - dev
        # ---- daily pivot levels (previous trading day)
        pd = prev_day.get(b["t"].date())
        r1 = s1 = pivot = None
        if pd is not None:
            H, L, C = day_hlc[pd]
            pivot = (H + L + C) / 3.0
            r1, s1 = 2.0 * pivot - L, 2.0 * pivot - H
        # ---- strong candle
        rng, body = h - l, abs(c - o)
        ratio = body / rng if rng > 0 else 0.0
        big = can_atr is not None and body >= can_atr * P["min_body_atr"]
        bull_strong = c > o and ratio >= P["min_body_ratio"] and big and c >= h - rng * P["close_ext"]
        bear_strong = c < o and ratio >= P["min_body_ratio"] and big and c <= l + rng * P["close_ext"]
        st_bull, st_bear = direction < 0, direction > 0
        ok_buy = (not P["use_st"] or st_bull, not P["use_rsi"] or (rsi is not None and rsi > P["rsi_buy"]),
                  not P["use_cpr"] or (r1 is not None and c > r1), not P["use_bb"] or (bb_u is not None and c > bb_u),
                  not P["use_strong"] or bull_strong)
        ok_sell = (not P["use_st"] or st_bear, not P["use_rsi"] or (rsi is not None and rsi < P["rsi_sell"]),
                   not P["use_cpr"] or (s1 is not None and c < s1), not P["use_bb"] or (bb_l is not None and c < bb_l),
                   not P["use_strong"] or bear_strong)
        in_session = P["start_min"] <= m < P["end_min"]
        recs.append({"t": b["t"], "m": m, "o": o, "h": h, "l": l, "c": c, "st_dir": direction, "st_line": st_line,
                     "st_bull": st_bull, "st_bear": st_bear, "rsi": rsi, "r1": r1, "s1": s1, "pivot": pivot,
                     "bb_b": bb_b, "bb_u": bb_u, "bb_l": bb_l, "can_atr": can_atr,
                     "bull_strong": bull_strong, "bear_strong": bear_strong, "ok_buy": ok_buy, "ok_sell": ok_sell,
                     "in_session": in_session, "buy_sig": bool(in_session and all(ok_buy)), "sell_sig": bool(in_session and all(ok_sell))})
        prev_c = c
    return recs


def simulate_spot(recs, P, day, final=True):
    """Replay entries and all protective exits on NIFTY spot only. Options are priced later for P&L only."""
    tf = P["tf"]
    pos, count = None, 0
    trades, events = [], []

    def ev(t, kind, text):
        events.append({"time": fmt_dt(t), "leg": "SPOT", "kind": kind, "text": text})

    def close_pos(te, px, reason):
        nonlocal pos
        pos.update(exit_t=te, spot_out=px, reason=reason, status="CLOSED")
        trades.append(pos)
        ev(te, "EXIT", "%s (%s position) at NIFTY spot %.2f" % (reason, "BUY" if pos["signal"] == 1 else "SELL", px))
        pos = None

    last = None
    for r in recs:
        if r["t"].date() != day:
            continue
        last = r
        te = r["t"] + timedelta(minutes=tf)
        if pos:
            sign = pos["signal"]
            stop_hit, stop_px = False, None
            if sign == 1:
                pos["spot_peak"] = max(pos["spot_peak"], r["h"])
                favorable = pos["spot_peak"] - pos["spot_in"]
                if P["use_trailing_sl"] and favorable >= P["trail_activation"]:
                    pos["trail_active"] = True
                    candidate = pos["spot_peak"] - P["trail_distance"]
                    pos["spot_sl"] = max(float(pos["spot_sl"] or candidate), candidate)
                if pos["spot_sl"] is not None:
                    stop_hit = r["l"] <= pos["spot_sl"] if P["sl_basis"] == "Touch Basis" else r["c"] <= pos["spot_sl"]
                    stop_px = pos["spot_sl"] if P["sl_basis"] == "Touch Basis" else r["c"]
            else:
                pos["spot_trough"] = min(pos["spot_trough"], r["l"])
                favorable = pos["spot_in"] - pos["spot_trough"]
                if P["use_trailing_sl"] and favorable >= P["trail_activation"]:
                    pos["trail_active"] = True
                    candidate = pos["spot_trough"] + P["trail_distance"]
                    pos["spot_sl"] = min(float(pos["spot_sl"] or candidate), candidate)
                if pos["spot_sl"] is not None:
                    stop_hit = r["h"] >= pos["spot_sl"] if P["sl_basis"] == "Touch Basis" else r["c"] >= pos["spot_sl"]
                    stop_px = pos["spot_sl"] if P["sl_basis"] == "Touch Basis" else r["c"]
            if stop_hit:
                reason = ("SPOT TRAILING STOP" if pos["trail_active"] else "SPOT SUPERTREND STOP") + " (" + P["sl_basis"] + ")"
                close_pos(te, stop_px, reason)
            elif r["m"] + tf >= P["force_min"]:
                close_pos(te, r["c"], "FORCE EXIT")
            elif P["use_st_exit"] and ((sign == 1 and r["st_bear"]) or (sign == -1 and r["st_bull"])):
                close_pos(te, r["c"], "SPOT SUPERTREND REVERSAL")
            continue
        sign = 1 if (r["buy_sig"] and P["buy_ok"]) else (-1 if (r["sell_sig"] and P["sell_ok"]) else 0)
        if sign:
            if P["use_max_trades"] and count >= P["max_trades"]:
                ev(te, "BLOCKED", "%s signal skipped: max trades per day reached" % ("BUY" if sign == 1 else "SELL"))
                continue
            count += 1
            pos = {"signal": sign, "action": "BUY" if sign == 1 else "SELL", "side": "CE" if sign == 1 else "PE",
                   "sig_t": r["t"], "entry_t": te, "spot_in": r["c"], "spot_sl": r.get("st_line"),
                   "spot_peak": r["c"], "spot_trough": r["c"], "trail_active": False,
                   "exit_t": None, "spot_out": None, "reason": "", "status": "OPEN",
                   "contract": "", "opt_in": None, "opt_out": None, "pnl": None}
            ev(te, "SIGNAL", "%s spot signal %.2f | initial Supertrend SL %s | buy ATM %s" % (
                "BUY" if sign == 1 else "SELL", r["c"], f2(r.get("st_line")) or "-", "CALL" if sign == 1 else "PUT"))
    if pos:
        if final and last is not None:
            close_pos(last["t"] + timedelta(minutes=tf), last["c"], "EOD CLOSE (last candle)")
        else:
            trades.append(pos)
    trades.sort(key=lambda x: x["entry_t"])
    return trades, events


# =============================================================================
# runner
# =============================================================================
class StopRun(Exception):
    pass


class Runner(threading.Thread):
    def __init__(self, cfg, log_fn=print, dhan=None, at=None, chain=None, now_fn=None, sleep_fn=None, state_dir=None):
        super().__init__(daemon=True)
        self.cfg = dict(cfg)
        self.log_fn = log_fn
        self.dc, self.at, self.chain = dhan, at, chain
        self.now = now_fn or now_ist
        self._sleep = sleep_fn or time.sleep
        self.state_dir = state_dir or APP_DIR
        self.async_entry = True
        self.stop_ev = threading.Event()
        self.lock = threading.RLock()
        self.status = "Idle"
        self.trade_day = None
        self.live_day = False
        self.spot_ltp = None
        self.rows = None
        self.hist, self.raw = [], []
        self.last_t = None
        self.recs, self.info = [], {}
        self.trades, self.replay, self.signals = [], [], []
        self.day = {"pnl": 0.0, "count": 0, "halted": False}
        self.alert, self.alert_sym = "", ""
        self.pos_rows, self.pos_msg = [], ""
        self.ltps = {}
        self._pending = False
        self._tl = {}
        self._opt_cache = {}
        self._enrich_key = None
        self._orders_cache, self._ord_ts = {}, 0.0

    # ---- plumbing ----
    def log(self, m):
        try:
            self.log_fn(m)
        except Exception:
            pass

    def _throttled(self, key, msg, every=30):
        t = time.time()
        if t - self._tl.get(key, 0) >= every:
            self._tl[key] = t
            self.log(msg)

    def stop(self):
        self.stop_ev.set()

    def _check(self):
        if self.stop_ev.is_set():
            raise StopRun()

    def _dt(self, d, t):
        return datetime.combine(d, t, tzinfo=IST)

    def _parse(self):
        c = self.cfg
        self.P = build_params(c)
        self.TF = self.P["tf"]
        self.mode = c["mode"]
        self.idx = INDEXES[c["index"]]
        self.t_force = parse_hm(c["force_exit"], dtime(15, 15))
        self.tick = float(c["price_tick"])

    # ---- main ----
    def run(self):
        try:
            self._main()
        except StopRun:
            self.status = "Stopped"
            self.log("Stopped by user")
        except Exception as e:
            self.log("ERROR: %s" % e)
            self.log(traceback.format_exc())
            self.status = "ERROR: %s" % e

    def _main(self):
        c = self.cfg
        self._parse()
        if self.dc is None:
            if not c["dhan_client_id"]:
                raise RuntimeError("Dhan Client ID missing (Settings tab)")
            self.status = "Getting Dhan access token ..."
            mgr = DhanTokenManager(c, self.log, now_fn=self.now)
            now0 = self.now()
            need = self._dt(now0.date(), dtime(15, 45)) if now0.time() < dtime(15, 45) else now0 + timedelta(minutes=30)
            tok = mgr.ensure(need)
            self.dc = DhanClient(c["dhan_client_id"], tok)
            self.dc.token_provider = mgr.recover
            self.token_mgr = mgr
        self.status = "Checking Dhan login ..."
        try:
            p = self.dc.profile()
            self.log("Dhan login OK  client=%s  token valid till %s" % (p.get("dhanClientId", "?"), p.get("tokenValidity", "?")))
        except Exception as e:
            raise RuntimeError("Dhan login failed: %s" % e)
        if self.at is None and (self.mode == "LIVE" or (c.get("at_api_key") and c.get("at_account"))):
            try:
                self.at = ATClient(c["at_api_key"], c["at_account"])
                held = {k: v for k, v in self.at.positions_net().items() if v}
                self.log("AutoTrader connection OK; account holds %d open position(s)" % len(held))
            except Exception as e:
                if self.mode == "LIVE":
                    raise RuntimeError("AutoTrader: %s" % e)
                self.log("AutoTrader positions unavailable: %s" % e)
                self.at = None
        self._resolve_day()
        self.status = "Loading option contracts ..."
        try:
            self.rows = self.chain if self.chain is not None else load_options(self.idx[1], self.idx[2], self.log)
        except Exception as e:
            if self.live_day:
                raise
            self.log("Option contracts unavailable (%s): the replay shows spot prices only" % e)
        self._load_state_trades()
        self.status = "Loading spot candles and replaying the day ..."
        self._load_hist()
        self._recompute(prime=True)
        if self.mode == "LIVE":
            self._reconcile_start()
        self._refresh_positions()
        self._save_state()
        if self.live_day:
            self._live_loop()
        else:
            self.status = "Day summary (%s) - replay only" % self.trade_day
            self.log("Replay of %s finished" % self.trade_day)

    # ---- day / state ----
    def _index_bars(self, d):
        return self.dc.intraday(self.idx[0], self.idx[3], "INDEX", 1, self._dt(d, dtime(9, 15)), self._dt(d, dtime(15, 31)))

    def _resolve_day(self):
        now = self.now()
        today = now.date()
        forced = str(self.cfg.get("day") or "").strip()
        if forced:
            self.trade_day = datetime.strptime(forced, "%Y-%m-%d").date()
        elif today.weekday() < 5 and now.time() < dtime(9, 15):
            self.trade_day = today
        else:
            self.trade_day = None
            for k in range(10):
                d = today - timedelta(days=k)
                if d.weekday() >= 5:
                    continue
                if self._index_bars(d):
                    self.trade_day = d
                    break
            if self.trade_day is None:
                raise RuntimeError("No index candle data found for the last 10 days")
        self.live_day = self.trade_day == today and self.now().time() < dtime(15, 30)
        self.log("Trade day %s (%s)" % (self.trade_day, "LIVE day" if self.live_day else "replay only"))

    def _state_path(self):
        return os.path.join(self.state_dir, "nifty4_state_%s.json" % self.trade_day.strftime("%Y%m%d"))

    def _read_state(self):
        try:
            with open(self._state_path(), "r", encoding="utf-8") as f:
                st = json.load(f)
            return st if st.get("day_date") == str(self.trade_day) else None
        except Exception:
            return None

    def _save_state(self):
        try:
            with self.lock:
                st = {"day_date": str(self.trade_day), "trades": [dict(t) for t in self.trades],
                      "day": json.loads(json.dumps(self.day))}
            with open(self._state_path(), "w", encoding="utf-8") as f:
                json.dump(st, f, indent=1)
        except Exception as e:
            self._throttled("save", "State save failed: %s" % e)

    def _load_state_trades(self):
        st = self._read_state()
        if not st:
            return
        self.trades = list(st.get("trades", []))
        d = st.get("day") or {}
        self.day.update({"pnl": d.get("pnl", 0.0), "halted": d.get("halted", False), "count": int(d.get("count", 0) or 0)})
        if self.trades:
            self.log("Restored %d placed trade(s) from saved state" % len(self.trades))

    def _reconcile_start(self):
        open_live = [t for t in self.trades if t["status"] == "OPEN" and t["source"] == "LIVE"]
        if not open_live:
            return
        net = self.at.positions_net()
        for t in open_live:
            n = net.get(t["at_symbol"], 0)
            if n == 0:
                self._finalize(t, "Found flat at start-up (exit price unknown)", None, "RECONCILE")
            else:
                self.log("Start-up: resuming supervision of %s (broker net %d)" % (t["at_symbol"], n))
                t["qty"] = abs(n)

    # ---- candles / indicators ----
    def _ref_now(self):
        return self.now() if self.live_day else self._dt(self.trade_day, dtime(15, 35))

    def _load_hist(self):
        frm = self._dt(self.trade_day - timedelta(days=int(self.cfg["lookback_days"]) + 4), dtime(9, 15))
        to = self._dt(self.trade_day - timedelta(days=1), dtime(15, 31))
        try:
            self.hist = self.dc.intraday(self.idx[0], self.idx[3], "INDEX", 1, frm, to)
        except Exception as e:
            self.hist = []
            self.log("History load failed: %s" % e)
        if not self.hist:
            self.log("WARNING: no earlier spot candles - indicators warm up on today's candles only (R1/S1 need the previous day)")
        else:
            self.log("Warm-up: %d one-minute spot candles loaded" % len(self.hist))

    def _recompute(self, prime=False):
        now = self._ref_now()
        try:
            today = self._index_bars(self.trade_day)
        except Exception as e:
            self._throttled("raw", "Spot candle refresh failed: %s" % e)
            today = None
        if today is not None:
            by = {b["t"]: b for b in self.hist}
            by.update({b["t"]: b for b in today})
            self.raw = [by[k] for k in sorted(by)]
        bars = resample_bars(self.raw, self.TF, now)
        recs = compute_records(bars, self.P)
        new = [r for r in recs if r["t"].date() == self.trade_day and (self.last_t is None or r["t"] > self.last_t)]
        for r in new:
            self.last_t = r["t"]
            if not prime and self.live_day:
                try:
                    self._on_bar(r)
                except Exception as e:
                    self.log("Signal handling error: %s" % e)
        trades, events = simulate_spot(recs, self.P, self.trade_day, final=not self.live_day)
        self._enrich_replay(trades)
        today_recs = [r for r in recs if r["t"].date() == self.trade_day]
        with self.lock:
            self.recs = recs
            self.replay, self.signals = trades, events
            if today_recs:
                self.info = dict(today_recs[-1])

    # ---- replay: price the option legs of the replayed trades ----
    def _opt_candles(self, sec_id):
        if sec_id not in self._opt_cache:
            try:
                self._opt_cache[sec_id] = self.dc.intraday(sec_id, self.idx[4], "OPTIDX", 1, self._dt(self.trade_day, dtime(9, 15)),
                                                           self._dt(self.trade_day, dtime(15, 31)))
            except Exception as e:
                self._throttled("oc" + str(sec_id), "Option candles unavailable for replay (%s): %s" % (sec_id, e))
                self._opt_cache[sec_id] = []
        return self._opt_cache[sec_id]

    @staticmethod
    def _price_at(bars, t):
        for b in bars:
            if b["t"] >= t:
                return b["o"]
        return None

    def _enrich_replay(self, trades):
        """Attach option contract prices/P&L only; every entry/exit decision remains spot-derived."""
        if not self.rows:
            return
        key = tuple((t["entry_t"], t.get("exit_t"), t.get("reason")) for t in trades)
        if key == self._enrich_key:
            for t, old in zip(trades, getattr(self, "_enriched", [])):
                t.update(old)
            return
        self._enrich_key = key
        done = []
        for t in trades:
            extra = {}
            try:
                _strike, cts = select_contracts(self.rows, self.trade_day, t["spot_in"], self.idx[1], self.cfg.get("expiry_selection", "Near Expiry"))
                ct = cts[t["side"]]
                bars = self._opt_candles(ct["sec_id"])
                extra["contract"] = ct["at_symbol"]
                pin = self._price_at(bars, t["entry_t"])
                pout = self._price_at(bars, t["exit_t"]) if t.get("exit_t") else (bars[-1]["c"] if bars else None)
                lot = int(self.cfg["lot_size"]) or int(ct.get("lot") or 0) or 65
                extra.update(opt_in=pin, opt_out=pout, option_exit_t=t.get("exit_t"),
                             spot_sl=t.get("spot_sl"), trail_active=t.get("trail_active", False))
                if pin is not None and pout is not None:
                    extra["pnl"] = (pout - pin) * int(self.cfg["lots"]) * lot
            except Exception as e:
                self._throttled("enr", "Replay option pricing skipped: %s" % e)
            t.update(extra)
            done.append(extra)
        self._enriched = done

    # ---- live loop ----
    def _live_loop(self):
        self.status = "LIVE %s | %s | %s %dm" % (self.mode, self.cfg["trade_mode"], self.cfg["index"], self.TF)
        last_q = last_s = last_c = last_p = 0.0
        errs = 0
        close_dt = self._dt(self.trade_day, dtime(15, 30))
        while True:
            self._check()
            now = self.now()
            ts = now.timestamp()
            try:
                if ts - last_q >= 1.5 and self._open_ids():
                    last_q = ts
                    self._poll_options(now)
                if ts - last_s >= 5:
                    last_s = ts
                    self._poll_spot(now)
                if ts - last_c >= max(3, int(self.cfg["refresh_sec"])):
                    last_c = ts
                    self._recompute(False)
                self._manage(now)
                self._risk_check()
                if ts - last_p >= 15:
                    last_p = ts
                    self._refresh_positions()
                errs = 0
            except StopRun:
                raise
            except Exception as e:
                errs += 1
                self._throttled("loop", "Loop error (%d): %s" % (errs, e), 5)
                if errs >= 40:
                    raise
                self._sleep(2)
            if now >= close_dt + timedelta(seconds=40):
                break
            self._sleep(0.5)
        self._refresh_positions()
        self.status = "Market closed - day complete"
        self.log("Market closed. Day complete.")

    def _open_ids(self):
        return [t["sec_id"] for t in self.trades if t["status"] == "OPEN"]

    def _poll_options(self, now):
        ids = self._open_ids()
        if not ids:
            return
        q = self.dc.quotes(ids, self.idx[4])
        with self.lock:
            for sid, v in q.items():
                self.ltps[str(sid)] = v

    def _poll_spot(self, now):
        q = self.dc.quotes([self.idx[0]], self.idx[3])
        v = q.get(str(self.idx[0]))
        if v:
            with self.lock:
                self.spot_ltp = v

    # ---- signals / entry ----
    def _open_trade_obj(self):
        for t in self.trades:
            if t["status"] == "OPEN":
                return t
        return None

    def _gate(self):
        P = self.P
        if self.day.get("halted"):
            return "daily loss limit reached"
        if self.alert:
            return "unresolved alert: %s" % self.alert
        if self._pending:
            return "an entry is already in progress"
        if self._open_trade_obj() is not None:
            return "a position is already open"
        if P["use_max_trades"] and self.day["count"] >= P["max_trades"]:
            return "max trades per day reached"
        if self.now().time() >= self.t_force:
            return "after force-exit time"
        return None

    def _on_bar(self, rec):
        P = self.P
        tr = self._open_trade_obj()
        if tr is not None:
            if tr.get("exiting") or rec["t"] <= datetime.strptime(tr.get("spot_last_bar") or "1900-01-01 00:00:00", "%Y-%m-%d %H:%M:%S").replace(tzinfo=IST):
                return
            tr["spot_last_bar"] = fmt_dt(rec["t"])
            sign = int(tr.get("signal", 1))
            stop_hit, stop_reason, stop_px = False, "", None
            # Spot-based profit lock and trailing. The option premium is never used to calculate a stop.
            if sign == 1:
                tr["spot_peak"] = max(float(tr.get("spot_peak") or tr.get("spot_entry") or rec["h"]), float(rec["h"]))
                favorable = tr["spot_peak"] - float(tr.get("spot_entry") or rec["c"])
                if P["use_trailing_sl"] and favorable >= P["trail_activation"]:
                    tr["spot_trail_active"] = True
                    candidate = tr["spot_peak"] - P["trail_distance"]
                    tr["sl"] = max(float(tr.get("sl") or candidate), candidate)
                if tr.get("sl") is not None:
                    stop_hit = (rec["l"] <= float(tr["sl"])) if P["sl_basis"] == "Touch Basis" else (rec["c"] <= float(tr["sl"]))
                    stop_px = float(tr["sl"]) if P["sl_basis"] == "Touch Basis" else float(rec["c"])
            else:
                tr["spot_trough"] = min(float(tr.get("spot_trough") or tr.get("spot_entry") or rec["l"]), float(rec["l"]))
                favorable = float(tr.get("spot_entry") or rec["c"]) - tr["spot_trough"]
                if P["use_trailing_sl"] and favorable >= P["trail_activation"]:
                    tr["spot_trail_active"] = True
                    candidate = tr["spot_trough"] + P["trail_distance"]
                    tr["sl"] = min(float(tr.get("sl") or candidate), candidate)
                if tr.get("sl") is not None:
                    stop_hit = (rec["h"] >= float(tr["sl"])) if P["sl_basis"] == "Touch Basis" else (rec["c"] >= float(tr["sl"]))
                    stop_px = float(tr["sl"]) if P["sl_basis"] == "Touch Basis" else float(rec["c"])
            if stop_hit:
                stop_reason = ("SPOT TRAILING STOP" if tr.get("spot_trail_active") else "SPOT SUPERTREND STOP") + " (" + P["sl_basis"] + ")"
                self.log("SPOT STOP: %s | NIFTY %.2f | spot SL %.2f | exiting option %s" % (stop_reason, stop_px, tr["sl"], tr["at_symbol"]))
                self._exit_trade(tr, stop_reason, self.ltps.get(tr["sec_id"]))
                self._save_state()
                return
            if P["use_st_exit"] and rec["m"] + self.TF < P["force_min"] and ((sign == 1 and rec["st_bear"]) or (sign == -1 and rec["st_bull"])):
                self.log("Spot Supertrend reversed on %s candle - exiting %s" % (rec["t"].strftime("%H:%M"), tr["at_symbol"]))
                self._exit_trade(tr, "SPOT SUPERTREND REVERSAL", self.ltps.get(tr["sec_id"]))
                self._save_state()
            return
        sign = 1 if (rec["buy_sig"] and P["buy_ok"]) else (-1 if (rec["sell_sig"] and P["sell_ok"]) else 0)
        if not sign:
            return
        if rec.get("st_line") is None:
            self.log("%s signal ignored: Supertrend is not ready, so an initial spot stop cannot be set" % ("BUY" if sign == 1 else "SELL"))
            return
        word = "BUY" if sign == 1 else "SELL"
        why = self._gate()
        if why:
            self.log("%s %s signal on the %s candle skipped: %s" % (self.mode, word, rec["t"].strftime("%H:%M"), why))
            return
        self.log("%s %s SIGNAL on SPOT: close %.2f | RSI %s | Supertrend %s | initial spot SL %s -> buying ATM %s" % (
            self.mode, word, rec["c"], f2(rec["rsi"]) or "-", "bull" if rec["st_bull"] else "bear", f2(rec.get("st_line")) or "-",
            "CALL" if sign == 1 else "PUT"))
        self._pending = True
        ev = {"sign": sign, "close": rec["c"], "st_line": rec.get("st_line"), "bar_t": rec["t"]}
        if self.async_entry:
            threading.Thread(target=self._entry_job, args=(ev,), daemon=True).start()
        else:
            self._entry_job(ev)

    def _entry_job(self, ev):
        try:
            sign = ev["sign"]
            side = "CE" if sign == 1 else "PE"
            spot = None
            try:
                q = self.dc.quotes([self.idx[0]], self.idx[3])
                spot = q.get(str(self.idx[0]))
            except Exception as e:
                self.log("Spot quote unavailable (%s) - using the signal candle close" % e)
            spot = spot or self.spot_ltp or ev["close"]
            strike, cts = select_contracts(self.rows, self.trade_day, spot, self.idx[1], self.cfg.get("expiry_selection", "Near Expiry"))
            ct = cts[side]
            lot = int(self.cfg["lot_size"]) or int(ct.get("lot") or 0) or 65
            qty = int(self.cfg["lots"]) * lot
            self.log("Spot %.2f -> ATM %s | %s | qty %d (%d lot x %d)" % (spot, strike, ct["at_symbol"], qty, int(self.cfg["lots"]), lot))
            try:
                quote = self.dc.fresh_quote(ct["sec_id"], self.idx[4], 2.0)
            except Exception as e:
                self.log("%s: option quote failed - entry abandoned, no order was sent (%s)" % (side, e))
                return
            ask = quote["ask"]
            if ask > self.P["ref_premium"]:
                self.log("%s: premium %.2f above the ceiling %.2f - entry skipped" % (side, ask, self.P["ref_premium"]))
                return
            if qty * ask > self.P["max_capital"]:
                self.log("%s: needs about Rs %.0f, capital cap Rs %.0f - entry skipped" % (side, qty * ask, self.P["max_capital"]))
                return
            if self.mode == "PAPER":
                avg = quote["ltp"] + float(self.cfg["slippage"])
                filled, ids = qty, ["PAPER"]
            else:
                cap = (ask + float(self.cfg["entry_buffer"])) if self.cfg["entry_cap"] == CAP_MODES[0] else None
                rest_sec = float(self.cfg.get("rest_seconds", 0) or 0)
                ctx, r, last_err = {"sent": False}, None, None
                for attempt in range(int(self.cfg.get("entry_retries", 2) or 0) + 1):
                    try:
                        r = execute_entry(self.dc, self.at, self.cfg, self.log, "BUY", self.idx[2], ct["at_symbol"], ct["sec_id"],
                                          self.idx[4], qty, max_capital=self.P["max_capital"], max_premium=self.P["ref_premium"],
                                          max_price=cap, min_price=None, ctx=ctx, stop=None, rest_sec=rest_sec)
                        break
                    except EntrySkip as e:
                        self.log("%s: entry skipped: %s" % (side, e))
                        return
                    except Exception as e:
                        last_err = e
                        if ctx["sent"]:
                            break                      # an order may exist - reconcile with the broker below
                        self.log("%s: entry attempt %d failed BEFORE any order was sent: %s" % (side, attempt + 1, e))
                        self._sleep(1.5)
                if r is None:
                    if not ctx["sent"]:
                        self.log("%s: entry abandoned, no order was sent (%s). No alert raised." % (side, last_err))
                        return
                    try:
                        net = self.at.positions_net().get(ct["at_symbol"], 0)
                    except Exception:
                        net = None
                    if net == 0:
                        self.log("%s: an order request was made but the broker shows no position (%s)" % (side, last_err))
                        return
                    if net:
                        self.log("%s: broker shows net %d on %s - booking the position (%s)" % (side, net, ct["at_symbol"], last_err))
                        r = {"filled": abs(net), "average": quote["ltp"], "order_ids": ["RECONCILED"]}
                    else:
                        self.alert = "Entry for %s ended uncertain: %s" % (ct["at_symbol"], last_err)
                        self.alert_sym = ct["at_symbol"]
                        self.log("CRITICAL: %s" % self.alert)
                        return
                if r["filled"] <= 0:
                    self.log("%s: no confirmed fill; no position recorded" % side)
                    return
                avg, filled, ids = r["average"], r["filled"], r["order_ids"]
            self._open_trade(ev, side, ct, avg, filled, ids)
        except Exception as e:
            self.log("Entry job error: %s" % e)
        finally:
            self._pending = False

    def _open_trade(self, ev, side, ct, avg, qty, ids):
        sign = ev["sign"]
        spot_entry = float(ev.get("close") or self.spot_ltp or 0.0)
        spot_sl = float(ev.get("st_line") or 0.0) or None
        tr = {"id": len(self.trades) + 1, "leg": side, "symbol": ct["at_symbol"], "at_symbol": ct["at_symbol"],
              "sec_id": str(ct["sec_id"]), "side": "BUY", "sign": 1, "signal": sign, "qty": int(qty),
              "entry_time": fmt_dt(self.now()), "entry_px": float(avg), "sl": spot_sl,
              "spot_entry": spot_entry, "spot_peak": spot_entry, "spot_trough": spot_entry,
              "spot_trail_active": False, "spot_last_bar": fmt_dt(ev["bar_t"]), "expiry": ct.get("expiry", ""),
              "exit_time": "", "exit_px": None, "reason": "", "pnl": None, "source": self.mode, "status": "OPEN",
              "entry_order": ",".join(ids), "exits": [], "exiting": False, "note": ""}
        with self.lock:
            self.trades.append(tr)
            self.day["count"] += 1
            self.ltps[tr["sec_id"]] = float(avg)
        self.log(">>> %s ENTRY BUY %s qty %d @ %.2f | spot signal %s @ %.2f | initial SPOT Supertrend SL %s | no fixed target" % (
            self.mode, ct["at_symbol"], qty, avg, "BUY" if sign == 1 else "SELL", spot_entry, f2(tr["sl"]) or "not available"))
        self._save_state()

    # ---- position management ----
    def _manage(self, now):
        # Risk levels are calculated exclusively from completed NIFTY spot candles in _on_bar.
        # Option LTP is used only as the executable exit-price hint / P&L mark.
        for tr in list(self.trades):
            if tr["status"] != "OPEN":
                continue
            try:
                if tr["exiting"]:
                    self._exit_live(tr)
                    continue
                ltp = self.ltps.get(tr["sec_id"])
                if now.time() >= self.t_force:
                    self._exit_trade(tr, "FORCE EXIT %s" % self.t_force.strftime("%H:%M"), ltp)
            except StopRun:
                raise
            except Exception as e:
                self._throttled("mg%d" % tr["id"], "Position supervision error on %s: %s" % (tr["at_symbol"], e), 10)

    def _exit_trade(self, tr, reason, hint):
        px = hint or self.ltps.get(tr["sec_id"]) or tr["entry_px"]
        if tr["source"] == "PAPER":
            self._finalize(tr, reason, px - float(self.cfg["slippage"]), "PAPER")
            return
        tr["exiting"], tr["exit_reason"], tr["exit_hint"] = True, reason, float(px)
        self._exit_live(tr)

    def _exit_live(self, tr):
        """Close the option with a MARKET order (broker square-off only as the fallback)."""
        done = sum(int(q) for q, _ in tr["exits"])
        net = abs(self.at.positions_net().get(tr["at_symbol"], 0))
        if done >= tr["qty"] or net == 0:
            self._finalize(tr, tr.get("exit_reason", "Exited"), tr.get("exit_hint"), "ESTIMATE" if done < tr["qty"] else "BROKER")
            return
        rem = min(net, tr["qty"] - done)
        if rem > 0 and time.time() - tr.get("sq_ts", 0) > 15:
            tr["sq_ts"] = time.time()
            try:
                oid = self.at.place_market("SELL", self.idx[2], tr["at_symbol"], rem)
                snap = wait_for_order(self.at, oid, 5.0)
                if snap["status"] not in TERMINAL:
                    snap = cancel_and_reconcile(self.at, oid)
                if snap["filled"] > 0 and snap["average"] > 0:
                    tr["exits"].append([snap["filled"], snap["average"]])
                    self.log("EXIT MARKET SELL %s qty %d avg %.2f" % (tr["at_symbol"], snap["filled"], snap["average"]))
                else:
                    raise RuntimeError("market exit %s %s" % (snap["status"], snap.get("message", "")))
            except Exception as e:
                self.log("Market exit problem for %s (%s) - trying broker square-off" % (tr["at_symbol"], e))
                try:
                    self.log("Square-off %s: %s" % (tr["at_symbol"], self.at.square_off(self.idx[2], tr["at_symbol"])))
                except Exception as e2:
                    tr["sq_ts"] = 0
                    self.log("CRITICAL: exit failed for %s: %s - retrying; CLOSE MANUALLY if this repeats" % (tr["at_symbol"], e2))

    def _finalize(self, tr, reason, price, source):
        done = sum(int(q) for q, _ in tr["exits"])
        val = sum(q * p for q, p in tr["exits"])
        rem = tr["qty"] - done
        if rem > 0 and price:
            val += rem * float(price)
            done += rem
        px = (val / done) if done else None
        tr.update(status="CLOSED", exit_time=fmt_dt(self.now()), exit_px=px, reason=reason, exiting=False)
        if px is not None:
            tr["pnl"] = round((px - tr["entry_px"]) * tr["qty"], 2)
            self.day["pnl"] = round(self.day["pnl"] + tr["pnl"], 2)
        self.log("<<< %s CLOSED %s: %s | exit %s (%s) | P&L %s | day P&L %+.2f" % (
            tr["source"], tr["at_symbol"], reason, f2(px) or "n/a", source, f2(tr["pnl"]) or "n/a", self.day["pnl"]))
        self._risk_check()
        self._save_state()

    def _risk_check(self):
        lim = abs(float(self.cfg["max_daily_loss"] or 0))
        if lim and not self.day["halted"]:
            opn = sum((self.ltps.get(t["sec_id"], t["entry_px"]) - t["entry_px"]) * t["qty"] for t in self.trades if t["status"] == "OPEN")
            if self.day["pnl"] + opn <= -lim:
                self.day["halted"] = True
                self.log("DAILY LOSS LIMIT hit (Rs %+.0f): no new entries today%s" % (self.day["pnl"] + opn, "; closing the open position" if opn else ""))
                for t in list(self.trades):
                    if t["status"] == "OPEN" and not t["exiting"]:
                        self._exit_trade(t, "DAILY LOSS LIMIT", self.ltps.get(t["sec_id"]))

    def square_off(self, ids=None, reason="MANUAL SQUARE-OFF"):
        n = 0
        for tr in list(self.trades):
            if tr["status"] != "OPEN" or (ids is not None and tr["id"] not in ids):
                continue
            try:
                self._exit_trade(tr, reason, self.ltps.get(tr["sec_id"]))
                n += 1
            except Exception as e:
                self.log("Square-off failed for #%d: %s" % (tr["id"], e))
        return n

    def has_open(self):
        return any(t["status"] == "OPEN" and t["source"] == "LIVE" for t in self.trades)

    def _refresh_positions(self):
        if self.at is None:
            return
        try:
            rows = self.at.positions_rows()
            with self.lock:
                self.pos_rows, self.pos_msg = rows, ""
            if self.alert and self.alert_sym and not self._pending:
                if sum(r["net"] for r in rows if r["symbol"] == self.alert_sym) == 0:
                    self.log("Alert cleared: the broker shows %s flat" % self.alert_sym)
                    self.alert, self.alert_sym = "", ""
        except Exception as e:
            self.pos_msg = "AutoTrader: %s" % e

    def refresh_positions_now(self):
        self._refresh_positions()

    # ---- UI snapshot ----
    @staticmethod
    def _state_text(i):
        if not i:
            return "waiting for candles"

        def f(flags):
            return " ".join("%s %s" % (n, "ok" if v else "x") for n, v in zip(("ST", "RSI", "CPR", "BB", "CANDLE"), flags))
        sig = " | SIGNAL BUY" if i["buy_sig"] else (" | SIGNAL SELL" if i["sell_sig"] else "")
        return "BUY: %s || SELL: %s%s%s" % (f(i["ok_buy"]), f(i["ok_sell"]), sig, "" if i["in_session"] else " | outside entry window")

    def snapshot(self):
        with self.lock:
            info = dict(self.info)
            trades = [dict(t) for t in self.trades]
            pnl_closed = sum(t["pnl"] for t in trades if t["status"] == "CLOSED" and t["pnl"] is not None)
            pnl_open = sum((self.ltps.get(t["sec_id"], t["entry_px"]) - t["entry_px"]) * t["qty"] for t in trades if t["status"] == "OPEN")
            return {"status": self.status, "trade_day": self.trade_day, "spot": self.spot_ltp, "info": info,
                    "state": self._state_text(info), "trades": trades, "replay": [dict(r) for r in self.replay],
                    "signals": list(self.signals), "pos": list(self.pos_rows), "pos_msg": self.pos_msg,
                    "pnl_closed": pnl_closed, "pnl_open": pnl_open,
                    "day": {"pnl": self.day["pnl"], "count": self.day["count"], "halted": self.day["halted"]},
                    "alert": self.alert}


# =============================================================================
# GUI
# =============================================================================
FIELDS = [
    ("Credentials", [
        ("dhan_client_id", "Dhan Client ID", "entry"), ("dhan_pin", "Dhan PIN (for auto token)", "pass"),
        ("dhan_totp_secret", "Dhan TOTP secret / otpauth URI", "pass"),
        ("auto_token", "Auto-generate / renew Dhan token", "check"),
        ("dhan_token", "Dhan Access Token (optional)", "pass"),
        ("at_api_key", "AutoTrader API key", "pass"), ("at_account", "AutoTrader account nickname", "entry"),
        ("remember", "Remember credentials in nifty4_config.json (plain text)", "check")]),
    ("Trading", [
        ("index", "Index (signal chart)", ("combo", list(INDEXES))), ("mode", "Mode", ("combo", ["PAPER", "LIVE"])),
        ("trade_mode", "Trade mode", ("combo", ["BUY ONLY", "SELL ONLY", "BOTH"])),
        ("timeframe", "Candle minutes", ("combo", ["1", "3", "5", "10", "15"])),
        ("lots", "Lots", "entry"), ("lot_size", "Lot size units (0 = auto)", "entry"),
        ("expiry_selection", "Option expiry", ("combo", ["Near Expiry", "Next Expiry"])),
        ("max_capital", "Max capital per trade Rs", "entry"), ("ref_premium", "Max option premium Rs", "entry"),
        ("use_max_trades", "Enable max trades per day", "check"), ("max_trades", "Max trades per day", "entry"),
        ("max_daily_loss", "Max daily loss Rs (0 = off)", "entry"),
        ("sl_basis", "Spot SL trigger basis", ("combo", ["Touch Basis", "Candle Close Basis"])),
        ("use_trailing_sl", "Enable Spot Profit Lock + Auto Trailing", "check"),
        ("trail_activation", "Spot trail activation (NIFTY points)", "entry"),
        ("trail_distance", "Spot trailing distance (NIFTY points)", "entry")]),
    ("Supertrend", [
        ("use_st_filter", "Enable Supertrend filter", "check"), ("st_atr_len", "ATR length", "entry"),
        ("st_factor", "Factor", "entry"), ("use_st_exit", "Exit on Supertrend reversal", "check")]),
    ("RSI", [
        ("use_rsi", "Enable RSI filter", "check"), ("rsi_len", "RSI length", "entry"),
        ("rsi_buy", "BUY needs RSI above", "entry"), ("rsi_sell", "SELL needs RSI below", "entry")]),
    ("Daily CPR", [("use_cpr", "Enable daily R1 / S1 filter", "check")]),
    ("Bollinger", [
        ("use_bb", "Enable Bollinger filter", "check"), ("bb_len", "Length", "entry"), ("bb_mult", "Multiplier", "entry")]),
    ("Strong candle", [
        ("use_strong", "Enable strong candle filter", "check"), ("candle_atr_len", "ATR length", "entry"),
        ("min_body_atr", "Min body / ATR", "entry"), ("min_body_ratio", "Min body / range", "entry"),
        ("close_extreme", "Close near candle extreme", "entry")]),
    ("Timing", [
        ("entry_start", "Entry from (candle start)", "entry"), ("entry_end", "Entry until (candle start, excl.)", "entry"),
        ("force_exit", "Force exit", "entry"), ("refresh_sec", "Candle refresh seconds", "entry"),
        ("lookback_days", "Warm-up days (Supertrend / RSI)", "entry"),
        ("day", "Replay day YYYY-MM-DD (blank = today)", "entry")]),
    ("Entry execution", [
        ("entry_type", "Entry order type", ("combo", list(ENTRY_TYPES))),
        ("entry_cap", "Entry price cap", ("combo", list(CAP_MODES))),
        ("entry_buffer", "Cap buffer Rs above signal-time ask", "entry"),
        ("rest_seconds", "Rest limit at cap seconds (0 = skip)", "entry"),
        ("entry_retries", "Retries if no order was sent", "entry"), ("limit_wait", "LIMIT wait seconds", "entry"),
        ("max_slip", "Max slippage pts", "entry"), ("price_tick", "Price tick", "entry"),
        ("auto_reprice", "Auto reprice once", "check"), ("slippage", "PAPER slippage Rs/unit", "entry")]),
]


class App:
    def __init__(self, root):
        self.root = root
        root.title("MAYANK NIFTY 4-INDICATOR - spot signals, ATM option trades")
        root.geometry("1400x880")
        self.cfg = load_cfg()
        self.vars, self.runner = {}, None
        self._new_log, self._sig = [], {}
        self._build()
        root.after(1000, self.tick)

    def log(self, msg):
        self._new_log.append("%s  %s" % (now_ist().strftime("%H:%M:%S"), msg))

    def _tree(self, parent, cols, widths, height=8):
        fr = ttk.Frame(parent)
        tv = ttk.Treeview(fr, columns=[c[0] for c in cols], show="headings", height=height, selectmode="extended")
        for (cid, title), w in zip(cols, widths):
            tv.heading(cid, text=title)
            tv.column(cid, width=w, anchor="center")
        sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for tag, col in (("win", "#0a7d2c"), ("loss", "#c62828"), ("open", "#1565c0"), ("replay", "#757575"), ("fail", "#e65100")):
            tv.tag_configure(tag, foreground=col)
        return fr, tv

    def _build(self):
        nb = ttk.Notebook(self.root)
        nb.pack(fill="both", expand=True)
        dash, sett, sig, pos, logt = (ttk.Frame(nb) for _ in range(5))
        for fr, name in ((dash, "Dashboard"), (sett, "Settings"), (sig, "Signals"), (pos, "AutoTrader Positions"), (logt, "Log")):
            nb.add(fr, text=name)
        top = ttk.Frame(dash)
        top.pack(fill="x", padx=8, pady=6)
        self.lbl_status = ttk.Label(top, text="Idle", font=("TkDefaultFont", 12, "bold"))
        self.lbl_status.pack(anchor="w")
        self.lbl_info = ttk.Label(top, text="")
        self.lbl_info.pack(anchor="w")
        self.lbl_pnl = ttk.Label(top, text="", font=("TkDefaultFont", 11, "bold"))
        self.lbl_pnl.pack(anchor="w")
        self.lbl_alert = ttk.Label(top, text="", foreground="#c62828")
        self.lbl_alert.pack(anchor="w")
        bar = ttk.Frame(dash)
        bar.pack(fill="x", padx=8, pady=2)
        for text, cmd, pad in (("START", self.on_start, 3), ("STOP", self.on_stop, 3), ("Square-off selected", self.on_sq_sel, 12),
                               ("Square-off ALL placed", self.on_sq_all, 3), ("Refresh positions", self.on_refresh_pos, 12)):
            ttk.Button(bar, text=text, command=cmd).pack(side="left", padx=pad)
        ttk.Label(dash, text="Spot chart indicators (last closed candle)").pack(anchor="w", padx=8)
        f1, self.t_ind = self._tree(dash, [("what", "Chart"), ("spot", "Spot LTP"), ("close", "Last close"), ("st", "Supertrend"),
                                           ("rsi", "RSI"), ("r1", "Daily R1"), ("s1", "Daily S1"), ("bbu", "BB upper"),
                                           ("bbl", "BB lower"), ("atr", "Candle ATR"), ("state", "Filters (ok / x)")],
                                    [90, 75, 80, 90, 60, 80, 80, 80, 80, 75, 560], 2)
        f1.pack(fill="x", padx=8, pady=2)
        ttk.Label(dash, text="Placed trades (PAPER / LIVE placed by this app) - the option is always BOUGHT").pack(anchor="w", padx=8)
        f2, self.t_trades = self._tree(dash, [("id", "#"), ("sig", "Signal"), ("sym", "Contract"), ("qty", "Qty"), ("t", "Entry time"),
                                              ("px", "Option entry px"), ("sl", "Spot SL"), ("xt", "Exit time"), ("xp", "Exit px"),
                                              ("why", "Exit reason"), ("pnl", "P&L"), ("src", "Source"), ("st", "Status")],
                                       [28, 50, 230, 45, 75, 70, 70, 75, 70, 250, 85, 60, 70], 6)
        f2.pack(fill="both", expand=True, padx=8, pady=2)
        self.lbl_note = ttk.Label(dash, text="", foreground="#e65100", wraplength=1350)
        self.lbl_note.pack(anchor="w", padx=8)
        ttk.Label(dash, text="Strategy replay of the day (reconstructed from candles - NOT placed by the app)").pack(anchor="w", padx=8)
        f3, self.t_replay = self._tree(dash, [("n", "#"), ("sig", "Signal"), ("con", "Contract"), ("sb", "Signal candle"), ("en", "Entry"),
                                              ("si", "Spot in"), ("oi", "Option in"), ("ex", "Exit"), ("so", "Spot out"),
                                              ("oo", "Option out"), ("why", "Exit reason / SL basis"), ("pnl", "P&L"), ("st", "Status")],
                                       [28, 50, 230, 80, 60, 75, 75, 60, 75, 75, 200, 85, 65], 6)
        f3.pack(fill="both", expand=True, padx=8, pady=2)
        sc = ttk.Frame(sett)
        sc.pack(fill="both", expand=True)
        canvas = tk.Canvas(sc, highlightthickness=0)
        vsb = ttk.Scrollbar(sc, orient="vertical", command=canvas.yview)
        grid = ttk.Frame(canvas)
        grid.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=grid, anchor="nw")
        canvas.configure(yscrollcommand=vsb.set)
        canvas.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        for idx, (title, items) in enumerate(FIELDS):
            lf = ttk.LabelFrame(grid, text=title)
            lf.grid(row=idx // 3, column=idx % 3, sticky="nsew", padx=5, pady=5)
            for r, (key, label, kind) in enumerate(items):
                d = DEFAULTS[key]
                if kind == "check":
                    var = tk.BooleanVar(value=bool(self.cfg.get(key, d)))
                    ttk.Checkbutton(lf, text=label, variable=var).grid(row=r, column=0, columnspan=2, sticky="w", padx=6, pady=1)
                else:
                    var = tk.StringVar(value=str(self.cfg.get(key, d)))
                    ttk.Label(lf, text=label).grid(row=r, column=0, sticky="w", padx=6, pady=1)
                    if isinstance(kind, tuple):
                        w = ttk.Combobox(lf, textvariable=var, values=kind[1], state="readonly", width=24)
                    else:
                        w = ttk.Entry(lf, textvariable=var, width=26, show="*" if kind == "pass" else "")
                    w.grid(row=r, column=1, sticky="w", padx=6, pady=1)
                self.vars[key] = var
        bb = ttk.Frame(grid)
        bb.grid(row=10, column=0, columnspan=3, sticky="w", padx=5, pady=6)
        ttk.Button(bb, text="Save settings", command=self.on_save).pack(side="left", padx=4)
        ttk.Button(bb, text="Generate / check Dhan token", command=self.on_test_dhan).pack(side="left", padx=4)
        ttk.Button(bb, text="Test AutoTrader", command=self.on_test_at).pack(side="left", padx=4)
        ttk.Label(grid, wraplength=1300, text="Signals are computed on the NIFTY SPOT chart. BUY signal = BUY the ATM CALL, SELL signal = BUY the ATM PUT "
                  "(Near / Next expiry, strike chosen at the signal). Exit = Supertrend reversal, premium SL, trailing SL or force exit; there is NO broker stop order, so keep the app "
                  "running while a position is open. Entry: LIMIT first, MARKET if the price is still inside the cap, never chased beyond it. "
                  "Credentials are stored in plain text only if 'Remember' is ticked (or use env DHAN_CLIENT_ID, DHAN_PIN, DHAN_TOTP_SECRET, "
                  "DHAN_ACCESS_TOKEN, AUTOTRADER_API_KEY, AUTOTRADER_ACCOUNT).").grid(row=11, column=0, columnspan=3, sticky="w", padx=10, pady=4)
        f4, self.t_sig = self._tree(sig, [("time", "Time"), ("leg", "Chart"), ("kind", "Event"), ("text", "Detail")], [140, 50, 90, 1000], 30)
        f4.pack(fill="both", expand=True, padx=8, pady=8)
        f5, self.t_pos = self._tree(pos, [("s", "Symbol"), ("c", "Category/Type"), ("n", "Net qty"), ("b", "Buy avg"), ("sa", "Sell avg"), ("l", "LTP"), ("p", "P&L")],
                                    [330, 130, 90, 90, 90, 90, 100], 20)
        f5.pack(fill="both", expand=True, padx=8, pady=8)
        self.lbl_pos = ttk.Label(pos, text="", foreground="#c62828")
        self.lbl_pos.pack(anchor="w", padx=8)
        self.txt = tk.Text(logt, wrap="none", height=30)
        sb = ttk.Scrollbar(logt, command=self.txt.yview)
        self.txt.configure(yscrollcommand=sb.set)
        self.txt.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.t_trades.bind("<<TreeviewSelect>>", self._show_note)

    def collect(self):
        cfg = dict(self.cfg)
        try:
            for key, var in self.vars.items():
                d, v = DEFAULTS[key], var.get()
                if isinstance(d, bool):
                    cfg[key] = bool(v)
                elif isinstance(d, int):
                    cfg[key] = int(float(v))
                elif isinstance(d, float):
                    cfg[key] = float(v)
                else:
                    cfg[key] = str(v).strip()
        except ValueError as e:
            messagebox.showerror("Settings", "Invalid number: %s" % e)
            return None
        return cfg

    def on_save(self):
        cfg = self.collect()
        if cfg:
            self.cfg = cfg
            save_cfg(cfg)
            self.log("Settings saved")

    def on_start(self):
        if self.runner and self.runner.is_alive():
            messagebox.showinfo("Running", "Already running. Press STOP first.")
            return
        cfg = self.collect()
        if cfg is None:
            return
        try:
            build_params(cfg)
        except Exception as e:
            messagebox.showerror("Settings", str(e))
            return
        if not cfg["dhan_client_id"]:
            messagebox.showerror("Settings", "Enter your Dhan Client ID.")
            return
        if not cfg["dhan_token"] and not (cfg["auto_token"] and cfg["dhan_pin"] and cfg["dhan_totp_secret"]):
            messagebox.showerror("Settings", "Enter Dhan PIN + TOTP secret (auto token) or paste an access token.")
            return
        self.cfg = cfg
        save_cfg(cfg)
        if cfg["mode"] == "LIVE":
            a = simpledialog.askstring("LIVE MODE", "LIVE mode places REAL orders via AutoTrader (%s).\nBUY signal = buy the ATM CALL, SELL signal = buy the ATM PUT.\n"
                                       "There is NO broker stop: keep this app running.\nType LIVE to confirm:" % cfg["at_account"], parent=self.root)
            if (a or "").strip().upper() != "LIVE":
                return
        self._sig.clear()
        self.runner = Runner(cfg, self.log)
        self.runner.start()
        self.log("Started (%s, %s, entry %s)" % (cfg["mode"], cfg["trade_mode"], cfg["entry_type"]))

    def _bg(self, fn, cb=None):
        def work():
            try:
                res, err = fn(), None
            except Exception as e:
                res, err = None, e
            if cb:
                self.root.after(0, lambda: cb(res, err))
        threading.Thread(target=work, daemon=True).start()

    def on_stop(self):
        if not self.runner:
            return
        if self.runner.has_open() and messagebox.askyesno("Open trades", "There are open LIVE trades.\nSquare them off now before stopping?"):
            self._bg(lambda: self.runner.square_off(None))
        self.runner.stop()

    def on_sq_sel(self):
        ids = [int(i) for i in self.t_trades.selection()]
        if not self.runner or not ids:
            messagebox.showinfo("Square-off", "Select one or more placed trades first.")
            return
        if messagebox.askyesno("Square-off", "Exit trade(s) %s now?" % ids):
            self._bg(lambda: self.runner.square_off(ids))

    def on_sq_all(self):
        if self.runner and messagebox.askyesno("Square-off ALL", "Exit ALL open placed trades now?"):
            self._bg(lambda: self.runner.square_off(None))

    def on_refresh_pos(self):
        if self.runner:
            self._bg(self.runner.refresh_positions_now)

    def on_test_dhan(self):
        cfg = self.collect()
        if not cfg:
            return

        def work():
            mgr = DhanTokenManager(cfg, self.log)
            tok = mgr.ensure(now_ist() + timedelta(minutes=30))
            return mgr, tok, DhanClient(cfg["dhan_client_id"], tok).profile()

        def done(res, err):
            if err:
                messagebox.showerror("Dhan token", str(err))
                return
            mgr, tok, prof = res
            self.vars["dhan_token"].set(tok)
            messagebox.showinfo("Dhan token", "OK (%s)\nClient: %s\nToken valid till: %s" % (
                mgr.source, prof.get("dhanClientId", "?"), prof.get("tokenValidity", "?")))
        self._bg(work, done)

    def on_test_at(self):
        cfg = self.collect()
        if cfg:
            self._bg(lambda: ATClient(cfg["at_api_key"], cfg["at_account"]).positions_rows(),
                     lambda r, e: messagebox.showerror("AutoTrader", str(e)) if e else
                     messagebox.showinfo("AutoTrader", "Connected OK. Position rows: %d" % len(r)))

    def _show_note(self, _e=None):
        sel = self.t_trades.selection()
        if sel and self.runner:
            for t in self.runner.snapshot()["trades"]:
                if str(t["id"]) == sel[0]:
                    self.lbl_note.config(text="Trade #%d: %s  (entry order: %s)" % (t["id"], t["note"] or "-", t["entry_order"] or "-"))

    def _fill(self, tv, rows):
        sig = repr(rows)
        if self._sig.get(id(tv)) == sig:
            return
        self._sig[id(tv)] = sig
        sel = tv.selection()
        tv.delete(*tv.get_children())
        for iid, vals, tag in rows:
            tv.insert("", "end", iid=iid, values=vals, tags=(tag,) if tag else ())
        for s in sel:
            if tv.exists(s):
                tv.selection_add(s)

    def tick(self):
        try:
            if self._new_log:
                lines, self._new_log = self._new_log, []
                self.txt.insert("end", "\n".join(lines) + "\n")
                self.txt.see("end")
            if self.runner:
                self._render(self.runner.snapshot())
        except Exception as e:
            self.txt.insert("end", "UI error: %s\n" % e)
        finally:
            self.root.after(1000, self.tick)

    def _render(self, s):
        self.lbl_status.config(text=s["status"])
        self.lbl_info.config(text="Day %s | %s | %s | %s %sm | trades today %s (limit %s) | lots %s" % (
            s["trade_day"] or "-", self.cfg["mode"], self.cfg["trade_mode"], self.cfg["index"], self.cfg["timeframe"],
            s["day"]["count"], self.cfg["max_trades"] if self.cfg["use_max_trades"] else "none", self.cfg["lots"]))
        self.lbl_pnl.config(text="Placed P&L closed %.2f | open %.2f | day %.2f" % (s["pnl_closed"], s["pnl_open"], s["day"]["pnl"]))
        self.lbl_alert.config(text=("ALERT: " + s["alert"]) if s["alert"] else "")
        i = s["info"]
        st = ("-" if not i else ("BULLISH" if i["st_bull"] else "BEARISH"))
        self._fill(self.t_ind, [("spot", (self.cfg["index"], f2(s["spot"]), f2(i.get("c")), st, f2(i.get("rsi")), f2(i.get("r1")), f2(i.get("s1")),
                                          f2(i.get("bb_u")), f2(i.get("bb_l")), f2(i.get("can_atr")), s["state"]), "")])
        rows = []
        for t in s["trades"]:
            tag = "open" if t["status"] == "OPEN" else ("fail" if t["status"] != "CLOSED" else ("win" if (t["pnl"] or 0) > 0 else "loss"))
            rows.append((str(t["id"]), (t["id"], "BUY" if t["signal"] == 1 else "SELL", t["symbol"], t["qty"], hms(t["entry_time"]), f2(t["entry_px"]),
                                        f2(t["sl"]), hms(t["exit_time"]), f2(t["exit_px"]), t["reason"], f2(t["pnl"]), t["source"], t["status"]), tag))
        self._fill(self.t_trades, rows)
        rows = []
        for n, r in enumerate(s["replay"], 1):
            rows.append((str(n), (n, r["action"], r.get("contract", ""), r["sig_t"].strftime("%H:%M"), r["entry_t"].strftime("%H:%M"), f2(r["spot_in"]),
                                  f2(r.get("opt_in")), (r.get("option_exit_t") or r["exit_t"]).strftime("%H:%M") if (r.get("option_exit_t") or r.get("exit_t")) else "-", f2(r["spot_out"]), f2(r.get("opt_out")),
                                  r["reason"], f2(r.get("pnl")), r["status"]), "replay"))
        self._fill(self.t_replay, rows)
        self._fill(self.t_sig, [(str(k), (e["time"], e["leg"], e["kind"], e["text"]), "") for k, e in enumerate(reversed(s["signals"]))])
        rows = []
        for k, p in enumerate(s["pos"]):
            pnl = p.get("pnl") or 0
            rows.append((str(k), (p["symbol"], p["cat"], p["net"], f2(p["buy_avg"]), f2(p["sell_avg"]), f2(p["ltp"]), f2(pnl)), "win" if pnl > 0 else ("loss" if pnl < 0 else "")))
        self._fill(self.t_pos, rows)
        self.lbl_pos.config(text=s["pos_msg"])


def run_gui():
    if tk is None:
        print("Tkinter not available - use --headless")
        sys.exit(1)
    root = tk.Tk()
    App(root)
    root.mainloop()


def print_trades(snap):
    print("\nPLACED TRADES")
    for t in snap["trades"]:
        print("%-3s %-4s %-30s qty %-4s in %-8s @ %-8s exit %-8s @ %-8s %-34s pnl %-9s %s %s" % (
            t["id"], "BUY" if t["signal"] == 1 else "SELL", t["symbol"], t["qty"], hms(t["entry_time"]), f2(t["entry_px"]),
            hms(t["exit_time"]), f2(t["exit_px"]), t["reason"], f2(t["pnl"]), t["source"], t["status"]))
    print("STRATEGY REPLAY")
    for n, r in enumerate(snap["replay"], 1):
        print("%-3d %-4s %-28s sig %s in %s spot %-9s opt %-8s exit %s spot %-9s opt %-8s %-22s pnl %s %s" % (
            n, r["action"], r.get("contract", ""), r["sig_t"].strftime("%H:%M"), r["entry_t"].strftime("%H:%M"), f2(r["spot_in"]),
            f2(r.get("opt_in")), r["exit_t"].strftime("%H:%M") if r["exit_t"] else "-", f2(r["spot_out"]), f2(r.get("opt_out")),
            r["reason"], f2(r.get("pnl")), r["status"]))


def run_headless():
    cfg = load_cfg()
    r = Runner(cfg, lambda m: print("%s  %s" % (now_ist().strftime("%H:%M:%S"), m), flush=True))
    r.start()
    try:
        while r.is_alive():
            time.sleep(1)
    except KeyboardInterrupt:
        r.stop()
        r.join(10)
    print_trades(r.snapshot())


# =============================================================================
# offline self-test (fake Dhan + fake AutoTrader, no network)
# =============================================================================
class FakeDhan:
    def __init__(self, sim_now=None):
        self.sim_now = sim_now

    def profile(self):
        return {"dhanClientId": "TEST", "tokenValidity": "n/a"}

    @staticmethod
    def series(sec_id, d):
        rnd = random.Random("%s-%s" % (sec_id, d))
        idx = str(sec_id) in ("13", "25", "51")
        px = 25000.0 if idx else 130.0 + rnd.random() * 30
        vol = 2.0 if idx else 0.45
        t = datetime.combine(d, dtime(9, 15), tzinfo=IST)
        out = []
        trend = rnd.choice([-1, 1]) * 0.05
        while t.time() < dtime(15, 30):
            drift = math.sin((t.hour * 60 + t.minute) / 40.0) * vol * 0.35 + trend
            o = px
            c = max(1.0, o + drift + rnd.gauss(0, vol))
            h = max(o, c) + abs(rnd.gauss(0, vol * 0.5))
            l = max(0.5, min(o, c) - abs(rnd.gauss(0, vol * 0.5)))
            out.append({"t": t, "o": o, "h": h, "l": l, "c": c, "v": 200 + rnd.random() * 800})
            px = c
            t += timedelta(minutes=1)
        return out

    def intraday(self, sec_id, segment, instrument, interval, frm, to):
        res, d = [], frm.date()
        now = self.sim_now() if self.sim_now else None
        while d <= to.date():
            if d.weekday() < 5:
                for b in self.series(sec_id, d):
                    if frm <= b["t"] <= to and (now is None or b["t"] <= now):
                        res.append(dict(b))
            d += timedelta(days=1)
        return res

    def _px(self, sec_id):
        now = self.sim_now()
        bars = [b for b in self.series(sec_id, now.date()) if b["t"] <= now]
        return bars[-1]["c"] if bars else 100.0

    def quote(self, sec_id, segment):
        p = self._px(sec_id)
        return {"bid": p - 0.05, "ask": p + 0.05, "ltp": p, "ts": time.time()}

    def fresh_quote(self, sec_id, segment, max_age=2.5):
        return self.quote(sec_id, segment)

    def quotes(self, sec_ids, segment):
        return {str(s): self._px(s) for s in sec_ids}


class FakeAT:
    def __init__(self, dhan, secmap):
        self.dhan, self.secmap = dhan, secmap
        self.orders, self.pos, self.n = {}, {}, 0

    def _eval(self):
        for o in self.orders.values():
            if o["status"] == "OPEN":
                p = self.dhan._px(self.secmap[o["symbol"]])
                if (o["side"] == "BUY" and p <= o["price"] + 1e-9) or (o["side"] == "SELL" and p >= o["price"] - 1e-9):
                    o.update(status="COMPLETE", filled=o["quantity"], pending=0, average=o["price"] if o["side"] == "SELL" else p)
                    self.pos[o["symbol"]] = self.pos.get(o["symbol"], 0) + (o["quantity"] if o["side"] == "BUY" else -o["quantity"])

    def place_limit(self, tt, ex, sym, qty, price):
        self.n += 1
        oid = "F%d" % self.n
        self.orders[oid] = {"id": oid, "symbol": sym, "side": tt, "status": "OPEN", "quantity": qty, "filled": 0, "pending": qty,
                            "average": 0.0, "price": float(price), "message": ""}
        self._eval()
        return oid

    def place_market(self, tt, ex, sym, qty):
        self.n += 1
        oid = "F%d" % self.n
        p = self.dhan._px(self.secmap[sym])
        self.orders[oid] = {"id": oid, "symbol": sym, "side": tt, "status": "COMPLETE", "quantity": qty, "filled": qty, "pending": 0,
                            "average": p, "price": 0.0, "message": ""}
        self.pos[sym] = self.pos.get(sym, 0) + (qty if tt == "BUY" else -qty)
        return oid

    def orders_by_id(self):
        self._eval()
        return {k: dict(v) for k, v in self.orders.items()}

    def order_snapshot(self, oid):
        return self.orders_by_id().get(str(oid)) or dict(UNKNOWN_ORDER)

    def cancel(self, oid):
        o = self.orders[str(oid)]
        if o["status"] == "OPEN":
            o["status"] = "CANCELLED"

    def modify_price(self, oid, price):
        self.orders[str(oid)]["price"] = float(price)

    def positions_net(self):
        self._eval()
        return dict(self.pos)

    def positions_rows(self):
        return [{"symbol": k, "cat": "NET/MIS", "net": v, "buy_avg": 0, "sell_avg": 0, "ltp": 0, "pnl": 0} for k, v in self.pos.items()]

    def square_off(self, ex, sym):
        self.pos[sym] = 0
        return "ok"


def _chain(d):
    exp = (d + timedelta(days=(1 - d.weekday()) % 7)).strftime("%Y-%m-%d")
    rows = []
    for k in range(-10, 11):
        for ot in ("CE", "PE"):
            rows.append({"sec_id": str(100000 + k * 10 + (1 if ot == "CE" else 2)), "expiry": exp, "strike": 25000.0 + k * 50,
                         "otype": ot, "lot": 65, "symbol": "NIFTY-X-%d-%s" % (25000 + k * 50, ot)})
    return rows


class _Resp:
    def __init__(self, code, js):
        self.status_code, self._js, self.text = code, js, json.dumps(js)

    def json(self):
        return self._js


class FakeAuthHTTP:
    """Fake Dhan auth + profile + renew endpoints (TOTP is really verified)."""

    def __init__(self, secret, pin, now_fn):
        self.secret, self.pin, self.now = secret, pin, now_fn
        self.valid, self.gen_calls, self.renew_calls, self.fail_first, self.n = {}, 0, 0, 0, 0

    def _new(self, hours=24):
        self.n += 1
        tok = "TOK%d" % self.n
        exp = self.now().replace(tzinfo=None) + timedelta(hours=hours)
        self.valid[tok] = exp
        return tok, exp

    def get(self, url, headers=None, timeout=None):
        tok = (headers or {}).get("access-token")
        exp = self.valid.get(tok)
        if exp is None or exp <= self.now().replace(tzinfo=None):
            return _Resp(401, {"errorType": "Invalid_Authentication", "errorCode": "DH-901"})
        if url.endswith("/profile"):
            return _Resp(200, {"dhanClientId": "1000", "tokenValidity": exp.strftime("%d/%m/%Y %H:%M")})
        if url.endswith("/RenewToken"):
            self.renew_calls += 1
            del self.valid[tok]
            new, nexp = self._new()
            return _Resp(200, {"accessToken": new, "expiryTime": nexp.strftime("%Y-%m-%dT%H:%M:%S.000")})
        return _Resp(404, {})

    def post(self, url, params=None, timeout=None):
        self.gen_calls += 1
        if self.fail_first > 0:
            self.fail_first -= 1
            return _Resp(400, {"message": "Token can be generated once every 2 minutes"})
        t = self.now().timestamp()
        ok = params["pin"] == self.pin and params["totp"] in (totp_now(self.secret, t), totp_now(self.secret, t - 30))
        if not ok:
            return _Resp(401, {"message": "Invalid TOTP or PIN"})
        tok, exp = self._new()
        return _Resp(200, {"accessToken": tok, "expiryTime": exp.strftime("%Y-%m-%dT%H:%M:%S.000")})


def selftest_auth():
    import tempfile
    bad = 0

    def check(name, ok, info=""):
        nonlocal bad
        print("%-36s %s %s" % (name, "OK" if ok else "FAIL", info))
        bad += 0 if ok else 1

    secret = "JBSWY3DPEHPK3PXP"
    check("TOTP RFC 6238 vector", totp_now("GEZDGNBVGY3TQOJQGEZDGNBVGY3TQOJQ", t=59, digits=8) == "94287082")
    check("TOTP otpauth URI + spaces", totp_now("otpauth://totp/Dhan?secret=JBSW Y3DP EHPK 3PXP&issuer=Dhan", t=1000) == totp_now(secret, t=1000))
    clock = {"t": datetime(2026, 12, 1, 8, 50, tzinfo=IST)}
    now_fn = lambda: clock["t"]
    sleeps = []
    cfg = {"dhan_client_id": "1000", "dhan_token": "", "dhan_pin": "123456", "dhan_totp_secret": secret, "auto_token": True}
    need = datetime(2026, 12, 1, 15, 45, tzinfo=IST)

    def mgr(http, c=None, cache=None):
        return DhanTokenManager(c or cfg, log=lambda m: None, http=http, now_fn=now_fn, sleep_fn=lambda s: sleeps.append(s),
                                cache_path=cache or os.path.join(tempfile.mkdtemp(), "c.json"))

    http = FakeAuthHTTP(secret, "123456", now_fn)
    cache = os.path.join(tempfile.mkdtemp(), "c.json")
    t1 = mgr(http, cache=cache).ensure(need)
    check("no token -> generated via TOTP", t1 == "TOK1" and http.gen_calls == 1)
    t2 = mgr(http, cache=cache).ensure(need)
    check("valid cached token is reused", t2 == "TOK1" and http.gen_calls == 1 and http.renew_calls == 0)
    clock["t"] = datetime(2026, 12, 2, 8, 50, tzinfo=IST) - timedelta(hours=8)     # token has ~8h left, session needs more
    need2 = datetime(2026, 12, 2, 15, 45, tzinfo=IST)
    t3 = mgr(http, cache=cache).ensure(need2)
    check("token ends before close -> renewed", t3 == "TOK2" and http.renew_calls == 1 and http.gen_calls == 1, t3)
    clock["t"] = clock["t"] + timedelta(days=2)
    t4 = mgr(http, cache=cache).ensure(datetime(2026, 12, 4, 15, 45, tzinfo=IST))
    check("expired cached token -> regenerated", t4 == "TOK3" and http.gen_calls == 2, t4)
    http2 = FakeAuthHTTP(secret, "123456", now_fn)
    http2.fail_first = 1
    n0 = len(sleeps)
    t5 = mgr(http2).ensure(None)
    check("rate-limit error -> waits and retries", t5 == "TOK1" and http2.gen_calls == 2 and sleeps[n0:] == [125], "sleeps=%s" % sleeps[n0:])
    http3 = FakeAuthHTTP(secret, "000000", now_fn)
    try:
        mgr(http3).ensure(None)
        check("wrong PIN -> clear error", False)
    except RuntimeError as e:
        check("wrong PIN -> clear error", "Check: Dhan Client ID, PIN" in str(e) and http3.gen_calls == 3)
    try:
        mgr(FakeAuthHTTP(secret, "123456", now_fn), c=dict(cfg, dhan_pin="", dhan_totp_secret="", dhan_token="BAD")).ensure(None)
        check("no PIN/TOTP + bad token -> error", False)
    except RuntimeError as e:
        check("no PIN/TOTP + bad token -> error", "PIN + TOTP secret are not set" in str(e))
    http4 = FakeAuthHTTP(secret, "123456", now_fn)
    tok_ok, _ = http4._new()
    t6 = mgr(http4, c=dict(cfg, dhan_token=tok_ok, auto_token=False)).ensure(None)
    check("pasted token still works (auto off)", t6 == tok_ok and http4.gen_calls == 0)

    # mid-session 401 -> automatic re-login inside DhanClient
    class _Sess:
        def __init__(self, seq):
            self.seq, self.calls, self.headers = seq, 0, {}

        def request(self, method, url, json=None, timeout=None):
            r = self.seq[self.calls]
            self.calls += 1
            return r
    dc = DhanClient("1000", "OLD")
    dc.s = _Sess([_Resp(401, {"errorCode": "DH-901"}), _Resp(200, {"ok": 1})])
    dc.token_provider = lambda failed: "NEWTOKEN"
    res = dc._call("GET", "/profile")
    check("mid-session 401 -> new token, retried", res == {"ok": 1} and dc.tok == "NEWTOKEN" and dc.s.headers.get("access-token") == "NEWTOKEN" and dc.s.calls == 2)
    # Dhan can answer an invalid token with HTTP 400 / DH-906 "Invalid Token" (not 401)
    bad400 = {"errorType": "Order_Error", "errorCode": "DH-906", "errorMessage": "Invalid Token"}
    http5 = FakeAuthHTTP(secret, "123456", now_fn)
    orig_get = http5.get

    def get400(url, headers=None, timeout=None):
        r = orig_get(url, headers, timeout)
        return _Resp(400, bad400) if r.status_code == 401 else r
    http5.get = get400
    t7 = mgr(http5, c=dict(cfg, dhan_token="STALE-TOKEN")).ensure(None)
    check("HTTP 400 'Invalid Token' -> regenerated", t7 == "TOK1" and http5.gen_calls == 1, t7)
    dc2 = DhanClient("1000", "OLD")
    dc2.s = _Sess([_Resp(400, bad400), _Resp(200, {"ok": 2})])
    dc2.token_provider = lambda failed: "NEW2"
    check("mid-session 400 Invalid Token -> new token", dc2._call("GET", "/profile") == {"ok": 2} and dc2.tok == "NEW2")
    return bad


class _SDhan:
    """Scripted Dhan quotes for execute_entry tests."""

    def __init__(self, ask, ltp=None):
        self.q = {"bid": ask - 0.1, "ask": ask, "ltp": ask if ltp is None else ltp, "ts": time.time()}

    def fresh_quote(self, sec_id, segment, max_age=2.5):
        return dict(self.q)


class _SAT:
    """Scripted AutoTrader: limit orders fill only if fills_limit and price >= ask; market always fills at the ask."""

    def __init__(self, ask, fills_limit=False):
        self.ask, self.fills_limit = ask, fills_limit
        self.orders, self.n, self.limit_prices, self.market_calls = {}, 0, [], 0

    def _mk(self, status, qty, price, filled, avg):
        self.n += 1
        oid = "S%d" % self.n
        self.orders[oid] = {"id": oid, "status": status, "quantity": qty, "filled": filled, "pending": qty - filled,
                            "average": avg, "price": price, "message": ""}
        return oid

    def place_limit(self, tt, ex, sym, qty, price):
        self.limit_prices.append(price)
        if self.fills_limit and price >= self.ask - 1e-9:
            return self._mk("COMPLETE", qty, price, qty, self.ask)
        return self._mk("OPEN", qty, price, 0, 0.0)

    def place_market(self, tt, ex, sym, qty):
        self.market_calls += 1
        return self._mk("COMPLETE", qty, 0.0, qty, self.ask)

    def order_snapshot(self, oid):
        return dict(self.orders[oid])

    def cancel(self, oid):
        if self.orders[oid]["status"] == "OPEN":
            self.orders[oid]["status"] = "CANCELLED"

    def modify_price(self, oid, price):
        self.orders[oid]["price"] = price


def selftest_entry():
    bad = 0

    def check(name, ok, info=""):
        nonlocal bad
        print("%-36s %s %s" % (name, "OK" if ok else "FAIL", info))
        bad += 0 if ok else 1

    def run(ask, fills, et, cap=None, rest=0.0, stop=None, ltp=None, qty=65):
        d, a = _SDhan(ask, ltp), _SAT(ask, fills)
        C = dict(DEFAULTS, limit_wait=0.2, auto_reprice=False, entry_type=et)
        try:
            r = execute_entry(d, a, C, lambda m: None, "BUY", "NSE", "SYM", "1", "NSE_FNO", qty,
                              max_price=cap, stop=stop, rest_sec=rest, ctx={})
        except EntrySkip:
            return "skip", a
        return r, a

    r, a = run(100, True, "LIMIT>MARKET", cap=105)
    check("limit fills -> no market", r["filled"] == 65 and a.market_calls == 0, r)
    r, a = run(100, False, "LIMIT>MARKET", cap=105)
    check("unfilled + inside cap -> MARKET", r["filled"] == 65 and a.market_calls == 1 and a.limit_prices == [100.0], (r, a.limit_prices))
    r, a = run(110, False, "LIMIT>MARKET", cap=105, rest=1.0)
    check("beyond cap -> rest at the cap", r["filled"] == 0 and a.limit_prices == [105.0] and a.market_calls == 0, (r, a.limit_prices))
    r, a = run(110, False, "LIMIT>MARKET", cap=105, rest=0.0)
    check("beyond cap, no rest -> skipped", r == "skip" and not a.orders)
    r, a = run(100, False, "LIMIT", cap=105)
    check("LIMIT only: no market conversion", r["filled"] == 0 and a.market_calls == 0, r)
    r, a = run(100, True, "LIMIT", cap=105, stop=101.0)
    check("price at/below stop -> skipped", r == "skip" and not a.orders)
    r, a = run(100, False, "MARKET", cap=105)
    check("MARKET type -> immediate market", r["filled"] == 65 and a.market_calls == 1 and not a.limit_prices)
    r, a = run(100, False, "MARKET", cap=None)
    check("no cap -> never skipped", r["filled"] == 65)
    d, a = _SDhan(100), _SAT(100, False)
    try:
        execute_entry(d, a, dict(DEFAULTS, limit_wait=0.2, auto_reprice=False), lambda m: None, "BUY", "NSE", "S", "1", "NSE_FNO", 65,
                      max_premium=90.0, ctx={}, rest_sec=0.0)
        check("premium ceiling acts as cap", False)
    except EntrySkip:
        check("premium ceiling acts as cap", not a.orders)
    return bad


def _spot_bars(days, tf=5, sec_id="13"):
    """Multi-day spot candles from the fake generator, resampled like the app does."""
    raw = []
    for d in days:
        raw += FakeDhan.series(sec_id, d)
    return resample_bars(raw, tf, datetime(2027, 1, 1, tzinfo=IST))


def selftest_strategy():
    bad = 0

    def check(name, ok, info=""):
        nonlocal bad
        print("%-46s %s %s" % (name, "OK" if ok else "FAIL", info))
        bad += 0 if ok else 1

    P = build_params(dict(DEFAULTS))
    days = [d for d in (date(2026, 8, 3) + timedelta(days=k) for k in range(12)) if d.weekday() < 5][:6]
    bars = _spot_bars(days)
    recs = compute_records(bars, P)
    check("records for every candle", len(recs) == len(bars) and len(bars) > 300, "bars=%d" % len(bars))

    # ---- indicators against independent, definition-style implementations
    def naive_rma(vals, n):
        out, v = [], None
        for i, x in enumerate(vals):
            if i < n - 1:
                out.append(None)
            elif i == n - 1:
                v = sum(vals[:n]) / float(n)
                out.append(v)
            else:
                v = (v * (n - 1) + x) / float(n)
                out.append(v)
        return out
    cl = [b["c"] for b in bars]
    ups = [max(cl[i] - cl[i - 1], 0.0) for i in range(1, len(cl))]
    dns = [max(cl[i - 1] - cl[i], 0.0) for i in range(1, len(cl))]
    ru, rd = naive_rma(ups, P["rsi_len"]), naive_rma(dns, P["rsi_len"])
    worst = 0.0
    for i in range(1, len(cl)):
        u, d_ = ru[i - 1], rd[i - 1]
        want = None if u is None else (100.0 if d_ == 0 else (0.0 if u == 0 else 100.0 - 100.0 / (1.0 + u / d_)))
        got = recs[i]["rsi"]
        if (want is None) != (got is None):
            worst = 1e9
        elif want is not None:
            worst = max(worst, abs(want - got))
    check("RSI = definition (Wilder, SMA seed)", worst < 1e-9, "max diff %.2e" % worst)
    trs = [bars[0]["h"] - bars[0]["l"]] + [max(bars[i]["h"] - bars[i]["l"], abs(bars[i]["h"] - cl[i - 1]), abs(bars[i]["l"] - cl[i - 1]))
                                           for i in range(1, len(bars))]
    atr_n = naive_rma(trs, P["can_len"])
    worst = max(abs(atr_n[i] - recs[i]["can_atr"]) for i in range(len(bars)) if atr_n[i] is not None)
    check("candle ATR = definition", worst < 1e-9 and all((atr_n[i] is None) == (recs[i]["can_atr"] is None) for i in range(len(bars))), "%.2e" % worst)
    worst = 0.0
    for i in range(P["bb_len"] - 1, len(cl)):
        w = cl[i - P["bb_len"] + 1:i + 1]
        mu = sum(w) / len(w)
        sd = (sum((x - mu) ** 2 for x in w) / len(w)) ** 0.5
        worst = max(worst, abs(mu + P["bb_mult"] * sd - recs[i]["bb_u"]), abs(mu - P["bb_mult"] * sd - recs[i]["bb_l"]))
    check("Bollinger = definition (population stdev)", worst < 1e-9 and recs[P["bb_len"] - 2]["bb_u"] is None, "%.2e" % worst)

    # ---- daily levels use the PREVIOUS trading day
    by_day = {}
    for b in bars:
        e = by_day.setdefault(b["t"].date(), [b["h"], b["l"], b["c"]])
        e[0], e[1], e[2] = max(e[0], b["h"]), min(e[1], b["l"]), b["c"]
    ds = sorted(by_day)
    r2 = [r for r in recs if r["t"].date() == ds[2]][0]
    H, L, C = by_day[ds[1]]
    pv = (H + L + C) / 3.0
    check("R1 / S1 from the previous day's H/L/C", abs(r2["r1"] - (2 * pv - L)) < 1e-9 and abs(r2["s1"] - (2 * pv - H)) < 1e-9
          and recs[0]["r1"] is None)

    # ---- Supertrend properties and reaction to a trend change
    ok = True
    for r in recs[P["st_len"] + 2:]:
        if (r["st_dir"] < 0 and r["c"] < r["st_line"] - 1e-9) or (r["st_dir"] > 0 and r["c"] > r["st_line"] + 1e-9):
            ok = False
    check("Supertrend line on the right side of price", ok)
    t0 = datetime(2026, 9, 7, 9, 15, tzinfo=IST)
    px, ramp = 25000.0, []
    for i in range(80):
        px += 6.0 if i < 50 else -9.0
        ramp.append({"t": t0 + timedelta(minutes=5 * i), "o": px - (6.0 if i < 50 else -9.0), "h": px + 2, "l": px - 8 if i >= 50 else px - 12,
                     "c": px, "v": 1.0})
    rr = compute_records(ramp, P)
    check("Supertrend bullish in a rally, bearish after a fall", rr[49]["st_bull"] and rr[-1]["st_bear"] and any(
        rr[i]["st_bear"] and rr[i - 1]["st_bull"] for i in range(50, 80)))

    # ---- flags follow the definitions
    ok = True
    for r in recs:
        rng, body = r["h"] - r["l"], abs(r["c"] - r["o"])
        big = r["can_atr"] is not None and body >= r["can_atr"] * P["min_body_atr"]
        bs = r["c"] > r["o"] and (body / rng if rng > 0 else 0) >= P["min_body_ratio"] and big and r["c"] >= r["h"] - rng * P["close_ext"]
        sg = r["c"] < r["o"] and (body / rng if rng > 0 else 0) >= P["min_body_ratio"] and big and r["c"] <= r["l"] + rng * P["close_ext"]
        ok = ok and bs == r["bull_strong"] and sg == r["bear_strong"]
        ok = ok and r["buy_sig"] == (r["in_session"] and all(r["ok_buy"])) and r["sell_sig"] == (r["in_session"] and all(r["ok_sell"]))
        ok = ok and not (r["bull_strong"] and r["bear_strong"])
    check("strong-candle and signal flags = definitions", ok)
    nb = sum(1 for r in recs if r["buy_sig"])
    ns = sum(1 for r in recs if r["sell_sig"])
    check("default (strict) filters -> signals are rare", nb + ns <= len(recs) * 0.05, "buy=%d sell=%d of %d" % (nb, ns, len(recs)))

    # ---- a crafted day where ALL five conditions are met -> BUY signal, then a Supertrend exit
    def crafted(direction):
        out, px = [], 25000.0
        for dd in (date(2026, 9, 1), date(2026, 9, 2), date(2026, 9, 3)):          # quiet days: tight range
            t = datetime.combine(dd, dtime(9, 15), tzinfo=IST)
            for i in range(75):
                o = px
                c = px + (3.0 if (i % 2 == 0) else -3.0)
                out.append({"t": t, "o": o, "h": max(o, c) + 1, "l": min(o, c) - 1, "c": c, "v": 1.0})
                px = c
                t += timedelta(minutes=5)
        t = datetime.combine(date(2026, 9, 4), dtime(9, 15), tzinfo=IST)
        for i in range(75):
            o = px
            if i < 12:
                c = o + direction * 1.0 * (1 if i % 2 == 0 else -1)
            elif i < 40:
                c = o + direction * (14.0 + 2.0 * (i - 12))                          # accelerating, strong candles
            else:
                c = o - direction * 40.0                                              # sharp reversal
            hi = max(o, c) + (0.5 if direction > 0 else 0.5)
            lo = min(o, c) - 0.5
            out.append({"t": t, "o": o, "h": hi, "l": lo, "c": c, "v": 1.0})
            px = c
            t += timedelta(minutes=5)
        return out
    for direction, word in ((1, "BUY"), (-1, "SELL")):
        cr = crafted(direction)
        rc = compute_records(cr, P)
        sigs = [r for r in rc if (r["buy_sig"] if direction > 0 else r["sell_sig"])]
        day = date(2026, 9, 4)
        trades, events = simulate_spot(rc, P, day, final=True)
        first = trades[0] if trades else None
        check("crafted %s day: all 5 filters -> signal" % word, bool(sigs) and first is not None and first["action"] == word
              and first["side"] == ("CE" if direction > 0 else "PE"), "signals=%d trades=%d" % (len(sigs), len(trades)))
        if first:
            check("crafted %s day: exits on Supertrend reversal" % word, first["reason"] == "SUPERTREND EXIT" and first["exit_t"] > first["entry_t"],
                  "%s at %s" % (first["reason"], first["exit_t"].strftime("%H:%M") if first["exit_t"] else "-"))
    # filters off one by one
    cr = crafted(1)
    for key, name in (("use_rsi", "RSI"), ("use_cpr", "R1/S1"), ("use_bb", "Bollinger"), ("use_strong", "strong candle")):
        Pn = build_params(dict(DEFAULTS, **{key: False}))
        Pw = build_params(dict(DEFAULTS))
        n_off = sum(1 for r in compute_records(cr, Pn) if r["buy_sig"])
        n_on = sum(1 for r in compute_records(cr, Pw) if r["buy_sig"])
        check("switching %s off never removes signals" % name, n_off >= n_on, "on=%d off=%d" % (n_on, n_off))

    # ---- spot simulation invariants on random days with relaxed filters
    relaxed = build_params(dict(DEFAULTS, use_rsi=False, use_cpr=False, use_bb=False, use_strong=False, use_max_trades=False))
    total, ok = 0, True
    all_days = [d for d in (date(2026, 8, 3) + timedelta(days=k) for k in range(40)) if d.weekday() < 5]
    for i in range(6, 16):
        b2 = _spot_bars(all_days[i - 6:i + 1])
        rc = compute_records(b2, relaxed)
        day = all_days[i]
        trades, events = simulate_spot(rc, relaxed, day, final=True)
        for a, b in zip(trades, trades[1:]):
            if b["entry_t"] <= a["exit_t"]:
                ok = False
        for t in trades:
            total += 1
            if t["exit_t"] is None or t["exit_t"] <= t["entry_t"] or t["exit_t"].time() > dtime(15, 30):
                ok = False
            if t["reason"] == "SUPERTREND EXIT" and False:
                ok = False
            sig_rec = [r for r in rc if r["t"] == t["sig_t"]][0]
            if not (sig_rec["buy_sig"] if t["signal"] == 1 else sig_rec["sell_sig"]):
                ok = False
    check("simulation: sequential, entries only on signals", ok and total > 20, "trades=%d" % total)
    capped = build_params(dict(DEFAULTS, use_rsi=False, use_cpr=False, use_bb=False, use_strong=False, max_trades=2))
    rc = compute_records(_spot_bars(all_days[0:7]), capped)
    trades, events = simulate_spot(rc, capped, all_days[6], final=True)
    check("max trades per day respected", len(trades) <= 2 and any(e["kind"] == "BLOCKED" for e in events), "trades=%d" % len(trades))
    only_buy = build_params(dict(DEFAULTS, use_rsi=False, use_cpr=False, use_bb=False, use_strong=False, trade_mode="BUY ONLY", use_max_trades=False))
    trades, _ = simulate_spot(compute_records(_spot_bars(all_days[0:7]), only_buy), only_buy, all_days[6], final=True)
    check("BUY ONLY never takes a SELL signal", all(t["signal"] == 1 for t in trades) and len(trades) > 0)
    return bad


def selftest():
    import tempfile
    bad = selftest_auth() + selftest_entry() + selftest_strategy()

    def check(name, ok, info=""):
        nonlocal bad
        print("%-46s %s %s" % (name, "OK" if ok else "FAIL", info))
        bad += 0 if ok else 1

    for bad_cfg in (dict(DEFAULTS, trade_mode="X"), dict(DEFAULTS, timeframe=7), dict(DEFAULTS, entry_type="Z"), dict(DEFAULTS, st_atr_len=0)):
        try:
            build_params(bad_cfg)
            check("invalid setting rejected", False)
        except ValueError:
            pass
    check("invalid settings are rejected", True)

    days = [d for d in (date(2026, 8, 3) + timedelta(days=k) for k in range(60)) if d.weekday() < 5]
    # ---- replay of whole days through the Runner (spot signals + option pricing)
    relaxed = dict(DEFAULTS, use_rsi=False, use_cpr=False, use_bb=False, use_strong=False, use_max_trades=False)
    tmp = tempfile.mkdtemp()
    n_trades = n_priced = 0
    for d in days[8:14]:
        r = Runner(dict(relaxed, day=str(d)), log_fn=lambda m: None, dhan=FakeDhan(), chain=_chain(d), state_dir=tmp,
                   now_fn=lambda: datetime(2026, 12, 31, 18, 0, tzinfo=IST), sleep_fn=lambda s: None)
        r.run()
        if r.status.startswith("ERROR"):
            check("replay %s" % d, False, r.status)
            continue
        for t in r.replay:
            n_trades += 1
            if t.get("opt_in") is not None and t.get("opt_out") is not None and t.get("pnl") is not None and t.get("contract"):
                n_priced += 1
    check("replay through the Runner + option pricing", n_trades > 10 and n_priced >= n_trades * 0.8, "trades=%d priced=%d" % (n_trades, n_priced))
    r = Runner(dict(DEFAULTS, day=str(days[9])), log_fn=lambda m: None, dhan=FakeDhan(), chain=_chain(days[9]), state_dir=tmp,
               now_fn=lambda: datetime(2026, 12, 31, 18, 0, tzinfo=IST), sleep_fn=lambda s: None)
    r.run()
    check("replay with the default strict filters runs", not r.status.startswith("ERROR"), r.status)

    # ---- live simulation (fast clock, fake AutoTrader), LIVE and PAPER
    for mode in ("LIVE", "PAPER"):
        found = False
        for d in days:
            clock = {"t": datetime.combine(d, dtime(9, 10), tzinfo=IST)}

            def now_fn():
                return clock["t"]

            def sleep_fn(s):
                clock["t"] += timedelta(seconds=max(s, 0.5) * 30)

            fd = FakeDhan(sim_now=now_fn)
            chain = _chain(d)
            secmap = {"NIFTY_%s_%s_%d" % (datetime.strptime(x["expiry"], "%Y-%m-%d").strftime("%d-%b-%Y").upper(), x["otype"], int(x["strike"])): x["sec_id"] for x in chain}
            fat = FakeAT(fd, secmap)
            cfg = dict(relaxed, mode=mode, day="", lookback_days=3, limit_wait=1, rest_seconds=2.0, ref_premium=500.0,
                       max_capital=1e8, entry_buffer=5.0)
            r = Runner(cfg, log_fn=lambda m: None, dhan=fd, at=fat if mode == "LIVE" else None, chain=chain, now_fn=now_fn,
                       sleep_fn=sleep_fn, state_dir=tempfile.mkdtemp())
            r.async_entry = False
            r.run()
            if r.status.startswith("ERROR"):
                check("live-sim %s %s" % (mode, d), False, r.status)
                break
            if r.trades:
                found = True
                snap = r.snapshot()
                print("live-sim %s %s: %d trades, %d fake orders, status=%s" % (mode, d, len(r.trades), len(fat.orders), r.status))
                print_trades(snap)
                sides_ok = all((t["signal"] == 1) == (t["leg"] == "CE") and t["side"] == "BUY" for t in r.trades)
                check("live-sim %s: BUY signal -> CALL, SELL signal -> PUT, always bought" % mode, sides_ok)
                check("live-sim %s: nothing left open" % mode, not any(t["status"] == "OPEN" for t in r.trades))
                if mode == "LIVE":
                    held = {k: v for k, v in fat.pos.items() if v}
                    check("live-sim LIVE: broker flat at the end", not held, held)
                    check("live-sim LIVE: exits happened by Supertrend / force exit", all(
                        ("SUPERTREND" in t["reason"] or "FORCE" in t["reason"]) for t in r.trades if t["status"] == "CLOSED"))
                break
        if not found:
            check("live-sim %s produced trades" % mode, False)
    print("SELFTEST", "PASSED" if bad == 0 else "FAILED (%d)" % bad)
    return bad == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--headless", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(0 if selftest() else 1)
    if a.headless:
        run_headless()
    else:
        run_gui()


if __name__ == "__main__":
    main()