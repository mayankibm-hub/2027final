#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""MAYANK NIFTY VWAP PULLBACK REVERSAL
=================================

Python conversion of the supplied Pine v5 strategy:
"NIFTY VWAP Band Pullback Reversal - Option Buying (R-multiple)
 [FIXED SL + PROFIT LOCK TRAIL + CE/PE]".

STRATEGY / EXECUTION SPLIT
--------------------------
* NIFTY spot is the signal chart; the ATM CE and PE are locked at market open.
* Bullish NIFTY spot signals route to the locked ATM CE; bearish signals route to
  the locked ATM PE. Each chart has an independent BUY / SELL action selected by
  the CE / PE combination dropdown. Both chart positions can be open together.
* PAPER, REPLAY and LIVE execution use the existing Dhan data/login and
  AutoTrader order-routing framework. Set Max open positions to 2 or more to
  permit CE and PE positions to overlap.

PINE INPUTS PORTED
------------------
R multiple, min/max risk, Band/VWAP/Signal Candle stop basis, fixed stop
(priority), Touch/Close initial stop trigger, profit-lock activation and
trailing distance, Touch/Close trailing basis, VWAP band multiplier, reversal
candle type, band-touch lookback, pending-entry validity, invalidation close,
CE/PE enable switches, max trades/day, entry session and square-off time.

LIVE SAFETY
-----------
There is NO broker-side stop order. This program supervises the selected locked
ATM option candles and sends an option square-off through AutoTrader when that
option-chart SL, target, trailing stop or time exit is reached. Keep the program, internet and
market data running while a LIVE position is open. Verify in PAPER / REPLAY
before enabling LIVE. Credentials should be protected; do not share API keys,
PINs, TOTP secrets or access tokens.

Install: pip install requests AutoTrader-Web-API-Stocks-Developer
Run:     python mayank_nifty_vwap_autotrader.py
         python mayank_nifty_vwap_autotrader.py --headless
         python mayank_nifty_vwap_autotrader.py --selftest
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
CONFIG_FILE = os.path.join(APP_DIR, "orb_config.json")
IST = timezone(timedelta(hours=5, minutes=30))

INDEXES = {  # name: (index security id, root, exchange, index segment, option segment)
    "NIFTY 50": ("13", "NIFTY", "NSE", "IDX_I", "NSE_FNO"),
    "NIFTY BANK": ("25", "BANKNIFTY", "NSE", "IDX_I", "NSE_FNO"),
    "SENSEX": ("51", "SENSEX", "BSE", "IDX_B", "BSE_FNO"),
}

DEFAULTS = {
    "dhan_client_id": "", "dhan_token": "", "dhan_pin": "", "dhan_totp_secret": "", "auto_token": True,
    "at_api_key": "", "at_account": "", "remember": True,
     "index": "NIFTY 50", "mode": "PAPER", "expiry_selection": "Near Expiry", "trade_mode": "BOTH", "option_action": "BUY", "chart_combo": "CE BUY + PE BUY", "timeframe": 5,
    "lots": 1, "lot_size": 0, "max_capital": 20000.0, "ref_premium": 250.0, "max_open": 2,
    "trade_ce": True, "trade_pe": True, "limit_scope": "TOTAL",
    "orb_bars": 4, "rr": 2.0, "use_max_trades": True, "max_trades": 3,
    "use_orb_target": False, "orb_target": "100%", "show_50": True, "show_100": True,
    "entry_start": "09:15", "last_entry": "14:00", "force_exit": "15:15",
     "use_orb_mid_sl": True, "use_original_sl": True, "use_fixed_sl": False, "fixed_sl_points": 20.0,
    "use_trailing_sl": True, "trail_activation": 15.0, "trail_distance": 15.0, "stop_basis": "Candle Touch Basis",
    "use_max_hold": True, "max_hold_bars": 20,
    "use_pro_filters": True, "atr_length": 14, "atr_mult": 0.5, "use_2bar": True, "trend_ma_len": 50,
    "entry_buffer": 1.0, "limit_wait": 3, "max_slip": 2.0, "price_tick": 0.05,
    "auto_reprice": True, "fallback": True, "slippage": 0.0,
    "lock_time": "09:16:05", "refresh_sec": 5, "lookback_days": 5, "max_daily_loss": 0.0, "day": "",
    # NIFTY VWAP Band Pullback Reversal inputs (all signal levels are INDEX points)
    "r_mult": 2.0, "min_risk": 5.0, "max_risk": 60.0, "option_sl_points": 20.0,
    "use_stop_basis": True, "sl_basis": "Band", "sl_trigger": "Touch",
    "use_fixed_sl": True, "fixed_sl_points": 20.0,
    "use_profit_trail": True, "trail_activation": 50.0, "trail_distance": 15.0,
    "trail_trigger": "Close", "band_mult": 1.0,
    "rev_type": "Any (Bullish / Hammer / Engulfing)", "touch_lb": 1,
    "valid_bars": 3, "disarm_break": True,
    "entry_start": "09:25", "last_entry": "14:45", "force_exit": "15:15",
    "sq_hour": 15, "sq_min": 15,
}
SECRET_KEYS = ("dhan_client_id", "dhan_token", "dhan_pin", "dhan_totp_secret", "at_api_key", "at_account")
TOKEN_CACHE = os.path.join(APP_DIR, "orb_token_cache.json")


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
        self._last_quote = 0.0
        self.token_provider = None      # callable(failed_token) -> new token (auto re-login)

    def set_token(self, tok):
        self.tok = str(tok).strip()
        self.s.headers["access-token"] = self.tok

    def _call(self, method, path, body=None, tries=3):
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
            if r.status_code in (401, 403) and self.token_provider and not refreshed:
                refreshed = True
                try:
                    self.set_token(self.token_provider(self.tok))
                except Exception as e:
                    raise RuntimeError("Dhan token rejected and automatic re-login failed: %s" % e)
                continue
            if r.status_code == 429 or r.status_code >= 500:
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

    def quote(self, sec_id, segment):
        js = self._call("POST", "/marketfeed/quote", {segment: [int(sec_id)]})
        block = (js.get("data") or {}).get(segment) or {}
        item = block.get(str(sec_id)) or block.get(int(sec_id))
        if not item:
            raise RuntimeError("Dhan quote missing security %s" % sec_id)
        depth = item.get("depth") or {}
        buys, sells = depth.get("buy") or [], depth.get("sell") or []
        ltp = float(item.get("last_price") or item.get("ltp") or 0)
        bid = float((buys[0] or {}).get("price") or 0) if buys else 0.0
        ask = float((sells[0] or {}).get("price") or 0) if sells else 0.0
        bid, ask = bid or ltp, ask or ltp
        if ltp <= 0:
            raise RuntimeError("Dhan returned invalid LTP for %s" % sec_id)
        return {"bid": bid, "ask": ask, "ltp": ltp}

    def quotes(self, sec_ids, segment):
        gap = time.time() - self._last_quote
        if gap < 1.05:
            time.sleep(1.05 - gap)
        js = self._call("POST", "/marketfeed/quote", {segment: [int(x) for x in sec_ids]})
        self._last_quote = time.time()
        block = (js.get("data") or {}).get(segment) or {}
        out = {}
        for sid in sec_ids:
            item = block.get(str(sid)) or block.get(int(sid))
            if item:
                ltp = float(item.get("last_price") or item.get("ltp") or 0)
                if ltp > 0:
                    out[str(sid)] = ltp
        return out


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
        if r.status_code in (401, 403):
            raise TokenInvalid("HTTP %s" % r.status_code)
        if r.status_code != 200:
            raise RuntimeError("Dhan profile HTTP %s: %s" % (r.status_code, str(r.text)[:200]))
        try:
            js = r.json()
        except ValueError:
            raise RuntimeError("Dhan profile returned non-JSON")
        if isinstance(js, dict) and js.get("errorCode") in ("DH-901", "DH-902") or (isinstance(js, dict) and js.get("errorType") == "Invalid_Authentication"):
            raise TokenInvalid(str(js.get("errorMessage", "invalid token")))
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
    mode = str(expiry_selection or "Near Expiry").strip()
    if mode not in ("Near Expiry", "Next Expiry"):
        raise ValueError("Expiry selection must be Near Expiry or Next Expiry")
    exp_index = 0 if mode == "Near Expiry" else 1
    if len(exps) <= exp_index:
        raise RuntimeError("Next Expiry selected, but only one eligible expiry (%s) is available" % exps[0])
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
# NIFTY VWAP BAND PULLBACK REVERSAL strategy (converted from supplied Pine v5)
# All entry / stop / target / trailing levels are NIFTY INDEX points.
# CE/PE option premiums are used only for actual option order fills and P&L.
# =============================================================================
def build_params(c):
    tf = int(c.get("timeframe", 3))
    if tf not in (1, 3, 5, 10, 15):
        raise ValueError("Timeframe must be 1, 3, 5, 10 or 15")
    if float(c.get("r_mult", 2.0)) < 0.5:
        raise ValueError("R multiple must be at least 0.5")
    combo = str(c.get("chart_combo", "CE BUY + PE BUY")).upper()
    allowed_combos = ("CE BUY + PE BUY", "CE BUY + PE SELL", "CE SELL + PE BUY", "CE SELL + PE SELL")
    if combo not in allowed_combos:
        raise ValueError("Select a valid CE / PE action combination")
    if float(c.get("option_sl_points", 20.0)) <= 0:
        raise ValueError("Option premium stop-loss points must be greater than zero")
    if str(c.get("trade_mode", "BOTH")).upper() not in ("BUY ONLY", "SELL ONLY", "BOTH"):
        raise ValueError("Signal direction must be BUY ONLY, SELL ONLY or BOTH")
    if float(c.get("min_risk", 5.0)) < 0 or float(c.get("max_risk", 60.0)) < 0:
        raise ValueError("Risk limits cannot be negative")
    if c.get("use_fixed_sl") and float(c.get("fixed_sl_points", 20.0)) <= 0:
        raise ValueError("Fixed stop-loss points must be greater than zero")
    if c.get("use_profit_trail") and (float(c.get("trail_activation", 50)) <= 0 or float(c.get("trail_distance", 15)) <= 0):
        raise ValueError("Trail activation and distance must be positive")
    # A fixed stop is self-contained: do not require or validate a VWAP/Band/
    # Signal Candle basis while fixed SL is enabled. The selected basis is
    # required only when fixed SL is OFF and the user enables selected basis.
    if (not c.get("use_fixed_sl", True)) and c.get("use_stop_basis", True):
        if c.get("sl_basis") not in ("Band", "VWAP", "Signal Candle"):
            raise ValueError("When Fixed SL is OFF, select Band, VWAP or Signal Candle stop basis")
    if c.get("sl_trigger", "Touch") not in ("Touch", "Close"):
        raise ValueError("Stop Loss Trigger must be Touch or Close")
    if c.get("trail_trigger", "Close") not in ("Touch", "Close"):
        raise ValueError("Profit Trail Trigger must be Touch or Close")
    if c.get("rev_type") not in ("Any (Bullish / Hammer / Engulfing)", "Hammer / Pin Bar only", "Engulfing only"):
        raise ValueError("Invalid reversal candle type")
    if int(c.get("touch_lb", 1)) < 0 or int(c.get("touch_lb", 1)) > 5:
        raise ValueError("Touch lookback must be 0 to 5")
    if int(c.get("valid_bars", 3)) < 1 or int(c.get("valid_bars", 3)) > 20:
        raise ValueError("Entry order validity must be 1 to 20 bars")
    if int(c.get("max_trades", 3)) < 1:
        raise ValueError("Max trades per day must be at least 1")
    if int(c.get("max_open", 1)) < 1:
        raise ValueError("Max open positions must be at least 1")
    return {
        "tf": tf, "r_mult": float(c.get("r_mult", 2.0)),
        "min_risk": float(c.get("min_risk", 5.0)), "max_risk": float(c.get("max_risk", 60.0)),
        # Fixed SL overrides all structural stop bases. When fixed SL is ON,
        # use_stop_basis is forced off internally, so no basis selection is needed.
        "use_stop_basis": bool(c.get("use_stop_basis", True)) and not bool(c.get("use_fixed_sl", True)),
        "sl_basis": c.get("sl_basis", "Band"),
        "sl_trigger": c.get("sl_trigger", "Touch"),
        "use_fixed_sl": bool(c.get("use_fixed_sl", True)), "fixed_sl_points": float(c.get("fixed_sl_points", 20.0)),
        "use_profit_trail": bool(c.get("use_profit_trail", True)),
        "trail_activation": float(c.get("trail_activation", 50.0)),
        "trail_distance": float(c.get("trail_distance", 15.0)),
        "trail_trigger": c.get("trail_trigger", "Close"),
        "band_mult": float(c.get("band_mult", 1.0)), "rev_type": c.get("rev_type"),
        "touch_lb": int(c.get("touch_lb", 1)), "valid_bars": int(c.get("valid_bars", 3)),
        "disarm_break": bool(c.get("disarm_break", True)),
        # Each locked option chart has its own independent action.
        "trade_mode": str(c.get("trade_mode", "BOTH")).upper(),
        "chart_combo": combo,
        "ce_action": "BUY" if "CE BUY" in combo else "SELL",
        "pe_action": "BUY" if "PE BUY" in combo else "SELL",
        "option_action": str(c.get("option_action", "BUY")).upper(),
        "trade_ce": str(c.get("trade_mode", "BOTH")).upper() in ("BUY ONLY", "BOTH"),
        "trade_pe": str(c.get("trade_mode", "BOTH")).upper() in ("SELL ONLY", "BOTH"),
        "option_sl_points": float(c.get("option_sl_points", 20.0)),
        "max_trades": int(c.get("max_trades", 3)),
        "start_min": hhmm(c.get("entry_start", "09:25")),
        "last_min": hhmm(c.get("last_entry", "14:45")),
        "force_min": hhmm(c.get("force_exit", "15:15")),
        "sq_minute": int(c.get("sq_hour", 15)) * 60 + int(c.get("sq_min", 15)),
        "max_open": int(c.get("max_open", 1)),
        "ref_premium": float(c.get("ref_premium", 250.0)),
        "max_capital": float(c.get("max_capital", 20000.0)),
    }


def compute_records(bars, P):
    """Pine-equivalent VWAP/band + reversal setup records on the supplied chart candles."""
    recs = []
    day = None
    sum_pv = sum_v = sum_p2v = 0.0
    armed_l = armed_s = False
    last_touch_l = last_touch_s = None
    pend_l_until = pend_s_until = None
    prev = None
    for i, b in enumerate(bars):
        d = b["t"].date()
        if d != day:
            day = d
            sum_pv = sum_v = sum_p2v = 0.0
            armed_l = armed_s = False
            last_touch_l = last_touch_s = None
            pend_l_until = pend_s_until = None
            prev = None
        o, h, l, c = b["o"], b["h"], b["l"], b["c"]
        if pend_l_until is not None and i >= pend_l_until:
            pend_l_until = None
        if pend_s_until is not None and i >= pend_s_until:
            pend_s_until = None
        src = (h + l + c) / 3.0
        vol = max(float(b.get("v", 0.0)), 0.0)
        # Pine ta.vwap(hlc3, timeframe.change("D"), bandMult)
        if vol > 0:
            sum_pv += src * vol
            sum_v += vol
            sum_p2v += src * src * vol
        vwap = sum_pv / sum_v if sum_v > 0 else src
        variance = max(sum_p2v / sum_v - vwap * vwap, 0.0) if sum_v > 0 else 0.0
        stdev = math.sqrt(variance)
        upper = vwap + P["band_mult"] * stdev
        lower = vwap - P["band_mult"] * stdev
        body = abs(c - o)
        rng = h - l
        low_wick = min(o, c) - l
        up_wick = h - max(o, c)
        hammer = rng > 0 and low_wick >= 2 * body and up_wick <= max(body, rng * 0.1)
        shoot_star = rng > 0 and up_wick >= 2 * body and low_wick <= max(body, rng * 0.1)
        bull_eng = bool(prev and c > o and prev["c"] < prev["o"] and c >= prev["o"] and o <= prev["c"])
        bear_eng = bool(prev and c < o and prev["c"] > prev["o"] and c <= prev["o"] and o >= prev["c"])
        bull_candle, bear_candle = c > o, c < o
        if P["rev_type"] == "Hammer / Pin Bar only":
            rev_long, rev_short = hammer, shoot_star
        elif P["rev_type"] == "Engulfing only":
            rev_long, rev_short = bull_eng, bear_eng
        else:
            rev_long = bull_candle or hammer or bull_eng
            rev_short = bear_candle or shoot_star or bear_eng

        m = b["t"].hour * 60 + b["t"].minute
        # Pine arm conditions are evaluated on completed candles of the active option chart.
        if P["trade_ce"] and c > upper and pend_l_until is None:
            armed_l = True
        if P["trade_pe"] and c < lower and pend_s_until is None:
            armed_s = True
        touch_l = armed_l and l <= lower
        touch_s = armed_s and h >= upper
        if touch_l:
            last_touch_l = i
        if touch_s:
            last_touch_s = i
        recent_l = last_touch_l is not None and i - last_touch_l <= P["touch_lb"]
        recent_s = last_touch_s is not None and i - last_touch_s <= P["touch_lb"]
        in_entry = P["start_min"] <= m <= P["last_min"]
        is_sq = m >= P["sq_minute"]

        long_source = lower if P["sl_basis"] == "Band" else (vwap if P["sl_basis"] == "VWAP" else l)
        short_source = upper if P["sl_basis"] == "Band" else (vwap if P["sl_basis"] == "VWAP" else h)
        # Fixed SL takes priority; if disabled and basis is disabled, signal candle is fallback.
        sl_l = h - P["fixed_sl_points"] if P["use_fixed_sl"] else (long_source if P["use_stop_basis"] else l)
        sl_s = l + P["fixed_sl_points"] if P["use_fixed_sl"] else (short_source if P["use_stop_basis"] else h)
        risk_l, risk_s = h - sl_l, sl_s - l
        ok_l = risk_l > 0 and risk_l >= P["min_risk"] and (P["max_risk"] == 0 or risk_l <= P["max_risk"])
        ok_s = risk_s > 0 and risk_s >= P["min_risk"] and (P["max_risk"] == 0 or risk_s <= P["max_risk"])
        setup_l = bool(P["trade_ce"] and in_entry and not is_sq and armed_l and recent_l and c > lower and rev_long and ok_l and pend_l_until is None)
        setup_s = bool(P["trade_pe"] and in_entry and not is_sq and armed_s and recent_s and c < upper and rev_short and ok_s and pend_s_until is None)
        tp_l = h + P["r_mult"] * risk_l
        tp_s = l - P["r_mult"] * risk_s
        if setup_l:
            pend_l_until = i + P["valid_bars"]
        if setup_s:
            pend_s_until = i + P["valid_bars"]
        if P["disarm_break"] and armed_l and c < lower and pend_l_until is None:
            armed_l = False
        if P["disarm_break"] and armed_s and c > upper and pend_s_until is None:
            armed_s = False
        recs.append({
            "t": b["t"], "m": m, "o": o, "h": h, "l": l, "c": c, "v": vol,
            "vwap": vwap, "upper": upper, "lower": lower, "stdev": stdev,
            "armed_l": armed_l, "armed_s": armed_s, "touch_l": touch_l, "touch_s": touch_s,
            "recent_l": recent_l, "recent_s": recent_s, "rev_long": rev_long, "rev_short": rev_short,
            "setupL": setup_l, "setupS": setup_s,
            "entryL": h, "slL": sl_l, "tpL": tp_l, "riskL": risk_l,
            "entryS": l, "slS": sl_s, "tpS": tp_s, "riskS": risk_s,
            "is_sq": is_sq, "in_entry": in_entry
        })
        prev = b
    return recs


def simulate_vwap(option_recs, option_bars, P, qty, day, final=True):
    """Replay the strategy independently on each locked ATM option chart."""
    recs = {side: [r for r in option_recs.get(side, []) if r["t"].date() == day]
            for side in ("CE", "PE")}
    bars = {side: {b["t"]: b for b in option_bars.get(side, []) if b["t"].date() == day}
            for side in ("CE", "PE")}
    pending, positions, counts = {"CE": None, "PE": None}, {"CE": None, "PE": None}, {"CE": 0, "PE": 0}
    trades, events = [], []
    def ev(t, side, kind, msg):
        events.append({"time": fmt_dt(t), "leg": side, "kind": kind, "text": msg})
    def close(side, t, premium, why):
        ps = positions[side]
        ps.update(exit_t=t, exit=float(premium), reason=why, status="CLOSED",
                  pnl=(float(premium)-ps["entry"])*ps["qty"])
        trades.append(ps); positions[side] = None
        ev(t, side, "EXIT", "%s @ %.2f option premium" % (why, premium))
    # Merge completed chart bars chronologically; each side retains its own VWAP state.
    timeline = sorted([(r["t"], side, i, r) for side in ("CE", "PE")
                       for i, r in enumerate(recs[side])], key=lambda x: (x[0], x[1]))
    for t, side, j, r in timeline:
        m = r["m"]
        p = pending[side]
        if p:
            age = j - p["sig_i"]
            invalid = r["c"] < p["sl"]
            if invalid or age >= P["valid_bars"] or r["is_sq"]:
                pending[side] = None
                ev(t, side, "CANCEL", "Pending option-chart entry expired / invalidated")
            elif age > 0 and r["h"] >= p["trigger"]:
                ob = bars[side].get(t)
                if ob:
                    px = max(p["trigger"], ob["o"])
                    ps = {"chart": side, "action": "BUY", "sign": 1, "signal_sign": 1,
                          "sig_t": p["t"], "entry_t": t, "entry": px, "sl": p["sl"], "tp": p["tp"],
                          "peak": p["trigger"], "trail_active": False, "bars": 0, "qty": qty,
                          "exit_t": None, "exit": None, "reason": "", "status": "OPEN", "pnl": 0.0}
                    positions[side] = ps; pending[side] = None; counts[side] += 1
                    ev(t, side, "ENTRY", "BUY locked ATM %s @ %.2f option-chart breakout" % (side, px))
        ps = positions[side]
        if ps:
            peak_basis = r["h"] if P["trail_trigger"] == "Touch" else r["c"]
            ps["peak"] = max(ps["peak"], peak_basis)
            if P["use_profit_trail"] and ps["peak"] - ps["entry"] >= P["trail_activation"]:
                ps["trail_active"] = True
                ps["sl"] = max(ps["sl"], ps["peak"] - P["trail_distance"])
            trigger = P["trail_trigger"] if ps["trail_active"] else P["sl_trigger"]
            stop_hit = (r["l"] <= ps["sl"]) if trigger == "Touch" else (r["c"] <= ps["sl"])
            target_hit = r["h"] >= ps["tp"]
            ob = bars[side].get(t)
            if m >= P["force_min"]:
                close(side, t, ob["c"] if ob else ps["entry"], "FORCE EXIT")
            elif stop_hit or target_hit:
                premium = ob["c"] if ob else ps["entry"]
                close(side, t, premium, "PROFIT TRAIL STOP" if stop_hit and ps["trail_active"] else ("STOP LOSS" if stop_hit else "R-MULTIPLE TARGET"))
        if (side == "CE" and not P["trade_ce"]) or (side == "PE" and not P["trade_pe"]):
            continue
        if r["is_sq"] or not r["in_entry"] or sum(counts.values()) >= P["max_trades"]:
            continue
        if any(positions.values()) or any(pending.values()):
            continue
        if r["setupL"]:
            pending[side] = {"sig_i": j, "t": t, "trigger": r["entryL"], "sl": r["slL"], "tp": r["tpL"]}
            ev(t, side, "SIGNAL", "Option-chart VWAP reversal; trigger %.2f, SL %.2f, TP %.2f" %
               (r["entryL"], r["slL"], r["tpL"]))
    for side in ("CE", "PE"):
        ps = positions[side]
        if ps:
            last = bars[side].get(recs[side][-1]["t"]) if recs[side] else None
            if final:
                close(side, recs[side][-1]["t"], last["c"] if last else ps["entry"], "EOD CLOSE")
            else:
                ps["pnl"] = 0.0
                trades.append(ps)
    trades.sort(key=lambda x: x["entry_t"])
    return trades, events


def simulate_spot_option(index_recs, option_bars, P, qty, day, final=True):
    """Replay NIFTY spot setups with independent CE and PE option positions."""
    idx = [r for r in index_recs if r["t"].date() == day]
    bars = {side: {b["t"]: b for b in option_bars.get(side, []) if b["t"].date() == day}
            for side in ("CE", "PE")}
    timeline = sorted(set([r["t"] for r in idx] + list(bars["CE"].keys()) + list(bars["PE"].keys())))
    idx_by_t = {r["t"]: (i, r) for i, r in enumerate(idx)}
    pending = {"L": None, "S": None}
    positions = {"CE": None, "PE": None}
    counts = {"CE": 0, "PE": 0}
    trades, events = [], []

    def emit(t, side, kind, message):
        events.append({"time": fmt_dt(t), "leg": side, "kind": kind, "text": message})

    def finish(side, t, price, reason):
        ps = positions[side]
        if ps is None:
            return
        ps.update(exit_t=t, exit=float(price), reason=reason, status="CLOSED",
                  pnl=round(ps["sign"] * (float(price) - ps["entry"]) * ps["qty"], 2))
        trades.append(ps)
        emit(t, side, "EXIT", "%s @ %.2f option premium" % (reason, price))
        positions[side] = None

    route = (("L", "CE", "setupL", "entryL", "slL", "ce_action", 1),
             ("S", "PE", "setupS", "entryS", "slS", "pe_action", -1))
    for t in timeline:
        pair = idx_by_t.get(t)
        if pair:
            i, ir = pair
            for direction, side, setup_key, trigger_key, invalid_key, action_key, sig_sign in route:
                enabled = P["trade_ce"] if direction == "L" else P["trade_pe"]
                if not enabled:
                    continue
                pend = pending[direction]
                if pend:
                    age = i - pend["sig_i"]
                    invalid = ir["c"] < pend["spot_sl"] if direction == "L" else ir["c"] > pend["spot_sl"]
                    if invalid or age > P["valid_bars"] or ir["is_sq"]:
                        emit(t, side, "CANCEL", "NIFTY pending setup invalidated / expired")
                        pending[direction] = None
                    else:
                        crossed = age > 0 and (ir["h"] >= pend["trigger"] if direction == "L" else ir["l"] <= pend["trigger"])
                        ob = bars[side].get(t)
                        open_n = sum(1 for x in positions.values() if x is not None)
                        if crossed and ob and positions[side] is None and open_n < P["max_open"] and sum(counts.values()) < P["max_trades"]:
                            action = P[action_key]
                            px = float(ob["o"] if ob["o"] > 0 else ob["c"])
                            risk = P["option_sl_points"]
                            sign = 1 if action == "BUY" else -1
                            sl = max(0.05, px - risk) if sign == 1 else px + risk
                            tp = px + P["r_mult"] * risk if sign == 1 else max(0.05, px - P["r_mult"] * risk)
                            positions[side] = {"chart": side, "action": action, "sign": sign,
                                "signal_sign": sig_sign, "sig_t": pend["t"], "entry_t": t, "entry": px,
                                "sl": sl, "tp": tp, "peak": px, "trough": px,
                                "trail_active": False, "bars": 0, "qty": qty,
                                "exit_t": None, "exit": None, "reason": "", "status": "OPEN", "pnl": 0.0}
                            counts[side] += 1
                            pending[direction] = None
                            emit(t, side, "ENTRY", "%s locked ATM %s @ %.2f from NIFTY %s signal" % (action, side, px, direction))
                # A setup on one side must not block a pending or open trade on the other side.
                if (ir["is_sq"] or not ir["in_entry"] or positions[side] is not None
                        or pending[direction] is not None or sum(counts.values()) >= P["max_trades"]):
                    continue
                open_n = sum(1 for x in positions.values() if x is not None)
                if open_n >= P["max_open"]:
                    continue
                if ir.get(setup_key):
                    pending[direction] = {"sig_i": i, "t": t, "trigger": ir[trigger_key], "spot_sl": ir[invalid_key]}
                    emit(t, side, "SIGNAL", "NIFTY %s VWAP setup; %s trigger %.2f" %
                         ("bullish" if direction == "L" else "bearish", P[action_key], ir[trigger_key]))

        for side in ("CE", "PE"):
            ps = positions[side]
            if not ps:
                continue
            ob = bars[side].get(t)
            if not ob or t <= ps["entry_t"]:
                continue
            if ps["sign"] == 1:
                basis = ob["h"] if P["trail_trigger"] == "Touch" else ob["c"]
                ps["peak"] = max(ps["peak"], basis)
                if P["use_profit_trail"] and ps["peak"] - ps["entry"] >= P["trail_activation"]:
                    ps["trail_active"] = True
                    ps["sl"] = max(ps["sl"], ps["peak"] - P["trail_distance"])
                trigger = P["trail_trigger"] if ps["trail_active"] else P["sl_trigger"]
                stop = ob["l"] <= ps["sl"] if trigger == "Touch" else ob["c"] <= ps["sl"]
                target = ob["h"] >= ps["tp"]
                stop_fill = min(ob["o"], ps["sl"]) if ob["o"] < ps["sl"] else ps["sl"]
                target_fill = max(ob["o"], ps["tp"]) if ob["o"] > ps["tp"] else ps["tp"]
            else:
                basis = ob["l"] if P["trail_trigger"] == "Touch" else ob["c"]
                ps["trough"] = min(ps["trough"], basis)
                if P["use_profit_trail"] and ps["entry"] - ps["trough"] >= P["trail_activation"]:
                    ps["trail_active"] = True
                    ps["sl"] = min(ps["sl"], ps["trough"] + P["trail_distance"])
                trigger = P["trail_trigger"] if ps["trail_active"] else P["sl_trigger"]
                stop = ob["h"] >= ps["sl"] if trigger == "Touch" else ob["c"] >= ps["sl"]
                target = ob["l"] <= ps["tp"]
                stop_fill = max(ob["o"], ps["sl"]) if ob["o"] > ps["sl"] else ps["sl"]
                target_fill = min(ob["o"], ps["tp"]) if ob["o"] < ps["tp"] else ps["tp"]
            if ob["t"].hour * 60 + ob["t"].minute >= P["force_min"]:
                finish(side, t, ob["c"], "FORCE EXIT")
            elif stop:
                finish(side, t, stop_fill, "PROFIT TRAIL STOP" if ps["trail_active"] else "STOP LOSS")
            elif target:
                finish(side, t, target_fill, "R-MULTIPLE TARGET")

    for side in ("CE", "PE"):
        ps = positions[side]
        if ps:
            last = bars[side]
            last_bar = max(last.values(), key=lambda x: x["t"]) if last else None
            if final:
                finish(side, last_bar["t"], last_bar["c"], "EOD CLOSE") if last_bar else finish(side, ps["entry_t"], ps["entry"], "EOD CLOSE")
            else:
                ps["pnl"] = ps["sign"] * ((last_bar["c"] if last_bar else ps["entry"]) - ps["entry"]) * ps["qty"]
                trades.append(ps)
    trades.sort(key=lambda x: x["entry_t"])
    return trades, events


# =============================================================================
# AutoTrader Web client + order helpers
# =============================================================================
BROKER_LOCK = threading.RLock()
UNKNOWN_ORDER = {"status": "UNKNOWN", "filled": 0, "pending": 0, "average": 0.0, "message": ""}
TERMINAL = ("COMPLETE", "CANCELLED", "REJECTED")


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
                  max_capital=None, max_premium=None, max_price=None, min_price=None):
    """LIMIT entry. BUY: max_price is a HARD CEILING for the first limit, the reprice and the fallback.
    SELL: min_price is the matching HARD FLOOR."""
    tick = float(C["price_tick"])
    remaining, filled_total, value = int(qty), 0, 0.0
    ids = []

    def book(snap):
        nonlocal remaining, filled_total, value
        f = max(0, min(int(snap["filled"]), remaining))
        if f > 0 and float(snap["average"]) > 0:
            filled_total += f
            value += f * float(snap["average"])
            remaining -= f

    def clamp(p):
        p = round_tick(p, tick)
        if trade_type == "BUY" and max_price is not None:
            p = min(p, round_tick(max_price, tick))
        if trade_type == "SELL" and min_price is not None:
            p = max(p, round_tick(min_price, tick))
        return p

    q = dc.quote(sec_id, segment)
    price = clamp(q["ask"] if trade_type == "BUY" else q["bid"])
    if trade_type == "BUY" and max_premium is not None and price > float(max_premium):
        raise RuntimeError("Premium filter: %s ask Rs %.2f above Rs %.2f ceiling. No order sent." % (symbol, price, float(max_premium)))
    if trade_type == "BUY" and max_capital is not None and remaining * price > float(max_capital):
        raise RuntimeError("Capital guard: needs about Rs %.0f, limit Rs %.0f. No order sent." % (remaining * price, float(max_capital)))
    oid = at.place_limit(trade_type, exchange, symbol, remaining, price)
    ids.append(oid)
    log("ENTRY LIMIT %s %s qty=%d price=%.2f id=%s" % (trade_type, symbol, remaining, price, oid))
    wait_s = float(C["limit_wait"])
    snap = wait_for_order(at, oid, wait_s)
    if snap["status"] not in TERMINAL and C["auto_reprice"]:
        try:
            q2 = dc.quote(sec_id, segment)
            step = min(0.5, float(C["max_slip"]))
            rp = clamp(q2["ask"] + step if trade_type == "BUY" else max(tick, q2["bid"] - step))
            if trade_type == "BUY" and max_premium is not None and rp > float(max_premium):
                log("REPRICE blocked by premium ceiling.")
            elif rp != price:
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
    elif remaining > 0 and C["fallback"]:
        q3 = dc.quote(sec_id, segment)
        slip = float(C["max_slip"])
        fp = clamp(q3["ask"] + slip if trade_type == "BUY" else max(tick, q3["bid"] - slip))
        if trade_type == "BUY" and max_premium is not None and fp > float(max_premium):
            log("Fallback blocked by premium ceiling.")
        elif trade_type == "BUY" and max_capital is not None and value + remaining * fp > float(max_capital):
            log("Fallback blocked by capital cap.")
        else:
            fid = at.place_limit(trade_type, exchange, symbol, remaining, fp)
            ids.append(fid)
            log("FALLBACK MARKETABLE-LIMIT %s qty=%d limit=%.2f id=%s" % (trade_type, remaining, fp, fid))
            fs = wait_for_order(at, fid, float(C["limit_wait"]))
            if fs["status"] not in TERMINAL:
                fs = cancel_and_reconcile(at, fid)
            book(fs)
    avg = value / filled_total if filled_total else 0.0
    if remaining > 0:
        log("ENTRY NOT FULL: filled %d/%d; the remainder is not chased beyond the price cap." % (filled_total, qty))
    return {"filled": filled_total, "average": avg, "order_ids": ids}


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
        self.spot = None
        self.atm = None
        self.legs = {}
        self.trades = []
        self.replay = []
        self.signals = []
        self.day = {"pnl": 0.0, "count": {"CE": 0, "PE": 0}, "halted": False}
        self.alert = ""
        self.pos_rows, self.pos_msg = [], ""
        self._busy = False
        self._busy_sides = set()
        self._tl = {}
        self._orders_cache, self._ord_ts = {}, 0.0
        self.pending = {"CE": None, "PE": None}
        self.index_raw, self.index_bars, self.index_recs = [], [], []
        self.index_last_t = None
        self.index_bar_counter = 0
        self.index_pending = {"L": None, "S": None}
        self.index_events = []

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

    def _wait_until(self, dt, msg):
        while self.now() < dt:
            self._check()
            self.status = "%s (%s)" % (msg, str(dt - self.now()).split(".")[0])
            self._sleep(1)

    def _parse(self):
        c = self.cfg
        self.P = build_params(c)
        self.TF = self.P["tf"]
        self.mode = c["mode"]
        self.idx = INDEXES[c["index"]]
        self.t_lock = parse_hm(c["lock_time"], dtime(9, 16, 5))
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
        if self.at is None and self.mode != "REPLAY" and (self.mode == "LIVE" or (c.get("at_api_key") and c.get("at_account"))):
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
        self._lock_contracts()
        self._load_state_trades()
        self.status = "Loading candles and replaying the day ..."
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

    # ---- day / contracts / state ----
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
        self.live_day = self.mode != "REPLAY" and self.trade_day == today and self.now().time() < dtime(15, 30)
        self.log("Trade day %s (%s)" % (self.trade_day, "LIVE day" if self.live_day else "replay only"))
        if self.live_day and self.now() < self._dt(self.trade_day, self.t_lock):
            self._wait_until(self._dt(self.trade_day, self.t_lock), "Waiting for market open / ATM lock")

    def _state_path(self):
        return os.path.join(self.state_dir, "orb_state_%s.json" % self.trade_day.strftime("%Y%m%d"))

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
                st = {"day_date": str(self.trade_day), "spot": self.spot, "atm": self.atm,
                      "expiry_selection": self.cfg.get("expiry_selection", "Near Expiry"),
                      "legs": {n: {k: v for k, v in l.items() if k in ("name", "sec_id", "symbol", "expiry", "strike", "lot", "at_symbol")}
                               for n, l in self.legs.items()},
                      "trades": [dict(t) for t in self.trades], "day": json.loads(json.dumps(self.day))}
            with open(self._state_path(), "w", encoding="utf-8") as f:
                json.dump(st, f, indent=1)
        except Exception as e:
            self._throttled("save", "State save failed: %s" % e)

    def _lock_contracts(self):
        st = self._read_state()
        root, exch = self.idx[1], self.idx[2]
        if st and st.get("legs") and st.get("expiry_selection", "Near Expiry") == self.cfg.get("expiry_selection", "Near Expiry"):
            self.spot, self.atm = st["spot"], st["atm"]
            contracts = st["legs"]
            self.log("Restored locked ATM %s from saved state" % self.atm)
        else:
            self.status = "Locking ATM from the index open ..."
            spot = None
            for _ in range(60):
                self._check()
                b = self._index_bars(self.trade_day)
                if b:
                    spot = b[0]["c"]
                    break
                self._sleep(2)
            if spot is None:
                raise RuntimeError("Index opening candle not available")
            self.spot = spot
            rows = self.chain if self.chain is not None else load_options(root, exch, self.log)
            self.atm, contracts = select_contracts(rows, self.trade_day, spot, root, self.cfg.get("expiry_selection", "Near Expiry"))
            self.log("Index %.2f -> ATM %s locked: %s | %s" % (spot, self.atm, contracts["CE"]["at_symbol"], contracts["PE"]["at_symbol"]))
        lot_cfg = int(self.cfg["lot_size"])
        for n in ("CE", "PE"):
            ct = dict(contracts[n])
            ct["lot"] = lot_cfg or int(ct.get("lot") or 0) or 65
            ct.update({"raw": [], "bars": [], "recs": [], "last_t": None, "ltp": None, "ltp_ts": 0.0, "info": {}})
            self.legs[n] = ct
        self.qty = int(self.cfg["lots"]) * self.legs["CE"]["lot"]
        self.log("Qty per trade: %d lot(s) x %d = %d" % (int(self.cfg["lots"]), self.legs["CE"]["lot"], self.qty))

    def _load_state_trades(self):
        st = self._read_state()
        if not st:
            return
        self.trades = list(st.get("trades", []))
        d = st.get("day") or {}
        self.day.update({"pnl": d.get("pnl", 0.0), "halted": d.get("halted", False)})
        self.day["count"].update(d.get("count") or {})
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
                if t.get("target_order_id"):
                    snap = self.at.order_snapshot(t["target_order_id"])
                    if snap["status"] in ("CANCELLED", "REJECTED", "UNKNOWN"):
                        t["target_order_id"], t["soft_target"] = None, True

    # ---- candles / signals ----
    def _ref_now(self):
        return self.now() if self.live_day else self._dt(self.trade_day, dtime(15, 35))

    def _fetch_raw(self, leg):
        frm = self._dt(self.trade_day - timedelta(days=int(self.cfg["lookback_days"]) + 4), dtime(9, 15))
        to = self._dt(self.trade_day, dtime(15, 31))
        return self.dc.intraday(leg["sec_id"], self.idx[4], "OPTIDX", 1, frm, to)

    def _on_option_bar(self, side, rec, bar_index):
        """Process one completed candle on the selected locked ATM option chart."""
        if rec["t"].date() != self.trade_day:
            return
        if (side == "CE" and not self.P["trade_ce"]) or (side == "PE" and not self.P["trade_pe"]):
            return
        # SELL ONLY uses the NIFTY spot bearish signal to buy PE; do not wait
        # for a bullish reversal on the PE premium chart as a second signal.
        if side == "PE" and self.P.get("trade_mode") == "SELL ONLY":
            return
        p = self.pending.get(side)
        if p:
            age = bar_index - p["bar_index"]
            invalid = rec["c"] < p["sl"]
            if invalid or rec["is_sq"]:
                self.log("%s pending option-chart entry cancelled: invalidated / square-off" % side)
                self.pending[side] = None
            elif age > 0 and rec["h"] >= p["trigger"]:
                if self._open_count() < self.P["max_open"] and not self._busy:
                    self.pending[side] = None
                    ev = dict(p)
                    ev["signal_bar_t"] = p["bar_t"]
                    ev["trigger_bar_t"] = rec["t"]
                    ev["option_entry"] = p["trigger"]
                    self.log("%s locked ATM option-chart breakout %.2f; buying %s" %
                             (side, p["trigger"], self.legs[side]["at_symbol"]))
                    self._busy = True
                    if self.async_entry:
                        threading.Thread(target=self._entry_job, args=(side, ev), daemon=True).start()
                    else:
                        self._entry_job(side, ev)
                else:
                    self.log("%s trigger ignored: position/entry gate is busy" % side)
                    self.pending[side] = None
            elif age >= self.P["valid_bars"]:
                self.log("%s pending option-chart entry expired after %d bars" % (side, self.P["valid_bars"]))
                self.pending[side] = None
        if rec["is_sq"] or not rec["in_entry"] or self.day.get("halted"):
            return
        if self.pending["CE"] or self.pending["PE"] or self._open_count() or self._busy:
            return
        if sum(self.day["count"].values()) >= self.P["max_trades"]:
            return
        if rec["setupL"]:
            self.pending[side] = {"signal_sign": 1, "trigger": rec["entryL"], "sl": rec["slL"], "tp": rec["tpL"],
                                  "risk": rec["riskL"], "bar_t": rec["t"], "bar_index": bar_index,
                                  "signal_close": rec["c"], "vwap": rec["vwap"], "upper": rec["upper"], "lower": rec["lower"]}
            self.log("%s VWAP REVERSAL setup %s | option close %.2f | trigger %.2f | SL %.2f | TP %.2f" %
                     (side, rec["t"].strftime("%H:%M"), rec["c"], rec["entryL"], rec["slL"], rec["tpL"]))

    def _on_index_signal_bar(self, rec, bar_index):
        """Route bullish NIFTY signals to CE and bearish signals to PE independently."""
        if rec["t"].date() != self.trade_day or self.day.get("halted"):
            return
        directions = (("L", "CE", "setupL", "entryL", "slL", self.P["ce_action"], 1),
                      ("S", "PE", "setupS", "entryS", "slS", self.P["pe_action"], -1))
        for direction, side, setup_key, trigger_key, invalid_key, action, sig_sign in directions:
            enabled = self.P["trade_ce"] if direction == "L" else self.P["trade_pe"]
            if not enabled:
                continue
            pending = self.index_pending[direction]
            if pending:
                age = bar_index - pending["bar_index"]
                invalid = rec["c"] < pending["spot_sl"] if direction == "L" else rec["c"] > pending["spot_sl"]
                if invalid or rec["is_sq"] or age > self.P["valid_bars"]:
                    self.log("NIFTY %s setup cancelled: invalidation / expiry / square-off" % direction)
                    self.index_events.append({"time": fmt_dt(rec["t"]), "leg": side, "kind": "CANCEL",
                                              "text": "NIFTY %s pending setup cancelled" % direction})
                    self.index_pending[direction] = None
                    pending = None
                else:
                    crossed = age > 0 and (rec["h"] >= pending["spot_trigger"] if direction == "L"
                                           else rec["l"] <= pending["spot_trigger"])
                    if crossed:
                        open_n = self._open_count()
                        if open_n < self.P["max_open"] and side not in self._busy_sides:
                            leg = self.legs[side]
                            premium = leg.get("ltp") or (leg["raw"][-1]["c"] if leg.get("raw") else 0.0)
                            if premium <= 0:
                                self.log("NIFTY %s trigger fired, but %s premium is unavailable; skipped" % (direction, side))
                                self.index_pending[direction] = None
                                continue
                            risk = self.P["option_sl_points"]
                            if action == "BUY":
                                opt_sl, opt_tp = premium - risk, premium + self.P["r_mult"] * risk
                            else:
                                opt_sl = premium + risk
                                opt_tp = max(float(self.cfg.get("price_tick", 0.05)), premium - self.P["r_mult"] * risk)
                            if action == "SELL" and opt_tp >= premium:
                                self.log("SELL %s setup skipped: target is not below entry premium" % side)
                                self.index_pending[direction] = None
                                continue
                            ev = {"signal_sign": sig_sign, "trigger_bar_t": rec["t"],
                                  "signal_bar_t": pending["bar_t"], "option_entry": float(premium),
                                  "sl": float(opt_sl), "tp": float(opt_tp),
                                  "spot_trigger": pending["spot_trigger"], "spot_sl": pending["spot_sl"],
                                  "option_action": action}
                            self.index_pending[direction] = None
                            self.index_events.append({"time": fmt_dt(rec["t"]), "leg": side, "kind": "ENTRY",
                                "text": "NIFTY %s -> %s %s %s" % (direction, action, side, leg["at_symbol"])})
                            self.log("NIFTY %s trigger -> %s locked ATM %s %s @ %.2f | premium SL %.2f TP %.2f" %
                                     (direction, action, side, leg["at_symbol"], premium, opt_sl, opt_tp))
                            self._busy_sides.add(side)
                            if self.async_entry:
                                threading.Thread(target=self._entry_job, args=(side, ev), daemon=True).start()
                            else:
                                self._entry_job(side, ev)
                        else:
                            self.log("NIFTY %s trigger waiting: max open positions reached or %s entry is busy" % (direction, side))
            # Do not let one chart's open position or pending order block the other chart.
            if rec["is_sq"] or not rec["in_entry"] or self.index_pending[direction] is not None:
                continue
            if self._open_count() >= self.P["max_open"] or sum(self.day["count"].values()) >= self.P["max_trades"]:
                continue
            if side in self._busy_sides or any(t["status"] == "OPEN" and t["leg"] == side for t in self.trades):
                continue
            if rec.get(setup_key):
                self.index_pending[direction] = {"bar_index": bar_index, "bar_t": rec["t"],
                    "spot_trigger": rec[trigger_key], "spot_sl": rec[invalid_key]}
                self.index_events.append({"time": fmt_dt(rec["t"]), "leg": side, "kind": "SETUP",
                    "text": "NIFTY %s VWAP reversal; %s trigger %.2f" % (direction, action, rec[trigger_key])})
                self.log("NIFTY %s setup %s | %s chart action %s | trigger %.2f" %
                         (direction, rec["t"].strftime("%H:%M"), side, action, rec[trigger_key]))

    def _recompute(self, prime=False):
        now = self._ref_now()
        option_bars, option_recs = {}, {}
        # Both bullish and bearish signals are generated on the NIFTY spot chart.
        if self.P["trade_ce"] or self.P["trade_pe"]:
            try:
                raw_idx = self._index_bars(self.trade_day)
                if raw_idx:
                    self.index_raw = raw_idx
                self.index_bars = resample_bars(self.index_raw, self.TF, now)
                idx_params = dict(self.P)
                self.index_recs = compute_records(self.index_bars, idx_params)
                fresh_idx = []
                for j, ir in enumerate(self.index_recs):
                    if ir["t"].date() == self.trade_day and (self.index_last_t is None or ir["t"] > self.index_last_t):
                        fresh_idx.append((j, ir))
                for j, ir in fresh_idx:
                    if not prime and self.live_day:
                        self._on_index_signal_bar(ir, j)
                    self.index_last_t = ir["t"]
            except Exception as e:
                self._throttled("index_signal", "NIFTY spot signal refresh failed: %s" % e, 10)
        for side in ("CE", "PE"):
            leg = self.legs[side]
            try:
                raw = self._fetch_raw(leg)
                if raw:
                    leg["raw"] = raw
            except Exception as e:
                self._throttled("raw" + side, "Option candle refresh failed for %s: %s" % (side, e), 10)
            leg["bars"] = resample_bars(leg["raw"], self.TF, now)
            # Option candles are used for position supervision only. NIFTY spot
            # remains the sole signal chart for both BUY and SELL option actions.
            leg_params = dict(self.P, trade_ce=False, trade_pe=False)
            leg["recs"] = compute_records(leg["bars"], leg_params)
            option_bars[side] = leg["bars"]
            option_recs[side] = leg["recs"]
            today = [r for r in self.index_recs if r["t"].date() == self.trade_day]
            if today:
                r = today[-1]
                leg["info"] = {"close": r["c"], "vwap": r["vwap"], "upper": r["upper"], "lower": r["lower"],
                               "armed_l": r["armed_l"], "armed_s": r["armed_s"],
                               "setupL": r["setupL"], "setupS": r["setupS"], "riskL": r["riskL"]}
            new_recs = []
            for j, r in enumerate(leg["recs"]):
                if r["t"].date() == self.trade_day and (leg.get("last_t") is None or r["t"] > leg["last_t"]):
                    new_recs.append((j, r))
            for j, r in new_recs:
                leg["last_t"] = r["t"]
        trades, events = simulate_spot_option(self.index_recs, option_bars, self.P, self.qty,
                                               self.trade_day, final=not self.live_day)
        for tr in trades:
            if tr["status"] == "OPEN":
                px = self.legs[tr["chart"]]["ltp"] or tr["entry"]
                tr["pnl"] = tr["sign"] * (px - tr["entry"]) * tr["qty"]
        with self.lock:
            self.replay = trades
            self.signals = events + list(self.index_events)

    # ---- live loop ----
    def _live_loop(self):
        self.status = "LIVE %s | CE %s / PE %s | NIFTY VWAP | ATM %s" % (self.mode, self.P["ce_action"], self.P["pe_action"], self.atm)
        last_q = last_c = last_p = 0.0
        errs = 0
        close_dt = self._dt(self.trade_day, dtime(15, 30))
        while True:
            self._check()
            now = self.now()
            ts = now.timestamp()
            try:
                if ts - last_q >= 1.2:
                    last_q = ts
                    self._poll_quotes(now)
                if ts - last_c >= max(3, int(self.cfg["refresh_sec"])):
                    last_c = ts
                    self._recompute(False)
                self._manage(now)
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

    def _poll_quotes(self, now):
        ids = [self.legs[s]["sec_id"] for s in ("CE", "PE")]
        q = self.dc.quotes(ids, self.idx[4])
        for s in ("CE", "PE"):
            v = q.get(str(self.legs[s]["sec_id"]))
            if v:
                with self.lock:
                    self.legs[s]["ltp"], self.legs[s]["ltp_ts"] = v, now.timestamp()

    # ---- option entry: every NIFTY spot signal routes to the locked ATM option ----
    def _entry_job(self, side, ev):
        try:
            leg = self.legs[side]
            qty = self.qty
            action = str(ev.get("option_action", self.P["option_action"])).upper()
            if self.mode == "PAPER":
                ref = leg["ltp"] or (leg["raw"][-1]["c"] if leg["raw"] else 0.0)
                if ref <= 0:
                    raise RuntimeError("No option LTP available for paper entry")
                slip = float(self.cfg["slippage"])
                avg = ref + slip if action == "BUY" else max(float(self.cfg["price_tick"]), ref - slip)
                filled, ids = qty, ["PAPER"]
            else:
                try:
                    r = execute_entry(self.dc, self.at, self.cfg, self.log, action, self.idx[2],
                                      leg["at_symbol"], leg["sec_id"], self.idx[4], qty,
                                      max_capital=self.P["max_capital"] if action == "BUY" else None,
                                      max_premium=self.P["ref_premium"] if action == "BUY" else None,
                                      max_price=None, min_price=None)
                except Exception as e:
                    if "Premium filter" in str(e) or "Capital guard" in str(e):
                        self.log("%s entry blocked: %s" % (side, e))
                    else:
                        self.alert = "Entry for %s ended uncertain: %s" % (leg["at_symbol"], e)
                        self.log("CRITICAL: %s" % self.alert)
                    return
                if r["filled"] <= 0:
                    self.log("%s: no confirmed option fill; no position recorded" % side)
                    return
                avg, filled, ids = r["average"], r["filled"], r["order_ids"]
            self._open_trade(side, ev, avg, filled, ids)
        except Exception as e:
            self.log("Entry job error: %s" % e)
        finally:
            self._busy = False
            self._busy_sides.discard(side)

    def _open_trade(self, side, ev, avg, qty, ids):
        leg = self.legs[side]
        action = str(ev.get("option_action", self.P["option_action"])).upper()
        risk = float(self.P["option_sl_points"])
        if action == "BUY":
            actual_sl = max(float(self.cfg.get("price_tick", 0.05)), float(avg) - risk)
            actual_tp = float(avg) + self.P["r_mult"] * risk
            sign = 1
        else:
            actual_sl = float(avg) + risk
            actual_tp = max(float(self.cfg.get("price_tick", 0.05)), float(avg) - self.P["r_mult"] * risk)
            sign = -1
        tr = {
            "id": len(self.trades) + 1, "leg": side, "symbol": leg["at_symbol"], "at_symbol": leg["at_symbol"],
            "side": action, "sign": sign, "signal_sign": int(ev["signal_sign"]),
            "qty": int(qty), "entry_time": fmt_dt(self.now()), "entry_px": float(avg),
            # All strategy levels are from the locked ATM option chart (premium points).
            "sl": actual_sl, "tp": actual_tp, "option_entry": float(avg),
            "option_peak": float(avg), "option_trough": float(avg),
            "option_bar_start": ev["trigger_bar_t"].isoformat(),
            "strategy_type": "NIFTY_SPOT_SIGNAL_OPTION_EXECUTION",
            "exit_time": "", "exit_px": None, "reason": "", "pnl": None, "source": self.mode, "status": "OPEN",
            "entry_order": ",".join(ids), "target_order_id": None, "soft_target": True, "exits": [],
            "exiting": False, "target_booked": 0, "note": "SL/TP/trailing are locked ATM option premium levels",
            "trail_active": False, "last_option_bar": ev["trigger_bar_t"].isoformat()
        }
        with self.lock:
            self.trades.append(tr)
            self.day["count"][side] += 1
        self.log(">>> %s %s %s qty %d @ %.2f | OPTION SL %.2f | OPTION TP %.2f" %
                 (self.mode, tr["side"], leg["at_symbol"], qty, avg, tr["sl"], tr["tp"]))
        # Target/stop are monitored on the same locked ATM option chart.
        self._save_state()

    # ---- position management ----
    def _orders(self, now):
        if now.timestamp() - self._ord_ts >= 2.0:
            self._orders_cache = self.at.orders_by_id()
            self._ord_ts = now.timestamp()
        return self._orders_cache

    def _open_count(self):
        return sum(1 for t in self.trades if t["status"] == "OPEN")

    def _manage(self, now):
        """Manage open positions using candles from the exact locked ATM option chart."""
        for tr in list(self.trades):
            if tr["status"] != "OPEN":
                continue
            if tr.get("exiting"):
                self._exit_live(tr)
                continue
            leg = self.legs[tr["leg"]]
            ltp = leg.get("ltp") or tr["entry_px"]
            if tr.get("strategy_type") not in ("NIFTY_SPOT_SIGNAL_OPTION_EXECUTION", "VWAP_PULLBACK_OPTION_CHART"):
                continue
            try:
                entry_bar = tr.get("last_option_bar", "")
                completed = [b for b in leg["bars"]
                             if b["t"].date() == self.trade_day and b["t"].isoformat() > entry_bar]
                for cb in completed:
                    if tr["status"] != "OPEN":
                        break
                    if tr["sign"] == 1:
                        trail_price = cb["h"] if self.P["trail_trigger"] == "Touch" else cb["c"]
                        tr["option_peak"] = max(float(tr.get("option_peak", tr["option_entry"])), float(trail_price))
                        profit_move = tr["option_peak"] - float(tr["option_entry"])
                        if self.P["use_profit_trail"] and profit_move >= self.P["trail_activation"]:
                            tr["trail_active"] = True
                            candidate = tr["option_peak"] - self.P["trail_distance"]
                            if candidate > tr["sl"]:
                                tr["sl"] = candidate
                        sl_trigger = self.P["trail_trigger"] if tr["trail_active"] else self.P["sl_trigger"]
                        stop_hit = cb["l"] <= tr["sl"] if sl_trigger == "Touch" else cb["c"] <= tr["sl"]
                        target_hit = cb["h"] >= tr["tp"]
                    else:
                        trail_price = cb["l"] if self.P["trail_trigger"] == "Touch" else cb["c"]
                        tr["option_trough"] = min(float(tr.get("option_trough", tr["option_entry"])), float(trail_price))
                        profit_move = float(tr["option_entry"]) - tr["option_trough"]
                        if self.P["use_profit_trail"] and profit_move >= self.P["trail_activation"]:
                            tr["trail_active"] = True
                            candidate = tr["option_trough"] + self.P["trail_distance"]
                            if candidate < tr["sl"]:
                                tr["sl"] = candidate
                        sl_trigger = self.P["trail_trigger"] if tr["trail_active"] else self.P["sl_trigger"]
                        stop_hit = cb["h"] >= tr["sl"] if sl_trigger == "Touch" else cb["c"] >= tr["sl"]
                        target_hit = cb["l"] <= tr["tp"]
                    tr["last_option_bar"] = cb["t"].isoformat()
                    if stop_hit:
                        reason = "PROFIT TRAIL STOP" if tr["trail_active"] else "INITIAL STOP LOSS"
                        self.log("%s %s option stop hit: close %.2f | stop %.2f" % (tr["side"], tr["leg"], cb["c"], tr["sl"]))
                        self._exit_trade(tr, reason + (" (close)" if sl_trigger == "Close" else " (touch)"), ltp)
                    elif target_hit:
                        self.log("%s locked ATM option R-multiple target hit at %s" %
                                 (tr["side"], cb["t"].strftime("%H:%M")))
                        self._exit_trade(tr, "R-MULTIPLE TARGET", ltp)
                    self._save_state()
                    if tr.get("exiting") or tr["status"] != "OPEN":
                        break
                if tr["status"] == "OPEN" and now.time() >= self.t_force:
                    self._exit_trade(tr, "FORCE EXIT %s" % self.t_force.strftime("%H:%M"), ltp)
            except StopRun:
                raise
            except Exception as e:
                self._throttled("mg%d" % tr["id"], "Option-chart position supervision error on %s: %s" % (tr["at_symbol"], e), 10)

    def _exit_trade(self, tr, reason, hint):
        leg = self.legs[tr["leg"]]
        px = hint or leg["ltp"] or tr["entry_px"]
        if tr["source"] == "PAPER":
            slip = float(self.cfg["slippage"])
            px = px - slip if tr["sign"] == 1 else px + slip
            self._finalize(tr, reason, px, "PAPER")
            return
        tr["exiting"], tr["exit_reason"], tr["exit_hint"] = True, reason, float(px)
        self._exit_live(tr)

    def _on_target_fill(self, tr, snap):
        delta = snap["filled"] - int(tr.get("target_booked", 0))
        if delta > 0 and snap["average"] > 0:
            tr["exits"].append([delta, snap["average"]])
            tr["target_booked"] = snap["filled"]
        if snap["status"] == "COMPLETE" or snap["filled"] >= tr["qty"]:
            self._finalize(tr, "TARGET (broker LIMIT filled)", None, "BROKER")
        elif snap["status"] in TERMINAL:
            tr["target_order_id"] = None
            self._exit_trade(tr, "Target partially filled; closing the rest", self.legs[tr["leg"]]["ltp"])

    def _exit_live(self, tr):
        if tr.get("target_order_id"):
            snap = cancel_and_reconcile(self.at, tr["target_order_id"])
            booked = int(tr.get("target_booked", 0))
            if snap["filled"] > booked and snap["average"] > 0:
                tr["exits"].append([snap["filled"] - booked, snap["average"]])
                tr["target_booked"] = snap["filled"]
            tr["target_order_id"] = None
        done = sum(int(q) for q, _ in tr["exits"])
        net = abs(self.at.positions_net().get(tr["at_symbol"], 0))
        if done >= tr["qty"] or net == 0:
            self._finalize(tr, tr.get("exit_reason", "Exited"), tr.get("exit_hint"), "ESTIMATE" if done < tr["qty"] else "BROKER")
            return
        if time.time() - tr.get("sq_ts", 0) > 15:
            tr["sq_ts"] = time.time()
            try:
                self.log("Square-off %s: %s" % (tr["at_symbol"], self.at.square_off(self.idx[2], tr["at_symbol"])))
            except Exception as e:
                tr["sq_ts"] = 0
                self.log("CRITICAL: square-off failed for %s: %s - retrying; CLOSE MANUALLY if this repeats" % (tr["at_symbol"], e))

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
            tr["pnl"] = round(tr["sign"] * (px - tr["entry_px"]) * tr["qty"], 2)
            self.day["pnl"] = round(self.day["pnl"] + tr["pnl"], 2)
            lim = abs(float(self.cfg["max_daily_loss"] or 0))
            if lim and self.day["pnl"] <= -lim:
                self.day["halted"] = True
                self.log("DAILY LOSS LIMIT hit (Rs %+.0f); no new entries today" % self.day["pnl"])
        self.log("<<< %s CLOSED %s: %s | exit %s (%s) | P&L %s | day P&L %+.2f" % (
            tr["source"], tr["at_symbol"], reason, f2(px) or "n/a", source, f2(tr["pnl"]) or "n/a", self.day["pnl"]))
        self._save_state()

    def square_off(self, ids=None, reason="MANUAL SQUARE-OFF"):
        n = 0
        for tr in list(self.trades):
            if tr["status"] != "OPEN" or (ids is not None and tr["id"] not in ids):
                continue
            try:
                self._exit_trade(tr, reason, self.legs[tr["leg"]]["ltp"])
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
        except Exception as e:
            self.pos_msg = "AutoTrader: %s" % e

    def refresh_positions_now(self):
        self._refresh_positions()

    # ---- UI snapshot ----
    @staticmethod
    def _state_text(i, P):
        if not i:
            return "waiting for NIFTY candles"
        status = "ARMED CE" if i.get("armed_l") else ("ARMED PE" if i.get("armed_s") else "waiting")
        if i.get("setupL"):
            status = "CE REVERSAL SETUP"
        elif i.get("setupS"):
            status = "NIFTY BEARISH SETUP"
        elif i.get("setupL"):
            status = "NIFTY BULLISH SETUP"
        return "%s | VWAP %.2f | bands %.2f / %.2f" % (
            status, i.get("vwap", 0.0), i.get("upper", 0.0), i.get("lower", 0.0))

    def snapshot(self):
        with self.lock:
            legs = []
            for n, l in self.legs.items():
                legs.append({"name": n, "symbol": l["at_symbol"], "ltp": l["ltp"], "info": dict(l["info"]),
                             "state": self._state_text(l["info"], self.P)})
            trades = [dict(t) for t in self.trades]
            pnl_closed = sum(t["pnl"] for t in trades if t["status"] == "CLOSED" and t["pnl"] is not None)
            pnl_open = 0.0
            for t in trades:
                if t["status"] == "OPEN":
                    ltp = self.legs[t["leg"]]["ltp"]
                    if ltp:
                        pnl_open += t["sign"] * (ltp - t["entry_px"]) * t["qty"]
            return {"status": self.status, "trade_day": self.trade_day, "spot": self.spot, "atm": self.atm, "legs": legs,
                    "trades": trades, "replay": [dict(r) for r in self.replay], "signals": list(self.signals),
                    "pos": list(self.pos_rows), "pos_msg": self.pos_msg, "pnl_closed": pnl_closed, "pnl_open": pnl_open,
                    "day": {"pnl": self.day["pnl"], "count": dict(self.day["count"]), "halted": self.day["halted"]},
                    "qty": getattr(self, "qty", 0), "alert": self.alert}


# =============================================================================
# GUI
# =============================================================================
FIELDS = [
    ("Credentials", [
        ("dhan_client_id", "Dhan Client ID", "entry"), ("dhan_pin", "Dhan PIN (auto token)", "pass"),
        ("dhan_totp_secret", "Dhan TOTP secret / otpauth URI", "pass"),
        ("auto_token", "Auto-generate / renew Dhan token", "check"),
        ("dhan_token", "Dhan Access Token (optional)", "pass"),
        ("at_api_key", "AutoTrader API key", "pass"), ("at_account", "AutoTrader account nickname", "entry"),
        ("remember", "Remember credentials in config file", "check")]),
    ("Trading / ATM lock", [
        ("index", "Underlying index", ("combo", list(INDEXES))),
        ("mode", "Mode", ("combo", ["REPLAY", "PAPER", "LIVE"])),
        ("expiry_selection", "Option expiry", ("combo", ["Near Expiry", "Next Expiry"])),
        ("timeframe", "NIFTY signal timeframe", ("combo", ["1", "3", "5", "10", "15"])),
        ("lots", "Lots", "entry"), ("lot_size", "Lot size (0 = auto)", "entry"),
        ("max_capital", "Max capital per trade Rs", "entry"), ("ref_premium", "Max option premium Rs", "entry"),
        ("max_open", "Max open positions (2 for CE + PE together)", "entry"),
        ("trade_mode", "NIFTY signal direction", ("combo", ["BUY ONLY", "SELL ONLY", "BOTH"])),
        ("chart_combo", "CE / PE action combination", ("combo", ["CE BUY + PE BUY", "CE BUY + PE SELL", "CE SELL + PE BUY", "CE SELL + PE SELL"]))]),
    ("VWAP / reversal setup", [
        ("band_mult", "VWAP band multiplier", "entry"),
        ("rev_type", "Reversal candle type", ("combo", ["Any (Bullish / Hammer / Engulfing)", "Hammer / Pin Bar only", "Engulfing only"])),
        ("touch_lb", "Band touch lookback bars", "entry"),
        ("valid_bars", "Stop-entry valid bars", "entry"),
        ("disarm_break", "Cancel armed setup on invalidation close", "check")]),
    ("Risk / reward", [
        ("r_mult", "Target R multiple", "entry"), ("option_sl_points", "Option premium SL points", "entry"),
        ("min_risk", "Minimum risk (NIFTY points)", "entry"),
        ("max_risk", "Maximum risk (0 = off)", "entry"),
        ("use_stop_basis", "Use VWAP / Band / Signal Candle SL (only when Fixed SL is OFF)", "check"),
        ("sl_basis", "Stop basis", ("combo", ["Band", "VWAP", "Signal Candle"])),
        ("use_fixed_sl", "Enable fixed stop (overrides selected stop basis)", "check"),
        ("fixed_sl_points", "Fixed SL points (NIFTY signal)", "entry"),
        ("sl_trigger", "Initial stop trigger", ("combo", ["Touch", "Close"]))]),
    ("Profit lock / trailing", [
        ("use_profit_trail", "Enable profit lock + auto trail", "check"),
        ("trail_activation", "Activate after profit (option points)", "entry"),
        ("trail_distance", "Trailing distance (option points)", "entry"),
        ("trail_trigger", "Trail basis", ("combo", ["Touch", "Close"]))]),
    ("Trade limits / timing", [
        ("max_trades", "Max trades per day", "entry"),
        ("entry_start", "Entry session start", "entry"), ("last_entry", "Entry session end", "entry"),
        ("sq_hour", "Square-off hour", "entry"), ("sq_min", "Square-off minute", "entry"),
        ("force_exit", "Force exit time", "entry"),
        ("lock_time", "ATM lock time", "entry"), ("refresh_sec", "Refresh seconds", "entry"),
        ("lookback_days", "Warm-up days", "entry"), ("max_daily_loss", "Max daily loss Rs (0 = off)", "entry"),
        ("day", "Replay date YYYY-MM-DD (blank = latest)", "entry")]),
    ("Order execution", [
        ("entry_buffer", "Entry price buffer (retained setting)", "entry"),
        ("limit_wait", "LIMIT wait seconds", "entry"), ("max_slip", "Max slippage points", "entry"),
        ("price_tick", "Price tick", "entry"), ("auto_reprice", "Auto reprice once", "check"),
        ("fallback", "Marketable-limit fallback", "check"), ("slippage", "PAPER slippage Rs/unit", "entry")])
]

class App:
    def __init__(self, root):
        self.root = root
        root.title("MAYANK NIFTY VWAP PULLBACK - ATM CE / PE BUY / SELL auto trader")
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
        ttk.Label(dash, text="Locked ATM contracts / NIFTY VWAP signal levels").pack(anchor="w", padx=8)
        f1, self.t_legs = self._tree(dash, [("leg", "Leg"), ("sym", "Locked contract"), ("ltp", "Option LTP"),
                                            ("close", "NIFTY close"), ("vwap", "VWAP"), ("upper", "Upper band"),
                                            ("lower", "Lower band"), ("state", "Signal state")],
                                     [45, 230, 80, 90, 90, 90, 90, 520], 3)
        f1.pack(fill="x", padx=8, pady=2)
        ttk.Label(dash, text="Placed trades (PAPER / LIVE placed by this app)").pack(anchor="w", padx=8)
        f2, self.t_trades = self._tree(dash, [("id", "#"), ("leg", "Leg"), ("sym", "Contract"), ("side", "Side"), ("qty", "Qty"), ("t", "Entry time"),
                                              ("px", "Entry px"), ("sl", "Option SL"), ("tp", "Option TP"), ("xt", "Exit time"), ("xp", "Exit px"),
                                              ("why", "Exit reason"), ("pnl", "P&L"), ("src", "Source"), ("st", "Status")],
                                       [28, 38, 210, 45, 45, 75, 70, 70, 70, 75, 70, 230, 80, 55, 70], 6)
        f2.pack(fill="both", expand=True, padx=8, pady=2)
        self.lbl_note = ttk.Label(dash, text="", foreground="#e65100", wraplength=1350)
        self.lbl_note.pack(anchor="w", padx=8)
        ttk.Label(dash, text="Strategy replay (NIFTY spot signals + locked ATM option execution; reconstructed, not placed)").pack(anchor="w", padx=8)
        f3, self.t_replay = self._tree(dash, [("n", "#"), ("ch", "Chart"), ("act", "Action"), ("sig", "Signal bar"), ("in", "Entry"), ("en", "Entry px"),
                                              ("sl", "Option SL"), ("trail", "Trail"), ("tp", "Option TP"), ("out", "Exit"), ("xp", "Exit px"), ("why", "Exit reason"),
                                              ("pnl", "P&L"), ("st", "Status")],
                                       [28, 50, 50, 70, 60, 75, 95, 55, 75, 60, 75, 240, 85, 65], 6)
        f3.pack(fill="both", expand=True, padx=8, pady=2)
        grid = ttk.Frame(sett)
        grid.pack(fill="both", expand=True, padx=8, pady=8)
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
        bb = ttk.Frame(sett)
        bb.pack(fill="x", padx=8, pady=4)
        ttk.Button(bb, text="Save settings", command=self.on_save).pack(side="left", padx=4)
        ttk.Button(bb, text="Generate / check Dhan token", command=self.on_test_dhan).pack(side="left", padx=4)
        ttk.Button(bb, text="Test AutoTrader", command=self.on_test_at).pack(side="left", padx=4)
        ttk.Label(sett, wraplength=1300, text="NIFTY spot is the only signal chart; ATM CE/PE are locked at market open. Signal direction: BUY ONLY = bullish NIFTY setups, SELL ONLY = bearish NIFTY setups, BOTH = both. Option action: BUY means bullish->BUY CE and bearish->BUY PE; SELL means bullish->SELL PE and bearish->SELL CE. Option premium SL uses Option premium SL points; R target and profit-lock trailing are managed in premium points with the correct direction for long/short options. SELL mode requires sufficient broker margin and permission. There is NO broker-side stop order: the app supervises option candles and exits at market, so keep this app and data connection running while a position is open. Start in PAPER mode.").pack(anchor="w", padx=10, pady=4)
        f4, self.t_sig = self._tree(sig, [("time", "Time"), ("leg", "Leg"), ("kind", "Event"), ("text", "Detail")], [140, 50, 90, 1000], 30)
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
            a = simpledialog.askstring("LIVE MODE", "LIVE mode places REAL orders via AutoTrader (%s).\nThere is NO broker stop: keep this app running.\nType LIVE to confirm:" % cfg["at_account"], parent=self.root)
            if (a or "").strip().upper() != "LIVE":
                return
        self._sig.clear()
        self.runner = Runner(cfg, self.log)
        self.runner.start()
        self.log("Started (%s | signal=%s | chart combination=%s)" %
                 (cfg["mode"], cfg.get("trade_mode", "BOTH"), cfg.get("chart_combo", "CE BUY + PE BUY")))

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
            now0 = now_ist()
            tok = mgr.ensure(now0 + timedelta(minutes=30))
            prof = DhanClient(cfg["dhan_client_id"], tok).profile()
            return mgr, tok, prof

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
        c = s["day"]["count"]
        self.lbl_info.config(text="Day %s | %s | NIFTY %sm | spot %s -> locked ATM %s | qty/trade %s | CE fills %s / PE fills %s | max trades %s" % (
            s["trade_day"] or "-", self.cfg["mode"], self.cfg["timeframe"], f2(s["spot"]) or "-", s["atm"] or "-",
            s["qty"], c.get("CE", 0), c.get("PE", 0), self.cfg["max_trades"]))
        self.lbl_pnl.config(text="Placed P&L closed %.2f | open %.2f | day %.2f" % (s["pnl_closed"], s["pnl_open"], s["day"]["pnl"]))
        self.lbl_alert.config(text=("ALERT: " + s["alert"]) if s["alert"] else "")
        rows = []
        for l in s["legs"]:
            i = l["info"]
            rows.append((l["name"], (l["name"], l["symbol"], f2(l["ltp"]), f2(i.get("close")),
                                     f2(i.get("vwap")), f2(i.get("upper")), f2(i.get("lower")), l["state"]), ""))
        self._fill(self.t_legs, rows)
        rows = []
        for t in s["trades"]:
            tag = "open" if t["status"] == "OPEN" else ("fail" if t["status"] != "CLOSED" else ("win" if (t["pnl"] or 0) > 0 else "loss"))
            rows.append((str(t["id"]), (t["id"], t["leg"], t["symbol"], t["side"], t["qty"], hms(t["entry_time"]), f2(t["entry_px"]), f2(t["sl"]),
                                        f2(t["tp"]), hms(t["exit_time"]), f2(t["exit_px"]), t["reason"], f2(t["pnl"]), t["source"], t["status"]), tag))
        self._fill(self.t_trades, rows)
        rows = []
        for n, r in enumerate(s["replay"], 1):
            rows.append((str(n), (n, r["chart"], r["action"], r["sig_t"].strftime("%H:%M"), r["entry_t"].strftime("%H:%M"), f2(r["entry"]), f2(r["sl"]),
                                  "ACTIVE" if r.get("trail_active") else "OFF", f2(r["tp"]), r["exit_t"].strftime("%H:%M") if r["exit_t"] else "-", f2(r["exit"]), r["reason"], f2(r["pnl"]), r["status"]), "replay"))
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
        print("%-3s %-3s %-4s qty %-4s in %-8s @ %-8s SL %-8s TP %-8s exit %-8s @ %-8s %-34s pnl %-9s %s %s" % (
            t["id"], t["leg"], t["side"], t["qty"], hms(t["entry_time"]), f2(t["entry_px"]), f2(t["sl"]), f2(t["tp"]),
            hms(t["exit_time"]), f2(t["exit_px"]), t["reason"], f2(t["pnl"]), t["source"], t["status"]))
    print("STRATEGY REPLAY")
    for n, r in enumerate(snap["replay"], 1):
        print("%-3d %-3s %-4s sig %s in %s @ %-8s SL %-8s TP %-8s exit %s @ %-8s %-26s pnl %s %s" % (
            n, r["chart"], r["action"], r["sig_t"].strftime("%H:%M"), r["entry_t"].strftime("%H:%M"), f2(r["entry"]), f2(r["sl"]),
            f2(r["tp"]), r["exit_t"].strftime("%H:%M") if r["exit_t"] else "-", f2(r["exit"]), r["reason"], f2(r["pnl"]), r["status"]))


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
        return {"bid": p - 0.05, "ask": p + 0.05, "ltp": p}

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


def _mk_bars(day, spec, total=75, flat=100.0):
    """spec = list of (o,h,l,c) for the first bars (5-minute); the rest are flat bars."""
    out = []
    t = datetime.combine(day, dtime(9, 15), tzinfo=IST)
    for i in range(total):
        if i < len(spec):
            o, h, l, c = spec[i]
        else:
            o, h, l, c = flat, flat + 0.2, flat - 0.2, flat
        out.append({"t": t, "o": o, "h": h, "l": l, "c": c, "v": 100.0})
        t += timedelta(minutes=5)
    return out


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
    return bad


def selftest():
    """Offline checks for the converted NIFTY VWAP strategy engine."""
    bad = 0
    def check(name, ok, detail=""):
        nonlocal bad
        print("%-34s %s %s" % (name, "OK" if ok else "FAIL", detail))
        if not ok:
            bad += 1

    cfg = dict(DEFAULTS)
    try:
        P = build_params(cfg)
        check("Pine inputs validate", P["tf"] in (1, 3, 5, 10, 15) and P["r_mult"] == 2.0)
    except Exception as e:
        P = build_params(dict(DEFAULTS, use_fixed_sl=False))
        check("Pine inputs validate", False, str(e))

    d = date(2026, 12, 1)
    bars = []
    # Deterministic intraday bars with volume; enough bars to build cumulative VWAP bands.
    px = 26000.0
    for i in range(90):
        t = datetime.combine(d, dtime(9, 15), tzinfo=IST) + timedelta(minutes=3*i)
        drift = 0.8 if i % 9 < 5 else -0.6
        o = px
        c = px + drift
        h = max(o, c) + 2.0
        l = min(o, c) - 2.0
        bars.append({"t": t, "o": o, "h": h, "l": l, "c": c, "v": 1000 + i * 5})
        px = c
    recs = compute_records(bars, P)
    check("VWAP records generated", len(recs) == len(bars) and all("vwap" in x and "upper" in x and "lower" in x for x in recs))
    check("VWAP band ordering", all(x["upper"] >= x["vwap"] >= x["lower"] for x in recs))
    check("Daily VWAP reset fields", recs[0]["vwap"] > 0 and recs[-1]["vwap"] > 0)

    # Validate reversal candle / risk math on a crafted signal candle.
    cfg2 = dict(DEFAULTS, use_fixed_sl=True, fixed_sl_points=20.0, min_risk=5.0, max_risk=60.0)
    P2 = build_params(cfg2)
    synthetic = [
        {"t": datetime.combine(d, dtime(9,15), tzinfo=IST), "o": 100, "h": 101, "l": 99, "c": 100, "v": 1000},
        {"t": datetime.combine(d, dtime(9,18), tzinfo=IST), "o": 100, "h": 103, "l": 99, "c": 102, "v": 1000},
    ]
    rr = compute_records(synthetic, P2)
    check("Fixed stop risk math", abs((rr[-1]["entryL"] - rr[-1]["slL"]) - 20.0) < 1e-9)
    check("R target math", abs(rr[-1]["tpL"] - (rr[-1]["entryL"] + 40.0)) < 1e-9)

    # Spot-driven routing and premium-side risk checks for option BUY and SELL.
    replay_times = [datetime.combine(d, dtime(9, 30), tzinfo=IST),
                    datetime.combine(d, dtime(9, 33), tzinfo=IST),
                    datetime.combine(d, dtime(9, 36), tzinfo=IST)]
    index_test = [
        {"t": replay_times[0], "m": 570, "o": 99, "h": 99, "l": 95, "c": 98,
         "is_sq": False, "in_entry": True, "setupL": True, "setupS": False,
         "entryL": 100, "slL": 80, "entryS": 90, "slS": 110},
        {"t": replay_times[1], "m": 573, "o": 99, "h": 101, "l": 95, "c": 100,
         "is_sq": False, "in_entry": True, "setupL": False, "setupS": False,
         "entryL": 100, "slL": 80, "entryS": 90, "slS": 110},
        {"t": replay_times[2], "m": 576, "o": 100, "h": 105, "l": 79, "c": 90,
         "is_sq": False, "in_entry": True, "setupL": False, "setupS": False,
         "entryL": 100, "slL": 80, "entryS": 90, "slS": 110},
    ]
    option_test = {
        "CE": [{"t": replay_times[1], "o": 100, "h": 102, "l": 98, "c": 100, "v": 1},
               {"t": replay_times[2], "o": 100, "h": 105, "l": 79, "c": 90, "v": 1}],
        "PE": [{"t": replay_times[1], "o": 100, "h": 102, "l": 98, "c": 100, "v": 1},
               {"t": replay_times[2], "o": 121, "h": 125, "l": 119, "c": 122, "v": 1}],
    }
    replay_buy_p = build_params(dict(DEFAULTS, trade_mode="BUY ONLY", chart_combo="CE BUY + PE BUY", use_profit_trail=False))
    buy_trades, _ = simulate_spot_option(index_test, option_test, replay_buy_p, 1, d, final=True)
    check("Bullish spot routes to BUY CE", bool(buy_trades and buy_trades[0]["chart"] == "CE" and buy_trades[0]["action"] == "BUY"))
    replay_sell_p = build_params(dict(DEFAULTS, trade_mode="BUY ONLY", chart_combo="CE SELL + PE BUY", use_profit_trail=False))
    sell_trades, _ = simulate_spot_option(index_test, option_test, replay_sell_p, 1, d, final=True)
    check("Bullish spot routes to SELL CE", bool(sell_trades and sell_trades[0]["chart"] == "CE" and sell_trades[0]["action"] == "SELL"))
    bearish_test = [dict(x, setupL=False, setupS=(i == 0), entryS=90, slS=110,
                         h=(89 if i == 1 else x["h"]), l=(88 if i == 1 else x["l"]))
                    for i, x in enumerate(index_test)]
    bearish_p = build_params(dict(DEFAULTS, trade_mode="SELL ONLY", chart_combo="CE SELL + PE BUY", use_profit_trail=False))
    bearish_trades, _ = simulate_spot_option(bearish_test, option_test, bearish_p, 1, d, final=True)
    check("Bearish spot routes to BUY PE", bool(bearish_trades and bearish_trades[0]["chart"] == "PE" and bearish_trades[0]["action"] == "BUY"))
    mixed_test = [dict(x, setupS=(i == 0), entryS=90, slS=110,
                       h=(101 if i == 1 else x["h"]), l=(89 if i == 1 else x["l"]))
                  for i, x in enumerate(index_test)]
    mixed_p = build_params(dict(DEFAULTS, trade_mode="BOTH", chart_combo="CE BUY + PE SELL", max_open=2, use_profit_trail=False))
    mixed_trades, _ = simulate_spot_option(mixed_test, option_test, mixed_p, 1, d, final=True)
    mixed_actions = {(x["chart"], x["action"]) for x in mixed_trades}
    check("Mixed mode opens CE BUY and PE SELL", {("CE", "BUY"), ("PE", "SELL")} <= mixed_actions)

    check("ATM selector available", callable(select_contracts))
    check("Dhan client available", callable(DhanClient))
    check("AutoTrader client available", callable(ATClient))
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
