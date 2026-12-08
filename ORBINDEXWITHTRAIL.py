#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MAYANK PRO ORB  |  ATM CE + ATM PE option charts  |  PAPER + LIVE + BACKTEST  |  Dhan data, AutoTrader orders
=============================================================================================================

Python port of the Pine strategy "PRO ORB - Intraday Risk Management [Clean]".

- At the market open the index spot is read and the ATM CALL and ATM PUT are LOCKED for the day
    (nearest expiry, strike nearest to the first 1-minute close of the index).
- The ORB strategy runs on the CE option chart and on the PE option chart separately:
        ORB      = high / low of the first ORB-bars candles from 09:15 (default 4)
        LONG     = close breaks above ORB high (2-bar confirmation) + pro filters + optional R1/S1 -> BUY that option
        SHORT    = close breaks below ORB low  (2-bar confirmation) + pro filters + optional R1/S1 -> SELL that option
        STOP     = ORB midpoint / original ORB range / fixed points from entry / R1-S1 close-back
        TARGET   = RR x ORB range (from the signal close) or ORB expansion (+50% / +100%)
        EXIT     = target / stop / max-hold bars / force exit 15:15
        FILTERS  = ORB size > ATR x mult, ATR > 0.8 x SMA(ATR,20), close vs SMA(50) trend, optional R1/S1
    Trade direction: Buy Only (default) / Sell Only / Both.  "Sell" = naked option selling (needs margin).
- PAPER, LIVE, and BACKTEST.

Install:  pip install requests AutoTrader-Web-API-Stocks-Developer
Run:      python mayank_pro_orb_autotrader.py                                          (GUI)
          python mayank_pro_orb_autotrader.py --headless                               (console, uses orb_config.json)
          python mayank_pro_orb_autotrader.py --backtest --from 2026-11-01 --to 2026-11-30
          python mayank_pro_orb_autotrader.py --backtest --backtest-offline --from 2026-08-03 --to 2026-08-21
          python mayank_pro_orb_autotrader.py --selftest                               (offline test with fake data)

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
    from tkinter import ttk, messagebox, simpledialog, filedialog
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
    "index": "NIFTY 50", "mode": "PAPER", "trade_mode": "Buy Only", "timeframe": 5,
    "expiry_selection": "Near Expiry",
    "lots": 1, "lot_size": 0, "max_capital": 20000.0, "ref_premium": 250.0, "max_open": 1,
    "trade_ce": True, "trade_pe": True, "limit_scope": "TOTAL",
    "orb_bars": 4, "rr": 2.0, "use_max_trades": True, "max_trades": 3,
    "use_orb_target": False, "orb_target": "100%", "show_50": True, "show_100": True,
    "entry_start": "09:15", "last_entry": "14:00", "force_exit": "15:15",
    "use_orb_mid_sl": True, "use_original_sl": True,
    "sl_basis": "Candle Close Basis",
    "use_trailing_sl": True, "trail_activation": 15.0, "trail_distance": 15.0,
    "use_fixed_sl": False, "fixed_sl_pts": 25.0,
    "use_r1_s1_filter": False, "use_r1_s1_sl": False,
    "use_max_hold": True, "max_hold_bars": 20,
    "use_pro_filters": True, "atr_length": 14, "atr_mult": 0.5, "use_2bar": True, "trend_ma_len": 50,
    "entry_buffer": 1.0, "limit_wait": 3, "max_slip": 2.0, "price_tick": 0.05,
    "auto_reprice": True, "fallback": True, "slippage": 0.0,
    "lock_time": "09:16:05", "refresh_sec": 5, "lookback_days": 5, "max_daily_loss": 0.0, "day": "",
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
        self.token_provider = None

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
# Dhan automatic token (PIN + TOTP)
# =============================================================================
def totp_now(secret, t=None, step=30, digits=6):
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

    def ensure(self, need_until=None):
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
        with self.lock:
            if self.current and failed_token and self.current != failed_token:
                return self.current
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
    """Select ATM CE/PE using the chosen listed expiry.

    Near Expiry = first available expiry on/after trade_day.
    Next Expiry = second available expiry on/after trade_day.
    """
    ds = trade_day.strftime("%Y-%m-%d")
    exps = sorted({str(r["expiry"])[:10] for r in rows
                   if r.get("expiry") and str(r["expiry"])[:10] >= ds})
    if not exps:
        raise RuntimeError("No %s expiries on/after %s in the instrument master" % (root, ds))

    choice = str(expiry_selection or "Near Expiry").strip().lower()
    expiry_index = {"near expiry": 0, "near": 0, "next expiry": 1, "next": 1}.get(choice)
    if expiry_index is None:
        raise ValueError("Expiry selection must be Near Expiry or Next Expiry")
    if len(exps) <= expiry_index:
        requested = "Next Expiry" if expiry_index == 1 else "Near Expiry"
        raise RuntimeError("%s selected, but only %d eligible expiry/expiries are available for %s on %s"
                           % (requested, len(exps), root, ds))
    exp = exps[expiry_index]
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
# PRO ORB strategy
# =============================================================================
def build_params(c):
    tm = str(c["trade_mode"]).strip().upper()
    if tm not in ("BUY ONLY", "SELL ONLY", "BOTH"):
        raise ValueError("Trade direction must be Buy Only, Sell Only or Both")
    has_sl = bool(c["use_orb_mid_sl"] or c["use_original_sl"] or c.get("use_fixed_sl") or c.get("use_r1_s1_sl"))
    if not has_sl:
        raise ValueError("Select at least one stop loss (ORB midpoint, original ORB range, fixed points SL, or R1/S1 SL) - trading without a stop is not allowed")
    fixed_pts = float(c.get("fixed_sl_pts", 25.0))
    if bool(c.get("use_fixed_sl")) and fixed_pts <= 0:
        raise ValueError("Fixed stop loss points must be greater than 0")
    if float(c.get("trail_activation", 15.0)) <= 0 or float(c.get("trail_distance", 15.0)) <= 0:
        raise ValueError("Trailing activation and trailing distance must be greater than 0")
    if int(c["timeframe"]) not in (1, 3, 5, 10, 15):
        raise ValueError("Timeframe must be 1, 3, 5, 10 or 15")
    if int(c["orb_bars"]) < 1:
        raise ValueError("ORB bars must be at least 1")
    if int(c["max_open"]) < 1:
        raise ValueError("Max open positions must be at least 1")
    tgt = str(c["orb_target"]).strip()
    if tgt not in ("50%", "100%"):
        raise ValueError("ORB expansion target must be 50% or 100%")
    scope = str(c["limit_scope"]).strip().upper()
    if scope not in ("TOTAL", "PER CHART"):
        raise ValueError("Trade limit scope must be TOTAL or PER CHART")
    return {
        "tf": int(c["timeframe"]), "orb_bars": int(c["orb_bars"]), "rr": float(c["rr"]),
        "long_ok": tm in ("BUY ONLY", "BOTH"), "short_ok": tm in ("SELL ONLY", "BOTH"),
        "use_max_trades": bool(c["use_max_trades"]), "max_trades": int(c["max_trades"]), "scope": scope,
        "start_min": hhmm(c["entry_start"]), "last_min": hhmm(c["last_entry"]), "force_min": hhmm(c["force_exit"]),
        "use_mid": bool(c["use_orb_mid_sl"]), "use_orig": bool(c["use_original_sl"]),
        "use_fixed_sl": bool(c.get("use_fixed_sl", False)), "fixed_sl_pts": fixed_pts,
        "sl_basis": str(c.get("sl_basis", "Candle Close Basis")),
        "use_trailing_sl": bool(c.get("use_trailing_sl", True)),
        "trail_activation": float(c.get("trail_activation", 15.0)),
        "trail_distance": float(c.get("trail_distance", 15.0)),
        "use_r1_s1_filter": bool(c.get("use_r1_s1_filter", False)), "use_r1_s1_sl": bool(c.get("use_r1_s1_sl", False)),
        "use_hold": bool(c["use_max_hold"]), "hold_bars": int(c["max_hold_bars"]),
        "use_pro": bool(c["use_pro_filters"]), "atr_len": int(c["atr_length"]), "atr_mult": float(c["atr_mult"]),
        "use_2bar": bool(c["use_2bar"]), "ma_len": int(c["trend_ma_len"]),
        "use_orb_tp": bool(c["use_orb_target"]), "orb_tp": tgt, "show50": bool(c["show_50"]), "show100": bool(c["show_100"]),
        "orb_tp_active": bool(c["use_orb_target"]) and (bool(c["show_50"]) if tgt == "50%" else bool(c["show_100"])),
        "ref_premium": float(c["ref_premium"]), "max_capital": float(c["max_capital"]),
        "max_open": int(c["max_open"]), "chart_on": {"CE": bool(c["trade_ce"]), "PE": bool(c["trade_pe"])},
    }


def compute_records(bars, P):
    recs = []
    cur = None
    oh = ol = None
    cnt = 0
    day_h = day_l = day_c = None
    prev_dh = prev_dl = prev_dc = None
    r1 = s1 = None
    atr = None
    trs, atr_vals, closes = [], [], []
    prev_c = None
    L = P["atr_len"]
    for b in bars:
        d = b["t"].date()
        if d != cur:
            if cur is not None and day_h is not None and day_l is not None and day_c is not None:
                prev_dh, prev_dl, prev_dc = day_h, day_l, day_c
                pivot = (prev_dh + prev_dl + prev_dc) / 3.0
                r1 = 2.0 * pivot - prev_dl
                s1 = 2.0 * pivot - prev_dh
            cur, oh, ol, cnt = d, None, None, 0
            day_h = day_l = day_c = None
        m = b["t"].hour * 60 + b["t"].minute
        h, l, c = b["h"], b["l"], b["c"]
        day_h = h if day_h is None else max(day_h, h)
        day_l = l if day_l is None else min(day_l, l)
        day_c = c
        tr = (h - l) if prev_c is None else max(h - l, abs(h - prev_c), abs(l - prev_c))
        if atr is None:
            trs.append(tr)
            if len(trs) >= L:
                atr = sum(trs[-L:]) / L
        else:
            atr = (atr * (L - 1) + tr) / L
        if atr is not None:
            atr_vals.append(atr)
        closes.append(c)
        if m >= P["start_min"] and cnt < P["orb_bars"]:
            oh = h if oh is None else max(oh, h)
            ol = l if ol is None else min(ol, l)
            cnt += 1
        ready = cnt >= P["orb_bars"] and oh is not None
        rng = (oh - ol) if ready else None
        mid = (oh + ol) / 2.0 if ready else None
        sma_atr = sum(atr_vals[-20:]) / 20.0 if len(atr_vals) >= 20 else None
        ma = sum(closes[-P["ma_len"]:]) / P["ma_len"] if len(closes) >= P["ma_len"] else None
        atr_ok = bool(ready and atr is not None and rng > atr * P["atr_mult"])
        vol_ok = bool(atr is not None and sma_atr is not None and atr > sma_atr * 0.8)
        t_long = bool(ma is not None and c > ma)
        t_short = bool(ma is not None and c < ma)
        if P["use_2bar"]:
            raw_long = bool(ready and prev_c is not None and c > oh and prev_c > oh)
            raw_short = bool(ready and prev_c is not None and c < ol and prev_c < ol)
        else:
            raw_long = bool(ready and prev_c is not None and c > oh and prev_c <= oh)
            raw_short = bool(ready and prev_c is not None and c < ol and prev_c >= ol)
        r1_ok = (not P["use_r1_s1_filter"]) or (r1 is not None and c > r1)
        s1_ok = (not P["use_r1_s1_filter"]) or (s1 is not None and c < s1)
        pro_long = raw_long and r1_ok and (not P["use_pro"] or (atr_ok and vol_ok and t_long))
        pro_short = raw_short and s1_ok and (not P["use_pro"] or (atr_ok and vol_ok and t_short))
        time_ok = P["start_min"] <= m <= P["last_min"]
        recs.append({"t": b["t"], "m": m, "o": b["o"], "h": h, "l": l, "c": c, "ready": ready, "cnt": cnt,
                     "orb_high": oh if ready else None, "orb_low": ol if ready else None, "orb_mid": mid,
                     "orb_range": rng, "r1": r1, "s1": s1,
                     "long_50": (oh + rng * 0.5) if ready else None, "long_100": (oh + rng) if ready else None,
                     "short_50": (ol - rng * 0.5) if ready else None, "short_100": (ol - rng) if ready else None,
                     "atr": atr, "atr_ok": atr_ok, "vol_ok": vol_ok, "ma": ma,
                     "t_long": t_long, "t_short": t_short,
                     "long": bool(pro_long and time_ok and ready), "short": bool(pro_short and time_ok and ready)})
        prev_c = c
    return recs


def levels(rec, sign, P):
    c, rng, mid = rec["c"], rec["orb_range"], rec["orb_mid"]
    fixed_pts = float(P.get("fixed_sl_pts") or 0.0)
    use_fixed = bool(P.get("use_fixed_sl")) and fixed_pts > 0
    if sign == 1:
        cands = []
        if P["use_mid"] and mid is not None:
            cands.append(mid)
        if P["use_orig"] and rng is not None:
            cands.append(c - rng)
        if use_fixed:
            cands.append(c - fixed_pts)
        sl = max(cands) if cands else None
        if P["orb_tp_active"]:
            tp = rec["long_50"] if P["orb_tp"] == "50%" else rec["long_100"]
        else:
            tp = c + rng * P["rr"]
    else:
        cands = []
        if P["use_mid"] and mid is not None:
            cands.append(mid)
        if P["use_orig"] and rng is not None:
            cands.append(c + rng)
        if use_fixed:
            cands.append(c + fixed_pts)
        sl = min(cands) if cands else None
        if P["orb_tp_active"]:
            tp = rec["short_50"] if P["orb_tp"] == "50%" else rec["short_100"]
        else:
            tp = c - rng * P["rr"]
    return sl, tp


def target_reached(sign, tp, close, P):
    return bool(P["orb_tp_active"] and tp is not None and ((sign == 1 and tp <= close) or (sign == -1 and tp >= close)))


def intrabar_exit(ps, r, P=None):
    """Exit on target touch; stop loss uses selectable Touch Basis or Candle Close Basis."""
    o, h, l, c = r["o"], r["h"], r["l"], r["c"]
    sl, tp = ps["sl"], ps["tp"]
    # Profit-lock trailing: activate after the option moves +activation points,
    # then trail the best favorable price by the configured distance.
    if P and P.get("use_trailing_sl"):
        activation = float(P.get("trail_activation", 15.0))
        distance = float(P.get("trail_distance", 15.0))
        entry = float(ps.get("entry", ps.get("entry_px", o)))
        if ps["sign"] == 1:
            ps["trail_peak"] = max(float(ps.get("trail_peak", entry)), h)
            if ps["trail_peak"] - entry >= activation:
                ps["trail_active"] = True
                candidate = ps["trail_peak"] - distance
                sl = candidate if sl is None else max(float(sl), candidate)
        else:
            ps["trail_trough"] = min(float(ps.get("trail_trough", entry)), l)
            if entry - ps["trail_trough"] >= activation:
                ps["trail_active"] = True
                candidate = ps["trail_trough"] + distance
                sl = candidate if sl is None else min(float(sl), candidate)
        ps["sl"] = sl
    close_basis = bool(P and P.get("sl_basis") == "Candle Close Basis")
    r1_sl = bool(P and P.get("use_r1_s1_sl"))
    r1, s1 = r.get("r1"), r.get("s1")
    near_high = abs(h - o) < abs(o - l)

    # Targets remain touch-based in both modes.
    if ps["sign"] == 1:
        hit_tp = tp is not None and (o >= tp or h >= tp)
        if close_basis:
            hit_sl = sl is not None and c <= sl
            if hit_sl and hit_tp:
                return (tp, "TARGET") if near_high else (c, "STOP LOSS (candle close)")
            if hit_tp:
                return (o, "TARGET (gap)") if o >= tp else (tp, "TARGET")
            if hit_sl:
                return c, "STOP LOSS (candle close)"
        else:
            if sl is not None and o <= sl:
                return o, "STOP LOSS (gap)"
            if tp is not None and o >= tp:
                return o, "TARGET (gap)"
            hit_sl = sl is not None and l <= sl
            if hit_sl and hit_tp:
                return (tp, "TARGET") if near_high else (sl, "STOP LOSS")
            if hit_tp:
                return tp, "TARGET"
            if hit_sl:
                return sl, "STOP LOSS"
        if r1_sl and r1 is not None and c <= r1:
            return c, "STOP LOSS (close below R1)"
    else:
        hit_tp = tp is not None and (o <= tp or l <= tp)
        if close_basis:
            hit_sl = sl is not None and c >= sl
            if hit_sl and hit_tp:
                return (sl, "STOP LOSS (candle close)") if near_high else (tp, "TARGET")
            if hit_tp:
                return (o, "TARGET (gap)") if o <= tp else (tp, "TARGET")
            if hit_sl:
                return c, "STOP LOSS (candle close)"
        else:
            if sl is not None and o >= sl:
                return o, "STOP LOSS (gap)"
            if tp is not None and o <= tp:
                return o, "TARGET (gap)"
            hit_sl = sl is not None and h >= sl
            if hit_sl and hit_tp:
                return (sl, "STOP LOSS") if near_high else (tp, "TARGET")
            if hit_tp:
                return tp, "TARGET"
            if hit_sl:
                return sl, "STOP LOSS"
        if r1_sl and s1 is not None and c >= s1:
            return c, "STOP LOSS (close above S1)"
    return None


def simulate(recs_by_chart, P, qty, day, final=True):
    idx = {ch: {r["t"]: r for r in recs_by_chart.get(ch, []) if r["t"].date() == day} for ch in ("CE", "PE")}
    times = sorted(set(idx["CE"]) | set(idx["PE"]))
    tf = timedelta(minutes=P["tf"])
    pos = {"CE": None, "PE": None}
    pend = {"CE": None, "PE": None}
    counts = {"CE": 0, "PE": 0}
    trades, events = [], []
    orb_seen = set()

    def ev(t, ch, kind, text):
        events.append({"time": fmt_dt(t), "leg": ch, "kind": kind, "text": text})

    def close_trade(ch, t, px, reason):
        ps = pos[ch]
        pos[ch] = None
        px = float(px)
        ps.update(exit_t=t, exit=px, reason=reason, status="CLOSED", pnl=ps["sign"] * (px - ps["entry"]) * ps["qty"])
        trades.append(ps)
        ev(t, ch, "EXIT", "%s @ %.2f" % (reason, px))

    for t in times:
        for ch in ("CE", "PE"):
            r = idx[ch].get(t)
            if r is None:
                continue
            m = r["m"]
            if r["ready"] and ch not in orb_seen:
                orb_seen.add(ch)
                ev(t + tf, ch, "ORB", "ORB formed: high %.2f low %.2f mid %.2f range %.2f" % (r["orb_high"], r["orb_low"], r["orb_mid"], r["orb_range"]))
            if pend[ch]:
                p = pend[ch]
                pend[ch] = None
                entry_px = r["o"]
                fixed_pts = float(P.get("fixed_sl_pts") or 0.0)
                if P.get("use_fixed_sl") and fixed_pts > 0:
                    fsl = (entry_px - fixed_pts) if p["sign"] == 1 else (entry_px + fixed_pts)
                    if p["sl"] is None:
                        p["sl"] = fsl
                    else:
                        p["sl"] = max(p["sl"], fsl) if p["sign"] == 1 else min(p["sl"], fsl)
                pos[ch] = {"day": str(day), "chart": ch, "sign": p["sign"], "action": "BUY" if p["sign"] == 1 else "SELL", "sig_t": p["t"],
                            "entry_t": t, "entry": entry_px, "sl": p["sl"], "tp": p["tp"], "bars": 0, "exit_next": None,
                           "trail_peak": entry_px, "trail_trough": entry_px, "trail_active": False,
                           "qty": qty, "exit_t": None, "exit": None, "reason": "", "status": "OPEN", "pnl": 0.0}
                ev(t, ch, "ENTRY", "%s filled @ %.2f | SL %s | target %s" % (pos[ch]["action"], entry_px, f2(p["sl"]), f2(p["tp"])))
            elif pos[ch]:
                ps = pos[ch]
                px = reason = None
                if m >= P["force_min"]:
                    px, reason = r["o"], "FORCE EXIT"
                elif ps["exit_next"]:
                    px, reason = r["o"], ps["exit_next"]
                else:
                    res = intrabar_exit(ps, r, P)
                    if res:
                        px, reason = res
                if px is not None:
                    close_trade(ch, t, px, reason)
            if pos[ch]:
                pos[ch]["bars"] += 1
                if P["use_hold"] and pos[ch]["bars"] >= P["hold_bars"] and not pos[ch]["exit_next"]:
                    pos[ch]["exit_next"] = "MAX HOLD EXIT"
            if pos[ch] is None and pend[ch] is None:
                sign = 0
                if r["long"] and P["long_ok"]:
                    sign = 1
                elif r["short"] and P["short_ok"]:
                    sign = -1
                if sign:
                    sl, tp = levels(r, sign, P)
                    why = None
                    if not P["chart_on"][ch]:
                        why = "chart disabled"
                    elif P["use_max_trades"] and (counts[ch] if P["scope"] == "PER CHART" else sum(counts.values())) >= P["max_trades"]:
                        why = "max trades per day reached"
                    elif sum(1 for k in ("CE", "PE") if pos[k] or pend[k]) >= P["max_open"]:
                        why = "max open positions reached"
                    elif sign == 1 and r["c"] > P["ref_premium"]:
                        why = "premium %.2f above ceiling %.2f" % (r["c"], P["ref_premium"])
                    elif sign == 1 and qty * r["c"] > P["max_capital"]:
                        why = "capital cap exceeded"
                    elif target_reached(sign, tp, r["c"], P):
                        why = "ORB expansion target %s already reached by the signal close" % P["orb_tp"]
                    if why:
                        ev(t + tf, ch, "BLOCKED", "%s signal skipped: %s" % ("BUY" if sign == 1 else "SELL", why))
                    else:
                        pend[ch] = {"sign": sign, "t": t, "sl": sl, "tp": tp}
                        counts[ch] += 1
                        ev(t + tf, ch, "SIGNAL", "%s signal: close %.2f %s ORB %s %.2f | SL %s | target %s" % (
                            "BUY" if sign == 1 else "SELL", r["c"], "above" if sign == 1 else "below",
                            "high" if sign == 1 else "low", r["orb_high"] if sign == 1 else r["orb_low"], f2(sl), f2(tp)))
    last = {ch: (max(idx[ch]) if idx[ch] else None) for ch in ("CE", "PE")}
    for ch in ("CE", "PE"):
        if pos[ch]:
            lr = idx[ch][last[ch]]
            if final:
                close_trade(ch, last[ch], lr["c"], "EOD CLOSE (last candle)")
            else:
                ps = pos[ch]
                ps["pnl"] = ps["sign"] * (lr["c"] - ps["entry"]) * ps["qty"]
                trades.append(ps)
    trades.sort(key=lambda x: x["entry_t"])
    return trades, events


# =============================================================================
# Multi-day backtester
# =============================================================================
def run_backtest(cfg, start_day, end_day, dhan=None, chain_fn=None, log=print):
    """Run multi-day historical backtest from start_day to end_day (inclusive)."""
    P = build_params(cfg)
    idx_meta = INDEXES[cfg["index"]]
    root, exch = idx_meta[1], idx_meta[2]
    slip = float(cfg.get("slippage") or 0.0)
    lookback = int(cfg.get("lookback_days") or 5) + 4
    lot_cfg = int(cfg.get("lot_size") or 0)
    lots = int(cfg.get("lots") or 1)

    if dhan is None:
        if not cfg.get("dhan_client_id"):
            raise RuntimeError("Dhan Client ID missing (Settings tab) or pass --backtest-offline")
        mgr = DhanTokenManager(cfg, log)
        tok = mgr.ensure(now_ist() + timedelta(minutes=30))
        dhan = DhanClient(cfg["dhan_client_id"], tok)
        dhan.token_provider = mgr.recover

    master_rows = None
    if chain_fn is None:
        master_rows = load_options(root, exch, log)

    all_trades = []
    daily_rows = []
    days_tested = 0
    cum_pnl = 0.0
    peak_pnl = 0.0
    max_dd = 0.0

    cur = start_day
    while cur <= end_day:
        if cur.weekday() >= 5:
            cur += timedelta(days=1)
            continue
        idx_bars = dhan.intraday(
            idx_meta[0], idx_meta[3], "INDEX", 1,
            datetime.combine(cur, dtime(9, 15), tzinfo=IST),
            datetime.combine(cur, dtime(15, 31), tzinfo=IST),
        )
        if not idx_bars:
            cur += timedelta(days=1)
            continue

        spot = idx_bars[0]["c"]
        rows = chain_fn(cur) if chain_fn is not None else master_rows
        try:
            atm, contracts = select_contracts(rows, cur, spot, root, cfg.get("expiry_selection", "Near Expiry"))
        except Exception as e:
            log("Skipping %s: %s" % (cur, e))
            cur += timedelta(days=1)
            continue

        lot_units = lot_cfg or int(contracts["CE"].get("lot") or 0) or 65
        qty = lots * lot_units
        frm = datetime.combine(cur - timedelta(days=lookback), dtime(9, 15), tzinfo=IST)
        to = datetime.combine(cur, dtime(15, 31), tzinfo=IST)
        ref_now = datetime.combine(cur, dtime(15, 35), tzinfo=IST)

        recs_by = {}
        for side in ("CE", "PE"):
            raw = dhan.intraday(contracts[side]["sec_id"], idx_meta[4], "OPTIDX", 1, frm, to)
            bars = resample_bars(raw, P["tf"], ref_now)
            recs_by[side] = compute_records(bars, P)

        day_trades, _ = simulate(recs_by, P, qty, cur, final=True)
        day_pnl = 0.0
        for tr in day_trades:
            tr["symbol"] = contracts[tr["chart"]]["at_symbol"]
            tr["atm"] = atm
            if slip:
                adj_entry = tr["entry"] + (slip if tr["sign"] == 1 else -slip)
                adj_exit = tr["exit"] - (slip if tr["sign"] == 1 else -slip)
                tr["entry"] = round(adj_entry, 2)
                tr["exit"] = round(adj_exit, 2)
                tr["pnl"] = round(tr["sign"] * (adj_exit - adj_entry) * tr["qty"], 2)
            else:
                tr["pnl"] = round(float(tr["pnl"]), 2)
            day_pnl = round(day_pnl + tr["pnl"], 2)

        days_tested += 1
        cum_pnl = round(cum_pnl + day_pnl, 2)
        peak_pnl = max(peak_pnl, cum_pnl)
        max_dd = max(max_dd, round(peak_pnl - cum_pnl, 2))
        all_trades.extend(day_trades)
        daily_rows.append({
            "day": str(cur),
            "spot": round(spot, 2),
            "atm": atm,
            "trades": len(day_trades),
            "pnl": day_pnl,
            "cum_pnl": cum_pnl,
        })
        log("Backtest %s | spot %.2f ATM %s | trades=%d | day P&L %+.2f | cum %+.2f" % (
            cur, spot, atm, len(day_trades), day_pnl, cum_pnl))
        cur += timedelta(days=1)

    wins = [t for t in all_trades if (t.get("pnl") or 0.0) > 0]
    losses = [t for t in all_trades if (t.get("pnl") or 0.0) < 0]
    gross_win = sum(t["pnl"] for t in wins)
    gross_loss = abs(sum(t["pnl"] for t in losses))
    pf = round(gross_win / gross_loss, 2) if gross_loss > 0 else (999.0 if gross_win > 0 else 0.0)
    win_rate = round((len(wins) / len(all_trades) * 100.0), 2) if all_trades else 0.0

    return {
        "from": str(start_day),
        "to": str(end_day),
        "days_tested": days_tested,
        "total_trades": len(all_trades),
        "wins": len(wins),
        "losses": len(losses),
        "win_rate": win_rate,
        "net_pnl": cum_pnl,
        "max_dd": max_dd,
        "profit_factor": pf,
        "daily": daily_rows,
        "trades": all_trades,
    }


def print_backtest_summary(res):
    print("\n=== BACKTEST SUMMARY (%s to %s) ===" % (res["from"], res["to"]))
    print("Days tested   : %d" % res["days_tested"])
    print("Total trades  : %d  (Wins: %d | Losses: %d | Win rate: %.2f%%)" % (
        res["total_trades"], res["wins"], res["losses"], res["win_rate"]))
    print("Net P&L       : Rs %+.2f" % res["net_pnl"])
    print("Max Drawdown  : Rs %.2f" % res["max_dd"])
    print("Profit Factor : %.2f" % res["profit_factor"])
    print("\nDAILY BREAKDOWN")
    for d in res["daily"]:
        print("%-12s spot %-9s ATM %-8s trades %-3d day P&L %+10.2f  cum P&L %+10.2f" % (
            d["day"], f2(d["spot"]), d["atm"], d["trades"], d["pnl"], d["cum_pnl"]))
    print("\nTRADES")
    for n, t in enumerate(res["trades"], 1):
        print("%-3d %-10s %-3s %-22s %-4s qty %-4d in %-5s @ %-7.2f SL %-7s TP %-7s out %-5s @ %-7.2f %-26s P&L %+9.2f" % (
            n, t["day"], t["chart"], t.get("symbol", ""), t["action"], t["qty"],
            t["entry_t"].strftime("%H:%M"), t["entry"], f2(t["sl"]), f2(t["tp"]),
            t["exit_t"].strftime("%H:%M") if t["exit_t"] else "-", t["exit"] or 0.0, t["reason"], t["pnl"]))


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
        self._tl = {}
        self._orders_cache, self._ord_ts = {}, 0.0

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
                      "expiry_selection": str(self.cfg.get("expiry_selection", "Near Expiry")),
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
        requested_expiry = str(self.cfg.get("expiry_selection", "Near Expiry")).strip()
        if st and st.get("legs"):
            self.spot = float(st.get("spot") or 0)
            self.atm = st.get("atm")
            saved_legs = st["legs"]
            saved_expiries = {str(v.get("expiry", "")) for v in saved_legs.values()}
            saved_expiries.discard("")
            saved_expiry = next(iter(saved_expiries)) if len(saved_expiries) == 1 else None
            if saved_expiry and str(st.get("expiry_selection", "Near Expiry")).strip().lower() == requested_expiry.lower():
                contracts = saved_legs
                self.log("Restored %s locked ATM %s | expiry %s from saved state" % (requested_expiry, self.atm, saved_expiry))
            else:
                # A prior session may have saved the other expiry choice. Re-select using
                # the current dropdown instead of silently restoring stale CE/PE symbols.
                open_trades = [t for t in st.get("trades", []) if str(t.get("status", "")).upper() == "OPEN"]
                if open_trades:
                    raise RuntimeError("Saved state contains OPEN trades on expiry %s. Square off/close them first; refusing to switch to %s." % (saved_expiry or "unknown", requested_expiry))
                rows = self.chain if self.chain is not None else load_options(root, exch, self.log)
                self.atm, contracts = select_contracts(rows, self.trade_day, self.spot, root, requested_expiry)
                self.log("Expiry setting changed: selected %s | ATM %s | expiry %s (saved closed-trade history will be retained)" % (requested_expiry, self.atm, contracts["CE"]["expiry"]))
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
            self.atm, contracts = select_contracts(rows, self.trade_day, spot, root, requested_expiry)
            self.log("Index %.2f -> %s ATM %s locked: %s | %s" % (spot, requested_expiry, self.atm, contracts["CE"]["at_symbol"], contracts["PE"]["at_symbol"]))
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

    def _ref_now(self):
        return self.now() if self.live_day else self._dt(self.trade_day, dtime(15, 35))

    def _fetch_raw(self, leg):
        frm = self._dt(self.trade_day - timedelta(days=int(self.cfg["lookback_days"]) + 4), dtime(9, 15))
        to = self._dt(self.trade_day, dtime(15, 31))
        return self.dc.intraday(leg["sec_id"], self.idx[4], "OPTIDX", 1, frm, to)

    def _recompute(self, prime=False):
        now = self._ref_now()
        recs_by, new_items = {}, []
        for side in ("CE", "PE"):
            leg = self.legs[side]
            try:
                raw = self._fetch_raw(leg)
            except Exception as e:
                self._throttled("raw" + side, "Candle refresh failed for %s: %s" % (side, e))
                raw = []
            if raw:
                leg["raw"] = raw
            bars = resample_bars(leg["raw"], self.TF, now)
            recs = compute_records(bars, self.P)
            recs_by[side] = recs
            lt = leg["last_t"]
            for r in recs:
                if r["t"].date() == self.trade_day and (lt is None or r["t"] > lt):
                    new_items.append((r["t"], 0 if side == "CE" else 1, side, r))
            with self.lock:
                leg["bars"], leg["recs"] = bars, recs
                today = [r for r in recs if r["t"].date() == self.trade_day]
                if today:
                    r = today[-1]
                    leg["info"] = {"close": r["c"], "orb_high": r["orb_high"], "orb_low": r["orb_low"], "orb_mid": r["orb_mid"],
                                   "r1": r["r1"], "s1": r["s1"],
                                   "atr": r["atr"], "ma": r["ma"], "ready": r["ready"], "long_50": r["long_50"], "long_100": r["long_100"],
                                   "short_50": r["short_50"], "short_100": r["short_100"], "cnt": r["cnt"], "long": r["long"],
                                   "short": r["short"], "atr_ok": r["atr_ok"], "vol_ok": r["vol_ok"], "t_long": r["t_long"], "t_short": r["t_short"]}
        for t, _o, side, r in sorted(new_items, key=lambda x: (x[0], x[1])):
            self.legs[side]["last_t"] = r["t"]
            if not prime and self.live_day:
                try:
                    self._on_signal_bar(side, r)
                except Exception as e:
                    self.log("Signal handling error on %s: %s" % (side, e))
        for side in ("CE", "PE"):
            if recs_by[side]:
                last = recs_by[side][-1]["t"]
                if self.legs[side]["last_t"] is None or last > self.legs[side]["last_t"]:
                    self.legs[side]["last_t"] = last
        last_price = {s: self.legs[s]["ltp"] or (self.legs[s]["raw"][-1]["c"] if self.legs[s]["raw"] else 0.0) for s in ("CE", "PE")}
        trades, events = simulate(recs_by, self.P, self.qty, self.trade_day, final=not self.live_day)
        for tr in trades:
            if tr["status"] == "OPEN":
                tr["pnl"] = tr["sign"] * (last_price[tr["chart"]] - tr["entry"]) * tr["qty"]
        with self.lock:
            self.replay = trades
            self.signals = events

    def _live_loop(self):
        self.status = "LIVE %s | %s | ATM %s" % (self.mode, self.cfg["trade_mode"], self.atm)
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

    def _open_count(self):
        return sum(1 for t in self.trades if t["status"] in ("OPEN",))

    def _gate(self, side, sign, rec):
        P = self.P
        if not P["chart_on"][side]:
            return "chart disabled"
        if self.day.get("halted"):
            return "daily loss limit reached"
        if self.alert:
            return "unresolved alert: %s" % self.alert
        if self._busy:
            return "another entry is in progress"
        if any(t["status"] == "OPEN" and t["leg"] == side for t in self.trades):
            return "position already open on this chart"
        if P["use_max_trades"]:
            used = self.day["count"][side] if P["scope"] == "PER CHART" else sum(self.day["count"].values())
            if used >= P["max_trades"]:
                return "max trades per day reached"
        if self._open_count() >= P["max_open"]:
            return "max open positions reached"
        if self.now().time() >= self.t_force:
            return "after force-exit time"
        if sign == 1:
            if rec["c"] > P["ref_premium"]:
                return "premium %.2f above ceiling %.2f" % (rec["c"], P["ref_premium"])
            if self.qty * rec["c"] > P["max_capital"]:
                return "capital cap exceeded"
        return None

    def _on_signal_bar(self, side, rec):
        P = self.P
        sign = 1 if (rec["long"] and P["long_ok"]) else (-1 if (rec["short"] and P["short_ok"]) else 0)
        if not sign:
            return
        word = "BUY" if sign == 1 else "SELL"
        why = self._gate(side, sign, rec)
        if why:
            self.log("%s %s signal on %s candle %s skipped: %s" % (self.mode, word, side, rec["t"].strftime("%H:%M"), why))
            return
        sl, tp = levels(rec, sign, P)
        if target_reached(sign, tp, rec["c"], P):
            self.log("%s %s signal on %s candle %s skipped: ORB expansion target %s (%.2f) already reached by the signal close %.2f" % (
                self.mode, word, side, rec["t"].strftime("%H:%M"), P["orb_tp"], tp, rec["c"]))
            return
        leg = self.legs[side]
        ltp = leg["ltp"] or rec["c"]
        if sl is not None and ((sign == 1 and not (sl < ltp)) or (sign == -1 and not (sl > ltp))):
            self.log("%s %s signal on %s skipped: price %.2f is already beyond the stop %.2f" % (self.mode, word, side, ltp, sl))
            return
        if tp is not None and tp <= self.tick:
            tp = None
        self.log("%s %s SIGNAL on %s (candle %s): close %.2f, ORB %.2f-%.2f | SL %s | target %s" % (
            self.mode, word, side, rec["t"].strftime("%H:%M"), rec["c"], rec["orb_low"], rec["orb_high"], f2(sl), f2(tp)))
        self._busy = True
        ev = {"sign": sign, "sl": sl, "tp": tp, "close": rec["c"], "bar_t": rec["t"]}
        if self.async_entry:
            threading.Thread(target=self._entry_job, args=(side, ev), daemon=True).start()
        else:
            self._entry_job(side, ev)

    def _entry_job(self, side, ev):
        try:
            leg = self.legs[side]
            sign = ev["sign"]
            ttype = "BUY" if sign == 1 else "SELL"
            qty = self.qty
            if self.mode == "PAPER":
                ref = leg["ltp"] or ev["close"]
                slip = float(self.cfg["slippage"])
                avg = ref + slip if sign == 1 else ref - slip
                filled, ids = qty, ["PAPER"]
            else:
                buf = float(self.cfg["entry_buffer"])
                ceil_ = (ev["close"] + buf) if sign == 1 else None
                floor_ = (ev["close"] - buf) if sign == -1 else None
                try:
                    r = execute_entry(self.dc, self.at, self.cfg, self.log, ttype, self.idx[2], leg["at_symbol"], leg["sec_id"],
                                      self.idx[4], qty,
                                      max_capital=self.P["max_capital"] if sign == 1 else None,
                                      max_premium=self.P["ref_premium"] if sign == 1 else None,
                                      max_price=ceil_, min_price=floor_)
                except Exception as e:
                    if "Premium filter" in str(e) or "Capital guard" in str(e):
                        self.log("%s: %s" % (side, e))
                    else:
                        self.alert = "Entry for %s ended uncertain: %s" % (leg["at_symbol"], e)
                        self.log("CRITICAL: %s" % self.alert)
                    return
                if r["filled"] <= 0:
                    self.log("%s: no confirmed fill; no position recorded" % side)
                    return
                avg, filled, ids = r["average"], r["filled"], r["order_ids"]
            self._open_trade(side, ev, ttype, avg, filled, ids)
        except Exception as e:
            self.log("Entry job error: %s" % e)
        finally:
            self._busy = False

    def _open_trade(self, side, ev, ttype, avg, qty, ids):
        leg = self.legs[side]
        sign = ev["sign"]
        sl_val = ev.get("sl")
        if self.P.get("use_fixed_sl") and float(self.P.get("fixed_sl_pts") or 0.0) > 0:
            fsl = float(avg) - float(self.P["fixed_sl_pts"]) if sign == 1 else float(avg) + float(self.P["fixed_sl_pts"])
            if sl_val is None:
                sl_val = fsl
            else:
                sl_val = max(float(sl_val), fsl) if sign == 1 else min(float(sl_val), fsl)
        tr = {"id": len(self.trades) + 1, "leg": side, "symbol": leg["at_symbol"], "at_symbol": leg["at_symbol"],
              "side": ttype, "sign": sign, "qty": int(qty), "entry_time": fmt_dt(self.now()), "entry_px": float(avg),
               "sl": float(sl_val) if sl_val is not None else None, "tp": ev["tp"],
              "trail_peak": float(avg), "trail_trough": float(avg), "trail_active": False, "trail_last_bar": "",
              "bar_start": (ev["bar_t"] + timedelta(minutes=self.TF)).isoformat(),
              "exit_time": "", "exit_px": None, "reason": "", "pnl": None, "source": self.mode, "status": "OPEN",
              "entry_order": ",".join(ids), "target_order_id": None, "soft_target": False, "exits": [], "exiting": False,
              "target_booked": 0, "note": ""}
        with self.lock:
            self.trades.append(tr)
            self.day["count"][side] += 1
        self.log(">>> %s ENTRY %s %s qty %d @ %.2f | SL %s | target %s | max hold %s bars" % (
            self.mode, ttype, leg["at_symbol"], qty, avg, f2(tr["sl"]) or "none", f2(tr["tp"]) or "none",
            self.P["hold_bars"] if self.P["use_hold"] else "off"))
        bad = tr["sl"] is not None and ((tr["sl"] >= avg) if sign == 1 else (tr["sl"] <= avg))
        if tr["tp"] is not None and ((sign == 1 and tr["tp"] <= avg) or (sign == -1 and tr["tp"] >= avg)):
            tr["tp"] = None
            tr["note"] = "Target was already behind the fill price; no target"
        if bad:
            tr["note"] = "Stop was already beyond the entry price"
            self._exit_trade(tr, "Stop already beyond entry price", avg)
        elif tr["tp"] is not None:
            if self.mode == "LIVE":
                try:
                    exit_type = "SELL" if sign == 1 else "BUY"
                    tr["target_order_id"] = self.at.place_limit(exit_type, self.idx[2], leg["at_symbol"], qty, round_tick(tr["tp"], self.tick))
                    self.log("TARGET LIMIT PLACED %s qty %d @ %.2f id=%s" % (exit_type, qty, tr["tp"], tr["target_order_id"]))
                except Exception as e:
                    tr["soft_target"] = True
                    tr["note"] = "Broker target failed (%s); target is app-managed" % e
                    self.log("WARNING: broker target failed: %s - target will be app-managed" % e)
            else:
                tr["soft_target"] = True
        self._save_state()

    def _orders(self, now):
        if now.timestamp() - self._ord_ts >= 2.0:
            self._orders_cache = self.at.orders_by_id()
            self._ord_ts = now.timestamp()
        return self._orders_cache

    def _manage(self, now):
        for tr in list(self.trades):
            if tr["status"] != "OPEN":
                continue
            leg = self.legs[tr["leg"]]
            try:
                if tr["exiting"]:
                    self._exit_live(tr)
                    continue
                ltp, sg, sl = leg["ltp"], tr["sign"], tr["sl"]
                if tr["source"] == "LIVE" and tr.get("target_order_id"):
                    snap = self._orders(now).get(str(tr["target_order_id"]))
                    if snap and snap["filled"] > 0:
                        self._on_target_fill(tr, snap)
                        continue
                    if snap and snap["status"] in ("CANCELLED", "REJECTED"):
                        tr["target_order_id"], tr["soft_target"] = None, True
                        self.log("WARNING: target order %s; the target is now app-managed" % snap["status"])
                elif tr.get("soft_target") and tr["tp"] is not None and ltp:
                    if (sg == 1 and ltp >= tr["tp"]) or (sg == -1 and ltp <= tr["tp"]):
                        self._exit_trade(tr, "TARGET", tr["tp"])
                        continue
                try:
                    em = datetime.strptime(tr["entry_time"], "%Y-%m-%d %H:%M:%S").replace(tzinfo=IST, second=0)
                except Exception:
                    em = now
                if self.P.get("sl_basis") == "Candle Close Basis":
                    # Process each fully completed option candle once. Update the trail
                    # from its favorable high/low, then test that candle's close.
                    hit_close = None
                    for b in leg["bars"]:
                        if b["t"] <= em or b["t"] + timedelta(minutes=self.TF) > now:
                            continue
                        bar_key = b["t"].isoformat()
                        if bar_key <= str(tr.get("trail_last_bar", "")):
                            continue
                        if self.P.get("use_trailing_sl"):
                            activation = float(self.P.get("trail_activation", 15.0))
                            distance = float(self.P.get("trail_distance", 15.0))
                            entry_px = float(tr["entry_px"])
                            if sg == 1:
                                tr["trail_peak"] = max(float(tr.get("trail_peak", entry_px)), float(b["h"]))
                                if tr["trail_peak"] - entry_px >= activation:
                                    tr["trail_active"] = True
                                    candidate = tr["trail_peak"] - distance
                                    tr["sl"] = candidate if tr.get("sl") is None else max(float(tr["sl"]), candidate)
                            else:
                                tr["trail_trough"] = min(float(tr.get("trail_trough", entry_px)), float(b["l"]))
                                if entry_px - tr["trail_trough"] >= activation:
                                    tr["trail_active"] = True
                                    candidate = tr["trail_trough"] + distance
                                    tr["sl"] = candidate if tr.get("sl") is None else min(float(tr["sl"]), candidate)
                        tr["trail_last_bar"] = bar_key
                        self._save_state()
                        current_sl = tr.get("sl")
                        if current_sl is not None and ((sg == 1 and float(b["c"]) <= float(current_sl)) or
                                                       (sg == -1 and float(b["c"]) >= float(current_sl))):
                            hit_close = b
                            sl = current_sl
                            break
                    if hit_close is not None:
                        self.log("STOP: %s timeframe candle %s CLOSED at %.2f beyond active SL %.2f%s" %
                                 (tr["at_symbol"], hit_close["t"].strftime("%H:%M"), hit_close["c"], sl,
                                  " (trailing)" if tr.get("trail_active") else ""))
                        self._exit_trade(tr, "TRAILING STOP (candle close)" if tr.get("trail_active") else
                                         "STOP LOSS (candle close)", hit_close["c"])
                        continue
                elif sl is not None:
                    # Touch Basis: real-time LTP and 1-minute high/low can trigger the stop.
                    if ltp and ((sg == 1 and ltp <= sl) or (sg == -1 and ltp >= sl)):
                        self.log("STOP: %s LTP %.2f touched the stop %.2f" % (tr["at_symbol"], ltp, sl))
                        self._exit_trade(tr, "STOP LOSS (LTP touch)", ltp)
                        continue
                    hit = None
                    for c in reversed(leg["raw"]):
                        if c["t"] <= em:
                            break
                        if (sg == 1 and c["l"] <= sl) or (sg == -1 and c["h"] >= sl):
                            hit = c
                            break
                    if hit is not None:
                        self.log("STOP: %s 1-minute candle %s reached the stop %.2f" %
                                 (tr["at_symbol"], hit["t"].strftime("%H:%M"), sl))
                        self._exit_trade(tr, "STOP LOSS (1m candle touch)", sl)
                        continue
                if self.P.get("use_r1_s1_sl"):
                    r1_s1_hit = None
                    for b in reversed(leg["bars"]):
                        if b["t"] <= em:
                            break
                        if b["t"] + timedelta(minutes=self.TF) > now:
                            continue
                        if sg == 1 and b.get("r1") is not None and b["c"] <= b["r1"]:
                            r1_s1_hit = (b, "STOP LOSS (close below R1)")
                            break
                        if sg == -1 and b.get("s1") is not None and b["c"] >= b["s1"]:
                            r1_s1_hit = (b, "STOP LOSS (close above S1)")
                            break
                    if r1_s1_hit is not None:
                        hb, rsn = r1_s1_hit
                        self.log("STOP: %s %s on bar %s (close %.2f)" % (tr["at_symbol"], rsn, hb["t"].strftime("%H:%M"), hb["c"]))
                        self._exit_trade(tr, rsn, hb["c"])
                        continue
                if self.P["use_hold"]:
                    n = sum(1 for b in leg["bars"] if b["t"].isoformat() >= tr["bar_start"])
                    if n >= self.P["hold_bars"]:
                        self._exit_trade(tr, "MAX HOLD EXIT (%d bars)" % n, ltp)
                        continue
                if now.time() >= self.t_force:
                    self._exit_trade(tr, "FORCE EXIT %s" % self.t_force.strftime("%H:%M"), ltp)
            except StopRun:
                raise
            except Exception as e:
                self._throttled("mg%d" % tr["id"], "Position supervision error on %s: %s" % (tr["at_symbol"], e), 10)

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

    @staticmethod
    def _state_text(i, P):
        if not i:
            return "waiting for candles"
        if not i["ready"]:
            return "ORB forming %d/%d" % (i["cnt"], P["orb_bars"])
        flt = "ATR %s | VOL %s | TREND %s" % ("ok" if i["atr_ok"] else "x", "ok" if i["vol_ok"] else "x",
                                              "up" if i["t_long"] else ("down" if i["t_short"] else "-"))
        piv = ""
        if P.get("use_r1_s1_filter") or P.get("use_r1_s1_sl"):
            piv = " | R1 %s S1 %s" % (f2(i.get("r1")) or "-", f2(i.get("s1")) or "-")
        sig = " | SIGNAL BUY" if i["long"] else (" | SIGNAL SELL" if i["short"] else "")
        return "ORB ready | %s%s%s" % (flt, piv, sig)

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
        ("dhan_client_id", "Dhan Client ID", "entry"), ("dhan_pin", "Dhan PIN (for auto token)", "pass"),
        ("dhan_totp_secret", "Dhan TOTP secret / otpauth URI", "pass"),
        ("auto_token", "Auto-generate / renew Dhan token", "check"),
        ("dhan_token", "Dhan Access Token (optional)", "pass"),
        ("at_api_key", "AutoTrader API key", "pass"), ("at_account", "AutoTrader account nickname", "entry"),
        ("remember", "Remember credentials in orb_config.json (plain text)", "check")]),
    ("Trading", [
        ("index", "Index", ("combo", list(INDEXES))), ("mode", "Mode", ("combo", ["PAPER", "LIVE"])),
        ("trade_mode", "Trade direction", ("combo", ["Buy Only", "Sell Only", "Both"])),
        ("timeframe", "Candle minutes", ("combo", ["1", "3", "5", "10", "15"])),
        ("expiry_selection", "Option expiry", ("combo", ["Near Expiry", "Next Expiry"])),
        ("lots", "Lots", "entry"), ("lot_size", "Lot size units (0 = auto)", "entry"),
        ("max_capital", "Max capital per BUY Rs", "entry"), ("ref_premium", "Max BUY premium Rs", "entry"),
        ("max_open", "Max open positions", "entry"), ("trade_ce", "Trade CE chart", "check"), ("trade_pe", "Trade PE chart", "check")]),
    ("ORB settings", [
        ("orb_bars", "ORB bars", "entry"), ("rr", "Risk : Reward", "entry"),
        ("use_max_trades", "Enable max trades per day", "check"), ("max_trades", "Max trades per day", "entry"),
        ("limit_scope", "Trade limit counts", ("combo", ["TOTAL", "PER CHART"])),
        ("entry_start", "ORB / entry start", "entry"), ("last_entry", "Last entry (bar open)", "entry"),
        ("force_exit", "Force exit", "entry")]),
    ("ORB targets", [
        ("use_orb_target", "Use ORB expansion target as exit (OFF = Risk:Reward)", "check"),
        ("orb_target", "Exit target", ("combo", ["50%", "100%"])),
        ("show_50", "Enable 50% ORB target", "check"), ("show_100", "Enable 100% ORB target", "check")]),
    ("Stop / exit", [
        ("use_orb_mid_sl", "ORB midpoint stop", "check"), ("use_original_sl", "Original ORB range stop", "check"),
        ("sl_basis", "SL trigger basis", ("combo", ["Touch Basis", "Candle Close Basis"])),
        ("use_trailing_sl", "Enable profit-lock trailing SL", "check"),
        ("trail_activation", "Trail activation profit (points)", "entry"),
        ("trail_distance", "Trailing distance (points)", "entry"),
        ("use_fixed_sl", "Fixed points SL from entry", "check"), ("fixed_sl_pts", "Fixed SL points (e.g. 20/30/40)", "entry"),
        ("use_r1_s1_sl", "SL if close <= R1 (BUY) / >= S1 (SELL)", "check"),
        ("use_max_hold", "Enable max bars hold", "check"), ("max_hold_bars", "Max holding bars", "entry")]),
    ("Pro & R1/S1 filters", [
        ("use_pro_filters", "Enable PRO filters", "check"), ("atr_length", "ATR length", "entry"),
        ("atr_mult", "Min ORB size vs ATR", "entry"), ("use_2bar", "2-bar confirmation", "check"),
        ("trend_ma_len", "Trend MA length", "entry"),
        ("use_r1_s1_filter", "Filter: BUY > R1 & SELL < S1", "check")]),
    ("Entry execution", [
        ("entry_buffer", "Price cap: signal close +/- x", "entry"), ("limit_wait", "LIMIT wait seconds", "entry"),
        ("max_slip", "Max slippage pts", "entry"), ("price_tick", "Price tick", "entry"),
        ("auto_reprice", "Auto reprice once", "check"), ("fallback", "Marketable-limit fallback (capped)", "check"),
        ("slippage", "PAPER slippage Rs/unit", "entry")]),
    ("Timing / safety", [
        ("lock_time", "ATM lock time", "entry"), ("refresh_sec", "Candle refresh seconds", "entry"),
        ("lookback_days", "Warm-up days (ATR / MA)", "entry"), ("max_daily_loss", "Max daily loss Rs (0 = off)", "entry"),
        ("day", "Replay day YYYY-MM-DD (blank = today)", "entry")]),
]


class App:
    def __init__(self, root):
        self.root = root
        root.title("MAYANK PRO ORB - ATM CE / PE auto trader & backtester")
        root.geometry("1420x900")
        self.cfg = load_cfg()
        self.vars, self.runner = {}, None
        self._new_log, self._sig = [], {}
        self._bt_result = None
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
        dash, sett, bt_tab, sig, pos, logt = (ttk.Frame(nb) for _ in range(6))
        for fr, name in (
            (dash, "Dashboard"),
            (sett, "Settings"),
            (bt_tab, "Backtest"),
            (sig, "Signals"),
            (pos, "AutoTrader Positions"),
            (logt, "Log"),
        ):
            nb.add(fr, text=name)

        # Dashboard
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
        ttk.Label(dash, text="Locked ATM contracts / ORB levels").pack(anchor="w", padx=8)
        f1, self.t_legs = self._tree(dash, [("leg", "Leg"), ("sym", "Contract"), ("ltp", "LTP"), ("close", "Last close"), ("oh", "ORB high"),
                                            ("ol", "ORB low"), ("om", "ORB mid"), ("r1", "R1"), ("s1", "S1"), ("l50", "Long +50%"), ("l100", "Long +100%"),
                                            ("s50", "Short -50%"), ("s100", "Short -100%"), ("atr", "ATR"), ("state", "State")],
                                     [45, 210, 65, 72, 68, 68, 68, 65, 65, 72, 78, 78, 82, 55, 260], 3)
        f1.pack(fill="x", padx=8, pady=2)
        ttk.Label(dash, text="Placed trades (PAPER / LIVE placed by this app)").pack(anchor="w", padx=8)
        f2, self.t_trades = self._tree(dash, [("id", "#"), ("leg", "Leg"), ("sym", "Contract"), ("side", "Side"), ("qty", "Qty"), ("t", "Entry time"),
                                              ("px", "Entry px"), ("sl", "Stop"), ("tp", "Target"), ("xt", "Exit time"), ("xp", "Exit px"),
                                              ("why", "Exit reason"), ("pnl", "P&L"), ("src", "Source"), ("st", "Status")],
                                       [28, 38, 210, 45, 45, 75, 70, 70, 70, 75, 70, 230, 80, 55, 70], 6)
        f2.pack(fill="both", expand=True, padx=8, pady=2)
        self.lbl_note = ttk.Label(dash, text="", foreground="#e65100", wraplength=1350)
        self.lbl_note.pack(anchor="w", padx=8)
        ttk.Label(dash, text="Strategy replay of the day (reconstructed from candles - NOT placed by the app)").pack(anchor="w", padx=8)
        f3, self.t_replay = self._tree(dash, [("n", "#"), ("ch", "Chart"), ("act", "Action"), ("sig", "Signal bar"), ("in", "Entry"), ("en", "Entry px"),
                                              ("sl", "Stop"), ("tp", "Target"), ("out", "Exit"), ("xp", "Exit px"), ("why", "Exit reason"),
                                              ("pnl", "P&L"), ("st", "Status")],
                                       [28, 50, 50, 70, 60, 75, 75, 75, 60, 75, 240, 85, 65], 6)
        f3.pack(fill="both", expand=True, padx=8, pady=2)

        # Settings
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
        ttk.Label(sett, wraplength=1300, text="LONG signal on an option chart = BUY that option; SHORT signal = SELL that option (naked selling needs margin). "
                  "Stops can combine ORB midpoint, ORB range, fixed points from entry, and R1/S1 close-back (close <= R1 for BUY, close >= S1 for SELL); R1/S1 filter requires BUY > R1 and SELL < S1. "
                  "Target = RR x ORB range from the signal close, or the +50% / +100% ORB expansion level when enabled.").pack(anchor="w", padx=10, pady=4)

        # Backtest tab
        bt_top = ttk.Frame(bt_tab)
        bt_top.pack(fill="x", padx=8, pady=8)
        default_to = date.today()
        default_from = default_to - timedelta(days=14)
        self.bt_from_var = tk.StringVar(value=str(default_from))
        self.bt_to_var = tk.StringVar(value=str(default_to))
        self.bt_offline_var = tk.BooleanVar(value=False)

        ttk.Label(bt_top, text="From (YYYY-MM-DD):").pack(side="left", padx=(0, 4))
        ttk.Entry(bt_top, textvariable=self.bt_from_var, width=14).pack(side="left", padx=(0, 10))
        ttk.Label(bt_top, text="To (YYYY-MM-DD):").pack(side="left", padx=(0, 4))
        ttk.Entry(bt_top, textvariable=self.bt_to_var, width=14).pack(side="left", padx=(0, 10))
        ttk.Checkbutton(bt_top, text="Offline fake data (no Dhan network)", variable=self.bt_offline_var).pack(side="left", padx=(0, 12))
        ttk.Button(bt_top, text="Run Backtest", command=self.on_run_backtest).pack(side="left", padx=4)
        ttk.Button(bt_top, text="Export Trades CSV", command=self.on_export_backtest).pack(side="left", padx=4)

        self.lbl_bt_summary = ttk.Label(
            bt_tab,
            text="Configure your strategy rules in Settings, pick a date range, and click Run Backtest.",
            font=("TkDefaultFont", 11, "bold"),
        )
        self.lbl_bt_summary.pack(anchor="w", padx=8, pady=(0, 6))

        f_bt_daily, self.t_bt_daily = self._tree(
            bt_tab,
            [("day", "Date"), ("spot", "Open Spot"), ("atm", "ATM Strike"), ("tr", "Trades"), ("pnl", "Day P&L"), ("cum", "Cumulative P&L")],
            [120, 110, 110, 80, 130, 140],
            6,
        )
        f_bt_daily.pack(fill="x", padx=8, pady=2)

        ttk.Label(bt_tab, text="Backtest trade log").pack(anchor="w", padx=8, pady=(6, 2))
        f_bt_tr, self.t_bt_trades = self._tree(
            bt_tab,
            [("n", "#"), ("day", "Date"), ("ch", "Chart"), ("sym", "Contract"), ("act", "Action"), ("qty", "Qty"),
             ("in", "Entry"), ("en", "Entry px"), ("sl", "Stop"), ("tp", "Target"), ("out", "Exit"), ("xp", "Exit px"),
             ("why", "Exit reason"), ("pnl", "P&L")],
            [35, 95, 48, 195, 52, 50, 62, 75, 75, 75, 62, 75, 220, 90],
            12,
        )
        f_bt_tr.pack(fill="both", expand=True, padx=8, pady=2)

        # Signals, Positions, Log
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

    def on_run_backtest(self):
        cfg = self.collect()
        if cfg is None:
            return
        try:
            build_params(cfg)
            d_from = datetime.strptime(self.bt_from_var.get().strip(), "%Y-%m-%d").date()
            d_to = datetime.strptime(self.bt_to_var.get().strip(), "%Y-%m-%d").date()
            if d_to < d_from:
                raise ValueError("End date must be on or after start date")
        except Exception as e:
            messagebox.showerror("Backtest", str(e))
            return

        offline = bool(self.bt_offline_var.get())
        self.lbl_bt_summary.config(text="Running backtest from %s to %s (%s)..." % (d_from, d_to, "offline" if offline else "Dhan"))

        def work():
            dhan = FakeDhan() if offline else None
            chain_fn = _chain if offline else None
            return run_backtest(cfg, d_from, d_to, dhan=dhan, chain_fn=chain_fn, log=self.log)

        def done(res, err):
            if err:
                self.lbl_bt_summary.config(text="Backtest failed: %s" % err)
                messagebox.showerror("Backtest", str(err))
                return
            self._bt_result = res
            self.lbl_bt_summary.config(
                text="Days: %d | Trades: %d (Wins: %d / Losses: %d | Win Rate: %.2f%%) | Net P&L: Rs %+.2f | Max DD: Rs %.2f | PF: %.2f"
                % (
                    res["days_tested"],
                    res["total_trades"],
                    res["wins"],
                    res["losses"],
                    res["win_rate"],
                    res["net_pnl"],
                    res["max_dd"],
                    res["profit_factor"],
                )
            )
            d_rows = []
            for k, d in enumerate(res["daily"]):
                tag = "win" if d["pnl"] > 0 else ("loss" if d["pnl"] < 0 else "")
                d_rows.append((str(k), (d["day"], f2(d["spot"]), d["atm"], d["trades"], f2(d["pnl"]), f2(d["cum_pnl"])), tag))
            self._fill(self.t_bt_daily, d_rows)

            t_rows = []
            for n, t in enumerate(res["trades"], 1):
                tag = "win" if (t["pnl"] or 0) > 0 else ("loss" if (t["pnl"] or 0) < 0 else "")
                t_rows.append((
                    str(n),
                    (
                        n,
                        t["day"],
                        t["chart"],
                        t.get("symbol", ""),
                        t["action"],
                        t["qty"],
                        t["entry_t"].strftime("%H:%M"),
                        f2(t["entry"]),
                        f2(t["sl"]),
                        f2(t["tp"]),
                        t["exit_t"].strftime("%H:%M") if t["exit_t"] else "-",
                        f2(t["exit"]),
                        t["reason"],
                        f2(t["pnl"]),
                    ),
                    tag,
                ))
            self._fill(self.t_bt_trades, t_rows)

        self._bg(work, done)

    def on_export_backtest(self):
        if not self._bt_result or not self._bt_result.get("trades"):
            messagebox.showinfo("Export CSV", "Run a backtest with at least one trade first.")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".csv",
            filetypes=[("CSV files", "*.csv")],
            initialfile="pro_orb_backtest_%s_to_%s.csv" % (self._bt_result["from"], self._bt_result["to"]),
        )
        if not path:
            return
        with open(path, "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["Date", "Chart", "Symbol", "Action", "Qty", "EntryTime", "EntryPx", "StopLoss", "Target", "ExitTime", "ExitPx", "Reason", "PnL"])
            for t in self._bt_result["trades"]:
                w.writerow([
                    t["day"],
                    t["chart"],
                    t.get("symbol", ""),
                    t["action"],
                    t["qty"],
                    t["entry_t"].strftime("%H:%M"),
                    f2(t["entry"]),
                    f2(t["sl"]),
                    f2(t["tp"]),
                    t["exit_t"].strftime("%H:%M") if t["exit_t"] else "",
                    f2(t["exit"]),
                    t["reason"],
                    f2(t["pnl"]),
                ])
        self.log("Exported backtest CSV to %s" % path)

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
        self.log("Started (%s, %s)" % (cfg["mode"], cfg["trade_mode"]))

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
        self.lbl_info.config(text="Day %s | %s | %s | %sm | index %s -> ATM %s | qty/trade %s | trades today CE %s / PE %s (limit %s)" % (
            s["trade_day"] or "-", self.cfg["mode"], self.cfg["trade_mode"], self.cfg["timeframe"], f2(s["spot"]) or "-", s["atm"] or "-",
            s["qty"], c.get("CE", 0), c.get("PE", 0), self.cfg["max_trades"] if self.cfg["use_max_trades"] else "none"))
        self.lbl_pnl.config(text="Placed P&L closed %.2f | open %.2f | day %.2f" % (s["pnl_closed"], s["pnl_open"], s["day"]["pnl"]))
        self.lbl_alert.config(text=("ALERT: " + s["alert"]) if s["alert"] else "")
        rows = []
        for l in s["legs"]:
            i = l["info"]
            rows.append((l["name"], (l["name"], l["symbol"], f2(l["ltp"]), f2(i.get("close")), f2(i.get("orb_high")), f2(i.get("orb_low")),
                                     f2(i.get("orb_mid")), f2(i.get("r1")), f2(i.get("s1")),
                                     f2(i.get("long_50")) if self.cfg.get("show_50") else "", f2(i.get("long_100")) if self.cfg.get("show_100") else "",
                                     f2(i.get("short_50")) if self.cfg.get("show_50") else "", f2(i.get("short_100")) if self.cfg.get("show_100") else "",
                                     f2(i.get("atr")), l["state"]), ""))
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
                                  f2(r["tp"]), r["exit_t"].strftime("%H:%M") if r["exit_t"] else "-", f2(r["exit"]), r["reason"], f2(r["pnl"]), r["status"]), "replay"))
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
    clock["t"] = datetime(2026, 12, 2, 8, 50, tzinfo=IST) - timedelta(hours=8)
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
    import tempfile
    bad = selftest_auth()
    day = date(2026, 9, 1)
    prev_day = date(2026, 8, 31)
    base = dict(DEFAULTS, sl_basis="Touch Basis", use_trailing_sl=False, use_pro_filters=False, use_max_hold=False, ref_premium=1000.0, max_capital=1e9)
    orb = [(100, 101, 99, 100), (100, 102, 98, 101), (101, 103, 99, 100), (100, 102, 98, 100)]

    def run(spec, over=None):
        cfg = dict(base, **(over or {}))
        P = build_params(cfg)
        recs = compute_records(_mk_bars(day, spec), P)
        return simulate({"CE": recs, "PE": []}, P, 65, day, final=True)

    def check(name, ok, info=""):
        nonlocal bad
        print("%-36s %s %s" % (name, "OK" if ok else "FAIL", info))
        bad += 0 if ok else 1

    lp = orb + [(100, 104.5, 100, 104), (104, 105.5, 103.5, 105), (105.5, 107, 104, 106)]
    sp = orb + [(100, 100, 96.5, 97), (97, 97.5, 95.5, 96), (95.5, 96, 94, 95)]
    desc = lambda tr: [(t["action"], t["entry"], t["exit"], t["reason"]) for t in tr]

    tr, _ = run(lp + [(106, 116, 104, 102)])
    check("long -> RR target", len(tr) == 1 and tr[0]["entry"] == 105.5 and abs(tr[0]["sl"] - 100.5) < 1e-9 and abs(tr[0]["tp"] - 115.0) < 1e-9
          and tr[0]["exit"] == 115.0 and tr[0]["reason"] == "TARGET", desc(tr))
    tr, _ = run(lp + [(106, 107, 100, 101)])
    check("long -> stop", len(tr) == 1 and tr[0]["exit"] == 100.5 and tr[0]["reason"] == "STOP LOSS", desc(tr))
    tr, _ = run(lp + [(106, 116, 100, 102)])
    check("both hit, open near low -> stop", len(tr) == 1 and tr[0]["reason"] == "STOP LOSS", desc(tr))
    tr, _ = run(lp + [(113, 116, 100, 102)])
    check("both hit, open near high -> target", len(tr) == 1 and tr[0]["reason"] == "TARGET", desc(tr))
    tr, _ = run(orb + [(100, 104.5, 100, 104), (104, 105.5, 103.5, 105), (105.5, 107, 99, 106)] + [(106, 107, 105, 106)] * 70)
    check("entry bar is not stopped", len(tr) == 1 and tr[0]["reason"] == "FORCE EXIT", desc(tr))
    tr, _ = run(sp + [(95, 96, 85, 99)], over={"trade_mode": "Both"})
    check("short -> RR target", len(tr) == 1 and tr[0]["action"] == "SELL" and tr[0]["entry"] == 95.5 and abs(tr[0]["tp"] - 86.0) < 1e-9
          and tr[0]["exit"] == 86.0, desc(tr))
    tr, _ = run(sp + [(95, 96, 85, 99)], over={"trade_mode": "Buy Only"})
    check("Buy Only blocks the short", len(tr) == 0)

    # ---- Fixed points SL & R1/S1 filter/SL tests
    tr_fsl, _ = run(
        lp + [(106, 107, 75, 102)],
        over={"use_orb_mid_sl": False, "use_original_sl": False, "use_fixed_sl": True, "fixed_sl_pts": 20.0},
    )
    check("fixed 20pt SL (long)", len(tr_fsl) == 1 and abs(tr_fsl[0]["sl"] - 85.5) < 1e-9 and tr_fsl[0]["exit"] == 85.5 and tr_fsl[0]["reason"] == "STOP LOSS", desc(tr_fsl))

    # Close-basis SL ignores an intrabar wick if the candle closes back above the stop.
    P_touch = build_params(dict(base, use_orb_mid_sl=False, use_original_sl=False,
                                use_fixed_sl=True, fixed_sl_pts=20.0, sl_basis="Touch Basis"))
    P_close = build_params(dict(base, use_orb_mid_sl=False, use_original_sl=False,
                                use_fixed_sl=True, fixed_sl_pts=20.0, sl_basis="Candle Close Basis"))
    probe = {"o": 100.0, "h": 105.0, "l": 80.0, "c": 90.0}
    ps_probe = {"sign": 1, "sl": 85.5, "tp": 120.0}
    touch_exit = intrabar_exit(ps_probe, probe, P_touch)
    close_exit = intrabar_exit(ps_probe, probe, P_close)
    check("touch basis stops on intrabar low", touch_exit is not None and touch_exit[1] == "STOP LOSS")
    check("close basis ignores wick above SL", close_exit is None)
    probe_close_below = dict(probe, c=84.0)
    close_exit2 = intrabar_exit(ps_probe, probe_close_below, P_close)
    check("close basis exits at candle close", close_exit2 == (84.0, "STOP LOSS (candle close)"))
    P_trail = build_params(dict(base, use_orb_mid_sl=True, use_original_sl=False,
                                use_fixed_sl=False, use_trailing_sl=True,
                                trail_activation=15.0, trail_distance=15.0,
                                sl_basis="Candle Close Basis"))
    ps_trail = {"sign": 1, "entry": 100.0, "sl": 80.0, "tp": 160.0,
                "trail_peak": 100.0, "trail_trough": 100.0, "trail_active": False}
    # A +20 favorable excursion activates trail at 105; close at 104 triggers close-basis exit.
    trail_result = intrabar_exit(ps_trail, {"o": 100.0, "h": 120.0, "l": 99.0, "c": 104.0}, P_trail)
    check("profit trail activates at +15 and trails 15 points", trail_result == (104.0, "STOP LOSS (candle close)") and
          ps_trail["trail_active"] and abs(ps_trail["sl"] - 105.0) < 1e-9,
          "result=%r sl=%r active=%r" % (trail_result, ps_trail["sl"], ps_trail["trail_active"]))
    ps_trail2 = {"sign": -1, "entry": 100.0, "sl": 120.0, "tp": 40.0,
                 "trail_peak": 100.0, "trail_trough": 100.0, "trail_active": False}
    trail_result2 = intrabar_exit(ps_trail2, {"o": 100.0, "h": 101.0, "l": 80.0, "c": 96.0}, P_trail)
    check("short-side profit trail mirrors correctly", trail_result2 == (96.0, "STOP LOSS (candle close)") and
          ps_trail2["trail_active"] and abs(ps_trail2["sl"] - 95.0) < 1e-9,
          "result=%r sl=%r active=%r" % (trail_result2, ps_trail2["sl"], ps_trail2["trail_active"]))

    prev_bars = _mk_bars(prev_day, [(100, 114, 90, 102)], total=75, flat=102.0)
    r1_sl_bars = prev_bars + _mk_bars(day, lp + [(106, 113.5, 104.0, 113.0)], total=75, flat=113.0)
    P_r1_sl = build_params(dict(base, use_orb_mid_sl=False, use_original_sl=False, use_fixed_sl=True, fixed_sl_pts=40.0, use_r1_s1_sl=True))
    recs_r1_sl = compute_records(r1_sl_bars, P_r1_sl)
    tr_r1_sl, _ = simulate({"CE": recs_r1_sl, "PE": []}, P_r1_sl, 65, day, final=True)
    check("R1 close-back SL (long)", len(tr_r1_sl) >= 1 and tr_r1_sl[0]["exit"] == 113.0 and "R1" in tr_r1_sl[0]["reason"], desc(tr_r1_sl))

    P_r1_filt = build_params(dict(base, use_r1_s1_filter=True))
    recs_r1_blk = compute_records(prev_bars + _mk_bars(day, lp + [(106, 116, 104, 102)]), P_r1_filt)
    tr_r1_blk, _ = simulate({"CE": recs_r1_blk, "PE": []}, P_r1_filt, 65, day, final=True)
    check("R1 filter blocks BUY <= R1", len(tr_r1_blk) == 0, desc(tr_r1_blk))

    # ---- Near / Next expiry selector tests
    expiry_rows = _chain(day)
    next_exp = (day + timedelta(days=7)).strftime("%Y-%m-%d")
    for row in _chain(day):
        row2 = dict(row)
        row2["expiry"] = next_exp
        row2["sec_id"] = str(int(row2["sec_id"]) + 5000)
        row2["symbol"] = row2["symbol"] + "-NEXT"
        expiry_rows.append(row2)
    near_atm, near_ct = select_contracts(expiry_rows, day, 25000.0, "NIFTY", "Near Expiry")
    next_atm, next_ct = select_contracts(expiry_rows, day, 25000.0, "NIFTY", "Next Expiry")
    check("near expiry selector", near_ct["CE"]["expiry"] < next_ct["CE"]["expiry"])
    check("next expiry selector", next_ct["CE"]["expiry"] == next_exp and next_ct["PE"]["expiry"] == next_exp)

    # ---- Multi-day backtester offline test
    bt_res = run_backtest(
        dict(DEFAULTS, use_pro_filters=False, trade_mode="Both", ref_premium=5000.0, max_capital=1e9),
        date(2026, 8, 3),
        date(2026, 8, 7),
        dhan=FakeDhan(),
        chain_fn=_chain,
        log=lambda m: None,
    )
    check("multi-day backtest runs", bt_res["days_tested"] == 5 and bt_res["total_trades"] > 0, "days=%d trades=%d" % (bt_res["days_tested"], bt_res["total_trades"]))

    print("SELFTEST", "PASSED" if bad == 0 else "FAILED (%d)" % bad)
    return bad == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--headless", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--backtest", action="store_true")
    ap.add_argument("--backtest-offline", action="store_true")
    ap.add_argument("--from", dest="bt_from", default="")
    ap.add_argument("--to", dest="bt_to", default="")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(0 if selftest() else 1)
    if a.backtest:
        cfg = load_cfg()
        d_to = datetime.strptime(a.bt_to, "%Y-%m-%d").date() if a.bt_to else date.today()
        d_from = datetime.strptime(a.bt_from, "%Y-%m-%d").date() if a.bt_from else (d_to - timedelta(days=14))
        dhan = FakeDhan() if a.backtest_offline else None
        chain_fn = _chain if a.backtest_offline else None
        res = run_backtest(cfg, d_from, d_to, dhan=dhan, chain_fn=chain_fn, log=print)
        print_backtest_summary(res)
        return
    if a.headless:
        run_headless()
    else:
        run_gui()


if __name__ == "__main__":
    main()