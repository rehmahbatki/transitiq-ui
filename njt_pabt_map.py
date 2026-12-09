#!/usr/bin/env python3
"""
NJT BUS G2: live map + analytics dashboard (static GTFS + vehicle positions + trip updates + alerts).

Pages (served locally):
  http://localhost:8000/            TransitIQ app: overview, live map with route/direction/status filters, vehicles,
                                    routes, stops + arrivals, hotspots, PABT corridor, trends, alerts, data health,
                                    export, API, settings, passenger preview, scope. "View as" switches persona.
  http://localhost:8000/details     Classic single-page data dashboard

Setup:   python -m pip install requests gtfs-realtime-bindings tzdata
Run:     $env:NJT_USER='me'; $env:NJT_PASS='secret'          (PowerShell, single quotes)
         python njt_pabt_map.py --prod
         (add --gtfs-zip GTFS_NJT_BUS_G2.zip if you already downloaded the schedule zip)
Options: --early-tol 60 --late-tol 300   on-time window in seconds (your own definition, NOT NJT's official one)
         --no-log                 do not write CSV history to ./logs
         --rebuild-cache          rebuild the local schedule database

First start builds gtfs_cache.sqlite from stop_times/shapes (1-3 min). Later starts are fast.
Delay sign convention everywhere: positive = late, negative = early.
"""
import argparse
import bisect
import csv
import hashlib
import io
import json
import os
import re
import sqlite3
import statistics
import sys
import threading
import time
import webbrowser
import zipfile
from collections import Counter, defaultdict, deque
from datetime import datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

import requests
from google.transit import gtfs_realtime_pb2 as pb

try:
    from zoneinfo import ZoneInfo
    TZ = ZoneInfo("America/New_York")
except Exception:
    TZ = None
    print("WARNING: tzdata missing (python -m pip install tzdata). Derived delays and coverage checks are disabled.")

TEST_BASE = "https://testpcsdata.njtransit.com/api/GTFSG2"
PROD_BASE = "https://pcsdata.njtransit.com/api/GTFSG2"
FEEDS = (("vp", "Vehicle positions", "getVehiclePositions"),
         ("tu", "Trip updates", "getTripUpdates"),
         ("al", "Service alerts", "getAlerts"))
PALETTE = ["#d1495b", "#00798c", "#c77d00", "#30638e", "#6a994e", "#8d5a97", "#e07a1f", "#2b9348", "#5e60ce", "#c9184a"]
BBOX = (38.5, 41.6, -76.5, -73.0)
EXPRESS_MI = 2.5  # a stop-to-stop stretch at least this long (miles) is labelled an express (non-stop) segment
PABT_LOOKAHEAD = 20 * 60  # scheduled PABT departures enter the departures card this many seconds ahead
PABT_NOT_SEEN = 15 * 60   # ...and leave it this long after their scheduled time if no bus ever appears
FREQ_MAX = 12 * 60        # a route direction counts as frequent when its scheduled headway this hour is at most this
BUNCH_RATIO, GAP_RATIO = 0.5, 1.5  # bunched below 50% of the scheduled headway, gap above 150%
TRAJ_KEEP = 4 * 3600      # session trajectories kept for the time-distance chart

# Alert categories, checked in this order; matched against the alert's headline + description.
RX_CANCEL = re.compile(r"\b(cancel+(ed|ation|ations)?|will not (operate|run|depart|be operated|be in service|make)|"
                       r"(is|are) not (operating|running|in service)|not operate|no service|suspended|suspension|"
                       r"discontinued|annulled|missed trips?|has been dropped)\b", re.I)
RX_DETOUR = re.compile(r"\b(detour\w*|re-?rout\w*|bypass\w*|will (use|travel via|operate via|be diverted)|divert\w*|"
                       r"stop (is |has been )?(closed|relocated|moved|out of service)|temporar\w* (relocat\w*|clos\w*|stop)|"
                       r"road (closure|closed|work)|street (closure|closed)|will not serve|alternate stop|use (the )?stop at)\b", re.I)
RX_GREETING = re.compile(r"\b(thanks?|thank you|good (day|morning|afternoon|evening|night)|welcome|have a (great|nice|good|safe)|"
                         r"hello|hi|happy|enjoy|greetings|stay safe|season'?s greetings|test(ing)?)\b", re.I)
RX_SERVICE = re.compile(r"\b(bus(es)?|routes?|delay\w*|service|stops?|operat\w*|schedul\w*|trips?|depart\w*|arriv\w*|"
                        r"minutes?|mins?|closed|closure|construction|weather|snow|ice|flood\w*|traffic|accident|incident|"
                        r"gates?|lanes?|elevator|escalator|fares?|tickets?|police|emergency|shuttle|express|local)\b", re.I)


# ---------------------------------------------------------------- small helpers
def local_now(ts=None):
    if TZ:
        return datetime.fromtimestamp(ts, TZ) if ts else datetime.now(TZ)
    return datetime.fromtimestamp(ts) if ts else datetime.now()


def has(msg, field):
    try:
        return msg.HasField(field)
    except ValueError:
        return False


def ename(enum_cls, val):
    try:
        return enum_cls.Name(val)
    except Exception:
        return str(val)


def hms(s):
    try:
        h, m, sec = s.strip().split(":")
        return int(h) * 3600 + int(m) * 60 + int(sec)
    except Exception:
        return None


def fmt_sec(sec):
    sec = int(sec) % 86400
    return f"{sec // 3600:02d}:{(sec % 3600) // 60:02d}"


def pct(vals, q):
    if not vals:
        return None
    vals = sorted(vals)
    return vals[min(len(vals) - 1, int(round(q / 100 * (len(vals) - 1))))]


def mean(vals):
    return sum(vals) / len(vals) if vals else None


def nat_key(s):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", s or "")]


def pick_color(rid, raw):
    raw = (raw or "").strip().lstrip("#")
    if re.fullmatch(r"[0-9A-Fa-f]{6}", raw):
        r, g, b = (int(raw[i:i + 2], 16) for i in (0, 2, 4))
        if (0.299 * r + 0.587 * g + 0.114 * b) / 255 < 0.78:
            return "#" + raw
    return PALETTE[int(hashlib.md5(rid.encode()).hexdigest(), 16) % len(PALETTE)]


def tr_text(ts):
    if not ts.translation:
        return ""
    for t in ts.translation:
        if (t.language or "").lower().startswith("en"):
            return t.text
    return ts.translation[0].text


def alert_category(header, desc, effect):
    """message | cancelled | detour | misc, from the alert text (NJT rarely sets cause/effect)."""
    text = f"{header} {desc}"
    if effect == "NO_SERVICE" or RX_CANCEL.search(text):
        return "cancelled"
    if effect in ("DETOUR", "STOP_MOVED") or RX_DETOUR.search(text):
        return "detour"
    if RX_GREETING.search(text) or not RX_SERVICE.search(text):
        return "message"
    return "misc"


def miles(la1, lo1, la2, lo2):
    """Approximate distance in miles (fine at NJ latitudes)."""
    return (((la1 - la2) * 69.05) ** 2 + ((lo1 - lo2) * 52.4) ** 2) ** 0.5


def along(pat, la, lo):
    """Distance in miles along a route pattern [(stop_id, name, lat, lon, cum_mi), ...] of the point nearest (la, lo).
    None when the point is more than 0.75 mi from the pattern."""
    best = None
    for (_, _, a1, o1, d1), (_, _, a2, o2, d2) in zip(pat, pat[1:]):
        ax, ay = (o1 - lo) * 52.4, (a1 - la) * 69.05
        vx, vy = (o2 - o1) * 52.4, (a2 - a1) * 69.05
        l2 = vx * vx + vy * vy
        t = 0.0 if l2 == 0 else max(0.0, min(1.0, -(ax * vx + ay * vy) / l2))
        px, py = ax + t * vx, ay + t * vy
        dist = (px * px + py * py) ** 0.5
        if best is None or dist < best[0]:
            best = (dist, d1 + t * (d2 - d1))
    return best[1] if best and best[0] <= 0.75 else None


def rnd(x, nd=0):
    return None if x is None else (round(x, nd) if nd else int(round(x)))


# -------------------------------------------------------------------------- API
class NJT:
    def __init__(self, base, user, pw):
        self.base, self.user, self.pw, self.token = base, user, pw, None

    def login(self):
        r = requests.post(f"{self.base}/authenticateUser",
                          files={"username": (None, self.user), "password": (None, self.pw)}, timeout=30)
        d = r.json()
        if str(d.get("Authenticated", "")).lower() != "true":
            raise RuntimeError(f"Authentication failed: {d}")
        self.token = d["UserToken"]

    def post(self, endpoint):
        for _ in range(2):
            if not self.token:
                self.login()
            r = requests.post(f"{self.base}/{endpoint}", files={"token": (None, self.token)}, timeout=90)
            if r.content[:1] == b"{":
                try:
                    msg = r.json().get("errorMessage", r.text)
                except Exception:
                    msg = r.text
                if "token" in msg.lower():
                    self.token = None
                    continue
                raise RuntimeError(f"{endpoint}: {msg}")
            r.raise_for_status()
            return r.content
        raise RuntimeError(f"{endpoint}: could not authenticate")


# ----------------------------------------------------------------- static GTFS
def stream(z, name, cols):
    with z.open(name) as fh:
        rd = csv.reader(io.TextIOWrapper(fh, encoding="utf-8-sig", newline=""))
        header = [h.strip() for h in next(rd)]
        idx = [header.index(c) if c in header else None for c in cols]
        for row in rd:
            yield tuple(row[i] if i is not None and i < len(row) else "" for i in idx)


def active_services(z, d):
    ymd, dow = d.strftime("%Y%m%d"), d.strftime("%A").lower()
    names, act = set(z.namelist()), set()
    if "calendar.txt" in names:
        for sid, s, e, flag in stream(z, "calendar.txt", ["service_id", "start_date", "end_date", dow]):
            if s <= ymd <= e and flag == "1":
                act.add(sid)
    if "calendar_dates.txt" in names:
        for sid, dt, t in stream(z, "calendar_dates.txt", ["service_id", "date", "exception_type"]):
            if dt == ymd:
                if t == "1":
                    act.add(sid)
                elif t == "2":
                    act.discard(sid)
    return act


class Static:
    def __init__(self, zip_path, regex, cache_path, rebuild=False):
        self.z = zipfile.ZipFile(zip_path)
        z = self.z
        now = local_now()
        self.today, self.yday = now.strftime("%Y%m%d"), (now - timedelta(days=1)).strftime("%Y%m%d")
        self.active_today = active_services(z, now)
        self.active_yday = active_services(z, now - timedelta(days=1))
        if not self.active_today:
            print("WARNING: no active service today per calendar files (feed expired?). Treating all services as active.")
            self.active_today = {s for _, s in stream(z, "trips.txt", ["trip_id", "service_id"])}

        self.stops = {}
        for sid, nm, la, lo in stream(z, "stops.txt", ["stop_id", "stop_name", "stop_lat", "stop_lon"]):
            try:
                self.stops[sid] = (nm, float(la), float(lo))
            except ValueError:
                pass
        self.routes = {}
        for rid, sh, lg, col in stream(z, "routes.txt", ["route_id", "route_short_name", "route_long_name", "route_color"]):
            self.routes[rid] = {"short": sh or rid, "long": lg, "color": pick_color(rid, col)}
        self.trips = {}
        for tid, rid, sid, dr, hd, shp in stream(z, "trips.txt",
                                                  ["trip_id", "route_id", "service_id", "direction_id", "trip_headsign", "shape_id"]):
            self.trips[tid] = (rid, sid, dr, hd, shp)
        self.pabt = {s for s, (n, _, _) in self.stops.items() if re.search(regex, n, re.I)}
        print(f"[static] {len(self.stops)} stops, {len(self.routes)} routes, {len(self.trips)} trips, "
              f"{len(self.pabt)} PABT stops (/{regex}/)")

        self._ensure_cache(zip_path, regex, cache_path, rebuild)
        self.db = sqlite3.connect(cache_path, check_same_thread=False)
        self.dblock = threading.Lock()
        self._sched, self._geo, self._shape = {}, {}, {}
        self.cache_path = cache_path
        self._stop_routes, self._sr_lock = None, threading.Lock()

        self.span = {}
        for tid, st, en, fs, ls, pb_ in self.db.execute("SELECT trip_id,start,end,first_stop,last_stop,pabt FROM trip_span"):
            self.span[tid] = (st, en, fs, ls, pb_)
        self.span_today = [(t, *self.span[t][:2]) for t, tr in self.trips.items()
                           if tr[1] in self.active_today and t in self.span and None not in self.span[t][:2]]
        self.span_yday = [(t, *self.span[t][:2]) for t, tr in self.trips.items()
                          if tr[1] in self.active_yday and t in self.span and None not in self.span[t][:2]
                          and self.span[t][1] > 86400]
        self.route_trips = defaultdict(list)
        self.route_pabt = Counter()
        for t, tr in self.trips.items():
            if tr[1] in self.active_today:
                self.route_trips[tr[0]].append(t)
                if t in self.span and self.span[t][4]:
                    self.route_pabt[tr[0]] += 1
        print(f"[static] routes running today: {len(self.route_trips)}; routes touching PABT today: {len(self.route_pabt)}")
        # trips that START at PABT: (trip_id, scheduled departure in seconds from today's midnight), by time
        self.pabt_origin = sorted([(t, s) for t, s, e in self.span_today if self.span[t][2] in self.pabt] +
                                  [(t, s - 86400) for t, s, e in self.span_yday if self.span[t][2] in self.pabt and s >= 86400],
                                  key=lambda x: x[1])
        self._first_next, self._next = {}, {}
        # scheduled trip starts per (route_id, direction_id), seconds from today's midnight: gives each hour's headway
        self.rd_starts = defaultdict(list)
        for t, s, e in self.span_today:
            tr = self.trips[t]
            self.rd_starts[(tr[0], tr[2])].append(s)
        for t, s, e in self.span_yday:
            if s >= 86400:
                tr = self.trips[t]
                self.rd_starts[(tr[0], tr[2])].append(s - 86400)
        for v in self.rd_starts.values():
            v.sort()
        self._ref = {}

    def _ensure_cache(self, zip_path, regex, cache_path, rebuild):
        sig = f"{os.path.getsize(zip_path)}-{int(os.path.getmtime(zip_path))}-{regex}"
        if not rebuild and os.path.exists(cache_path):
            try:
                con = sqlite3.connect(cache_path)
                row = con.execute("SELECT v FROM meta WHERE k='sig'").fetchone()
                con.close()
                if row and row[0] == sig:
                    print("[static] using cached schedule database")
                    return
            except Exception:
                pass
        print("[static] building schedule database (one-time, 1-3 minutes)...")
        tmp = cache_path + ".tmp"
        if os.path.exists(tmp):
            os.remove(tmp)
        con = sqlite3.connect(tmp)
        con.executescript("""
            CREATE TABLE stop_times(trip_id TEXT, seq INTEGER, stop_id TEXT, arr INTEGER, dep INTEGER);
            CREATE TABLE shapes(shape_id TEXT, seq INTEGER, lat REAL, lon REAL);
            CREATE TABLE trip_span(trip_id TEXT PRIMARY KEY, start INTEGER, end INTEGER,
                                   first_stop TEXT, last_stop TEXT, pabt INTEGER);
            CREATE TABLE meta(k TEXT PRIMARY KEY, v TEXT);""")
        spans, batch, n = {}, [], 0
        for tid, sid, seq, arr, dep in stream(self.z, "stop_times.txt",
                                              ["trip_id", "stop_id", "stop_sequence", "arrival_time", "departure_time"]):
            try:
                s = int(seq)
            except ValueError:
                continue
            a, d = hms(arr), hms(dep)
            batch.append((tid, s, sid, a, d))
            tf = d if d is not None else a
            tl = a if a is not None else d
            sp = spans.get(tid)
            if sp is None:
                spans[tid] = [s, s, sid, sid, tf, tl, 1 if sid in self.pabt else 0]
            else:
                if s < sp[0]:
                    sp[0], sp[2], sp[4] = s, sid, tf
                if s > sp[1]:
                    sp[1], sp[3], sp[5] = s, sid, tl
                if sid in self.pabt:
                    sp[6] = 1
            if len(batch) >= 50000:
                con.executemany("INSERT INTO stop_times VALUES (?,?,?,?,?)", batch)
                n += len(batch)
                batch.clear()
                if n % 500000 < 50000:
                    print(f"[static]   stop_times rows: {n:,}")
        con.executemany("INSERT INTO stop_times VALUES (?,?,?,?,?)", batch)
        batch.clear()
        if "shapes.txt" in self.z.namelist():
            print("[static]   loading shapes...")
            for shp, la, lo, seq in stream(self.z, "shapes.txt", ["shape_id", "shape_pt_lat", "shape_pt_lon", "shape_pt_sequence"]):
                try:
                    batch.append((shp, int(float(seq)), float(la), float(lo)))
                except ValueError:
                    continue
                if len(batch) >= 50000:
                    con.executemany("INSERT INTO shapes VALUES (?,?,?,?)", batch)
                    batch.clear()
            con.executemany("INSERT INTO shapes VALUES (?,?,?,?)", batch)
        con.executemany("INSERT INTO trip_span VALUES (?,?,?,?,?,?)",
                        [(t, v[4], v[5], v[2], v[3], v[6]) for t, v in spans.items()])
        print("[static]   indexing...")
        con.execute("CREATE INDEX i_st ON stop_times(trip_id, seq)")
        con.execute("CREATE INDEX i_sh ON shapes(shape_id, seq)")
        con.execute("INSERT INTO meta VALUES ('sig', ?)", (sig,))
        con.commit()
        con.close()
        os.replace(tmp, cache_path)
        print("[static] schedule database ready")

    def sched(self, tid):
        c = self._sched.get(tid)
        if c is None:
            with self.dblock:
                rows = self.db.execute("SELECT seq,stop_id,arr,dep FROM stop_times WHERE trip_id=? ORDER BY seq", (tid,)).fetchall()
            by_seq = {r[0]: (r[2], r[3]) for r in rows}
            by_stop = {}
            for r in rows:
                by_stop.setdefault(r[1], (r[2], r[3]))
            c = (by_seq, by_stop)
            if len(self._sched) > 30000:
                self._sched.clear()
            self._sched[tid] = c
        return c

    def sched_headway(self, rd, secs):
        """Scheduled headway (s) of a route direction around a time of day: median gap between trip starts in the
        window from 60 min before to 30 min after. None when fewer than 3 trips start in that window."""
        st = self.rd_starts.get(rd)
        if not st:
            return None
        w = st[bisect.bisect_left(st, secs - 3600):bisect.bisect_right(st, secs + 1800)]
        gaps = sorted(b - a for a, b in zip(w, w[1:]) if b > a)
        return gaps[len(gaps) // 2] if len(w) >= 3 and gaps else None

    def ref_pattern(self, rid, dr):
        """Reference stop pattern of a route direction (its most common shape): [(stop_id, name, lat, lon, cum_mi)]."""
        key = (rid, dr)
        c = self._ref.get(key)
        if c is None:
            cnt, rep_ = Counter(), {}
            for t in self.route_trips.get(rid, []):
                tr = self.trips[t]
                if tr[2] == dr:
                    k = tr[4] or t
                    cnt[k] += 1
                    rep_.setdefault(k, t)
            c = []
            if cnt:
                tid = rep_[cnt.most_common(1)[0][0]]
                with self.dblock:
                    rows = self.db.execute("SELECT stop_id FROM stop_times WHERE trip_id=? ORDER BY seq", (tid,)).fetchall()
                d, prev = 0.0, None
                for (sid,) in rows:
                    st = self.stops.get(sid)
                    if not st:
                        continue
                    if prev:
                        d += miles(prev[1], prev[2], st[1], st[2])
                    c.append((sid, st[0], st[1], st[2], round(d, 3)))
                    prev = st
            self._ref[key] = c
        return c

    def next_stops(self, tid):
        """{stop_id: the stop that follows it} on a trip, from stop_times order (cached)."""
        c = self._next.get(tid)
        if c is None:
            with self.dblock:
                rows = self.db.execute("SELECT stop_id FROM stop_times WHERE trip_id=? ORDER BY seq", (tid,)).fetchall()
            c = {}
            for (a,), (b,) in zip(rows, rows[1:]):
                c.setdefault(a, b)
            if len(self._next) > 30000:
                self._next.clear()
            self._next[tid] = c
        return c

    def first_next_stop(self, tid):
        """First stop after the PABT origin on a trip: (stop_id, scheduled seconds) or None."""
        c = self._first_next.get(tid, 0)
        if c == 0:
            with self.dblock:
                rows = self.db.execute("SELECT stop_id, arr, dep FROM stop_times WHERE trip_id=? ORDER BY seq", (tid,)).fetchall()
            c = None
            for sid, a, d in rows[1:]:
                if sid not in self.pabt:
                    c = (sid, a if a is not None else d)
                    break
            if len(self._first_next) > 20000:
                self._first_next.clear()
            self._first_next[tid] = c
        return c

    def approach_path(self, tid, start, stop_id):
        """Road path from a point (lat, lon) to a stop, cut from the trip's shape. None if the shape can't be used."""
        b = self.stops.get(stop_id)
        pts = self.shape_pts(self.trips.get(tid, (None,) * 5)[4])
        if not b or len(pts) < 2:
            return None
        d2 = lambda p, la, lo: (p[0] - la) ** 2 + ((p[1] - lo) * 0.76) ** 2
        ia = min(range(len(pts)), key=lambda i: d2(pts[i], start[0], start[1])) if start else 0
        ib = min(range(ia, len(pts)), key=lambda i: d2(pts[i], b[1], b[2]))
        if d2(pts[ib], b[1], b[2]) > 1e-5:  # stop more than ~350 m from the shape
            return None
        return ([[start[0], start[1]]] if start else []) + [[la, lo] for la, lo in pts[ia:ib + 1]] + [[b[1], b[2]]]

    def stop_routes(self):
        """{stop_id: [route_id, ...]} for trips running today. Built once (a few seconds) on its own DB connection."""
        with self._sr_lock:
            if self._stop_routes is None:
                active = {t: tr[0] for t, tr in self.trips.items() if tr[1] in self.active_today}
                m = defaultdict(set)
                con = sqlite3.connect(self.cache_path)
                for tid, sid in con.execute("SELECT trip_id, stop_id FROM stop_times"):
                    r = active.get(tid)
                    if r:
                        m[sid].add(r)
                con.close()
                self._stop_routes = {sid: sorted(v, key=nat_key) for sid, v in m.items()}
                print(f"[static] stop list ready: {len(self._stop_routes)} stops served today")
        return self._stop_routes

    def shape_pts(self, shape_id):
        if not shape_id:
            return []
        c = self._shape.get(shape_id)
        if c is None:
            with self.dblock:
                c = self.db.execute("SELECT lat,lon FROM shapes WHERE shape_id=? ORDER BY seq", (shape_id,)).fetchall()
            if len(self._shape) > 2000:
                self._shape.clear()
            self._shape[shape_id] = c
        return c

    def segment_path(self, tid, a_id, b_id):
        """Road path between two stops, cut from the trip's GTFS shape. Falls back to a straight line."""
        a, b = self.stops.get(a_id), self.stops.get(b_id)
        if not a or not b:
            return None, None
        straight = [[a[1], a[2]], [b[1], b[2]]]
        pts = self.shape_pts(self.trips.get(tid, (None,) * 5)[4])
        if len(pts) < 2:
            return straight, "straight"
        d2 = lambda p, q: (p[0] - q[1]) ** 2 + ((p[1] - q[2]) * 0.76) ** 2  # longitude scaled for ~40.7 N
        ia = min(range(len(pts)), key=lambda i: d2(pts[i], a))
        ib = min(range(ia, len(pts)), key=lambda i: d2(pts[i], b))
        if ib <= ia or d2(pts[ia], a) > 1e-5 or d2(pts[ib], b) > 1e-5:  # stop more than ~350 m from the shape
            return straight, "straight"
        path = [[a[1], a[2]]] + [[la, lo] for la, lo in pts[ia:ib + 1]] + [[b[1], b[2]]]
        road = sum(miles(p[0], p[1], q[0], q[1]) for p, q in zip(path, path[1:]))
        if road > 3 * miles(a[1], a[2], b[1], b[2]) + 1:  # the cut caught a loop of the shape, not the road between
            return straight, "straight"
        return path, "shape"

    def route_geo(self, rid):
        g = self._geo.get(rid)
        if g is not None:
            return g
        cnt, rep = defaultdict(Counter), {}
        for tid in self.route_trips.get(rid, []):
            t = self.trips[tid]
            cnt[t[2]][t[4]] += 1
            rep.setdefault((t[2], t[4]), tid)
        lines, stops, seen = [], [], set()
        for dr, c in cnt.items():
            shp = c.most_common(1)[0][0]
            tid = rep[(dr, shp)]
            with self.dblock:
                if shp:
                    pts = self.db.execute("SELECT lat,lon FROM shapes WHERE shape_id=? ORDER BY seq", (shp,)).fetchall()
                    if pts:
                        lines.append([[a, b] for a, b in pts])
                srows = self.db.execute("SELECT stop_id FROM stop_times WHERE trip_id=? ORDER BY seq", (tid,)).fetchall()
            for (sid,) in srows:
                if sid in self.stops and sid not in seen:
                    seen.add(sid)
                    n, la, lo = self.stops[sid]
                    stops.append({"id": sid, "name": n, "lat": la, "lon": lo})
        g = {"lines": lines, "stops": stops}
        self._geo[rid] = g
        return g


# ----------------------------------------------------------------- feed health
class FeedHealth:
    def __init__(self):
        self.ok = self.fail = 0
        self.last_ok = self.err = self.fetch_ms = self.header_ts = None
        self.entities = self.bytes = 0
        self.gaps = deque(maxlen=60)

    def good(self, feed, now, ms, nbytes):
        self.ok += 1
        self.last_ok, self.fetch_ms, self.bytes, self.err = now, ms, nbytes, None
        self.entities = len(feed.entity)
        ts = feed.header.timestamp or None
        if ts and self.header_ts and ts != self.header_ts:
            self.gaps.append(ts - self.header_ts)
        if ts:
            self.header_ts = ts

    def bad(self, msg):
        self.fail += 1
        self.err = msg

    def view(self, now, interval):
        age = now - self.last_ok if self.last_ok else None
        hdr_age = now - self.header_ts if self.header_ts else None
        if age is None:
            status = "down"
        elif age <= 2 * interval + 5 and not self.err:
            status = "ok"
        elif age <= 180:
            status = "stale"
        else:
            status = "down"
        if status == "ok" and hdr_age is not None and hdr_age > 120:
            status = "stale"
        return {"status": status, "ok": self.ok, "fail": self.fail, "last_ok_age": rnd(age), "header_age": rnd(hdr_age),
                "fetch_ms": rnd(self.fetch_ms), "entities": self.entities, "kb": rnd(self.bytes / 1024),
                "cadence": rnd(statistics.median(self.gaps)) if self.gaps else None, "err": self.err}


class CsvLog:
    def __init__(self, folder):
        self.folder = folder
        os.makedirs(folder, exist_ok=True)

    def write(self, name, header, rows):
        path = os.path.join(self.folder, f"{name}_{local_now():%Y%m%d}.csv")
        new = not os.path.exists(path)
        with open(path, "a", newline="", encoding="utf-8") as fh:
            w = csv.writer(fh)
            if new:
                w.writerow(header)
            w.writerows(rows)


def level(val, good, warn, higher_is_better=True):
    if val is None:
        return "warn"
    if higher_is_better:
        return "ok" if val >= good else ("warn" if val >= warn else "bad")
    return "ok" if val <= good else ("warn" if val <= warn else "bad")


# ------------------------------------------------------------------------- app
class App:
    def __init__(self, api, S, args):
        self.api, self.S, self.args = api, S, args
        self.interval = args.interval
        self.early, self.late = args.early_tol, args.late_tol
        self.severe = args.severe_tol
        self.info_latest = {}
        self.pabt_dep, self.pabt_done = {}, {}  # PABT departures: key -> time left PABT / time finished
        self.traj = {}  # (route_id, direction_id) -> {trip_id: {"bus": id, "pts": [(epoch, miles along route), ...]}}
        self.cong_seen = {"polls": 0, "polls_with_field": 0, "vehicles_with_field": 0, "values": {}}
        self.health = {k: FeedHealth() for k, _, _ in FEEDS}
        self.lock = threading.Lock()
        self.live = {"vehicles": [], "route_stats": {}, "alerts": [], "updated": None}
        self.dash = None
        self.hist = deque(maxlen=960)
        self.veh_stats, self.trip_stats = {}, {}
        self.errors = deque(maxlen=15)
        self.polls = 0
        self.started = time.time()
        self.log = None if args.no_log else CsvLog("logs")
        self.default_routes = self._default_routes()

    def _default_routes(self):
        S = self.S
        if self.args.routes:
            want = set(self.args.routes)
            return [r for r, v in S.routes.items() if r in want or v["short"] in want]
        pool = S.route_pabt if S.route_pabt else Counter({r: len(t) for r, t in S.route_trips.items()})
        return [r for r, _ in pool.most_common(self.args.default_routes)]

    def routes_payload(self):
        S, out = self.S, []
        for rid, v in S.routes.items():
            n = len(S.route_trips.get(rid, []))
            out.append({"id": rid, "short": v["short"], "long": v["long"], "color": v["color"], "trips": n,
                        "pabt": S.route_pabt.get(rid, 0), "default": rid in self.default_routes})
        out.sort(key=lambda r: nat_key(r["short"]))
        return out

    # ---- processing -------------------------------------------------------
    def process_tu(self, tu):
        S, info, q = self.S, {}, Counter()
        tnow = time.time()
        mid_cache = {}

        def midnight(ds):
            m = mid_cache.get(ds)
            if m is None:
                m = datetime.strptime(ds, "%Y%m%d").replace(tzinfo=TZ).timestamp()
                mid_cache[ds] = m
            return m

        for e in tu.entity:
            if not e.HasField("trip_update"):
                continue
            u = e.trip_update
            tid = u.trip.trip_id
            q["total"] += 1
            st = S.trips.get(tid)
            if st is None:
                q["not_in_static"] += 1
            rid = st[0] if st else (u.trip.route_id or "")
            rel = ename(pb.TripDescriptor.ScheduleRelationship, u.trip.schedule_relationship) \
                if has(u.trip, "schedule_relationship") else "SCHEDULED"
            if rel not in ("SCHEDULED",):
                q["special_" + rel] += 1
            stus = list(u.stop_time_update)
            if not stus:
                q["no_stu"] += 1
            by_seq, by_stop = (S.sched(tid) if (st and TZ) else ({}, {}))
            dates = [u.trip.start_date] if (has(u.trip, "start_date") and u.trip.start_date) else [S.today, S.yday]
            out, last_d = [], None
            for s in stus:
                q["stus"] += 1
                if s.stop_id and s.stop_id not in S.stops:
                    q["stus_unknown_stop"] += 1
                ev, kind = None, None
                for k, cand in (("arr", s.arrival), ("dep", s.departure)):
                    if (has(cand, "time") and cand.time) or has(cand, "delay"):
                        ev, kind = cand, k
                        break
                pred = ev.time if ev is not None and has(ev, "time") and ev.time else None
                fd = ev.delay if ev is not None and has(ev, "delay") else None
                sched_sec = None
                if by_seq or by_stop:
                    ent = by_seq.get(s.stop_sequence) if has(s, "stop_sequence") else None
                    if ent is None:
                        ent = by_stop.get(s.stop_id)
                    if ent:
                        a, dp = ent
                        sched_sec = (a if a is not None else dp) if kind != "dep" else (dp if dp is not None else a)
                if fd is not None:
                    d, src = fd, "feed"
                elif pred is not None and sched_sec is not None:
                    best = None
                    for ds in dates:
                        dd = pred - (midnight(ds) + sched_sec)
                        if best is None or abs(dd) < abs(best):
                            best = dd
                    d, src = best, "derived"
                elif last_d is not None:
                    d, src = last_d, "carried"
                else:
                    d, src = None, "none"
                if src in ("feed", "derived"):
                    last_d = d
                elif pred is not None and sched_sec is None and TZ and st:
                    q["no_sched_match"] += 1
                out.append({"id": s.stop_id, "stop": S.stops.get(s.stop_id, (s.stop_id,))[0], "pred": pred, "delay": d,
                            "src": src, "rel": ename(pb.TripUpdate.StopTimeUpdate.ScheduleRelationship, s.schedule_relationship)
                            if has(s, "schedule_relationship") else "SCHEDULED"})
            cur, csrc = None, "none"
            for o in out:
                if o["src"] in ("feed", "derived"):
                    cur, csrc = o["delay"], o["src"]
                    break
            if cur is None and has(u, "delay"):
                cur, csrc = u.delay, "trip"
            q["delay_" + csrc] += 1
            rec = {"trip": tid, "route": rid, "head": st[3] if st else "", "dir": st[2] if st else "",
                   "delay": cur, "src": csrc, "rel": rel, "stops": out, "vehicle": None, "pabt_eta": None}
            for o in out:
                if o["id"] in S.pabt and o["pred"] and o["pred"] >= tnow - 60:  # next PABT arrival, never a past one
                    rec["pabt_eta"] = o
                    break
            info[tid] = rec
        return info, q

    def process_vp(self, vp, info, now):
        S, vehicles, q = self.S, [], Counter()
        ids = Counter()
        for e in vp.entity:
            if not e.HasField("vehicle"):
                continue
            v = e.vehicle
            q["total"] += 1
            vid = v.vehicle.id or v.vehicle.label or e.id
            ids[vid] += 1
            tid = v.trip.trip_id
            if not tid:
                q["no_trip_id"] += 1
            st = S.trips.get(tid)
            if tid and st is None:
                q["not_in_static"] += 1
            rid = st[0] if st else (v.trip.route_id or "")
            la, lo = v.position.latitude, v.position.longitude
            if la == 0 or lo == 0 or not (BBOX[0] < la < BBOX[1] and BBOX[2] < lo < BBOX[3]):
                q["bad_coords"] += 1
                continue
            if not v.timestamp:
                q["no_timestamp"] += 1
            age = now - v.timestamp if v.timestamp else None
            if age is not None:
                if age > 120:
                    q["stale_2m"] += 1
                if age > 600:
                    q["stale_10m"] += 1
            cong = None
            if has(v, "congestion_level"):
                cong = ename(pb.VehiclePosition.CongestionLevel, v.congestion_level)
                q["cong_set"] += 1
                q["cong_" + cong] += 1
            inf = info.get(tid)
            if inf is not None:
                inf["vehicle"] = vid
                q["with_tu"] += 1
            vehicles.append({
                "id": vid, "trip": tid, "route": rid, "short": S.routes.get(rid, {}).get("short", rid or "?"),
                "head": st[3] if st else "", "dir": st[2] if st else "", "lat": la, "lon": lo,
                "bearing": rnd(v.position.bearing) if has(v.position, "bearing") else None,
                "mph": rnd(v.position.speed * 2.23694) if has(v.position, "speed") else None,
                "age": rnd(age), "status": ename(pb.VehiclePosition.VehicleStopStatus, v.current_status) if has(v, "current_status") else None,
                "at_stop": S.stops.get(v.stop_id, (v.stop_id,))[0] if has(v, "stop_id") and v.stop_id else None,
                "occ": ename(pb.VehiclePosition.OccupancyStatus, v.occupancy_status) if has(v, "occupancy_status") else None,
                "cong": cong,
                "delay": inf["delay"] if inf else None, "dsrc": inf["src"] if inf else "none",
                "next": [{"id": o["id"], "stop": o["stop"], "pred": o["pred"], "delay": o["delay"], "src": o["src"], "rel": o["rel"]}
                         for o in inf["stops"][:8]] if inf else [],
            })
        q["dup_ids"] = sum(1 for c in ids.values() if c > 1)
        return vehicles, q

    def process_alerts(self, al, now):
        S, out, q = self.S, [], Counter()
        for e in al.entity:
            if not e.HasField("alert"):
                continue
            a = e.alert
            q["total"] += 1
            periods = [(p.start if has(p, "start") else None, p.end if has(p, "end") else None) for p in a.active_period]
            active = (not periods) or any((s is None or s <= now) and (en is None or now <= en) for s, en in periods)
            routes, stops, trips, agencies = set(), set(), set(), set()
            for ie in a.informed_entity:
                if has(ie, "route_id") and ie.route_id:
                    routes.add(ie.route_id)
                if has(ie, "stop_id") and ie.stop_id:
                    stops.add(ie.stop_id)
                if ie.HasField("trip") and ie.trip.trip_id:
                    trips.add(ie.trip.trip_id)
                    tr = S.trips.get(ie.trip.trip_id)
                    if tr:
                        routes.add(tr[0])
                    elif ie.trip.route_id:
                        routes.add(ie.trip.route_id)
                if has(ie, "agency_id") and ie.agency_id:
                    agencies.add(ie.agency_id)
            header, desc = tr_text(a.header_text), tr_text(a.description_text)
            if not header:
                q["no_text"] += 1
            for r in routes:
                q["route_refs"] += 1
                if r not in S.routes:
                    q["route_unknown"] += 1
            for sid in stops:
                q["stop_refs"] += 1
                if sid not in S.stops:
                    q["stop_unknown"] += 1
            names = sorted({S.stops.get(x, (x,))[0] for x in stops})
            is_pabt = bool(re.search(r"port authority|pabt", header + " " + desc, re.I) or (stops & S.pabt))
            scope = "route" if routes else ("stop" if stops else ("trip" if trips else "network"))
            cat = alert_category(header, desc, ename(pb.Alert.Effect, a.effect) if has(a, "effect") else "UNKNOWN_EFFECT")
            out.append({
                "id": e.id, "header": header, "desc": desc, "url": tr_text(a.url),
                "cause": ename(pb.Alert.Cause, a.cause) if has(a, "cause") else "UNKNOWN_CAUSE",
                "effect": ename(pb.Alert.Effect, a.effect) if has(a, "effect") else "UNKNOWN_EFFECT",
                "severity": ename(pb.Alert.SeverityLevel, a.severity_level) if has(a, "severity_level") else None,
                "routes": sorted(routes, key=nat_key), "route_names": [S.routes.get(r, {}).get("short", r) for r in sorted(routes, key=nat_key)],
                "stops": names[:6], "n_names": len(names), "stop_ids": sorted(stops), "n_trips": len(trips),
                "active": active, "start": periods[0][0] if periods else None, "end": periods[0][1] if periods else None,
                "scope": scope, "pabt": is_pabt, "cat": cat})
            out[-1]["info"] = out[-1]["effect"] in ("UNKNOWN_EFFECT", "NO_EFFECT")
            if active:
                q["active"] += 1
                if out[-1]["info"]:
                    q["info"] += 1
        return out, q

    def poll_once(self):
        S, now = self.S, time.time()
        feeds = {}
        for key, _, ep in FEEDS:
            t0 = time.time()
            try:
                raw = self.api.post(ep)
                feed = pb.FeedMessage()
                feed.ParseFromString(raw)
                self.health[key].good(feed, time.time(), (time.time() - t0) * 1000, len(raw))
                feeds[key] = feed
            except Exception as ex:
                self.health[key].bad(str(ex)[:200])
                self.errors.appendleft(f"{local_now():%H:%M:%S} {ep}: {str(ex)[:160]}")
                feeds[key] = None
        self.polls += 1
        tuq, info = Counter(), {}
        if feeds["tu"] is not None:
            info, tuq = self.process_tu(feeds["tu"])
        vehicles, vq, alerts, aq = None, Counter(), None, Counter()
        if feeds["vp"] is not None:
            vehicles, vq = self.process_vp(feeds["vp"], info, now)
            cs = self.cong_seen
            cs["polls"] += 1
            if vq.get("cong_set"):
                cs["polls_with_field"] += 1
                cs["vehicles_with_field"] += vq["cong_set"]
                for k, c in vq.items():
                    if k.startswith("cong_") and k != "cong_set":
                        cs["values"][k[5:]] = cs["values"].get(k[5:], 0) + c
        if feeds["al"] is not None:
            alerts, aq = self.process_alerts(feeds["al"], now)
        if vehicles is None:
            vehicles = self.live["vehicles"]  # keep last known (ages keep growing in the UI)
        if alerts is None:
            alerts = self.live["alerts"]

        # session stats
        for v in vehicles:
            if feeds["vp"] is None:
                break
            vs = self.veh_stats.setdefault(v["id"], {"n": 0, "nd": 0, "sum": 0.0, "max": None, "route": v["route"], "trip": v["trip"]})
            vs["n"] += 1
            vs["last"], vs["route"], vs["trip"] = now, v["route"], v["trip"]
            if v["delay"] is not None:
                vs["nd"] += 1
                vs["sum"] += v["delay"]
                vs["max"] = v["delay"] if vs["max"] is None else max(vs["max"], v["delay"])
        for tid, inf in info.items():
            if inf["delay"] is None:
                continue
            ts = self.trip_stats.get(tid)
            if ts is None:
                self.trip_stats[tid] = {"first": inf["delay"], "first_t": now, "last": inf["delay"], "last_t": now,
                                        "max": inf["delay"], "n": 1, "route": inf["route"]}
            else:
                ts.update(last=inf["delay"], last_t=now, max=max(ts["max"], inf["delay"]), n=ts["n"] + 1, route=inf["route"])
        if self.polls % 100 == 0:
            cut = now - 3600
            self.veh_stats = {k: v for k, v in self.veh_stats.items() if v.get("last", 0) > cut}
            self.trip_stats = {k: v for k, v in self.trip_stats.items() if v["last_t"] > cut}

        # route stats for the map list
        rs = defaultdict(lambda: {"v": 0, "t": 0, "d": [], "a": 0})
        for v in vehicles:
            rs[v["route"]]["v"] += 1
        for inf in info.values():
            r = rs[inf["route"]]
            r["t"] += 1
            if inf["delay"] is not None:
                r["d"].append(inf["delay"])
        for a in alerts:
            if a["active"]:
                for r in a["routes"]:
                    rs[r]["a"] += 1
        route_stats = {r: {"v": x["v"], "t": x["t"], "d": rnd(mean(x["d"])), "a": x["a"]} for r, x in rs.items()}

        dash = self.build_dash(now, feeds, info, vehicles, alerts, vq, tuq, aq)
        with self.lock:
            if feeds["vp"] is not None:
                self.live = {"vehicles": vehicles, "route_stats": route_stats, "alerts": alerts, "updated": now,
                             "tu_ok": feeds["tu"] is not None}
            else:
                self.live["alerts"] = alerts
                self.live["route_stats"] = route_stats
            self.dash = dash
            if feeds["tu"] is not None:
                self.info_latest = info
        if self.log and feeds["vp"] is not None:
            try:
                self.log.write("vehicles", ["poll_epoch", "vehicle_id", "trip_id", "route_id", "lat", "lon", "gps_age_s", "delay_s", "delay_src"],
                               [[int(now), v["id"], v["trip"], v["route"], v["lat"], v["lon"], v["age"], v["delay"], v["dsrc"]] for v in vehicles])
                if info:
                    self.log.write("trip_delays", ["poll_epoch", "trip_id", "route_id", "delay_s", "delay_src", "next_stop", "next_pred_epoch", "has_vehicle"],
                                   [[int(now), t, i["route"], i["delay"], i["src"], i["stops"][0]["id"] if i["stops"] else "",
                                     i["stops"][0]["pred"] if i["stops"] else "", int(i["vehicle"] is not None)] for t, i in info.items()])
            except Exception as ex:
                self.errors.appendleft(f"log write failed: {ex}")
        return vq, tuq, aq

    # ---- dashboard --------------------------------------------------------
    def build_dash(self, now, feeds, info, vehicles, alerts, vq, tuq, aq):
        S, early, late = self.S, self.early, self.late
        short = lambda r: S.routes.get(r, {}).get("short", r or "?")
        delays = [i["delay"] for i in info.values() if i["delay"] is not None]
        n = len(delays)
        kpi = {"vehicles": len(vehicles), "trips_pred": len(info), "trips_delay": n,
               "median": rnd(statistics.median(delays)) if n else None, "mean": rnd(mean(delays)),
               "p90": rnd(pct(delays, 90)), "max": rnd(max(delays)) if n else None,
               "early": rnd(100 * sum(d < -early for d in delays) / n, 1) if n else None,
               "ontime": rnd(100 * sum(-early <= d <= late for d in delays) / n, 1) if n else None,
               "late": rnd(100 * sum(d > late for d in delays) / n, 1) if n else None,
               "severe": rnd(100 * sum(d > self.severe for d in delays) / n, 1) if n else None,
               "n_early": sum(d < -early for d in delays), "n_ontime": sum(-early <= d <= late for d in delays),
               "n_late": sum(d > late for d in delays), "n_severe": sum(d > self.severe for d in delays),
               "alerts_cat": dict(Counter(a.get("cat", "misc") for a in alerts if a["active"])),
               "alerts_active": aq.get("active", 0), "alerts_total": aq.get("total", 0), "alerts_info": aq.get("info", 0)}
        edges = [(-10 ** 9, -300, "< -5m"), (-300, -60, "-5 to -1m"), (-60, 60, "-1 to +1m"), (60, 300, "+1 to +5m"),
                 (300, 600, "+5 to +10m"), (600, 900, "+10 to +15m"), (900, 1800, "+15 to +30m"), (1800, 10 ** 9, "> +30m")]
        buckets = [{"label": lb, "n": sum(lo <= d < hi for d in delays)} for lo, hi, lb in edges]

        # hotspots
        def vrow(v):
            vs = self.veh_stats.get(v["id"], {})
            return {"id": v["id"], "route": v["route"], "short": v["short"], "head": v["head"], "trip": v["trip"],
                    "delay": v["delay"], "avg": rnd(vs["sum"] / vs["nd"]) if vs.get("nd") else None,
                    "max": rnd(vs.get("max")), "n": vs.get("nd", 0)}
        buses_now = [vrow(v) for v in sorted((v for v in vehicles if v["delay"] is not None), key=lambda v: -v["delay"])[:5]]
        cur_ids = {v["id"] for v in vehicles}
        avg_rows = []
        for vid, vs in self.veh_stats.items():
            if vid in cur_ids and vs["nd"] >= 4:
                avg_rows.append({"id": vid, "route": vs["route"], "short": short(vs["route"]), "head": "", "trip": vs["trip"],
                                 "delay": None, "avg": rnd(vs["sum"] / vs["nd"]), "max": rnd(vs["max"]), "n": vs["nd"]})
        buses_avg = sorted(avg_rows, key=lambda r: -r["avg"])[:5]

        def trow(tid, i):
            ts = self.trip_stats.get(tid, {})
            return {"trip": tid, "route": i["route"], "short": short(i["route"]), "head": i["head"], "vehicle": i["vehicle"],
                    "delay": i["delay"], "first": rnd(ts.get("first")), "growth": rnd(ts["last"] - ts["first"]) if ts else None,
                    "mins": rnd((ts["last_t"] - ts["first_t"]) / 60, 1) if ts else None,
                    "next": i["stops"][0]["stop"] if i["stops"] else ""}
        trips_now = [trow(t, i) for t, i in sorted(((t, i) for t, i in info.items() if i["delay"] is not None),
                                                   key=lambda kv: -kv[1]["delay"])[:5]]
        grow = [(t, i) for t, i in info.items() if i["delay"] is not None and t in self.trip_stats
                and self.trip_stats[t]["n"] >= 3 and self.trip_stats[t]["last_t"] - self.trip_stats[t]["first_t"] >= 120]
        trips_growth = [trow(t, i) for t, i in sorted(grow, key=lambda kv: -(self.trip_stats[kv[0]]["last"] - self.trip_stats[kv[0]]["first"]))[:5]
                        if self.trip_stats[t]["last"] - self.trip_stats[t]["first"] > 0]

        by_route, by_stop, seg = defaultdict(list), defaultdict(list), defaultdict(list)
        seg_routes = defaultdict(set)
        seg_trip = {}
        for t, i in info.items():
            if i["delay"] is None:
                continue
            by_route[i["route"]].append(i["delay"])
            first = next((o for o in i["stops"] if o["src"] in ("feed", "derived")), None)
            if first:
                by_stop[(first["id"], first["stop"])].append(first["delay"])
            prev, nxt = None, S.next_stops(t)
            for o in i["stops"]:
                if o["src"] in ("feed", "derived") and o["delay"] is not None:
                    # only stops that follow each other in the schedule; a stop without its own delay breaks the chain
                    if prev is not None and (nxt.get(prev["id"]) == o["id"] if nxt else True):
                        seg[(prev["id"], o["id"], prev["stop"], o["stop"])].append(o["delay"] - prev["delay"])
                        seg_routes[(prev["id"], o["id"], prev["stop"], o["stop"])].add(short(i["route"]))
                        seg_trip.setdefault((prev["id"], o["id"], prev["stop"], o["stop"]), t)
                    prev = o
                else:
                    prev = None
        routes_hot = sorted(({"id": r, "short": short(r), "long": S.routes.get(r, {}).get("long", ""), "n": len(d),
                              "mean": rnd(mean(d)), "median": rnd(statistics.median(d)),
                              "pct_late": rnd(100 * sum(x > late for x in d) / len(d))}
                             for r, d in by_route.items() if len(d) >= 3), key=lambda r: -r["mean"])[:5]
        stops_hot = sorted(({"id": k[0], "stop": k[1], "n": len(d), "mean": rnd(mean(d)), "max": rnd(max(d)),
                             "lat": S.stops[k[0]][1] if k[0] in S.stops else None,
                             "lon": S.stops[k[0]][2] if k[0] in S.stops else None}
                            for k, d in by_stop.items() if len(d) >= 3), key=lambda r: -r["mean"])[:5]
        seg_hot = sorted(({"from": k[2], "to": k[3], "n": len(d), "mean": rnd(mean(d)), "max": rnd(max(d)),
                           "routes": sorted(seg_routes[k], key=nat_key)[:4],
                           "a": list(S.stops[k[0]][1:]) if k[0] in S.stops else None,
                           "b": list(S.stops[k[1]][1:]) if k[1] in S.stops else None, "key": k}
                          for k, d in seg.items() if len(d) >= 3 and mean(d) > 0), key=lambda r: -r["mean"])[:5]
        for sh in seg_hot:
            k = sh.pop("key")
            path, how = S.segment_path(seg_trip.get(k), k[0], k[1])
            path = path or []
            km = sum((((p[0] - q[0]) * 111.2) ** 2 + ((p[1] - q[1]) * 84.4) ** 2) ** 0.5 for p, q in zip(path, path[1:]))
            mi = km * 0.621371
            sh.update(path=path, geom=how, mi=round(mi, 1), express=mi >= EXPRESS_MI)

        # coverage (schedule vs realtime)
        coverage = {"available": False}
        if TZ:
            ln = local_now(now)
            secs = ln.hour * 3600 + ln.minute * 60 + ln.second
            inprog = {t: s for t, s, e in S.span_today if s <= secs <= e}
            inprog.update({t: s - 86400 for t, s, e in S.span_yday if s <= secs + 86400 <= e})
            seen = {v["trip"] for v in vehicles if v["trip"]} | set(info.keys())
            vp_trips = {v["trip"] for v in vehicles if v["trip"]}
            unseen = [(t, s) for t, s in inprog.items() if t not in seen and secs - s >= 300]
            unseen.sort(key=lambda x: x[1])
            origin_unseen = [t for t, _ in unseen if S.span[t][2] in S.pabt]
            cov_rows = []
            for t, s in unseen[:10]:
                tr = S.trips[t]
                cov_rows.append({"trip": t, "route": tr[0], "short": short(tr[0]), "head": tr[3], "start": fmt_sec(s),
                                 "mins": (secs - s) // 60, "pabt_origin": S.span[t][2] in S.pabt})
            coverage = {"available": True, "scheduled": len(inprog), "observed": len(set(inprog) & vp_trips),
                        "with_prediction": len(set(inprog) & set(info)),
                        "unseen": len(unseen), "pabt_origin_unseen": len(origin_unseen), "rows": cov_rows,
                        "observed_not_scheduled": len(vp_trips - set(inprog))}

        # PABT
        heading = sorted((i for i in info.values() if i["pabt_eta"] and i["pabt_eta"]["pred"]), key=lambda i: i["pabt_eta"]["pred"])
        pabt_d = [i["pabt_eta"]["delay"] for i in heading if i["pabt_eta"]["delay"] is not None]
        pabt = {"stops": len(S.pabt), "heading": len(heading), "mean": rnd(mean(pabt_d)),
                "alerts": sum(1 for a in alerts if a["pabt"] and a["active"]),
                "rows": [{"trip": i["trip"], "short": short(i["route"]), "head": i["head"], "stop": i["pabt_eta"]["stop"],
                          "pred": i["pabt_eta"]["pred"], "delay": i["pabt_eta"]["delay"], "route": i["route"]}
                         for i in heading[:8]],
                "deps": self.pabt_departures(now, info, vehicles)}

        # alerts summary
        act = [a for a in alerts if a["active"]]
        by_route_alerts = Counter(r for a in act for r in a["routes"])
        alert_sum = {"total": len(alerts), "active": len(act), "info": aq.get("info", 0),
                     "by_effect": Counter(a["effect"] for a in act).most_common(),
                     "by_cause": Counter(a["cause"] for a in act).most_common(),
                     "by_scope": Counter(a["scope"] for a in act).most_common(),
                     "top_routes": [{"id": r, "short": short(r), "n": c} for r, c in by_route_alerts.most_common(5)],
                     "list": [{k: a[k] for k in ("header", "desc", "effect", "cause", "route_names", "scope", "pabt", "start", "end", "info")} for a in act[:12]]}

        # data quality table
        H = {k: h.view(now, self.interval) for k, h in self.health.items()}
        vt, tt = vq.get("total", 0), tuq.get("total", 0)
        P = lambda a, b: rnd(100 * a / b, 1) if b else None
        nd_src = {k: tuq.get("delay_" + k, 0) for k in ("feed", "derived", "trip", "none")}
        stus = tuq.get("stus", 0)
        lag = H["vp"]["header_age"]
        quality = [
            {"label": "Vehicle feed age (header)", "value": f"{lag}s" if lag is not None else "n/a", "level": level(lag, 30, 90, False),
             "hint": "Target <= 30s (plan NFR-01)."},
            {"label": "Vehicles matching static trip_id", "value": f"{P(vt - vq.get('not_in_static', 0) - vq.get('no_trip_id', 0), vt)}%",
             "level": level(P(vt - vq.get('not_in_static', 0) - vq.get('no_trip_id', 0), vt), 99, 95), "hint": "Join key between realtime and schedule."},
            {"label": "Vehicles without trip_id", "value": vq.get("no_trip_id", 0), "level": "ok" if not vq.get("no_trip_id") else "warn", "hint": "Cannot be joined to schedule."},
            {"label": "Invalid / out-of-region coordinates", "value": vq.get("bad_coords", 0), "level": "ok" if not vq.get("bad_coords") else "warn", "hint": "Dropped from the map."},
            {"label": "Duplicate vehicle IDs in one poll", "value": vq.get("dup_ids", 0), "level": "ok" if not vq.get("dup_ids") else "warn", "hint": ""},
            {"label": "GPS older than 2 min / 10 min", "value": f"{vq.get('stale_2m', 0)} / {vq.get('stale_10m', 0)}",
             "level": level(P(vq.get('stale_2m', 0), vt), 2, 10, False) if vt else "warn", "hint": "Shown greyed on the map."},
            {"label": "Trip updates matching static trip_id", "value": f"{P(tt - tuq.get('not_in_static', 0), tt)}%",
             "level": level(P(tt - tuq.get('not_in_static', 0), tt), 99, 95), "hint": ""},
            {"label": "Predicted stop_ids found in static", "value": f"{P(stus - tuq.get('stus_unknown_stop', 0), stus)}%",
             "level": level(P(stus - tuq.get('stus_unknown_stop', 0), stus), 99, 95), "hint": ""},
            {"label": "Trip updates with no stop predictions", "value": tuq.get("no_stu", 0), "level": "ok" if not tuq.get("no_stu") else "warn", "hint": ""},
            {"label": "Delay source (feed / derived / trip-level / none)", "value": f"{nd_src['feed']} / {nd_src['derived']} / {nd_src['trip']} / {nd_src['none']}",
             "level": level(P(tt - nd_src['none'], tt), 90, 60), "hint": "Derived = predicted time minus static schedule."},
            {"label": "Vehicles that have a trip update", "value": f"{P(vq.get('with_tu', 0), vt)}%", "level": level(P(vq.get('with_tu', 0), vt), 90, 70),
             "hint": "Without one, no ETA/delay is available."},
            {"label": "Trip updates with a live vehicle", "value": f"{P(sum(1 for i in info.values() if i['vehicle']), tt)}%", "level": "ok", "hint": "Lower values mean predictions for trips without GPS (e.g. not yet departed)."},
            {"label": "Alerts with text", "value": f"{P(aq.get('total', 0) - aq.get('no_text', 0), aq.get('total', 0))}%" if aq.get("total") else "no alerts",
             "level": "ok" if not aq.get("no_text") else "warn", "hint": ""},
            {"label": "Alert route_ids found in static", "value": f"{P(aq.get('route_refs', 0) - aq.get('route_unknown', 0), aq.get('route_refs', 0))}%" if aq.get("route_refs") else "n/a",
             "level": "ok" if not aq.get("route_unknown") else "warn", "hint": ""},
        ]
        cset = vq.get("cong_set", 0)
        congestion = {"total": vt, "set": cset, "pct": P(cset, vt),
                      "by": sorted(((k[5:], c) for k, c in vq.items() if k.startswith("cong_") and k != "cong_set"), key=lambda x: -x[1]),
                      "session_seen": self.cong_seen}
        quality.append({"label": "Vehicles reporting congestion_level", "value": f"{P(cset, vt)}% ({cset}/{vt})" if vt else "n/a",
                        "level": "ok" if cset else "warn",
                        "hint": "Optional GTFS-RT field. 0% means NJT does not populate it; use bus speed vs baseline instead."})
        if coverage["available"] and coverage["scheduled"]:
            cp = P(coverage["observed"], coverage["scheduled"])
            quality.append({"label": "Scheduled trips in progress seen on GPS", "value": f"{cp}% ({coverage['observed']}/{coverage['scheduled']})",
                            "level": level(cp, 90, 70), "hint": "Schedule says they should be running right now."})

        headways = self.headways(now, info, vehicles)
        with self.lock:
            self.record_traj(now, vehicles, headways.get("freq", []))
        self.hist.append({"t": int(now), "veh": len(vehicles), "tu": len(info), "median": kpi["median"], "late": kpi["late"],
                          "lag": lag, "unseen": coverage.get("unseen")})
        return {"updated": now, "polls": self.polls, "uptime_s": rnd(now - self.started), "interval": self.interval,
                "tol": {"early": early, "late": late, "severe": self.severe}, "feeds": H, "quality": quality, "kpi": kpi, "buckets": buckets,
                "hot": {"buses_now": buses_now, "buses_avg": buses_avg, "trips_now": trips_now, "trips_growth": trips_growth,
                        "routes": routes_hot, "stops": stops_hot, "segments": seg_hot},
                "coverage": coverage, "congestion": congestion, "pabt": pabt, "alerts": alert_sum, "headways": headways, "hist": list(self.hist), "errors": list(self.errors),
                "log": bool(self.log)}

    def headways(self, now, info, vehicles):
        """Live headways on frequent route directions, from this poll's predictions.

        For every upcoming stop, the buses predicted to reach it are put in arrival order; each pair of consecutive
        buses there is a (leader, follower) pair. Each follower keeps the pair at the first stop where it trails a
        leader. Predicted headway = follower's predicted time - leader's predicted time at that stop. Scheduled
        headway = the two trips' scheduled times at that stop (stop_times), else the route direction's hourly headway.
        """
        S = self.S
        if not TZ:
            return {"available": False}
        ln = local_now(now)
        secs = ln.hour * 3600 + ln.minute * 60 + ln.second
        vt = {v["trip"]: v for v in vehicles if v["trip"] and (v["age"] is None or v["age"] <= 120)}
        groups = defaultdict(list)
        for tid in vt:
            tr = S.trips.get(tid)
            if tr and tid in info:
                groups[(tr[0], tr[2])].append(tid)
        out, freq = [], []
        for rd, tids in groups.items():
            sh = S.sched_headway(rd, secs)
            if not sh or sh > FREQ_MAX:
                continue
            freq.append(list(rd))
            at = defaultdict(list)
            for t in tids:
                for o in info[t]["stops"]:
                    if o["pred"] and o["pred"] >= now - 60:
                        at[o["id"]].append((o["pred"], t))
            byf = {}
            for sid, lst in at.items():
                lst.sort()
                for (p1, t1), (p2, t2) in zip(lst, lst[1:]):
                    if t1 != t2 and (t2 not in byf or p2 < byf[t2][3]):
                        byf[t2] = (t1, sid, p1, p2)
            pairs = []
            for t2, (t1, sid, p1, p2) in byf.items():
                a, b = S.sched(t1)[1].get(sid), S.sched(t2)[1].get(sid)
                sa = (a[0] if a[0] is not None else a[1]) if a else None
                sb = (b[0] if b[0] is not None else b[1]) if b else None
                psh = sb - sa if (sa is not None and sb is not None and 0 < sb - sa < 7200) else sh
                hw = p2 - p1
                ratio = hw / psh if psh else None
                state = "bunched" if ratio is not None and ratio < BUNCH_RATIO else (
                    "gap" if ratio is not None and ratio > GAP_RATIO else "ok")
                pairs.append({"lead_trip": t1, "follow_trip": t2, "lead_bus": vt[t1]["id"], "follow_bus": vt[t2]["id"],
                              "stop_id": sid, "stop": S.stops.get(sid, (sid,))[0], "at": p1, "hw": rnd(hw),
                              "sched": rnd(psh), "ratio": round(ratio, 2) if ratio is not None else None, "state": state})
            pairs.sort(key=lambda x: (x["ratio"] if x["ratio"] is not None else 9))
            heads = Counter(S.trips[t][3] for t in tids)
            out.append({"route": rd[0], "dir": rd[1], "short": S.routes.get(rd[0], {}).get("short", rd[0]),
                        "head": heads.most_common(1)[0][0] if heads else "", "sched": sh, "buses": len(tids),
                        "bunched": sum(x["state"] == "bunched" for x in pairs), "gaps": sum(x["state"] == "gap" for x in pairs),
                        "min_hw": min((x["hw"] for x in pairs), default=None), "pairs": pairs})
        out.sort(key=lambda r: (-r["bunched"], -r["gaps"], r["min_hw"] if r["min_hw"] is not None else 1e9))
        return {"available": True, "routes": out, "freq": freq,
                "bunched": sum(r["bunched"] for r in out), "gaps": sum(r["gaps"] for r in out),
                "buses": sum(r["buses"] for r in out),
                "bunched_pairs": [[x["lead_bus"], x["follow_bus"], x["hw"], x["sched"], r["short"]]
                                  for r in out for x in r["pairs"] if x["state"] == "bunched"]}

    def record_traj(self, now, vehicles, freq):
        """Session trajectories for the time-distance chart: each poll, every bus on a frequent route direction is
        placed at its distance along that direction's reference pattern. Points older than TRAJ_KEEP are dropped."""
        S, fr = self.S, {tuple(x) for x in freq}
        for v in vehicles:
            tr = S.trips.get(v["trip"])
            if not tr or (tr[0], tr[2]) not in fr or (v["age"] is not None and v["age"] > 120):
                continue
            pat = S.ref_pattern(tr[0], tr[2])
            d = along(pat, v["lat"], v["lon"]) if len(pat) > 1 else None
            if d is None:
                continue
            rec = self.traj.setdefault((tr[0], tr[2]), {}).setdefault(v["trip"], {"bus": v["id"], "pts": []})
            rec["bus"] = v["id"]
            if not rec["pts"] or rec["pts"][-1][0] < now:
                rec["pts"].append((int(now), round(d, 3)))
        if self.polls % 20 == 0:
            cut = now - TRAJ_KEEP
            for rd in list(self.traj):
                trips = self.traj[rd]
                for t in list(trips):
                    trips[t]["pts"] = [p for p in trips[t]["pts"] if p[0] >= cut]
                    if not trips[t]["pts"]:
                        del trips[t]
                if not trips:
                    del self.traj[rd]

    def headway_traj(self, rid, dr):
        """Time-distance data for one route direction, plus bunching observed this session at its stops."""
        S = self.S
        pat = S.ref_pattern(rid, dr)
        with self.lock:
            trips = {t: {"bus": r["bus"], "pts": list(r["pts"])} for t, r in self.traj.get((rid, dr), {}).items()}
        series = [{"trip": t, "bus": r["bus"], "pts": r["pts"]} for t, r in trips.items() if len(r["pts"]) >= 2]
        passes = defaultdict(list)  # stop index -> [(time passed, trip, bus)]
        cums = [p[4] for p in pat]
        for sr in series:
            for (t1, d1), (t2, d2) in zip(sr["pts"], sr["pts"][1:]):
                if d2 <= d1:
                    continue
                for k in range(bisect.bisect_right(cums, d1), bisect.bisect_right(cums, d2)):
                    passes[k].append((t1 + (cums[k] - d1) / (d2 - d1) * (t2 - t1), sr["trip"], sr["bus"]))
        evs = {}
        for k, lst in passes.items():
            lst.sort()
            for (ta, tra, ba), (tb, trb, bb) in zip(lst, lst[1:]):
                ln = local_now(tb)
                sh = S.sched_headway((rid, dr), ln.hour * 3600 + ln.minute * 60 + ln.second)
                if not sh or tb - ta >= BUNCH_RATIO * sh:
                    continue
                e = evs.setdefault((tra, trb), {"lead_bus": ba, "follow_bus": bb, "first": tb, "stop": pat[k][1],
                                                "stops": 0, "min_hw": tb - ta, "sched": sh})
                e["stops"] += 1
                e["min_hw"] = min(e["min_hw"], tb - ta)
                if tb < e["first"]:
                    e["first"], e["stop"] = tb, pat[k][1]
        events = sorted(({**e, "min_hw": rnd(e["min_hw"]), "first": int(e["first"])} for e in evs.values()),
                        key=lambda e: -e["first"])
        r = S.routes.get(rid, {})
        return {"route": rid, "dir": dr, "short": r.get("short", rid), "color": r.get("color"),
                "stops": [{"name": p[1], "d": p[4]} for p in pat], "series": series, "events": events[:60],
                "n_events": len(events)}

    def pabt_departures(self, now, info, vehicles):
        """Scheduled departures from PABT, newest scheduled on top.

        A trip whose first stop is at PABT enters PABT_LOOKAHEAD before its scheduled time:
          sched    - no bus on GPS yet, scheduled time ahead
          at       - its bus is on GPS within 0.3 mi of the PABT stop
          notseen  - scheduled time passed, no bus on GPS yet (dropped after PABT_NOT_SEEN; then it counts as overdue)
          left     - its bus has been seen more than 0.3 mi away from PABT; stays until the bus reaches its first stop
                     after PABT (that stop's prediction is in the past or gone from the trip update), max 90 min
        """
        S = self.S
        if not TZ or not S.pabt_origin:
            return []
        ln = local_now(now)
        mid = datetime(ln.year, ln.month, ln.day, tzinfo=TZ).timestamp()
        vt = {v["trip"]: v for v in vehicles if v["trip"]}
        rows = []
        for tid, s in S.pabt_origin:
            sched = mid + s
            if sched > now + PABT_LOOKAHEAD:
                break
            key = f"{tid}@{int(sched)}"
            if sched < now - 3 * 3600 or key in self.pabt_done:
                continue
            tr, o, v, inf = S.trips[tid], S.stops.get(S.span[tid][2]), vt.get(tid), info.get(tid)
            if v and o and key not in self.pabt_dep and miles(v["lat"], v["lon"], o[1], o[2]) > 0.3:
                t0 = now
                for st in (inf["stops"] if inf else []):
                    if st["id"] in S.pabt and st["pred"] and st["pred"] <= now:
                        t0 = min(t0, st["pred"])
                self.pabt_dep[key] = t0
            if key in self.pabt_dep:
                nxt, reached = S.first_next_stop(tid), False
                if nxt and inf and inf["stops"]:
                    hit = next((st for st in inf["stops"] if st["id"] == nxt[0]), None)
                    reached = hit is None or (hit["pred"] is not None and hit["pred"] <= now)
                elif nxt and v:
                    b = S.stops.get(nxt[0])
                    reached = bool(b) and miles(v["lat"], v["lon"], b[1], b[2]) < 0.1
                if reached or now - self.pabt_dep[key] > 90 * 60:
                    self.pabt_done[key] = now
                    continue
                status, mins = "left", (now - self.pabt_dep[key]) / 60
            elif v:
                status, mins = "at", (sched - now) / 60
            elif sched >= now:
                status, mins = "sched", (sched - now) / 60
            elif now - sched <= PABT_NOT_SEEN:
                status, mins = "notseen", (now - sched) / 60
            else:
                continue
            rows.append({"trip": tid, "route": tr[0], "short": S.routes.get(tr[0], {}).get("short", tr[0]), "head": tr[3],
                         "sched": sched, "status": status, "mins": max(0, int(mins)), "vehicle": v["id"] if v else None,
                         "delay": inf["delay"] if inf else None})
        cut = now - 6 * 3600
        if len(self.pabt_dep) > 3000:
            self.pabt_dep = {k: t for k, t in self.pabt_dep.items() if t > cut}
        if len(self.pabt_done) > 3000:
            self.pabt_done = {k: t for k, t in self.pabt_done.items() if t > cut}
        rows.sort(key=lambda r: -r["sched"])
        return rows[:150]

    # ---- API payloads -----------------------------------------------------
    def stop_search(self, q):
        q = (q or "").strip().lower()
        if len(q) < 2:
            return []
        S, out = self.S, []
        for sid, (n, la, lo) in S.stops.items():
            if q in n.lower() or q == sid.lower():
                out.append({"id": sid, "name": n, "lat": la, "lon": lo})
        out.sort(key=lambda r: (not r["name"].lower().startswith(q), r["name"]))
        return out[:25]

    def stop_arrivals(self, sid):
        S, now = self.S, time.time()
        with self.lock:
            info = self.info_latest
        rows = []
        for tid, i in info.items():
            for o in i["stops"]:
                if o["id"] == sid and o["pred"] and o["pred"] >= now - 60:
                    rows.append({"trip": tid, "route": i["route"], "short": S.routes.get(i["route"], {}).get("short", i["route"]),
                                 "head": i["head"], "vehicle": i["vehicle"], "pred": o["pred"], "delay": o["delay"],
                                 "sched": (o["pred"] - o["delay"]) if o["delay"] is not None else None, "src": o["src"], "rel": o["rel"]})
                    break
        rows.sort(key=lambda r: r["pred"])
        st = S.stops.get(sid)
        return {"stop": {"id": sid, "name": st[0], "lat": st[1], "lon": st[2]} if st else None, "arrivals": rows[:30],
                "updated": self.live.get("updated")}

    def stop_list(self):
        S, sr = self.S, self.S.stop_routes()
        return [{"id": sid, "name": n, "routes": [S.routes.get(r, {}).get("short", r) for r in sr.get(sid, [])],
                 "pabt": sid in S.pabt, "lat": round(la, 5), "lon": round(lo, 5)} for sid, (n, la, lo) in S.stops.items()]

    def approach(self, tid, sid):
        """One arrival at a stop: the bus (if on GPS), the stops still ahead of it, and its road path to the stop."""
        S = self.S
        with self.lock:
            info, vs = self.info_latest, self.live["vehicles"]
        tr, b, inf = S.trips.get(tid), S.stops.get(sid), info.get(tid)
        if not tr or not b:
            return {"error": "unknown trip or stop"}
        v = next((x for x in vs if x["trip"] == tid), None)
        up = []
        for o in (inf["stops"] if inf else []):
            st = S.stops.get(o["id"])
            if st:
                up.append({"id": o["id"], "name": st[0], "lat": st[1], "lon": st[2], "pred": o["pred"]})
            if o["id"] == sid:
                break
        start = (v["lat"], v["lon"]) if v else ((up[0]["lat"], up[0]["lon"]) if up else None)
        path, how = S.approach_path(tid, start, sid), "shape"
        if path is None:
            path, how = ([[start[0], start[1]]] if start else []) + [[u["lat"], u["lon"]] for u in up], "stops"
            if not path or path[-1] != [b[1], b[2]]:
                path.append([b[1], b[2]])
        r = S.routes.get(tr[0], {})
        return {"trip": tid, "route": tr[0], "short": r.get("short", tr[0]), "color": r.get("color"), "head": tr[3],
                "path": path, "geom": how, "stops": [u for u in up if u["id"] != sid],
                "bus": {k: v[k] for k in ("id", "lat", "lon", "age", "delay")} if v else None}

    def stop_live(self):
        """Per stop, from the latest TripUpdates: [upcoming arrivals, mean delay s, next predicted epoch]."""
        with self.lock:
            info = self.info_latest
        now, agg = time.time(), {}
        for i in info.values():
            for o in i["stops"]:
                if not o["pred"] or o["pred"] < now - 60:
                    continue
                a = agg.get(o["id"])
                if a is None:
                    a = agg[o["id"]] = [0, 0.0, 0, o["pred"]]
                a[0] += 1
                if o["delay"] is not None:
                    a[1] += o["delay"]
                    a[2] += 1
                a[3] = min(a[3], o["pred"])
        return {sid: [a[0], rnd(a[1] / a[2]) if a[2] else None, a[3]] for sid, a in agg.items()}

    def set_tol(self, d):
        e, l, sv = int(d.get("early", self.early)), int(d.get("late", self.late)), int(d.get("severe", self.severe))
        if not (0 <= e <= 1800 and 0 < l < sv <= 7200):
            raise ValueError("need 0 <= early, 0 < late < severe (seconds)")
        self.early, self.late, self.severe = e, l, sv
        return {"early": e, "late": l, "severe": sv}

    def vehicles_csv(self):
        with self.lock:
            vs = list(self.live["vehicles"])
        buf = io.StringIO()
        w = csv.writer(buf)
        w.writerow(["vehicle_id", "trip_id", "route_id", "route", "headsign", "direction_id", "lat", "lon", "gps_age_s", "delay_s", "delay_source", "congestion_level"])
        for v in vs:
            w.writerow([v["id"], v["trip"], v["route"], v["short"], v["head"], v["dir"], v["lat"], v["lon"], v["age"], v["delay"], v["dsrc"], v.get("cong") or ""])
        return buf.getvalue().encode()

    def live_payload(self, routes):
        with self.lock:
            live = dict(self.live)
        vs = live["vehicles"]
        if routes is not None:
            sel = set(routes)
            vs = [v for v in vs if v["route"] in sel]
        upd = live["updated"]
        return {"updated": upd, "age_s": rnd(time.time() - upd) if upd else None, "tol": {"early": self.early, "late": self.late, "severe": self.severe},
                "vehicles": vs, "route_stats": live["route_stats"], "alerts": live["alerts"], "errors": list(self.errors)[:3],
                "tu_ok": live.get("tu_ok", False)}

    def dash_payload(self):
        with self.lock:
            d = self.dash
        return d or {"error": "No data yet; first poll still running."}


def poll_loop(app):
    time.sleep(app.interval)  # the first poll already ran in main()
    while True:
        t0 = time.time()
        try:
            vq, tuq, aq = app.poll_once()
            print(f"[{local_now():%H:%M:%S}] vehicles={vq.get('total')} (in static {vq.get('total', 0) - vq.get('not_in_static', 0)}) "
                  f"tripUpdates={tuq.get('total')} alerts={aq.get('total')} congestion_level={vq.get('cong_set', 0)}/{vq.get('total', 0)} "
                  f"errors={[h.err for h in app.health.values() if h.err]}")
        except Exception as ex:
            app.errors.appendleft(f"poll crashed: {ex!r}")
            print("poll error:", repr(ex))
        time.sleep(max(1, app.interval - (time.time() - t0)))


# ------------------------------------------------------------------------- web
CSS = r"""
:root{--bg:#f6f7f9;--card:#fff;--bd:#dfe3e8;--tx:#1d2733;--mut:#667085;--ok:#1e9e4a;--warn:#c77d00;--bad:#d62828;--blue:#2f6fed;--chip:#eef1f5}
@media (prefers-color-scheme:dark){:root{--bg:#14181d;--card:#1d232b;--bd:#2e3742;--tx:#e6e9ee;--mut:#9aa4b2;--chip:#27303a}}
*{box-sizing:border-box}html,body{height:100%;margin:0}
body{font-family:system-ui,-apple-system,Segoe UI,sans-serif;background:var(--bg);color:var(--tx);font-size:13px}
a{color:var(--blue);text-decoration:none}a:hover{text-decoration:underline}
nav{display:flex;gap:14px;align-items:center;padding:8px 12px;border-bottom:1px solid var(--bd);background:var(--card)}
nav b{font-size:14px;margin-right:6px}nav a.on{font-weight:700;color:var(--tx);border-bottom:2px solid var(--blue)}
.mut{color:var(--mut)}.ok{color:var(--ok)}.warn{color:var(--warn)}.bad{color:var(--bad)}
.chip{display:inline-block;min-width:34px;text-align:center;padding:1px 6px;border-radius:10px;color:#fff;font-weight:700;font-size:11px}
.pill{display:inline-block;padding:1px 7px;border-radius:9px;font-size:11px;background:var(--chip)}
.pill.ok{background:rgba(30,158,74,.15)}.pill.warn{background:rgba(199,125,0,.18)}.pill.bad{background:rgba(214,40,40,.15)}
table{border-collapse:collapse;width:100%}td,th{padding:4px 6px;border-bottom:1px solid var(--bd);text-align:left;vertical-align:top}
th{font-weight:600;color:var(--mut);font-size:11px;text-transform:uppercase;letter-spacing:.03em}
td.n,th.n{text-align:right;white-space:nowrap}
"""

MAIN_HTML = r"""<!doctype html><html lang="en"><head><meta charset="utf-8"><title>TransitIQ · NJ TRANSIT Bus</title>
<link rel="icon" type="image/png" href="__FAVICON__">
<meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&display=swap" rel="stylesheet">
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css">
<script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js"></script>
<style>
:root{--bg:#f5f6f8;--card:#fff;--bd:#e4e7ec;--bd2:#eef0f3;--tx:#111827;--mut:#6b7280;--faint:#9ca3af;--acc:#2563eb;--hdr:#111827;
--early:#2563eb;--ok:#16a34a;--late:#d97706;--sev:#dc2626;--na:#9ca3af}
@media (prefers-color-scheme:dark){:root{--bg:#0e1116;--card:#161b22;--bd:#2a313b;--bd2:#202630;--tx:#e6e9ee;--mut:#9aa3b2;--faint:#6b7480;--hdr:#07090c;--acc:#5b8cff}}
*{box-sizing:border-box;min-width:0}
html,body{margin:0}
body{font:14px/1.45 Inter,system-ui,-apple-system,"Segoe UI",sans-serif;background:var(--bg);color:var(--tx)}
a{color:var(--acc);text-decoration:none}a:hover{text-decoration:underline}
button,input,select,textarea{font:inherit;color:inherit}
/* header + nav */
.hdr{display:flex;align-items:center;gap:12px 18px;flex-wrap:wrap;padding:10px 24px;background:var(--hdr);color:#e5e7eb}
.logo{height:28px;width:auto;display:block;padding-right:18px;border-right:1px solid #374151}
.brand{font-weight:700;font-size:16px;color:#fff;white-space:nowrap}
.brand span{font-weight:400;color:#9ca3af;margin-left:8px;font-size:13px}
.live{display:inline-flex;align-items:center;gap:8px;font-size:12.5px;color:#d1d5db;white-space:nowrap}
.live i{width:8px;height:8px;border-radius:50%;background:var(--ok)}
.live.bad i{background:var(--sev)}.live.warn i{background:var(--late)}
.hdr .sp{flex:1}
.hdr label{font-size:12.5px;color:#9ca3af;display:flex;align-items:center;gap:8px}
.hdr select{background:#1f2937;border:1px solid #374151;color:#f3f4f6;border-radius:6px;padding:6px 8px;font-size:13px}
.hdr a{color:#9ca3af;font-size:12.5px}
nav.tabs{display:flex;gap:2px;overflow-x:auto;background:var(--card);border-bottom:1px solid var(--bd);padding:0 16px;position:sticky;top:0;z-index:1000}
.hdr .clock{font-size:12.5px;color:#9ca3af;white-space:nowrap;font-variant-numeric:tabular-nums;padding-right:18px;border-right:1px solid #374151}
.hdr .clock b{color:#f9fafb;font-size:14px;font-weight:600;margin:0 4px}
nav.tabs a{flex:none;padding:12px 12px 10px;color:var(--mut);font-weight:500;font-size:13.5px;border-bottom:2px solid transparent;white-space:nowrap;text-decoration:none}
nav.tabs a:hover{color:var(--tx)}
nav.tabs a.on{color:var(--tx);border-bottom-color:var(--acc);font-weight:600}
nav.tabs .gap{width:1px;background:var(--bd);margin:10px 6px}
main{padding:20px 24px 48px;max-width:1600px;margin:0 auto}
.banner{padding:9px 24px;font-size:13px;font-weight:500;display:none}
.banner.red{display:block;background:#fef2f2;color:#991b1b;border-bottom:1px solid #fecaca}
.banner.amber{display:block;background:#fffbeb;color:#92400e;border-bottom:1px solid #fde68a}
@media (prefers-color-scheme:dark){.banner.red{background:#3a1414;color:#fecaca;border-color:#5b1d1d}.banner.amber{background:#33270c;color:#fde68a;border-color:#4d3b10}}
/* headings + status notes */
.vh{display:flex;justify-content:space-between;align-items:flex-end;gap:8px 20px;flex-wrap:wrap;margin-bottom:16px}
h1{font-size:22px;font-weight:700;margin:0;letter-spacing:-.01em}
h2{font-size:14.5px;font-weight:600;margin:0 0 10px;display:flex;justify-content:space-between;gap:8px;align-items:baseline}
.lead{color:var(--mut);margin:4px 0 0;max-width:90ch;font-size:13.5px}
.fx{color:var(--faint);font-size:12px;margin-top:6px}
.fx.ph{font-style:italic}
.phbox{border:1px dashed var(--bd);border-radius:8px;padding:16px;color:var(--faint);font-size:13px;background:repeating-linear-gradient(135deg,transparent 0 10px,color-mix(in srgb,var(--bd) 35%,transparent) 10px 11px)}
.phbox b{color:var(--mut);display:block;margin-bottom:4px;font-weight:600}
/* layout */
.grid{display:grid;gap:14px}
.g2{grid-template-columns:repeat(2,minmax(0,1fr))}.g3{grid-template-columns:repeat(3,minmax(0,1fr))}
.g21{grid-template-columns:minmax(0,2fr) minmax(0,1fr)}.g12{grid-template-columns:minmax(0,1fr) minmax(0,2fr)}
@media(max-width:1100px){.g3{grid-template-columns:repeat(2,minmax(0,1fr))}.g21,.g12{grid-template-columns:minmax(0,1fr)}}
@media(max-width:720px){.g2,.g3{grid-template-columns:minmax(0,1fr)}main{padding:16px}}
.card{background:var(--card);border:1px solid var(--bd);border-radius:8px;padding:14px 16px}
.mt{margin-top:14px}
.kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px;margin-bottom:14px}
.kpi{background:var(--card);border:1px solid var(--bd);border-radius:8px;padding:12px 14px}
.kpi .l{font-size:12.5px;color:var(--mut);display:flex;align-items:center;gap:6px}
.kpi .v{font-size:26px;font-weight:700;letter-spacing:-.02em;margin-top:2px;white-space:nowrap;font-variant-numeric:tabular-nums}
.kpi .n{font-size:12px;color:var(--faint);margin-top:2px}
.dot{display:inline-block;width:8px;height:8px;border-radius:50%;flex:none}
.mix{display:flex;height:8px;border-radius:4px;overflow:hidden;background:var(--bd2)}
.mix i{display:block;height:100%}
.legend{display:flex;flex-wrap:wrap;gap:6px 14px;font-size:12.5px;color:var(--mut);margin-top:8px}
.legend span{display:inline-flex;align-items:center;gap:6px;white-space:nowrap}
/* tables */
.tw{overflow-x:auto}
table{width:100%;border-collapse:collapse;font-size:13px}
th{text-align:left;font-weight:500;color:var(--mut);font-size:12px;padding:7px 8px;border-bottom:1px solid var(--bd);white-space:nowrap}
td{padding:7px 8px;border-bottom:1px solid var(--bd2);vertical-align:top}
td.n,th.n{text-align:right;white-space:nowrap;font-variant-numeric:tabular-nums}
tr.ck{cursor:pointer}tr.ck:hover td{background:color-mix(in srgb,var(--acc) 5%,transparent)}
.rc{display:inline-block;min-width:36px;text-align:center;padding:2px 6px;border-radius:4px;color:#fff;font-weight:600;font-size:12px}
.st{display:inline-flex;align-items:center;gap:6px;font-size:12.5px;white-space:nowrap}
.mute{color:var(--mut)}.faint{color:var(--faint)}
.empty{color:var(--faint);font-size:13px;padding:8px 0}
/* controls */
.btn{border:1px solid var(--bd);background:var(--card);border-radius:6px;padding:6px 11px;cursor:pointer;font-size:13px;font-weight:500;white-space:nowrap}
.btn:hover{border-color:var(--acc)}
.btn.pri{background:var(--acc);border-color:var(--acc);color:#fff}
.btn.on{background:var(--tx);color:var(--card);border-color:var(--tx)}
.inp{border:1px solid var(--bd);background:var(--card);border-radius:6px;padding:7px 10px;font-size:13.5px;width:100%}
.ctl{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.flab{font-size:12px;color:var(--mut);font-weight:600;margin:14px 0 6px}
.flab:first-child{margin-top:0}
:focus-visible{outline:2px solid var(--acc);outline-offset:1px}
/* map */
.mapgrid{display:grid;grid-template-columns:minmax(0,1fr) 330px;gap:14px}
@media(max-width:1100px){.mapgrid{grid-template-columns:minmax(0,1fr)}}
.mapbox{position:relative;border:1px solid var(--bd);border-radius:8px;overflow:hidden;height:calc(100vh - 210px);min-height:460px;background:var(--card)}
.mapbox.sm{height:380px;min-height:0}
.mapbox>.m{position:absolute;inset:0}
.mfloat{position:absolute;z-index:500;background:var(--card);border:1px solid var(--bd);border-radius:6px;padding:6px 10px;font-size:12.5px;box-shadow:0 1px 4px #0000001a}
.leaflet-tile-pane{filter:saturate(.45)}
@media (prefers-color-scheme:dark){.leaflet-tile-pane{filter:invert(1) hue-rotate(180deg) brightness(.85) saturate(.4)}}
.rlist{max-height:260px;overflow-y:auto;border:1px solid var(--bd2);border-radius:6px;margin-top:8px}
.rli{display:grid;grid-template-columns:auto auto minmax(0,1fr) auto;gap:8px;align-items:center;padding:5px 8px;font-size:12.5px;cursor:pointer;border-bottom:1px solid var(--bd2)}
.rli:hover{background:color-mix(in srgb,var(--acc) 5%,transparent)}
.rli .nm{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:var(--mut)}
.rli .bd{font-size:11.5px;color:var(--faint);white-space:nowrap}
.chips{display:flex;flex-wrap:wrap;gap:6px}
.chipb{display:inline-flex;align-items:center;gap:6px;border:1px solid var(--bd);border-radius:14px;padding:4px 10px;font-size:12.5px;cursor:pointer;background:var(--card)}
.chipb.off{opacity:.45;text-decoration:line-through}
.tog{display:flex;justify-content:space-between;align-items:center;font-size:13px;padding:4px 0}
.xtag{display:inline-block;font-size:11px;font-weight:600;color:var(--mut);border:1px solid var(--bd);border-radius:4px;padding:0 5px;margin-left:4px;white-space:nowrap;vertical-align:1px}
.hnum{width:22px;height:22px;border-radius:50%;background:var(--sev);color:#fff;font-weight:700;font-size:11.5px;display:grid;place-items:center;border:2px solid #fff;box-shadow:0 1px 4px #0005}
/* drawer */
.drawer{position:fixed;top:0;right:0;height:100%;width:min(420px,100vw);background:var(--card);border-left:1px solid var(--bd);box-shadow:-10px 0 30px #0000001a;transform:translateX(105%);transition:transform .18s;z-index:2000;display:flex;flex-direction:column}
.drawer.open{transform:none}
.drawer header{padding:16px 18px;border-bottom:1px solid var(--bd);display:flex;justify-content:space-between;gap:10px}
.drawer .b{padding:16px 18px;overflow-y:auto}
dl.kv{display:grid;grid-template-columns:max-content minmax(0,1fr);gap:6px 16px;margin:0;font-size:13px}
dl.kv dt{color:var(--mut)}dl.kv dd{margin:0;font-weight:500}
.na{color:var(--faint);font-style:italic;font-weight:400}
/* alerts */
.al{border:1px solid var(--bd);border-radius:8px;padding:12px 14px;background:var(--card)}
.al+.al{margin-top:10px}
.al .h{font-weight:600;font-size:14px}
.al .d{white-space:pre-line;font-size:13.5px;margin-top:6px;color:var(--tx)}
.al .m{font-size:12.5px;color:var(--mut);margin-top:8px}
.eff{display:inline-block;font-size:11px;font-weight:600;padding:2px 7px;border-radius:4px;margin-right:6px;background:#fee2e2;color:#991b1b;vertical-align:1px}
.eff.info{background:var(--bd2);color:var(--mut)}
@media (prefers-color-scheme:dark){.eff{background:#3a1414;color:#fecaca}}
/* bars */
.bars{display:grid;gap:6px}
.br{display:grid;grid-template-columns:minmax(90px,1.2fr) minmax(0,2fr) auto;gap:10px;align-items:center;font-size:13px;cursor:default}
.br[data-go],.br[data-act]{cursor:pointer}.br[data-go]:hover .l,.br[data-act]:hover .l{color:var(--acc)}
.br .t{height:8px;background:var(--bd2);border-radius:4px;overflow:hidden}.br .t i{display:block;height:100%;border-radius:4px}
.br .v{font-weight:600;white-space:nowrap;text-align:right;min-width:62px;font-variant-numeric:tabular-nums}
.br .l{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
svg.ch{width:100%;height:auto;max-height:240px;display:block}
svg.ch text{font-size:8.5px;fill:var(--faint);font-family:Inter,system-ui,sans-serif}
.hist{display:flex;align-items:flex-end;gap:4px;height:120px;border-bottom:1px solid var(--bd)}
.hist div{flex:1;border-radius:3px 3px 0 0;min-height:2px}
.histx{display:flex;gap:4px;font-size:11px;color:var(--faint)}.histx span{flex:1;text-align:center}
pre.json{background:var(--bg);border:1px solid var(--bd);border-radius:6px;padding:12px;max-height:480px;overflow:auto;font-size:12px;margin:0}
.stage{display:grid;grid-template-columns:repeat(8,minmax(0,1fr));gap:6px}
@media(max-width:900px){.stage{grid-template-columns:repeat(2,minmax(0,1fr))}}
.stage div{border:1px solid var(--bd);border-radius:6px;padding:9px 10px;font-size:12.5px;background:var(--card)}
.stage div b{display:block;font-size:12px;color:var(--mut);font-weight:500}
.stage .now{border-color:var(--acc);box-shadow:inset 0 2px 0 var(--acc)}
.phone{width:min(360px,100%);height:680px;border:9px solid #1f2937;border-radius:34px;background:#fff;color:#111827;display:flex;flex-direction:column;overflow:hidden;color-scheme:light}
.phone .ph{background:#111827;color:#fff;padding:14px 16px}
.phone .pb{flex:1;overflow-y:auto;padding:10px 12px;background:#f5f6f8}
.prow{display:grid;grid-template-columns:auto minmax(0,1fr) auto;gap:10px;align-items:center;background:#fff;border:1px solid #e5e7eb;border-radius:8px;padding:10px;margin-bottom:8px}
.fr-ok{color:var(--ok)}.fr-part{color:var(--late)}.fr-ph{color:var(--faint)}
body{display:flex;flex-direction:column;min-height:100vh}
main{flex:1 0 auto;width:100%}
.foot{background:var(--hdr);color:#9ca3af;font-size:12px;text-align:center;padding:9px 24px}
.kpi.ck{cursor:pointer;transition:border-color .12s}.kpi.ck:hover{border-color:var(--acc)}
table.dgrid th.so{cursor:pointer;user-select:none}table.dgrid th.so:hover{color:var(--tx)}
.sa{font-size:10px;margin-left:4px;color:var(--acc)}
tr.flt th{padding:4px 4px 8px;border-bottom:1px solid var(--bd);font-weight:400}
tr.flt input,tr.flt select{width:100%;min-width:56px;font:inherit;font-size:12px;padding:4px 6px;border:1px solid var(--bd);border-radius:4px;background:var(--card);color:var(--tx)}
.pager{display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:flex-end;margin-top:12px;font-size:12.5px;color:var(--mut)}
.pager .btn{padding:4px 10px;font-size:12.5px}.pager .btn:disabled{opacity:.4;cursor:default;border-color:var(--bd)}
.pager select{padding:4px 6px;font-size:12.5px}
tr.sel td{background:color-mix(in srgb,var(--acc) 10%,transparent)}
.scrollbox{max-height:560px;overflow-y:auto}
.eff.c-message{background:var(--bd2);color:var(--mut)}
.eff.c-detour{background:#fef3c7;color:#92400e}
.eff.c-misc{background:#e0e7ff;color:#3730a3}
@media (prefers-color-scheme:dark){.eff.c-detour{background:#3a2e0c;color:#fde68a}.eff.c-misc{background:#1e2448;color:#c7d2fe}}
.dep-left{color:var(--ok);font-weight:600}
.bn{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:4px}
.bn.bunched{background:#f3e8ff;color:#7e22ce}.bn.gap{background:#fef3c7;color:#92400e}.bn.ok{background:var(--bd2);color:var(--mut)}
@media (prefers-color-scheme:dark){.bn.bunched{background:#2e1a47;color:#e9d5ff}.bn.gap{background:#3a2e0c;color:#fde68a}}
svg.td{width:100%;height:auto;display:block}svg.td text{font-size:10.5px;fill:var(--faint);font-family:Inter,system-ui,sans-serif}.dep-at{color:var(--acc);font-weight:600}.dep-late{color:var(--late);font-weight:600}
</style></head><body>
<div class="hdr">
 <img class="logo" src="__LOGO__" alt="ASB Resources">
 <div class="brand">TransitIQ<span>NJ TRANSIT Bus</span></div>
 <div class="live" id="live"><i></i><span>Connecting…</span></div>
 <div class="sp"></div>
 <div class="clock" id="clk" title="Current time in New Jersey / New York. All times in this app are Eastern Time."></div>
 <label for="role">View as <select id="role"></select></label>
 <a href="/details" title="Original single-page data dashboard">Data</a>
</div>
<nav class="tabs" id="nav"></nav>
<div class="banner" id="banner"></div>
<main id="main"><div class="empty">Loading…</div></main>
<footer class="foot">© 2022 ASB Resources. All Rights Reserved</footer>
<aside class="drawer" id="drawer" aria-label="Detail panel"></aside>
<script>
{
const INTERVAL=__INTERVAL__;
const $=id=>document.getElementById(id);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const C={early:'#2563eb',ok:'#16a34a',late:'#d97706',severe:'#dc2626',nodata:'#9ca3af',stale:'#9ca3af'};
const LBL={early:'Early',ok:'On time',late:'Late',severe:'Severe',nodata:'No prediction',stale:'Stale GPS'};
const SRC={feed:'from feed',derived:'predicted − schedule',carried:'carried from earlier stop',trip:'trip-level',none:'unavailable'};
const fT=e=>e?new Date(e*1000).toLocaleTimeString('en-US',{timeZone:'America/New_York',hour:'numeric',minute:'2-digit'}):'';
const fP=e=>e?new Date(e*1000).toLocaleString('en-US',{timeZone:'America/New_York',month:'short',day:'numeric',hour:'numeric',minute:'2-digit'}):'';
const mn=s=>Math.round(Math.abs(s)/60);
const dS=d=>d==null?'–':(Math.abs(d)<60?'0 min':(d>0?'+':'−')+mn(d)+' min');
const dL=d=>d==null?'No delay data':(Math.abs(d)<60?'On time':(d>0?mn(d)+' min late':mn(d)+' min early'));
const P=v=>v==null?'–':Math.round(v)+'%';
const inM=e=>{if(!e)return'';const m=Math.round((e-Date.now()/1000)/60);return m<=0?'due':'in '+m+' min';};
const clock=()=>{const d=new Date();$('clk').innerHTML=`NJ time<b>${d.toLocaleTimeString('en-US',{timeZone:'America/New_York',hour:'numeric',minute:'2-digit',second:'2-digit'})}</b>ET · ${d.toLocaleDateString('en-US',{timeZone:'America/New_York',weekday:'short',month:'short',day:'numeric'})}`;};
clock();setInterval(clock,1000);
const OK=t=>`<div class="fx">● Functional — ${t}</div>`;
const PH=t=>`<div class="fx ph">○ Placeholder — ${t}</div>`;
const phbox=(title,why)=>`<div class="phbox"><b>${title}</b>${why}</div>`;
const CAT={message:'Message',cancelled:'Cancelled',detour:'Detour',misc:'Miscellaneous'};

/* ---------------- tables: paging, sorting, per-column filters ---------------- */
const G={}; // table state (page, page size, filters, sort) kept across refreshes and tab switches
const terms=q=>(q||'').split(',').map(x=>x.trim().toLowerCase()).filter(Boolean);
const numF=(f,v)=>{let m;if(v==null||v==='')return /^[<>=]/.test(f)||/^-?\d/.test(f)?false:null;
 if((m=f.match(/^(-?\d+(?:\.\d+)?)\s*(?:\.\.|to)\s*(-?\d+(?:\.\d+)?)$/)))return v>=+m[1]&&v<=+m[2];
 if((m=f.match(/^(>=|<=|>|<|=)\s*(-?\d+(?:\.\d+)?)$/))){const n=+m[2];return m[1]==='>'?v>n:m[1]==='<'?v<n:m[1]==='>='?v>=n:m[1]==='<='?v<=n:v===n;}
 if(/^-?\d+(\.\d+)?$/.test(f))return v===+f;return null;};
function grid(id,cols,o={}){
 if(!G[id])G[id]={page:0,size:100,f:{},sort:o.sort||null,dir:o.dir||-1};const st=G[id];
 const fc=c=>c.nof?'':c.opts?`<select data-f="${c.k}" aria-label="Filter ${esc(c.l)}"><option value="">All</option>${c.opts.map(([v,l])=>`<option value="${esc(v)}" ${st.f[c.k]===v?'selected':''}>${esc(l)}</option>`).join('')}</select>`
  :`<input data-f="${c.k}" placeholder="${esc(c.ph||(c.num?'e.g. >5':'filter'))}" value="${esc(st.f[c.k]||'')}" aria-label="Filter ${esc(c.l)}">`;
 return `<div class="tw"><table class="dgrid" id="${id}"><thead><tr>${cols.map(c=>`<th class="${c.num||c.right?'n ':''}${c.nof?'faint':'so'}" data-k="${c.k}">${esc(c.l)}<span class="sa"></span></th>`).join('')}</tr><tr class="flt">${cols.map(c=>`<th>${fc(c)}</th>`).join('')}</tr></thead><tbody></tbody></table></div><div class="pager" id="${id}-pg"></div>`;}
const gridPreset=(id,f,sort)=>{G[id]={page:0,size:100,f:{...f},sort:sort||null,dir:-1};};
function gridFill(id,cols,rows,o){
 const t=$(id);if(!t)return;const st=G[id];
 if(!t._b){t._b=1;const h=()=>gridFill(id,cols,t._rows,t._o),fr=t.querySelector('tr.flt'),pg=$(id+'-pg');
  const onf=e=>{const k=e.target.dataset.f;if(!k)return;st.f[k]=e.target.value;st.page=0;h();};fr.addEventListener('input',onf);fr.addEventListener('change',onf);
  t.tHead.rows[0].addEventListener('click',e=>{const th=e.target.closest('th.so');if(!th)return;const k=th.dataset.k,c=cols.find(x=>x.k===k);if(st.sort===k)st.dir=-st.dir;else{st.sort=k;st.dir=c.num||c.right?-1:1;}h();});
  pg.addEventListener('click',e=>{const b=e.target.closest('button[data-p]');if(!b||b.disabled)return;st.page=+b.dataset.p;h();});
  pg.addEventListener('change',e=>{if(e.target.matches('select[data-sz]')){st.size=+e.target.value;st.page=0;h();}});}
 t._rows=rows;t._o=o;
 const fv=(c,r)=>c.f?c.f(r):c.v(r);
 let r=rows.filter(row=>cols.every(c=>{const f=(st.f[c.k]||'').trim();if(!f||c.nof)return true;const v=fv(c,row);
  if(c.opts)return String(v)===f;if(c.num){const ok=numF(f,v);if(ok!==null)return ok;}
  const x=String(c.t?c.t(row):(v??'')).toLowerCase();return terms(f).some(q=>x.includes(q));}));
 if(st.sort){const c=cols.find(x=>x.k===st.sort);if(c){const sv=c.s||c.v;r=r.slice().sort((a,b)=>{const x=sv(a),y=sv(b),nx=x==null||x==='',ny=y==null||y==='';
  if(nx&&ny)return 0;if(nx)return 1;if(ny)return -1;return (typeof x==='number'&&typeof y==='number'?x-y:String(x).localeCompare(String(y),undefined,{numeric:true,sensitivity:'base'}))*st.dir;});}}
 const n=r.length,size=st.size||Math.max(1,n),pages=Math.max(1,Math.ceil(n/size));if(st.page>=pages)st.page=pages-1;if(st.page<0)st.page=0;
 const s0=st.page*size,page=r.slice(s0,s0+size);
 t.tBodies[0].innerHTML=page.length?page.map(o.row).join(''):`<tr><td colspan="${cols.length}" class="empty">${o.empty||'No rows match.'}</td></tr>`;
 [...t.tHead.rows[0].cells].forEach(th=>{const a=th.querySelector('.sa');if(a)a.textContent=th.dataset.k===st.sort?(st.dir>0?'▲':'▼'):'';});
 const b=(p,l,on)=>`<button class="btn" data-p="${p}" ${on?'':'disabled'}>${l}</button>`;
 $(id+'-pg').innerHTML=`<span>${n?`${(s0+1).toLocaleString()}–${(s0+page.length).toLocaleString()} of ${n.toLocaleString()}`:'0 rows'}${n!==rows.length?` <span class="faint">(filtered from ${rows.length.toLocaleString()})</span>`:''}</span>
  <select class="inp" data-sz aria-label="Rows per page" style="width:auto">${[50,100,250,500,0].map(z=>`<option value="${z}" ${st.size===z?'selected':''}>${z?z+' per page':'All rows'}</option>`).join('')}</select>
  ${b(0,'First',st.page>0)}${b(st.page-1,'Prev',st.page>0)}<span>Page ${st.page+1} of ${pages}</span>${b(st.page+1,'Next',st.page<pages-1)}${b(pages-1,'Last',st.page<pages-1)}`;}

/* ---------------- click actions (KPI cards, bars) ---------------- */
const go=h=>{if(location.hash==='#'+h)render();else location.hash=h;};
const ACT={
 veh:a=>{gridPreset('vt',a==='ok'?{st:'ok'}:a==='late'?{d:'>'+D.tol.late/60}:a==='severe'?{d:'>'+D.tol.severe/60}:{},'d');ctx.vq='';go('vehicles');},
 go:a=>go(a),
 alerts:()=>{Object.assign(ctx,{aq:'',ae:'',ap:false,ai:false});go('context');},
 alertsp:()=>{Object.assign(ctx,{aq:'',ae:'',ap:true,ai:false});go('context');},
 stopsp:()=>{Object.assign(ctx,{sq:'',sp:true,sa:false});delete G.stl;go('stops');},
 scroll:a=>{const el=$(a);if(el)el.scrollIntoView({behavior:'smooth',block:'start'});},
 acat:a=>{ctx.ae=a;const x=$('ae');if(x)x.value=a;V.context.update();}};
document.addEventListener('click',e=>{const t=e.target.closest('[data-act]');if(!t)return;const a=t.dataset.act,i=a.indexOf(':');(ACT[a.slice(0,i)]||(()=>{}))(a.slice(i+1));});
document.addEventListener('keydown',e=>{if(e.key==='Enter'&&e.target.matches&&e.target.matches('.kpi[data-act]'))e.target.click();});

/* ---------------- state ---------------- */
const D={routes:[],byId:{},live:null,dash:null,tol:{early:60,late:300,severe:600}};
const F={routes:new Set(),dir:'all',cls:new Set(['early','ok','late','severe','nodata','stale']),hot:false,shapes:true,stops:true,rq:'',rlive:false};
let role='admin',maps=[],selVeh=null,busy=false,lastHash=null,ctx={};
try{const s=JSON.parse(localStorage.getItem('tiq')||'{}');if(s.role)role=s.role;if(s.routes)F.routes=new Set(s.routes);}catch(e){}
const save=()=>{try{localStorage.setItem('tiq',JSON.stringify({role,routes:[...F.routes]}))}catch(e){}};

const vstat=v=>{if(v.age!=null&&v.age>120)return'stale';if(v.delay==null)return'nodata';if(v.delay<-D.tol.early)return'early';
 if(v.delay<=D.tol.late)return'ok';if(v.delay<=D.tol.severe)return'late';return'severe';};
const dcol=d=>d==null?'var(--na)':d<-D.tol.early?C.early:d<=D.tol.late?C.ok:d<=D.tol.severe?C.late:C.severe;
const rc=(rid,short)=>{const r=D.byId[rid]||{};return `<span class="rc" style="background:${r.color||'#4b5563'}">${esc(short||r.short||rid||'?')}</span>`;};
const stt=k=>`<span class="st"><span class="dot" style="background:${C[k]}"></span>${LBL[k]}</span>`;
const isPabt=rid=>(D.byId[rid]||{}).pabt>0;

/* ---------------- roles & views ---------------- */
const VIEWS={overview:'Overview',map:'Map',vehicles:'Vehicles',routes:'Routes',stops:'Stops',hotspots:'Hotspots',corridor:'PABT',
 trends:'Trends',headways:'Headways',context:'Alerts',health:'Data',export:'Export',api:'API',admin:'Settings',passenger:'Passenger',roadmap:'Roadmap'};
const GROUPS=[['overview','map','vehicles'],['routes','stops','hotspots','corridor','trends','headways','context'],['health','export','api','admin'],['passenger','roadmap']];
const ROLES={
 ops:{n:'Operations controller',v:['overview','map','vehicles','routes','stops','hotspots','corridor','context','health','roadmap']},
 analyst:{n:'Performance analyst',v:['overview','map','routes','stops','hotspots','corridor','trends','headways','context','export','api','roadmap']},
 exec:{n:'Transit executive',v:['overview','hotspots','corridor','trends','export','roadmap']},
 data:{n:'Technology & data team',v:['health','map','api','admin','export','roadmap']},
 admin:{n:'Platform administrator',v:Object.keys(VIEWS)},
 passenger:{n:'Passenger (Phase 2 preview)',v:['passenger','roadmap']}};
$('role').innerHTML=Object.entries(ROLES).map(([k,r])=>`<option value="${k}">${r.n}</option>`).join('');
const parse=()=>{const h=location.hash.slice(1);const i=h.indexOf('-');const v=i<0?h:h.slice(0,i),a=i<0?'':decodeURIComponent(h.slice(i+1));return{v:v||ROLES[role].v[0],a};};
const base=v=>v==='route'?'routes':v==='stop'?'stops':v;
const allowed=v=>ROLES[role].v.includes(base(v));
function nav(cur){
 const vs=ROLES[role].v;
 $('nav').innerHTML=GROUPS.map(g=>g.filter(x=>vs.includes(x)).map(x=>`<a href="#${x}" class="${base(cur)===x?'on':''}">${VIEWS[x]}</a>`).join('')).filter(Boolean).join('<span class="gap"></span>');
}

/* ---------------- maps ---------------- */
function makeMap(el,center=[40.757,-74.03],z=12){
 const m=L.map(el,{zoomControl:true,preferCanvas:true}).setView(center,z);
 L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'&copy; OpenStreetMap contributors'}).addTo(m);
 m.createPane('shape').style.zIndex=380;m.createPane('hot').style.zIndex=390;m.createPane('bus').style.zIndex=420;
 const r=L.canvas({pane:'bus',tolerance:5});m._r={shape:r,hot:r,bus:r}; // one canvas: stacked canvases block each other's clicks
 maps.push(m);return m;
}
function busStyle(st){
 if(st==='severe')return{radius:6.5,weight:2,color:'#fff',fillColor:C.severe,fillOpacity:1};
 if(st==='late')return{radius:5.5,weight:1.5,color:'#fff',fillColor:C.late,fillOpacity:1};
 if(st==='stale')return{radius:4.5,weight:1.5,color:C.stale,fillColor:C.stale,fillOpacity:.15,dashArray:'2 2'};
 return{radius:4.5,weight:1.2,color:'#fff',fillColor:C[st],fillOpacity:.95};
}
function busLayer(m){
 const g=L.layerGroup().addTo(m),mk={};
 return{g,update(vs){const seen=new Set();
  vs.forEach(v=>{seen.add(v.id);const st=vstat(v);let x=mk[v.id];
   if(x){x.setLatLng([v.lat,v.lon]);if(x._st!==st){x.setStyle(busStyle(st));x._st=st;}}
   else{x=L.circleMarker([v.lat,v.lon],{...busStyle(st),renderer:m._r.bus});x._st=st;x.on('click',()=>openVeh(x._id));x.addTo(g);mk[v.id]=x;}
   x._id=v.id;x.unbindTooltip();x.bindTooltip(`${esc(v.short)} · ${dL(v.delay)}${st==='stale'?' · stale':''}`,{direction:'top'});
   if(st==='severe'||st==='late')x.bringToFront();});
  Object.keys(mk).forEach(k=>{if(!seen.has(k)){g.removeLayer(mk[k]);delete mk[k];}});}};
}
function drawHot(m,g){
 g.clearLayers();const H=D.dash&&D.dash.hot;if(!H)return;
 const segs=(H.segments||[]).filter(s=>s.a&&s.b),mx=Math.max(60,...segs.map(s=>s.mean));
 segs.forEach((s,i)=>{const w=4+8*s.mean/mx,pts=segPts(s),tip=`<b>+${(s.mean/60).toFixed(1)} min</b> added between<br>${esc(s.from)} → ${esc(s.to)}<br>${s.express?`<b>Express segment</b> · ${s.mi} mi non-stop: delay is spread along this stretch, not at one street<br>`:''}${s.n} buses · routes ${esc(s.routes.join(', '))}${s.geom==='straight'?'<br><i>Road path unavailable, straight line shown</i>':''}`;
  const dash=s.geom==='straight'?'6 8':null,wt=s.express?Math.max(3,w*.6):w;
  L.polyline(pts,{renderer:m._r.hot,interactive:false,color:C.severe,weight:wt+8,opacity:.15,lineCap:'round',lineJoin:'round'}).addTo(g);
  L.polyline(pts,{renderer:m._r.hot,color:C.severe,weight:wt,opacity:.8,lineCap:'round',lineJoin:'round',dashArray:dash}).bindTooltip(tip,{sticky:true}).addTo(g);
  L.marker(pts[Math.floor(pts.length/2)],{icon:L.divIcon({className:'',html:`<div class="hnum">${i+1}</div>`,iconSize:[22,22],iconAnchor:[11,11]})}).bindTooltip(tip).addTo(g);});
 (H.stops||[]).filter(s=>s.lat!=null).forEach(s=>L.circleMarker([s.lat,s.lon],{renderer:m._r.hot,interactive:false,radius:10+Math.min(14,s.mean/60*1.5),color:C.late,weight:1.5,fillColor:C.late,fillOpacity:.12})
  .bindTooltip(`<b>${esc(s.stop)}</b><br>Upcoming arrivals ${dS(s.mean)} on average (${s.n} buses)`).addTo(g));
}
const segPts=s=>(s.path&&s.path.length>1)?s.path:[s.a,s.b];
const BUNCH='#9333ea';
function drawBunch(m,g,only){ // Headways map only: purple link + rings around each bunched pair of the given routes
 g.clearLayers();const H=D.dash&&D.dash.headways;if(!H||!H.bunched_pairs||!D.live)return;const pos={};D.live.vehicles.forEach(v=>pos[v.id]=v);
 H.bunched_pairs.forEach(([a,b,hw,sh,short])=>{if(only&&!only.includes(short))return;const A=pos[a],B=pos[b];if(!A||!B)return;
  const tip=`<b>Bunched</b> · route ${esc(short)}<br>Bus ${esc(a)} and bus ${esc(b)}: ${mn(hw)} min apart, scheduled ${mn(sh)} min`;
  L.polyline([[A.lat,A.lon],[B.lat,B.lon]],{renderer:m._r.bus,color:BUNCH,weight:3,opacity:.9,dashArray:'4 5'}).bindTooltip(tip,{sticky:true}).addTo(g);
  [A,B].forEach(v=>L.circleMarker([v.lat,v.lon],{renderer:m._r.bus,interactive:false,radius:11,color:BUNCH,weight:2.5,fill:false}).addTo(g));});}
const toBack=g=>{if(!g)return;const a=[];g.eachLayer(l=>{if(l.bringToBack)a.push(l);});a.reverse().forEach(l=>l.bringToBack());}; // keeps the group's own order
async function loadStops(){if(!D.stops){try{D.stops=await (await fetch('/api/stop_list')).json();}catch(e){D.stops=null;}}return D.stops;}
function drawStops(m,g){g.clearLayers();const h=$('mhint');if(!F.stops||!D.stops){if(h)h.style.display='none';return;}
 if(m.getZoom()<14){if(h)h.style.display='';return;}if(h)h.style.display='none';
 const b=m.getBounds().pad(0.1);let n=0;
 for(const s of D.stops){if(s.lat==null||!b.contains([s.lat,s.lon]))continue;if(++n>2500)break;
  L.circleMarker([s.lat,s.lon],{renderer:m._r.shape,radius:3.5,color:'#6b7280',weight:1.2,fillColor:'#fff',fillOpacity:1})
   .bindTooltip(`<b>${esc(s.name)}</b>${s.routes.length?'<br>Routes '+esc(s.routes.slice(0,10).join(', '))+(s.routes.length>10?' …':''):''}<br><span style="color:#6b7280">Click for upcoming buses</span>`)
   .on('click',()=>openStop(s.id)).addTo(g);}}
const segTag=s=>s.express?` <span class="xtag">Express · ${s.mi} mi non-stop</span>`:'';
const geoCache={};
async function getGeo(ids){const need=ids.filter(i=>!geoCache[i]);if(need.length){const g=await (await fetch('/api/route_geo?ids='+encodeURIComponent(need.join(',')))).json();Object.assign(geoCache,g);}return ids.map(i=>[i,geoCache[i]]).filter(x=>x[1]);}
async function drawShapes(m,g,ids,fit){
 g.clearLayers();if(!ids.length)return;const pts=[];
 for(const [id,d] of await getGeo(ids.slice(0,25))){const col=(D.byId[id]||{}).color||'#4b5563';
  d.lines.forEach(l=>{L.polyline(l,{renderer:m._r.shape,interactive:false,color:col,weight:3.5,opacity:.55}).addTo(g);pts.push(...l);});
  if(ids.length<=3)d.stops.forEach(s=>L.circleMarker([s.lat,s.lon],{renderer:m._r.shape,radius:2.5,color:col,weight:1,fillColor:'#fff',fillOpacity:1}).bindTooltip(esc(s.name)).on('click',()=>openStop(s.id)).addTo(g));}
 toBack(g);
 if(fit&&pts.length)m.fitBounds(L.latLngBounds(pts),{padding:[30,30]});
}

/* ---------------- charts ---------------- */
function lineChart(series,ts,fmt){
 const W=600,H=170,L=44,R=12,T=10,B=22,all=series.flatMap(s=>s.v.filter(x=>x!=null));
 if(all.length<2)return '<div class="empty">Collecting data — needs at least two polls.</div>';
 const lo=Math.min(0,...all),hi=Math.max(...all,lo+1)*1.1,n=ts.length,x=i=>L+i*(W-L-R)/Math.max(1,n-1),y=v=>T+(H-T-B)*(1-(v-lo)/(hi-lo));
 let o='';for(let k=0;k<=3;k++){const v=lo+(hi-lo)*k/3;o+=`<line x1="${L}" x2="${W-R}" y1="${y(v)}" y2="${y(v)}" stroke="var(--bd2)"/><text x="${L-6}" y="${y(v)+4}" text-anchor="end">${fmt(v)}</text>`;}
 [0,Math.floor((n-1)/2),n-1].forEach(i=>{if(ts[i])o+=`<text x="${x(i)}" y="${H-5}" text-anchor="${i===0?'start':i===n-1?'end':'middle'}">${fT(ts[i])}</text>`;});
 series.forEach(s=>{let d='',pen=false;s.v.forEach((v,i)=>{if(v==null){pen=false;return;}d+=(pen?'L':'M')+x(i).toFixed(1)+' '+y(v).toFixed(1);pen=true;});o+=`<path d="${d}" fill="none" stroke="${s.c}" stroke-width="2" stroke-linejoin="round"/>`;});
 return `<svg class="ch" viewBox="0 0 ${W} ${H}">${o}</svg>`;
}
const bars=(items,fmt)=>{const mx=Math.max(1,...items.map(i=>Math.abs(i.v||0)));return `<div class="bars">${items.map(i=>`<div class="br" ${i.attr||''}><span class="l" title="${esc(i.t||'')}">${i.l}</span><span class="t"><i style="width:${Math.max(2,Math.abs(i.v||0)/mx*100)}%;background:${i.c||'var(--acc)'}"></i></span><span class="v">${fmt(i.v)}</span></div>`).join('')}</div>`;};
const kpi=(l,v,n,dot,act)=>`<div class="kpi${act?' ck':''}"${act?` data-act="${act}" role="button" tabindex="0" title="Open details"`:''}><div class="l">${dot?`<span class="dot" style="background:${dot}"></span>`:''}${l}</div><div class="v">${v}</div>${n?`<div class="n">${n}</div>`:''}</div>`;
function mixBar(k){const sev=k.severe||0,late=Math.max(0,(k.late||0)-sev),ok=k.ontime||0,early=k.early||0;
 return `<div class="mix">${[[early,C.early],[ok,C.ok],[late,C.late],[sev,C.severe]].map(([p,c])=>`<i style="width:${p}%;background:${c}"></i>`).join('')}</div>
 <div class="legend"><span><span class="dot" style="background:${C.early}"></span>Early ${P(early)}</span><span><span class="dot" style="background:${C.ok}"></span>On time ${P(ok)}</span><span><span class="dot" style="background:${C.late}"></span>Late ${P(late)}</span><span><span class="dot" style="background:${C.severe}"></span>Severe ${P(sev)}</span><span class="faint">On time = ${D.tol.early/60} min early to ${D.tol.late/60} min late · severe &gt; ${D.tol.severe/60} min (configurable in Settings)</span></div>`;}
const waiting=()=>`<div class="card empty">Waiting for the first realtime poll…</div>`;

/* ---------------- vehicle drawer (FR-05) ---------------- */
function openVeh(id){selStop=null;selVeh=id;drawVeh();$('drawer').classList.add('open');}
/* stop side panel: upcoming buses at a stop */
let selStop=null;
const dstat=d=>d==null?'nodata':d<-D.tol.early?'early':d<=D.tol.late?'ok':d<=D.tol.severe?'late':'severe';
function openStop(id){selVeh=null;selStop=id;const dr=$('drawer');dr.innerHTML=`<header><b>Stop</b><button class="btn" id="dx">Close</button></header><div class="b"><div class="empty">Loading arrivals…</div></div>`;$('dx').onclick=closeVeh;dr.classList.add('open');drawStop();}
async function drawStop(){const id=selStop;if(!id)return;let d;try{d=await (await fetch('/api/stop_arrivals?id='+encodeURIComponent(id))).json();}catch(e){return;}
 if(selStop!==id)return;const dr=$('drawer'),meta=(D.stops||[]).find(x=>x.id===id),st=d.stop,arr=d.arrivals||[];
 const late=arr.filter(a=>a.delay!=null&&a.delay>D.tol.late).length,box=dr.querySelector('.b'),y=box?box.scrollTop:0;
 dr.innerHTML=`<header><div><div class="mute" style="font-size:12px">Stop ${esc(id)}${meta&&meta.pabt?' · PABT':''}</div>
 <div style="font-size:17px;font-weight:700;margin:4px 0 6px">${esc(st?st.name:id)}</div>
 <div class="mute" style="font-size:12.5px">${meta&&meta.routes.length?'Routes today: '+esc(meta.routes.slice(0,14).join(', '))+(meta.routes.length>14?` +${meta.routes.length-14}`:''):''}</div></div><button class="btn" id="dx">Close</button></header>
 <div class="b"><div style="font-size:15px;font-weight:600;margin-bottom:12px">${arr.length?`${arr.length} upcoming bus${arr.length===1?'':'es'}${late?` · <span style="color:${C.late}">${late} late</span>`:' · none late'}`:'No upcoming buses in the current feed'}</div>
 ${arr.length?`<div class="tw"><table><tr><th>Route</th><th>To</th><th class="n">Arrives</th><th>Status</th></tr>${arr.map(a=>{const k=dstat(a.delay);return `<tr><td>${rc(a.route,a.short)}</td><td>${esc(a.head)}<div class="faint" style="font-size:12px">${a.vehicle?`<a href="#" data-v="${esc(a.vehicle)}">bus ${esc(a.vehicle)}</a>`:'not yet on GPS'}</div></td><td class="n"><b>${fT(a.pred)}</b><div class="faint" style="font-size:12px">${inM(a.pred)}</div></td><td><span class="st"><span class="dot" style="background:${C[k]}"></span>${k==='nodata'?'No delay data':dL(a.delay)}</span>${a.sched?`<div class="faint" style="font-size:12px">sched ${fT(a.sched)}</div>`:''}</td></tr>`;}).join('')}</table></div>`:''}
 <div class="ctl mt"><a class="btn" href="#stop-${encodeURIComponent(id)}">Open stop page with map</a></div>
 ${OK('upcoming arrivals from NJT TripUpdates; refreshes every poll')}</div>`;
 $('dx').onclick=closeVeh;const b2=dr.querySelector('.b');if(b2)b2.scrollTop=y;}
function drawVeh(){
 const v=D.live&&D.live.vehicles.find(x=>x.id===selVeh),dr=$('drawer');
 if(!selVeh)return;
 if(!v){dr.innerHTML=`<header><b>Bus ${esc(selVeh)}</b><button class="btn" id="dx">Close</button></header><div class="b"><div class="empty">This bus is no longer in the vehicle feed.</div></div>`;$('dx').onclick=closeVeh;return;}
 const st=vstat(v),na=t=>`<span class="na">${t}</span>`,r=D.byId[v.route]||{};
 dr.innerHTML=`<header><div><div class="mute" style="font-size:12px">Bus ${esc(v.id)} · trip ${esc(v.trip||'–')}</div>
 <div style="font-size:17px;font-weight:700;margin:4px 0 6px">${rc(v.route,v.short)} ${esc(v.head||'Unknown headsign')}</div>${stt(st)}</div><button class="btn" id="dx">Close</button></header>
 <div class="b">${st==='stale'?`<div class="banner red" style="border-radius:6px;margin-bottom:12px">GPS position is ${v.age}s old — not shown as current.</div>`:''}
 <div style="font-size:26px;font-weight:700;color:${st==='stale'?C.stale:dcol(v.delay)}">${dL(v.delay)}</div>
 <div class="fx" style="margin:2px 0 14px">Delay source: ${SRC[v.dsrc]||v.dsrc}. Positive = late.</div>
 ${(()=>{const bp=((D.dash&&D.dash.headways&&D.dash.headways.bunched_pairs)||[]).find(p=>p[0]===v.id||p[1]===v.id);if(!bp)return'';const o=bp[0]===v.id?bp[1]:bp[0];
  return `<div style="margin:-6px 0 14px"><span class="bn bunched">Bunched</span> with <a href="#" data-v="${esc(o)}">bus ${esc(o)}</a>: ${mn(bp[2])} min apart, scheduled ${mn(bp[3])} min</div>`;})()}
 <dl class="kv">
  <dt>Route</dt><dd>${esc(r.long||v.route||'–')}</dd>
  <dt>Direction</dt><dd>${v.dir!==''?'direction_id '+esc(v.dir):na('unavailable')}</dd>
  <dt>GPS age</dt><dd>${v.age==null?na('no timestamp'):v.age+' s'}</dd>
  <dt>Speed</dt><dd>${v.mph!=null?v.mph+' mph':na('not in feed')}</dd>
  <dt>Status</dt><dd>${v.status?esc(v.status.replace(/_/g,' ').toLowerCase())+(v.at_stop?': '+esc(v.at_stop):''):na('not in feed')}</dd>
  <dt>Occupancy</dt><dd>${v.occ?esc(v.occ.replace(/_/g,' ').toLowerCase()):na('not in feed')}</dd>
  <dt>Congestion level</dt><dd>${v.cong?esc(v.cong.replace(/_/g,' ').toLowerCase()):na('not in feed')}</dd>
  <dt>Position</dt><dd>${v.lat.toFixed(5)}, ${v.lon.toFixed(5)}</dd>
 </dl>
 <h2 class="mt">Next stops</h2>
 ${(v.next||[]).length?`<div class="tw"><table><tr><th>Stop</th><th class="n">ETA</th><th class="n">Delay</th></tr>${v.next.map(n=>`<tr><td><a href="#stop-${encodeURIComponent(n.id)}" data-s="${esc(n.id)}">${esc(n.stop)}</a>${n.rel&&n.rel!=='SCHEDULED'?` <span class="faint">(${esc(n.rel.toLowerCase())})</span>`:''}</td><td class="n">${n.pred?fT(n.pred)+` <span class="faint">${inM(n.pred)}</span>`:'<span class="na">–</span>'}</td><td class="n" style="color:${dcol(n.delay)}">${dS(n.delay)}${n.src==='carried'?'*':''}</td></tr>`).join('')}</table></div><div class="fx">${v.next.some(n=>n.src==='carried')?'* carried forward from an earlier stop. ':''}ETAs are NJT feed predictions.</div>`
  :`<div class="empty">No trip update for this bus — ETA and destination estimate unavailable.</div>`}
 <div class="ctl mt"><a class="btn" href="#route-${encodeURIComponent(v.route)}">Open route ${esc(v.short)}</a></div>
 ${OK('vehicle detail from NJT VehiclePositions + TripUpdates (FR-05, FR-07)')}${PH('destination ETA via historical model; prediction-error tracking')}</div>`;
 $('dx').onclick=closeVeh;
}
function closeVeh(){selVeh=null;selStop=null;$('drawer').classList.remove('open');}
$('drawer').onclick=e=>{const s=e.target.closest('[data-s]');if(s){e.preventDefault();openStop(s.dataset.s);return;}const v=e.target.closest('[data-v]');if(v){e.preventDefault();openVeh(v.dataset.v);}};
document.addEventListener('keydown',e=>{if(e.key==='Escape')closeVeh();});

/* ---------------- views ---------------- */
const V={};
const head=(title,lead,notes='')=>`<div class="vh"><div><h1>${title}</h1>${lead?`<p class="lead">${lead}</p>`:''}${notes}</div></div>`;

/* Overview (FR-12) */
V.overview={live:1,html(){
 const d=D.dash;if(!d||d.error)return head('Network overview')+waiting();
 const k=d.kpi,H=d.hot,F_=d.feeds.vp,cv=d.coverage,exec=role==='exec',ac=k.alerts_cat||{},of=a=>`${(a??0).toLocaleString()} / ${(k.trips_delay??0).toLocaleString()} trips`;
 return head('Network overview',`${k.vehicles.toLocaleString()} buses reporting · ${P(k.ontime)} of predicted trips on time · median delay ${dS(k.median)}.`,
  OK(`live NJT feeds, updated every ${INTERVAL}s; figures cover the current session only`))+
 `<div class="kpis">${kpi('Buses on GPS',k.vehicles.toLocaleString(),`${k.trips_pred.toLocaleString()} trips with predictions`,null,'veh:')}
  ${kpi('On time',P(k.ontime),of(k.n_ontime),C.ok,'veh:ok')}${kpi('Late',P(k.late),`${of(k.n_late)} · over ${D.tol.late/60} min`,C.late,'veh:late')}
  ${kpi('Severe',P(k.severe),`${of(k.n_severe)} · over ${D.tol.severe/60} min`,C.severe,'veh:severe')}${kpi('Median delay',dS(k.median),`p90 ${dS(k.p90)} · worst ${dS(k.max)}`,null,'go:trends')}
  ${kpi('Feed age',F_.header_age==null?'–':F_.header_age+' s','target ≤ 30 s (NFR-01)',F_.status==='ok'?C.ok:C.severe,'go:health')}
  ${kpi('Active alerts',k.alerts_active,[['cancelled','cancelled'],['detour','detour'],['misc','other'],['message','message']].filter(([c])=>ac[c]).map(([c,l])=>`${ac[c]} ${l}${ac[c]>1&&(c==='detour'||c==='message')?'s':''}`).join(' · ')||'none',null,'alerts:')}</div>
 <div class="card">${mixBar(k)}</div>
 <div class="grid g21 mt">
  <div class="card"><h2>Median delay and % late this session</h2>${lineChart([{v:d.hist.map(x=>x.median==null?null:x.median/60),c:'var(--acc)'},{v:d.hist.map(x=>x.late==null?null:x.late/10),c:C.late}],d.hist.map(x=>x.t),v=>v.toFixed(1))}
   <div class="legend"><span><span class="dot" style="background:var(--acc)"></span>Median delay (min)</span><span><span class="dot" style="background:${C.late}"></span>% late ÷ 10</span></div>
   ${OK('session history since the app started')}${PH('comparison to weekday baseline needs ≥ 4 weeks of stored observations (FR-10, NFR-10)')}</div>
  <div class="card"><h2>Most delayed routes <a href="#routes" style="font-weight:500;font-size:12.5px">All routes</a></h2>
   ${H.routes.length?bars(H.routes.map(r=>({l:`${rc(r.id,r.short)} <span class="mute">${esc(r.long)}</span>`,t:r.long,v:r.mean,c:dcol(r.mean),attr:`data-go="route-${esc(r.id)}"`})),dS):'<div class="empty">Needs 3+ trips per route.</div>'}
   ${OK('mean predicted delay, routes with 3+ trips')}</div>
 </div>
 <div class="grid g3 mt">
  <div class="card"><h2>Where delay builds up <a href="#hotspots" style="font-weight:500;font-size:12.5px">Hotspots</a></h2>
   ${H.segments.length?bars(H.segments.map((s,i)=>({l:`${i+1}. ${esc(s.from)} → ${esc(s.to)}${segTag(s)}`,t:s.from+' → '+s.to,v:s.mean,c:C.severe,attr:`data-go="hotspots-${i}"`})),v=>'+'+(v/60).toFixed(1)+' min'):'<div class="empty">No segment is adding delay right now.</div>'}
   ${OK('growth in predicted delay between consecutive stops')}</div>
  <div class="card"><h2>Next buses into Port Authority</h2>
   ${d.pabt.rows.length?`<table>${d.pabt.rows.slice(0,6).map(r=>`<tr><td>${rc(r.route,r.short)}</td><td class="mute">${esc(r.head)}</td><td class="n">${fT(r.pred)} <span class="faint">${inM(r.pred)}</span></td><td class="n" style="color:${dcol(r.delay)}">${dS(r.delay)}</td></tr>`).join('')}</table>`:'<div class="empty">No live predictions into PABT.</div>'}
   ${OK('TripUpdates with a PABT stop')}</div>
  <div class="card"><h2>Schedule coverage</h2>${cv.available?`<dl class="kv"><dt>Scheduled in progress</dt><dd>${cv.scheduled}</dd><dt>Seen on GPS</dt><dd>${cv.observed} (${cv.scheduled?Math.round(100*cv.observed/cv.scheduled):0}%)</dd><dt>Not seen (5+ min)</dt><dd>${cv.unseen}</dd><dt>PABT-origin not seen</dt><dd>${cv.pabt_origin_unseen}</dd></dl>`:'<div class="empty">Needs tzdata.</div>'}
   ${OK('static schedule vs realtime')}</div>
 </div>
 ${exec?`<div class="grid g2 mt">${phbox('12-week on-time trend by corridor','Needs stored history (FR-08). CSV logs are being written to ./logs; a history database and baseline jobs come next.')}${phbox('Impact estimate (passenger-minutes lost)','Needs ridership data — not yet sourced.')}</div>`:''}`;
}};

/* Live map (FR-03, FR-04) */
const vis=v=>(!F.routes.size||F.routes.has(v.route))&&(F.dir==='all'||String(v.dir)===F.dir)&&F.cls.has(vstat(v));
V.map={live:1,html(){
 return head('Live map','Select routes to focus; leave none selected to see the whole network. Click a bus for trip detail, or a stop for its upcoming buses.',
  OK('positions and delays from NJT VehiclePositions + TripUpdates; route shapes from static GTFS'))+
 `<div class="mapgrid"><div class="mapbox"><div class="m" id="lm"></div><div class="mfloat" id="mstat" style="left:10px;bottom:10px"></div><div class="mfloat" id="mhint" style="right:10px;top:10px;display:none">Zoom in to see bus stops</div></div>
 <div class="card">
  <div class="flab">Routes <span class="faint" id="rsel"></span></div>
  <input class="inp" id="rq" placeholder="Search number or name" value="${esc(F.rq)}" aria-label="Search routes">
  <div class="ctl" style="margin-top:8px"><button class="btn" id="rP">PABT routes</button><button class="btn ${F.rlive?'on':''}" id="rL">With buses</button><button class="btn" id="rS">Select shown</button><button class="btn" id="rC">Clear</button></div>
  <div class="rlist" id="rl"></div>
  <div class="flab">Direction</div><div class="ctl" id="fd">${[['all','Both'],['0','Direction 0'],['1','Direction 1']].map(([k,l])=>`<button class="btn ${F.dir===k?'on':''}" data-k="${k}">${l}</button>`).join('')}</div>
  <div class="flab">Delay status</div><div class="chips" id="fc">${Object.keys(LBL).map(k=>`<span class="chipb ${F.cls.has(k)?'':'off'}" data-k="${k}"><span class="dot" style="background:${C[k]}"></span>${LBL[k]}</span>`).join('')}</div>
  <div class="flab">Layers</div>
  <label class="tog">Delay hotspots <input type="checkbox" id="lh" ${F.hot?'checked':''}></label>
  <label class="tog">Route shapes (selected routes) <input type="checkbox" id="ls" ${F.shapes?'checked':''}></label>
  <label class="tog">Bus stops (when zoomed in) <input type="checkbox" id="lst" ${F.stops?'checked':''}></label>
  ${OK('route, direction and status filters')}${PH('area polygons and time-window replay filters')}
 </div></div>
 <div class="card mt"><h2>Matching buses <span class="faint" id="mcount"></span></h2><div class="tw" id="mtab"></div></div>`;
},mount(){
 const m=makeMap('lm');ctx.m=m;ctx.bl=busLayer(m);ctx.hg=L.layerGroup().addTo(m);ctx.sg=L.layerGroup().addTo(m);
 ctx.stg=L.layerGroup().addTo(m);ctx.restack=()=>{toBack(ctx.stg);toBack(ctx.hg);toBack(ctx.sg);};const ds=()=>{drawStops(m,ctx.stg);ctx.restack();};m.on('moveend',ds);loadStops().then(ds);
 const list=()=>{const q=F.rq.trim().toLowerCase(),rs=(D.live&&D.live.route_stats)||{};
  const shown=D.routes.filter(r=>r.trips>0&&(!q||r.short.toLowerCase().includes(q)||(r.long||'').toLowerCase().includes(q))&&(!F.rlive||(rs[r.id]||{}).v>0));
  ctx.shown=shown;
  $('rl').innerHTML=shown.map(r=>{const s=rs[r.id]||{};return `<label class="rli"><input type="checkbox" data-r="${esc(r.id)}" ${F.routes.has(r.id)?'checked':''}>${rc(r.id,r.short)}<span class="nm" title="${esc(r.long)}">${esc(r.long)}</span><span class="bd">${s.v?s.v+' bus':''}${s.d!=null?' · '+dS(s.d):''}</span></label>`;}).join('')||'<div class="empty" style="padding:8px">No routes match.</div>';
  $('rsel').textContent=F.routes.size?`· ${F.routes.size} selected`:'· all routes';};
 ctx.list=list;list();
 const changed=async fit=>{save();$('rsel').textContent=F.routes.size?`· ${F.routes.size} selected`:'· all routes';V.map.update();
  if(F.shapes)await drawShapes(m,ctx.sg,[...F.routes],fit);else ctx.sg.clearLayers();ctx.restack();};
 $('rq').oninput=e=>{F.rq=e.target.value;list();};
 $('rl').onchange=e=>{const id=e.target.dataset.r;if(!id)return;e.target.checked?F.routes.add(id):F.routes.delete(id);changed(true);};
 $('rP').onclick=()=>{F.routes=new Set(D.routes.filter(r=>r.pabt>0).map(r=>r.id));list();changed(true);};
 $('rL').onclick=e=>{F.rlive=!F.rlive;e.target.classList.toggle('on',F.rlive);list();};
 $('rS').onclick=()=>{(ctx.shown||[]).forEach(r=>F.routes.add(r.id));list();changed(true);};
 $('rC').onclick=()=>{F.routes.clear();list();changed(false);};
 $('fd').onclick=e=>{const b=e.target.closest('button');if(!b)return;F.dir=b.dataset.k;[...$('fd').children].forEach(x=>x.classList.toggle('on',x===b));V.map.update();};
 $('fc').onclick=e=>{const b=e.target.closest('[data-k]');if(!b)return;const k=b.dataset.k;F.cls.has(k)?F.cls.delete(k):F.cls.add(k);b.classList.toggle('off');V.map.update();};
 $('lh').onchange=e=>{F.hot=e.target.checked;V.map.update();};
 $('ls').onchange=e=>{F.shapes=e.target.checked;changed(false);};
 $('lst').onchange=e=>{F.stops=e.target.checked;ds();};

 $('mtab').onclick=e=>{const t=e.target.closest('[data-v]');if(t){openVeh(t.dataset.v);const v=D.live.vehicles.find(x=>x.id===t.dataset.v);if(v)m.setView([v.lat,v.lon],Math.max(m.getZoom(),14));}};
 if(F.routes.size&&F.shapes)drawShapes(m,ctx.sg,[...F.routes],true).then(()=>ctx.restack());
 V.map.update();
},update(){
 if(!ctx.bl||!D.live)return;const vs=D.live.vehicles.filter(vis);ctx.bl.update(vs);
 if(F.hot)drawHot(ctx.m,ctx.hg);else ctx.hg.clearLayers();
 if(ctx.restack)ctx.restack();
 if(document.activeElement!==$('rq'))ctx.list();
 $('mstat').textContent=`${vs.length.toLocaleString()} of ${D.live.vehicles.length.toLocaleString()} buses · updated ${D.live.updated?fT(D.live.updated):'–'} ET`;
 const top=[...vs].sort((a,b)=>(b.delay??-1e9)-(a.delay??-1e9)).slice(0,40);
 $('mcount').textContent=vs.length>40?`· top 40 of ${vs.length} by delay`:`· ${vs.length}`;
 $('mtab').innerHTML=top.length?`<table><tr><th>Route</th><th>Headsign</th><th>Bus</th><th>Status</th><th class="n">Delay</th><th>Next stop</th><th class="n">ETA</th><th class="n">GPS age</th></tr>${top.map(v=>{const st=vstat(v),n=(v.next||[])[0];return `<tr class="ck" data-v="${esc(v.id)}"><td>${rc(v.route,v.short)}</td><td>${esc(v.head)}</td><td class="mute">${esc(v.id)}</td><td>${stt(st)}</td><td class="n" style="color:${dcol(v.delay)}">${dS(v.delay)}</td><td>${n?esc(n.stop):'<span class="na">–</span>'}</td><td class="n">${n&&n.pred?fT(n.pred)+` <span class="faint">${inM(n.pred)}</span>`:'–'}</td><td class="n">${v.age??'–'} s</td></tr>`;}).join('')}</table>`:'<div class="empty">No buses match the filters.</div>';
}};

/* Vehicles (FR-05) */
const VCOLS=[
 {k:'r',l:'Route',v:v=>v.short},
 {k:'id',l:'Bus',v:v=>v.id},
 {k:'h',l:'Headsign',v:v=>v.head},
 {k:'st',l:'Status',v:v=>vstat(v),s:v=>Object.keys(LBL).indexOf(vstat(v)),opts:Object.entries(LBL)},
 {k:'d',l:'Delay',num:1,v:v=>v.delay,f:v=>v.delay==null?null:Math.round(v.delay/60),ph:'min, e.g. >5'},
 {k:'src',l:'Delay source',v:v=>SRC[v.dsrc]||'',opts:Object.values(SRC).map(x=>[x,x])},
 {k:'ns',l:'Next stop',v:v=>((v.next||[])[0]||{}).stop||''},
 {k:'eta',l:'ETA',right:1,v:v=>((v.next||[])[0]||{}).pred||null,t:v=>{const n=(v.next||[])[0];return n&&n.pred?fT(n.pred)+' '+inM(n.pred):'';},ph:'e.g. 10:4'},
 {k:'age',l:'GPS age (s)',num:1,v:v=>v.age}];
const vrow=v=>{const st=vstat(v),n=(v.next||[])[0];return `<tr class="ck" data-v="${esc(v.id)}"><td>${rc(v.route,v.short)}</td><td>${esc(v.id)}</td><td>${esc(v.head)}</td><td>${stt(st)}</td><td class="n" style="color:${dcol(v.delay)}">${dS(v.delay)}</td><td class="faint" style="white-space:nowrap">${SRC[v.dsrc]||''}</td><td>${n?esc(n.stop):'–'}</td><td class="n">${n&&n.pred?fT(n.pred)+` <span class="faint">${inM(n.pred)}</span>`:'–'}</td><td class="n">${v.age??'–'}</td></tr>`;};
V.vehicles={live:1,html(){
 return head('Vehicles','Every bus in the current VehiclePositions feed. Click a column title to sort; type in the box under it to filter.',OK('live; stale GPS (> 2 min) is never shown as current'))+
 `<div class="card"><div class="ctl" style="margin-bottom:10px"><input class="inp" id="vq" placeholder="Search route, bus or headsign; separate several with commas, e.g. 126, 158" style="max-width:440px" value="${esc(ctx.vq||'')}"><button class="btn" id="vclr">Clear filters</button></div>${grid('vt',VCOLS,{sort:'d'})}</div>`;
},mount(){$('vq').oninput=e=>{ctx.vq=e.target.value;G.vt.page=0;V.vehicles.update();};$('vclr').onclick=()=>{delete G.vt;ctx.vq='';render();};
 $('vt').onclick=e=>{const t=e.target.closest('tr[data-v]');if(t)openVeh(t.dataset.v);};V.vehicles.update();},
update(){if(!D.live||!$('vt'))return;const ts=terms(ctx.vq);
 const rows=D.live.vehicles.filter(v=>!ts.length||ts.some(q=>/^\d+[a-z]?$/i.test(q)?(String(v.short).toLowerCase()===q||String(v.id).toLowerCase()===q):[v.short,v.id,v.head].some(x=>String(x||'').toLowerCase().includes(q))));
 gridFill('vt',VCOLS,rows,{row:vrow,empty:'No buses match.'});}};

/* Routes (FR-10) */
const rsOf=r=>((D.live&&D.live.route_stats)||{})[r.id]||{};
const RCOLS=[
 {k:'r',l:'Route',v:r=>r.short},
 {k:'nm',l:'Name',v:r=>r.long||'',t:r=>(r.long||'')+(r.pabt?' pabt':'')},
 {k:'b',l:'Buses now',num:1,v:r=>rsOf(r).v||0},
 {k:'tp',l:'Trips w/ predictions',num:1,v:r=>rsOf(r).t||0},
 {k:'md',l:'Mean delay now',num:1,v:r=>rsOf(r).d,f:r=>rsOf(r).d==null?null:Math.round(rsOf(r).d/60),ph:'min, e.g. >5'},
 {k:'al',l:'Active alerts',num:1,v:r=>rsOf(r).a||0},
 {k:'td',l:'Trips today',num:1,v:r=>r.trips},
 {k:'d7',l:'7-day on time',num:1,nof:1,v:()=>null}];
const rtrow=r=>{const s=rsOf(r);return `<tr class="ck" data-go="route-${esc(r.id)}"><td>${rc(r.id,r.short)}</td><td>${esc(r.long)}${r.pabt?' <span class="faint">· PABT</span>':''}</td><td class="n">${s.v||0}</td><td class="n">${s.t||0}</td><td class="n" style="color:${dcol(s.d)};font-weight:600">${dS(s.d)}</td><td class="n">${s.a||''}</td><td class="n">${r.trips}</td><td class="n faint">—</td></tr>`;};
V.routes={live:1,html(){
 return head('Routes','All routes running today with live state. Select one for detail.',OK('live counts and mean delay')+PH('7-day on-time %, p90 and variability need stored history (FR-08/FR-10)'))+
 `<div class="card"><div class="ctl" style="margin-bottom:10px"><input class="inp" id="rtq" placeholder="Search routes; separate several with commas, e.g. 126, 158, Newark" style="max-width:420px" value="${esc(ctx.rtq||'')}"><button class="btn ${ctx.rtp?'on':''}" id="rtp">PABT only</button><button class="btn ${ctx.rtl?'on':''}" id="rtl">With buses</button><button class="btn" id="rtc">Clear filters</button></div>${grid('rtt',RCOLS,{sort:'md'})}</div>`;
},mount(){const re=()=>{G.rtt.page=0;V.routes.update();};
 $('rtq').oninput=e=>{ctx.rtq=e.target.value;re();};$('rtp').onclick=e=>{ctx.rtp=!ctx.rtp;e.target.classList.toggle('on',ctx.rtp);re();};
 $('rtl').onclick=e=>{ctx.rtl=!ctx.rtl;e.target.classList.toggle('on',ctx.rtl);re();};$('rtc').onclick=()=>{delete G.rtt;Object.assign(ctx,{rtq:'',rtp:false,rtl:false});render();};
 $('rtt').onclick=e=>{const t=e.target.closest('tr[data-go]');if(t)location.hash=t.dataset.go;};V.routes.update();},
update(){if(!$('rtt'))return;const ts=terms(ctx.rtq);
 const rows=D.routes.filter(r=>r.trips>0&&(!ctx.rtp||r.pabt>0)&&(!ctx.rtl||(rsOf(r).v||0)>0)&&(!ts.length||ts.some(q=>/^\d+[a-z]?$/i.test(q)?r.short.toLowerCase()===q:(r.short.toLowerCase().includes(q)||(r.long||'').toLowerCase().includes(q)))));
 gridFill('rtt',RCOLS,rows,{row:rtrow,empty:'No routes match.'});}};

V.route={live:1,html(id){
 const r=D.byId[id];if(!r)return head('Route not found')+`<a href="#routes">Back to routes</a>`;
 return `<a href="#routes" style="font-size:13px">← Routes</a>`+head(`${rc(id)} ${esc(r.long)}`,'',OK('live buses, delay mix and alerts for this route'))+
 `<div class="kpis" id="rk"></div><div class="grid g21"><div class="mapbox sm"><div class="m" id="rm"></div></div><div class="card"><h2>Current delay distribution</h2><div id="rh"></div></div></div>
 <div class="grid g2 mt"><div class="card"><h2>Buses on this route</h2><div class="tw" id="rb"></div></div><div class="card"><h2>Alerts for this route</h2><div id="ra"></div></div></div>
 <div class="grid g2 mt">${phbox('Delay by hour vs weekday baseline','Needs ≥ 4 weeks of stored observations (FR-08, FR-10).')}${phbox('Delay propagation along stop sequence','Needs observed stop events per trip (stop-event inference, Stage 3).')}</div>`;
},mount(id){const m=makeMap('rm');ctx.m=m;ctx.bl=busLayer(m);ctx.sg=L.layerGroup().addTo(m);drawShapes(m,ctx.sg,[id],true);
 $('rb').onclick=e=>{const t=e.target.closest('[data-v]');if(t)openVeh(t.dataset.v);};V.route.update(id);},
update(id){if(!D.live||!$('rk'))return;id=id||parse().a;const vs=D.live.vehicles.filter(v=>v.route===id),tr=vs.filter(v=>v.delay!=null&&vstat(v)!=='stale');
 ctx.bl.update(vs);const mean=tr.length?tr.reduce((a,v)=>a+v.delay,0)/tr.length:null,late=tr.filter(v=>v.delay>D.tol.late).length,al=D.live.alerts.filter(a=>a.active&&a.routes.includes(id));
 $('rk').innerHTML=kpi('Buses now',vs.length,`${vs.length-tr.length} without usable delay`,null,'scroll:rb')+kpi('Mean delay',dS(mean),'tracked buses',dcol(mean),'scroll:rh')+kpi('Late now',tr.length?Math.round(100*late/tr.length)+'%':'–',`${late} / ${tr.length} buses · over ${D.tol.late/60} min`,C.late,'scroll:rb')+kpi('Active alerts',al.length,'',null,'scroll:ra')+kpi('Trips today',(D.byId[id]||{}).trips||0,'from static GTFS',null,'scroll:rm');
 const b=[[-1e9,-60,'early'],[-60,300,'0–5'],[300,600,'5–10'],[600,900,'10–15'],[900,1800,'15–30'],[1800,1e9,'30+']],cnt=b.map(([lo,hi])=>tr.filter(v=>v.delay>=lo&&v.delay<hi).length),mx=Math.max(1,...cnt);
 $('rh').innerHTML=`<div class="hist">${cnt.map((c,i)=>`<div title="${c} buses" style="height:${c/mx*100}%;background:${[C.early,C.ok,C.late,C.severe,C.severe,C.severe][i]}"></div>`).join('')}</div><div class="histx">${b.map(x=>`<span>${x[2]}</span>`).join('')}</div><div class="fx">Buses by current delay (minutes), n = ${tr.length}.</div>`;
 $('rb').innerHTML=vs.length?`<table><tr><th>Bus</th><th>Headsign</th><th>Status</th><th class="n">Delay</th><th>Next stop</th><th class="n">ETA</th></tr>${[...vs].sort((a,b)=>(b.delay??-1e9)-(a.delay??-1e9)).map(v=>{const n=(v.next||[])[0];return `<tr class="ck" data-v="${esc(v.id)}"><td>${esc(v.id)}</td><td>${esc(v.head)}</td><td>${stt(vstat(v))}</td><td class="n" style="color:${dcol(v.delay)}">${dS(v.delay)}</td><td>${n?esc(n.stop):'–'}</td><td class="n">${n&&n.pred?fT(n.pred)+` <span class="faint">${inM(n.pred)}</span>`:'–'}</td></tr>`;}).join('')}</table>`:'<div class="empty">No buses on GPS for this route right now.</div>';
 $('ra').innerHTML=al.length?al.map(alertCard).join(''):'<div class="empty">No active alerts.</div>';}};

/* Stops (FR-07, FR-10) */
const slv=s=>(D.stopLive||{})[s.id]||[0,null,null];
const SCOLS=[
 {k:'nm',l:'Stop',v:s=>s.name,t:s=>s.name+(s.pabt?' pabt':'')},
 {k:'id',l:'Stop ID',v:s=>s.id},
 {k:'rt',l:'Routes today',v:s=>s.routes.join(', '),s:s=>s.routes.length,ph:'e.g. 126'},
 {k:'ua',l:'Upcoming arrivals',num:1,v:s=>slv(s)[0]||0},
 {k:'md',l:'Mean delay',num:1,v:s=>slv(s)[1],f:s=>slv(s)[1]==null?null:Math.round(slv(s)[1]/60),ph:'min, e.g. >5'},
 {k:'nx',l:'Next arrival',right:1,v:s=>slv(s)[2],t:s=>slv(s)[2]?fT(slv(s)[2])+' '+inM(slv(s)[2]):'',ph:'e.g. 10:4'}];
const strow=s=>{const l=(D.stopLive||{})[s.id];const rr=s.routes.slice(0,6).join(', ')+(s.routes.length>6?` +${s.routes.length-6}`:'');
 return `<tr class="ck" data-go="stop-${encodeURIComponent(s.id)}"><td>${esc(s.name)}${s.pabt?' <span class="faint">· PABT</span>':''}</td><td class="mute">${esc(s.id)}</td><td class="mute">${esc(rr)||'–'}</td><td class="n">${l?l[0]:'–'}</td><td class="n" style="color:${dcol(l?l[1]:null)};font-weight:600">${l?dS(l[1]):'–'}</td><td class="n">${l&&l[2]?fT(l[2])+` <span class="faint">${inM(l[2])}</span>`:'–'}</td></tr>`;};
V.stops={live:1,html(){
 return head('Stops','All stops served today, with live predicted arrivals. Select a stop for its arrivals board and map.',OK('stop list and routes from static GTFS; arrivals, delays and next arrival from TripUpdates')+PH('28-day reliability ranking (mean, p90, variability) and dwell times need stored history (FR-08/FR-10)'))+
 `<div class="grid g21"><div class="card"><div class="ctl" style="margin-bottom:10px"><input class="inp" id="sq" placeholder="Search stops, IDs or routes; separate several with commas" style="max-width:400px" value="${esc(ctx.sq||'')}">
  <button class="btn ${ctx.sp?'on':''}" id="sp">PABT only</button><button class="btn ${ctx.sa!==false?'on':''}" id="sa">With arrivals now</button><button class="btn" id="sclr">Clear filters</button></div>${grid('stl',SCOLS,{sort:'md'})}</div>
 <div><div class="card"><h2>Most delayed upcoming arrivals</h2><div id="sh"></div>${OK('stops with 3+ approaching buses, this poll')}</div>
 <div class="mt">${phbox('28-day stop reliability ranking','Mean, p90 and variability per stop need stored stop events and baselines (FR-08, FR-10).')}</div></div></div>`;
},async mount(){
 const re=()=>{G.stl.page=0;V.stops.draw();};
 $('sq').oninput=e=>{ctx.sq=e.target.value;re();};
 $('sp').onclick=e=>{ctx.sp=!ctx.sp;e.target.classList.toggle('on',ctx.sp);re();};
 $('sa').onclick=e=>{ctx.sa=ctx.sa===false;e.target.classList.toggle('on',ctx.sa);re();};
 $('sclr').onclick=()=>{delete G.stl;Object.assign(ctx,{sq:'',sp:false,sa:true});render();};
 $('main').onclick=e=>{const g=e.target.closest('[data-go]');if(g)location.hash=g.dataset.go;};
 $('stl').tBodies[0].innerHTML='<tr><td colspan="6" class="empty">Loading stop list…</td></tr>';
 await loadStops();await V.stops.update();},
async update(){
 if(!$('stl'))return;
 try{D.stopLive=await (await fetch('/api/stop_live')).json();}catch(e){}
 V.stops.draw();
 if(D.dash&&!D.dash.error&&$('sh')){const s=D.dash.hot.stops;$('sh').innerHTML=s.length?bars(s.map(x=>({l:esc(x.stop),t:x.stop,v:x.mean,c:dcol(x.mean),attr:x.id?`data-go="stop-${encodeURIComponent(x.id)}"`:''})),dS):'<div class="empty">Not enough data yet.</div>';}},
draw(){
 if(!$('stl'))return;if(!D.stops){$('stl').tBodies[0].innerHTML='<tr><td colspan="6" class="empty">Stop list unavailable.</td></tr>';return;}
 const L_=D.stopLive||{},ts=terms(ctx.sq),wantLive=ctx.sa!==false;
 const rows=D.stops.filter(s=>(s.routes.length||L_[s.id])&&(!ctx.sp||s.pabt)&&(!wantLive||L_[s.id])&&(!ts.length||ts.some(q=>s.name.toLowerCase().includes(q)||s.id.toLowerCase().includes(q)||s.routes.some(r=>r.toLowerCase()===q))));
 gridFill('stl',SCOLS,rows,{row:strow,empty:wantLive&&!Object.keys(L_).length?'No live predictions yet; turn off "With arrivals now" to see all stops.':'No stops match.'});}};

V.stop={live:1,html(id){
 return `<a href="#stops" style="font-size:13px">← Stops</a><div id="sth">${head('Stop '+esc(id))}</div>
 <div class="grid g21"><div class="card"><h2>Arrivals board <span class="faint" id="stu"></span></h2><div class="tw" id="sta"></div>${OK('NJT TripUpdates predictions; select an arrival to follow it on the map')}</div>
 <div class="mapbox" style="height:540px"><div class="m" id="stm"></div><div class="mfloat" id="stinfo" style="left:10px;bottom:10px;right:10px"></div></div></div>
 <div class="mt">${phbox('Stop lateness by hour (28 days)','Needs stored history (FR-08).')}</div>`;
},async mount(id){const m=makeMap('stm');ctx.m=m;ctx.mk=null;ctx.ag=L.layerGroup().addTo(m);ctx.selT=null;ctx.drawnT=null;
 $('sta').onclick=e=>{const b=e.target.closest('[data-v]');if(b){e.preventDefault();openVeh(b.dataset.v);return;}
  const t=e.target.closest('tr[data-t]');if(!t)return;ctx.selT=t.dataset.t;[...$('sta').querySelectorAll('tr[data-t]')].forEach(r=>r.classList.toggle('sel',r===t));V.stop.approach(id,true);};
 await V.stop.update(id);},
async update(id){id=id||parse().a;if(!$('sta'))return;let d;try{d=await (await fetch('/api/stop_arrivals?id='+encodeURIComponent(id))).json();}catch(e){return;}
 ctx.stop=d.stop;ctx.arr=d.arrivals;
 if(d.stop){$('sth').innerHTML=head(esc(d.stop.name),`Stop ${esc(id)}`);if(!ctx.mk){ctx.mk=L.circleMarker([d.stop.lat,d.stop.lon],{renderer:ctx.m._r.bus,radius:9,color:'#111827',weight:3,fillColor:'#fff',fillOpacity:1}).bindTooltip(esc(d.stop.name)).addTo(ctx.m);ctx.m.setView([d.stop.lat,d.stop.lon],15);}}
 $('stu').textContent=d.updated?'· updated '+fT(d.updated)+' ET':'';
 if(!d.arrivals.some(a=>a.trip===ctx.selT))ctx.selT=d.arrivals.length?d.arrivals[0].trip:null;
 $('sta').innerHTML=d.arrivals.length?`<table><tr><th>Route</th><th>To</th><th class="n">Scheduled</th><th class="n">Predicted</th><th class="n">Delay</th><th>Bus</th></tr>${d.arrivals.map(a=>`<tr class="ck${a.trip===ctx.selT?' sel':''}" data-t="${esc(a.trip)}"><td>${rc(a.route,a.short)}</td><td>${esc(a.head)}</td><td class="n faint">${a.sched?fT(a.sched):'–'}</td><td class="n"><b>${fT(a.pred)}</b> <span class="faint">${inM(a.pred)}</span></td><td class="n" style="color:${dcol(a.delay)}">${dS(a.delay)}</td><td class="mute">${a.vehicle?`<a href="#" data-v="${esc(a.vehicle)}">${esc(a.vehicle)}</a>`:'not yet on GPS'}</td></tr>`).join('')}</table>`:'<div class="empty">No upcoming arrivals at this stop in the current feed.</div>';
 await V.stop.approach(id,ctx.drawnT!==ctx.selT);},
async approach(id,fit){const g=ctx.ag,t=ctx.selT,info=$('stinfo');if(!g||!info)return;
 if(!t){g.clearLayers();info.textContent='No upcoming arrivals to show on the map.';ctx.drawnT=null;return;}
 let a;try{a=await (await fetch(`/api/approach?trip=${encodeURIComponent(t)}&stop=${encodeURIComponent(id)}`)).json();}catch(e){return;}
 if(ctx.selT!==t||!$('stm'))return;g.clearLayers();
 if(a.error){info.textContent='Route for this arrival is unavailable.';return;}
 const col=a.color||'#2563eb',m=ctx.m;
 if(a.path.length>1){L.polyline(a.path,{renderer:m._r.hot,color:'#fff',weight:9,opacity:.9}).addTo(g);L.polyline(a.path,{renderer:m._r.hot,color:col,weight:5,opacity:.95,dashArray:a.geom==='stops'?'6 8':null}).addTo(g);}
 a.stops.forEach(s=>L.circleMarker([s.lat,s.lon],{renderer:m._r.hot,radius:3.5,color:col,weight:1.5,fillColor:'#fff',fillOpacity:1}).bindTooltip(`${esc(s.name)}${s.pred?' · '+fT(s.pred):''}`).addTo(g));
 toBack(g);if(ctx.mk)ctx.mk.bringToFront();
 if(a.bus)L.circleMarker([a.bus.lat,a.bus.lon],{renderer:m._r.bus,radius:8,color:'#fff',weight:2.5,fillColor:dcol(a.bus.delay),fillOpacity:1}).bindTooltip(`Bus ${esc(a.bus.id)} · ${dL(a.bus.delay)}`).on('click',()=>openVeh(a.bus.id)).addTo(g);
 const row=(ctx.arr||[]).find(x=>x.trip===t),k=a.stops.length;
 info.innerHTML=`${rc(a.route,a.short)} <b>${esc(a.head)}</b>${row?` · arrives ${fT(row.pred)} <span class="faint">${inM(row.pred)}</span>`:''} · ${a.bus?`bus ${esc(a.bus.id)}, ${k?`${k} stop${k===1?'':'s'} before this one`:'this is its next stop'}`:'bus not on GPS yet; path shown from its next stop'}${a.geom==='stops'?' · <span class="faint">road path unavailable, straight lines between stops</span>':''}`;
 if(fit){const pts=a.path.slice();if(ctx.stop)pts.push([ctx.stop.lat,ctx.stop.lon]);if(pts.length>1)m.fitBounds(pts,{padding:[50,50],maxZoom:16});ctx.drawnT=t;}}};

/* Hotspots (FR-11) */
V.hotspots={live:1,html(){
 return head('Delay hotspots','Where delay is accumulating right now, and which buses and trips are worst.',OK('segments where predicted delay grows between consecutive stops (≥ 3 buses), drawn along the GTFS route shape; session statistics')+PH('persistence over weeks, selectable period and minimum-sample control need stored history'))+
 `<div class="grid g21"><div class="mapbox" style="height:520px"><div class="m" id="hm"></div><div class="mfloat" style="left:10px;bottom:10px"><span class="legend" style="margin:0"><span><span class="dot" style="background:${C.severe}"></span>Segment adding delay (numbered)</span><span><span class="dot" style="background:${C.late}"></span>Stop with late arrivals</span></span></div></div>
 <div class="card"><h2>Segments</h2><div id="hs"></div></div></div>
 <div class="grid g2 mt"><div class="card"><h2>Trips with fastest-growing delay</h2><div class="tw" id="htg"></div></div><div class="card"><h2>Buses with highest average delay (session)</h2><div class="tw" id="hba"></div></div></div>`;
},mount(a){const m=makeMap('hm');ctx.m=m;ctx.hg=L.layerGroup().addTo(m);ctx.fit=false;ctx.focus=a===''||a==null?null:+a;
 $('hs').onclick=e=>{const t=e.target.closest('[data-seg]');if(t){ctx.focus=+t.dataset.seg;[...$('hs').querySelectorAll('[data-seg]')].forEach(r=>r.classList.toggle('sel',r===t));const s=D.dash.hot.segments[ctx.focus];if(s&&s.a)m.fitBounds(segPts(s),{padding:[80,80],maxZoom:15});}};
 $('hba').onclick=e=>{const t=e.target.closest('[data-v]');if(t)openVeh(t.dataset.v);};V.hotspots.update();},
update(){if(!ctx.hg||!D.dash||D.dash.error)return;const H=D.dash.hot;drawHot(ctx.m,ctx.hg);
 const pts=H.segments.filter(s=>s.a).flatMap(segPts),fs=ctx.focus!=null&&H.segments[ctx.focus];
 if(!ctx.fit&&fs&&fs.a){ctx.m.fitBounds(segPts(fs),{padding:[80,80],maxZoom:15});ctx.fit=true;}
 else if(!ctx.fit&&pts.length){ctx.m.fitBounds(pts,{padding:[60,60],maxZoom:14});ctx.fit=true;}
 $('hs').innerHTML=H.segments.length?`<table>${H.segments.map((s,i)=>`<tr class="ck${i===ctx.focus?' sel':''}" data-seg="${i}"><td><span class="hnum" style="display:inline-grid">${i+1}</span></td><td>${esc(s.from)} → ${esc(s.to)}${segTag(s)}<div class="faint" style="font-size:12px">Routes ${esc(s.routes.join(', '))} · ${s.n} buses${s.mi!=null?` · ${s.mi} mi`:''}</div></td><td class="n" style="color:${C.severe};font-weight:600">+${(s.mean/60).toFixed(1)} min</td></tr>`).join('')}</table>`:'<div class="empty">No segment is adding delay right now.</div>';
 $('htg').innerHTML=H.trips_growth.length?`<table><tr><th>Route</th><th>To</th><th class="n">First seen</th><th class="n">Now</th><th class="n">Growth</th></tr>${H.trips_growth.map(r=>`<tr><td>${rc(r.route,r.short)}</td><td>${esc(r.head)}</td><td class="n">${dS(r.first)}</td><td class="n">${dS(r.delay)}</td><td class="n" style="color:${C.severe}">+${mn(r.growth)} min over ${r.mins} min</td></tr>`).join('')}</table>`:'<div class="empty">Needs trips observed 3+ times over 2+ minutes.</div>';
 $('hba').innerHTML=H.buses_avg.length?`<table><tr><th>Route</th><th>Bus</th><th class="n">Average</th><th class="n">Max</th><th class="n">Polls</th></tr>${H.buses_avg.map(r=>`<tr class="ck" data-v="${esc(r.id)}"><td>${rc(r.route,r.short)}</td><td>${esc(r.id)}</td><td class="n" style="color:${dcol(r.avg)}">${dS(r.avg)}</td><td class="n">${dS(r.max)}</td><td class="n">${r.n}</td></tr>`).join('')}</table>`:'<div class="empty">Needs 4+ observations per bus.</div>';}};

/* PABT corridor (FR-14) */
const depStatus=r=>r.status==='left'?`<span class="dep-left">Left PABT ${r.mins<1?'just now':r.mins+' min ago'}</span>`
 :r.status==='at'?`<span class="dep-at">At PABT · bus ${esc(r.vehicle)} on GPS</span>`
 :r.status==='notseen'?`<span class="dep-late">Not seen yet · ${r.mins} min past schedule</span>`
 :`<span class="faint">Scheduled · ${r.mins<1?'now':'in '+r.mins+' min'}</span>`;
V.corridor={live:1,html(){
 return head('Port Authority Bus Terminal','Buses arriving at PABT, scheduled departures leaving it, and departures that never appeared.',OK('PABT stops matched by name in static GTFS; arrivals from TripUpdates; departures from the static schedule, tracked with VehiclePositions'))+
 `<div class="kpis" id="pk"></div>
 <div class="grid g2"><div class="card" id="pnext"><h2>Next buses due at PABT</h2><div id="pn"></div><div class="fx">Upcoming predicted arrivals only; an arrival drops off once its time has passed.</div></div>
 <div class="card"><h2>Next scheduled departures from PABT <span class="faint" id="pdc"></span></h2><div class="scrollbox" id="pd"></div><div class="fx">A departure appears at the top 20 min before its scheduled time and stays until its bus reaches its first stop after PABT. Not seen 15 min after its scheduled time, it moves to overdue trips below.</div></div></div>
 <div class="card mt" id="pover"><h2>Overdue trips not in either feed</h2><div id="po"></div><div class="fx">Scheduled to have started 5+ min ago but in neither the vehicle nor the trip-updates feed. May be cancelled, not yet reporting, or missing GPS.</div></div>
 <div class="grid g2 mt">${phbox('Corridor travel time vs schedule and baseline (by hour)','Needs a drawn corridor and stored trip entry/exit times (FR-14, Stage 4).')}${phbox('Define a custom corridor','Corridor editor on the map — planned for Stage 4.')}</div>`;
},mount(){$('main').onclick=e=>{const t=e.target.closest('[data-v]');if(t)openVeh(t.dataset.v);};V.corridor.update();},
update(){const d=D.dash;if(!$('pk'))return;if(!d||d.error){$('pk').innerHTML=waiting();return;}const pb=d.pabt,cv=d.coverage,deps=pb.deps||[];
 $('pk').innerHTML=`${kpi('PABT stops matched',pb.stops,'gates and platforms',null,'stopsp:')}${kpi('Trips heading to PABT',pb.heading,'with a live arrival prediction',null,'scroll:pnext')}${kpi('Mean delay at PABT ETA',dS(pb.mean),'trips heading to PABT',dcol(pb.mean),'scroll:pnext')}${kpi('PABT alerts',pb.alerts,'active',null,'alertsp:')}${kpi('PABT-origin trips not seen',cv.available?cv.pabt_origin_unseen:'–','scheduled to have departed 5+ min ago',cv.pabt_origin_unseen?C.late:null,'scroll:pover')}`;
 $('pn').innerHTML=pb.rows.length?`<table><tr><th>Route</th><th>Headsign</th><th>Stop</th><th class="n">ETA</th><th class="n">Delay</th></tr>${pb.rows.map(r=>`<tr><td>${rc(r.route,r.short)}</td><td>${esc(r.head)}</td><td class="mute">${esc(r.stop)}</td><td class="n">${fT(r.pred)} <span class="faint">${inM(r.pred)}</span></td><td class="n" style="color:${dcol(r.delay)}">${dS(r.delay)}</td></tr>`).join('')}</table>`:'<div class="empty">No upcoming predicted arrivals into PABT.</div>';
 $('pdc').textContent=deps.length?`· ${deps.length}`:'';
 $('pd').innerHTML=deps.length?`<table><tr><th>Route</th><th>Headsign</th><th class="n">Scheduled</th><th>Status</th></tr>${deps.map(r=>`<tr${r.vehicle?` class="ck" data-v="${esc(r.vehicle)}"`:''}><td>${rc(r.route,r.short)}</td><td>${esc(r.head)}</td><td class="n">${fT(r.sched)}</td><td>${depStatus(r)}</td></tr>`).join('')}</table>`:`<div class="empty">${cv.available?'No departures scheduled from PABT in the next 20 min.':'Needs tzdata.'}</div>`;
 $('po').innerHTML=cv.available&&cv.rows.length?`<table><tr><th>Route</th><th>Headsign</th><th class="n">Sched start</th><th class="n">Overdue</th><th>PABT origin</th></tr>${cv.rows.map(r=>`<tr><td>${rc(r.route,r.short)}</td><td>${esc(r.head)}</td><td class="n">${r.start}</td><td class="n">${r.mins} min</td><td>${r.pabt_origin?'Yes':''}</td></tr>`).join('')}</table>`:'<div class="empty">None.</div>';}};

/* Trends (FR-08) */
V.trends={live:1,html(){
 const d=D.dash;if(!d||d.error)return head('Trends')+waiting();const h=d.hist,ts=h.map(x=>x.t);
 return head('Trends','Session trends since this app started.',OK(`${h.length} polls this session`))+
 `<div class="grid g2"><div class="card"><h2>Median delay (min)</h2>${lineChart([{v:h.map(x=>x.median==null?null:x.median/60),c:'var(--acc)'}],ts,v=>v.toFixed(1))}</div>
 <div class="card"><h2>% of trips late (&gt; ${D.tol.late/60} min)</h2>${lineChart([{v:h.map(x=>x.late),c:C.late}],ts,v=>Math.round(v)+'%')}</div>
 <div class="card"><h2>Buses on GPS</h2>${lineChart([{v:h.map(x=>x.veh),c:'var(--tx)'}],ts,v=>Math.round(v))}</div>
 <div class="card"><h2>Delay distribution now (trips)</h2>${bars(d.buckets.map((b,i)=>({l:esc(b.label),v:b.n,c:[C.early,C.early,C.ok,C.ok,C.late,C.severe,C.severe,C.severe][i]})),v=>v)}</div></div>
 <div class="grid g3 mt">${phbox('Day × hour delay heatmap','Needs ≥ 4 weeks of stored history (Definition of Done).')}${phbox('12-week on-time trend vs baseline','Needs stored history and baseline jobs.')}${phbox('Weekday comparison','Needs stored history.')}</div>`;
}};

/* Headways (FR-15) */
V.headways={live:1,html(){
 return head('Headways & bunching','Spacing between consecutive buses on frequent routes (scheduled every 12 min or better). Bunched: under 50% of the scheduled headway. Gap: over 150%.',
  OK('live headways from TripUpdates predictions vs scheduled headways from static GTFS; time–distance chart from VehiclePositions recorded this session (up to 4 h)')+PH('weekly baselines, recurring bunching hotspots and headway reliability trends need stored history (FR-15)'))+
 `<div class="kpis" id="hk"></div>
 <div class="grid g12"><div class="card" id="hrc"><h2>Frequent routes now</h2><div class="tw" id="hr"></div></div>
 <div class="card"><h2 id="ht">Route detail</h2><div class="mapbox sm"><div class="m" id="hmap"></div></div><div class="tw mt" id="hp"></div></div></div>
 <div class="card mt" id="tdc"><h2 id="tdt">Time–distance chart (this session)</h2><div id="td"><div class="empty">Select a route.</div></div>
  <div class="legend" id="tdl"></div><div class="fx">One line per trip: distance along the route (up) over time (right). Lines that converge are buses bunching; purple dots mark stops where two buses passed less than half the scheduled headway apart.</div><div class="tw mt" id="tde"></div></div>
 <div class="grid g2 mt">${phbox('Bunching against a normal day','Whether today is worse than usual needs several weeks of stored headways per route and hour (FR-15).')}${phbox('Recurring bunching hotspots and reliability','Where bunching usually starts, share of trips bunched by hour, and excess waiting time need stored history.')}</div>`;
},mount(){const m=makeMap('hmap');ctx.m=m;ctx.bl=busLayer(m);ctx.sg=L.layerGroup().addTo(m);ctx.bng=L.layerGroup().addTo(m);ctx.hfit=null;
 $('hr').onclick=e=>{const t=e.target.closest('tr[data-rd]');if(!t)return;ctx.hsel=t.dataset.rd;V.headways.update();};
 $('main').onclick=e=>{const t=e.target.closest('[data-v]');if(t){e.preventDefault();openVeh(t.dataset.v);}};
 V.headways.update();},
async update(){const d=D.dash;if(!$('hk'))return;const H=d&&d.headways;
 if(!H||!H.available){$('hk').innerHTML='';$('hr').innerHTML=`<div class="empty">${d&&!d.error?'Needs tzdata.':'Waiting for the first realtime poll…'}</div>`;return;}
 const R=H.routes,key=r=>r.route+'|'+r.dir,mm=s=>s==null?'–':(s/60).toFixed(1)+' min';
 $('hk').innerHTML=kpi('Frequent route directions',R.length,'scheduled every 12 min or better now',null,'scroll:hrc')+kpi('Buses on them',H.buses,'on GPS with predictions',null,'scroll:hrc')
  +kpi('Bunched pairs',H.bunched,'under 50% of scheduled headway',H.bunched?BUNCH:null,'scroll:hrc')+kpi('Gaps',H.gaps,'over 150% of scheduled headway',H.gaps?C.late:null,'scroll:hrc')
  +kpi('Session bunching',ctx.hev==null?'–':ctx.hev,'pairs seen on the selected route','','scroll:tdc');
 if(!R.some(r=>key(r)===ctx.hsel))ctx.hsel=R.length?key(R[0]):null;
 $('hr').innerHTML=R.length?`<table><tr><th>Route</th><th>To</th><th class="n">Every</th><th class="n">Buses</th><th class="n">Bunched</th><th class="n">Gaps</th><th class="n">Tightest</th></tr>${R.map(r=>`<tr class="ck${key(r)===ctx.hsel?' sel':''}" data-rd="${esc(key(r))}"><td>${rc(r.route,r.short)}</td><td>${esc(r.head)}</td><td class="n">${mm(r.sched)}</td><td class="n">${r.buses}</td><td class="n" style="${r.bunched?`color:${BUNCH};font-weight:600`:''}">${r.bunched||''}</td><td class="n" style="${r.gaps?`color:${C.late};font-weight:600`:''}">${r.gaps||''}</td><td class="n">${mm(r.min_hw)}</td></tr>`).join('')}</table>`
  :'<div class="empty">No route direction is running every 12 min or better right now.</div>';
 const r=R.find(x=>key(x)===ctx.hsel);
 if(!r){$('ht').textContent='Route detail';$('hp').innerHTML='';ctx.bl.update([]);ctx.bng.clearLayers();$('td').innerHTML='<div class="empty">Select a route.</div>';return;}
 $('ht').innerHTML=`<span>${rc(r.route,r.short)} ${esc(r.head)} <span class="faint" style="font-weight:400">· scheduled every ${mm(r.sched)}</span></span>`;
 const ids=new Set(r.pairs.filter(p=>p.state==='bunched').flatMap(p=>[p.lead_bus,p.follow_bus])),vs=(D.live?D.live.vehicles:[]).filter(v=>v.route===r.route&&String(v.dir)===String(r.dir));
 ctx.bl.update(vs);drawBunch(ctx.m,ctx.bng,[r.short]);
 if(ctx.hfit!==ctx.hsel){ctx.hfit=ctx.hsel;await drawShapes(ctx.m,ctx.sg,[r.route],!vs.length);if(vs.length)ctx.m.fitBounds(vs.map(v=>[v.lat,v.lon]),{padding:[40,40],maxZoom:15});}
 const st=p=>`<span class="bn ${p.state}">${p.state==='bunched'?'Bunched':p.state==='gap'?'Gap':'OK'}</span>`;
 $('hp').innerHTML=r.pairs.length?`<table><tr><th>Bus ahead</th><th>Bus behind</th><th>At stop</th><th class="n">Predicted gap</th><th class="n">Scheduled</th><th>Status</th></tr>${r.pairs.map(p=>`<tr><td><a href="#" data-v="${esc(p.lead_bus)}">${esc(p.lead_bus)}</a></td><td><a href="#" data-v="${esc(p.follow_bus)}">${esc(p.follow_bus)}</a></td><td class="mute">${esc(p.stop)} <span class="faint">${fT(p.at)}</span></td><td class="n">${mm(p.hw)}</td><td class="n faint">${mm(p.sched)}</td><td>${st(p)}</td></tr>`).join('')}</table>`
  :'<div class="empty">Only one bus on this route direction right now.</div>';
 let T;try{T=await (await fetch(`/api/headway_traj?route=${encodeURIComponent(r.route)}&dir=${encodeURIComponent(r.dir)}`)).json();}catch(e){return;}
 if(!$('td')||ctx.hsel!==key(r))return;ctx.hev=T.n_events;
 $('tdt').innerHTML=`<span>Time–distance chart (this session) · ${rc(r.route,r.short)} <span class="faint" style="font-weight:400">${esc(r.head)}</span></span>`;
 $('td').innerHTML=tdChart(T,ids);
 $('tdl').innerHTML=T.series.length?`<span><span class="dot" style="background:${T.color||'var(--acc)'}"></span>Trip</span><span><span class="dot" style="background:${BUNCH}"></span>Bunched now / passed a stop bunched</span>`:'';
 $('tde').innerHTML=T.events.length?`<h2 style="font-size:13.5px">Bunching seen this session · ${T.n_events} pair${T.n_events===1?'':'s'}</h2><table><tr><th>First seen</th><th>Bus ahead</th><th>Bus behind</th><th>From stop</th><th class="n">Stops bunched</th><th class="n">Closest</th><th class="n">Scheduled</th></tr>${T.events.slice(0,20).map(e=>`<tr><td>${fT(e.first)}</td><td><a href="#" data-v="${esc(e.lead_bus)}">${esc(e.lead_bus)}</a></td><td><a href="#" data-v="${esc(e.follow_bus)}">${esc(e.follow_bus)}</a></td><td class="mute">${esc(e.stop)}</td><td class="n">${e.stops}</td><td class="n">${mm(e.min_hw)}</td><td class="n faint">${mm(e.sched)}</td></tr>`).join('')}</table>`:'';
 const k=$('hk').querySelectorAll('.kpi .v');if(k[4])k[4].textContent=T.n_events;}};
function tdChart(T,hot){
 if(!T.series.length)return '<div class="empty">Collecting positions: lines appear after a few polls of this route.</div>';
 const W=1100,H=320,L0=150,R0=16,T0=12,B0=26,all=T.series.flatMap(s=>s.pts),t0=Math.min(...all.map(p=>p[0])),t1=Math.max(...all.map(p=>p[0]),t0+60);
 const dmax=Math.max(T.stops.length?T.stops[T.stops.length-1].d:0,...all.map(p=>p[1]),0.1),x=t=>L0+(t-t0)/(t1-t0)*(W-L0-R0),y=d=>H-B0-d/dmax*(H-T0-B0);
 let o='';const n=T.stops.length,step=Math.max(1,Math.ceil(n/9));
 T.stops.forEach((s,i)=>{if(i%step&&i!==n-1)return;o+=`<line x1="${L0}" x2="${W-R0}" y1="${y(s.d)}" y2="${y(s.d)}" stroke="var(--bd2)"/><text x="${L0-6}" y="${y(s.d)+3.5}" text-anchor="end">${esc(s.name.length>24?s.name.slice(0,23)+'…':s.name)}</text>`;});
 const span=t1-t0,tick=span>7200?1800:span>1800?900:300;for(let t=Math.ceil(t0/tick)*tick;t<=t1;t+=tick)o+=`<line x1="${x(t)}" x2="${x(t)}" y1="${T0}" y2="${H-B0}" stroke="var(--bd2)"/><text x="${x(t)}" y="${H-8}" text-anchor="middle">${fT(t)}</text>`;
 T.series.forEach(s=>{const b=hot.has(s.bus);o+=`<polyline points="${s.pts.map(p=>x(p[0]).toFixed(1)+','+y(p[1]).toFixed(1)).join(' ')}" fill="none" stroke="${b?BUNCH:(T.color||'var(--acc)')}" stroke-width="${b?2.4:1.4}" opacity="${b?1:.75}"><title>Bus ${esc(s.bus)} · trip ${esc(s.trip)}</title></polyline>`;});
 const cum=Object.fromEntries(T.stops.map(s=>[s.name,s.d]));
 T.events.forEach(e=>{if(cum[e.stop]!=null)o+=`<circle cx="${x(e.first)}" cy="${y(cum[e.stop])}" r="4" fill="${BUNCH}"><title>Bus ${esc(e.follow_bus)} ${mn(e.min_hw)} min behind bus ${esc(e.lead_bus)} (scheduled ${mn(e.sched)})</title></circle>`;});
 return `<svg class="td" viewBox="0 0 ${W} ${H}">${o}</svg>`;}

/* Alerts & context (FR-13) */
const alertCard=a=>`<div class="al"><div class="h"><span class="eff c-${a.cat||'misc'}">${CAT[a.cat]||'Miscellaneous'}</span>${esc(a.header||'(no headline)')}</div>
 ${a.desc&&a.desc!==a.header?`<div class="d">${esc(a.desc)}</div>`:''}
 <div class="m">${a.route_names.length?'Routes: '+a.route_names.slice(0,20).map(esc).join(', ')+(a.route_names.length>20?` +${a.route_names.length-20} more`:''):a.stops.length?'Stops: '+a.stops.map(esc).join(', '):'Network-wide'}
 ${a.cause&&a.cause!=='UNKNOWN_CAUSE'?' · cause: '+esc(a.cause.replace(/_/g,' ').toLowerCase()):''}${!a.info&&a.effect?' · effect: '+esc(a.effect.replace(/_/g,' ').toLowerCase()):''}${a.start?' · from '+fP(a.start):''}${a.end?' to '+fP(a.end):''}${a.pabt?' · PABT':''}
 ${a.url?` · <a href="${esc(a.url)}" target="_blank" rel="noopener">more info</a>`:''}</div></div>`;
V.context={live:1,html(){
 return head('Alerts & context','Agency service alerts, plus contextual sources that will help explain delays.',OK('NJT ServiceAlerts feed, sorted into Message, Cancelled, Detour or Miscellaneous by keywords in the alert text')+PH('weather (NOAA/NWS), traffic and incident providers'))+
 `<div class="grid g21"><div class="card"><div class="ctl" style="margin-bottom:12px"><input class="inp" id="aq" placeholder="Search alert text or route" style="max-width:300px" value="${esc(ctx.aq||'')}">
  <select class="inp" id="ae" style="width:auto"></select><button class="btn ${ctx.ap?'on':''}" id="ap">PABT only</button><button class="btn ${ctx.ai?'on':''}" id="ai">Include inactive</button><span class="faint" id="ac"></span></div><div id="al"></div></div>
 <div><div class="card"><h2>Active alerts by type</h2><div id="abe"></div></div>
  <div class="card mt"><h2>How delay causes are labelled</h2><dl class="kv"><dt>Observed delay</dt><dd>Measured from feeds vs schedule</dd><dt>Likely contributor</dt><dd>Condition at the same time and place (weather, traffic) — <span class="faint">placeholder</span></dd><dt>Confirmed cause</dt><dd>Agency or authoritative incident source, e.g. NJT alerts</dd></dl></div>
  <div class="card mt">${phbox('Weather now and weather sensitivity','NOAA/NWS observations and alerts — first enrichment source (Stage 4).')}<div class="mt">${phbox('Traffic speeds and incidents','Pending provider licensing review (HERE, TomTom, INRIX, NJ 511).')}</div></div></div></div>`;
},mount(){const ids=['aq','ae'];$('aq').oninput=e=>{ctx.aq=e.target.value;V.context.update();};$('ae').onchange=e=>{ctx.ae=e.target.value;V.context.update();};
 $('ap').onclick=e=>{ctx.ap=!ctx.ap;e.target.classList.toggle('on');V.context.update();};$('ai').onclick=e=>{ctx.ai=!ctx.ai;e.target.classList.toggle('on');V.context.update();};V.context.update();},
update(){if(!D.live||!$('al'))return;const all=D.live.alerts,q=(ctx.aq||'').toLowerCase();
 const sel=$('ae');if(document.activeElement!==sel)sel.innerHTML=`<option value="">All types</option>`+Object.entries(CAT).map(([k,l])=>`<option ${ctx.ae===k?'selected':''} value="${k}">${l}</option>`).join('');
 const list=all.filter(a=>(ctx.ai||a.active)&&(!ctx.ae||(a.cat||'misc')===ctx.ae)&&(!ctx.ap||a.pabt)&&(!q||(a.header+' '+a.desc+' '+a.route_names.join(' ')).toLowerCase().includes(q)));
 $('ac').textContent=`${list.length} shown · ${all.filter(a=>a.active).length} active in feed`;
 $('al').innerHTML=list.length?list.slice(0,100).map(alertCard).join(''):'<div class="empty">No alerts match.</div>';
 const c={};all.filter(a=>a.active).forEach(a=>c[a.cat||'misc']=(c[a.cat||'misc']||0)+1);const cc={message:'var(--faint)',cancelled:C.severe,detour:C.late,misc:'var(--acc)'};
 $('abe').innerHTML=Object.keys(c).length?bars(Object.keys(CAT).filter(k=>c[k]).map(k=>({l:CAT[k],v:c[k],c:cc[k],attr:`data-act="acat:${k}" title="Show only ${CAT[k]}"`})),v=>v):'<div class="empty">No active alerts.</div>';}};

/* Data health (FR-16) */
V.health={live:1,html(){
 const d=D.dash;if(!d||d.error)return head('Data health')+waiting();const F_=d.feeds,cl={ok:C.ok,stale:C.late,down:C.severe};
 return head('Data health','Feed availability, freshness and validation for every source.',OK('all counters computed from each poll')+PH('raw byte-for-byte archive and replay (FR-02), alerting'))+
 `<div class="grid g3">${[['vp','Vehicle positions'],['tu','Trip updates'],['al','Service alerts']].map(([k,n])=>{const f=F_[k];return `<div class="card"><h2>${n}<span class="st"><span class="dot" style="background:${cl[f.status]}"></span>${f.status.toUpperCase()}</span></h2>
  <dl class="kv"><dt>Entities</dt><dd>${f.entities}</dd><dt>Last success</dt><dd>${f.last_ok_age??'–'} s ago</dd><dt>Source header age</dt><dd>${f.header_age??'–'} s</dd><dt>Source cadence</dt><dd>${f.cadence??'–'} s</dd><dt>Download</dt><dd>${f.fetch_ms??'–'} ms · ${f.kb??'–'} KB</dd><dt>Polls ok / failed</dt><dd>${f.ok} / ${f.fail}</dd></dl>${f.err?`<div class="fx" style="color:${C.severe}">${esc(f.err)}</div>`:''}</div>`;}).join('')}</div>
 <div class="grid g21 mt"><div class="card"><h2>Data quality checks</h2><div class="tw"><table><tr><th>Check</th><th class="n">Value</th><th>Status</th><th>Note</th></tr>${d.quality.map(q=>`<tr><td>${esc(q.label)}</td><td class="n">${esc(q.value)}</td><td><span class="st"><span class="dot" style="background:${{ok:C.ok,warn:C.late,bad:C.severe}[q.level]}"></span>${q.level}</span></td><td class="faint">${esc(q.hint)}</td></tr>`).join('')}</table></div></div>
 <div><div class="card"><h2>Static schedule</h2><dl class="kv"><dt>Routes running today</dt><dd>${D.routes.filter(r=>r.trips>0).length}</dd><dt>Routes touching PABT</dt><dd>${D.routes.filter(r=>r.pabt>0).length}</dd><dt>Poll interval</dt><dd>${d.interval} s</dd><dt>Uptime</dt><dd>${Math.round(d.uptime_s/60)} min · ${d.polls} polls</dd></dl>${PH('feed version history and SHA-256 register (FR-01)')}</div>
 <div class="card mt"><h2>congestion_level field (GTFS-RT)</h2>${(()=>{const c=d.congestion||{},ss=c.session_seen||{};
  const verdict=!ss.polls?'Waiting for the first vehicle poll.':ss.polls_with_field?`NJT populates it: seen in ${ss.polls_with_field} of ${ss.polls} polls this session.`:`Not populated: 0 of ${ss.total||c.total||0} buses this poll, and never seen in ${ss.polls} poll${ss.polls===1?'':'s'} this session.`;
  return `<div style="font-weight:600;margin-bottom:8px">${verdict}</div><dl class="kv"><dt>This poll</dt><dd>${c.set??0} of ${c.total??0} buses (${c.pct??0}%)</dd>${(c.by||[]).map(([k,n])=>`<dt>${esc(k.replace(/_/g,' ').toLowerCase())}</dt><dd>${n}</dd>`).join('')}${Object.keys(ss.values||{}).length?`<dt>Session values</dt><dd>${Object.entries(ss.values).map(([k,n])=>esc(k.replace(/_/g,' ').toLowerCase())+' '+n).join(' · ')}</dd>`:''}</dl>`;})()}
  ${OK('read from every VehiclePositions poll; also in the vehicles CSV export')}</div>
 <div class="card mt"><h2>Recent errors</h2>${d.errors.length?`<div style="font-size:12.5px;color:${C.severe}">${d.errors.map(esc).join('<br>')}</div>`:'<div class="empty">None.</div>'}</div>
 <div class="card mt"><h2>Feed age this session (s)</h2>${lineChart([{v:d.hist.map(x=>x.lag),c:'var(--tx)'}],d.hist.map(x=>x.t),v=>Math.round(v))}</div></div></div>`;
}};

/* Export (FR-18) */
const summary=()=>{const d=D.dash,k=d.kpi;const now=new Date().toLocaleString('en-US',{timeZone:'America/New_York'});
 return `TransitIQ network summary — NJ TRANSIT Bus
Generated: ${now} ET
Source: NJT GTFS-RT (vehicle positions, trip updates, alerts) + static GTFS; session started ${Math.round(d.uptime_s/60)} min ago (${d.polls} polls)

Buses on GPS: ${k.vehicles}
Trips with predictions: ${k.trips_pred}
On time: ${P(k.ontime)} · Late: ${P(k.late)} · Severe: ${P(k.severe)}
Median delay: ${dS(k.median)} · p90: ${dS(k.p90)}
Active alerts: ${k.alerts_active}

Most delayed routes:
${d.hot.routes.map(r=>`  ${r.short} ${r.long}: mean ${dS(r.mean)}, ${r.pct_late}% late (${r.n} trips)`).join('\n')||'  none'}

Segments adding delay:
${d.hot.segments.map(s=>`  ${s.from} -> ${s.to}: +${(s.mean/60).toFixed(1)} min (${s.n} buses)${s.express?` [express segment, ${s.mi} mi non-stop]`:''}`).join('\n')||'  none'}

Definitions: delay = predicted time − scheduled time (positive = late). On time = ${D.tol.early/60} min early to ${D.tol.late/60} min late; severe > ${D.tol.severe/60} min (local setting, not NJT's official definition).
Limitations: snapshot of live predictions and session history; no historical baseline yet.`;};
const dl=(name,text,type)=>{const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([text],{type}));a.download=name;document.body.appendChild(a);a.click();setTimeout(()=>{URL.revokeObjectURL(a.href);a.remove();},500);};
V.export={html(){
 if(!D.dash||D.dash.error)return head('Export')+waiting();
 return head('Evidence export','Summaries that carry their period, sources and definitions.',OK('CSV, text and JSON downloads of the live state')+PH('PDF report and saved route/corridor summaries over a chosen period'))+
 `<div class="grid g12"><div class="card"><h2>Downloads</h2><div style="display:grid;gap:8px">
  <a class="btn" href="/api/export/vehicles.csv">Vehicles snapshot (.csv)</a>
  <button class="btn" id="x1">Network summary (.txt)</button><button class="btn" id="x2">Dashboard data (.json)</button><button class="btn pri" id="x3">Copy summary</button><span class="faint" id="xm"></span></div></div>
 <div class="card"><h2>Preview</h2><pre class="json" style="white-space:pre-wrap">${esc(summary())}</pre></div></div>`;
},mount(){const st=()=>new Date().toISOString().slice(0,16).replace(/[:T]/g,'');
 $('x1').onclick=()=>dl(`transitiq_summary_${st()}.txt`,summary(),'text/plain');
 $('x2').onclick=()=>dl(`transitiq_dashboard_${st()}.json`,JSON.stringify(D.dash,null,2),'application/json');
 $('x3').onclick=async()=>{try{await navigator.clipboard.writeText(summary());$('xm').textContent='Copied.';}catch(e){$('xm').textContent='Clipboard blocked by the browser.';}};}};

/* API (FR-17) */
const EPS=[['/api/routes','All routes with colour, trips today and PABT flag'],['/api/live','Vehicles, route stats, alerts (add ?routes=ID,ID)'],['/api/dashboard','KPIs, hotspots, coverage, quality, session history'],
 ['/api/route_geo?ids=','Route shapes and stops (needs route ids)'],['/api/stops?q=port','Stop search'],['/api/stop_list','All stops with routes served today'],['/api/stop_live','Upcoming arrivals, mean delay and next arrival per stop'],['/api/stop_arrivals?id=','Upcoming predicted arrivals at a stop'],['/api/approach?trip=&stop=','One arrival: bus position, stops ahead and road path (stop map)'],['/api/headway_traj?route=&dir=','Session time–distance data and observed bunching for one route direction'],['/api/export/vehicles.csv','Vehicle snapshot as CSV'],['POST /api/settings','Update on-time thresholds (JSON, seconds)']];
V.api={html(){
 return head('API','Every screen reads from these local JSON endpoints, so other clients can reuse them.',OK('local endpoints served by this script')+PH('versioned /v1 API with OpenAPI 3.1, auth, and Server-Sent Events stream'))+
 `<div class="grid g12"><div class="card"><h2>Endpoints</h2><table>${EPS.map(([p,d],i)=>`<tr class="${p.startsWith('POST')?'':'ck'}" data-i="${i}"><td><code>${esc(p)}</code><div class="faint" style="font-size:12px">${esc(d)}</div></td></tr>`).join('')}</table>
 <h2 class="mt">Planned (Appendix A)</h2><div class="faint" style="font-size:12.5px;line-height:1.8">/v1/routes · /v1/routes/{id}/vehicles · /v1/vehicles/{id} · /v1/stops/{id}/arrivals · /v1/analytics/delay · /v1/analytics/hotspots · /v1/analytics/corridor · /v1/context/incidents · /v1/health/feeds · /v1/assistant/query</div></div>
 <div class="card"><h2><span id="au">Choose an endpoint</span></h2><pre class="json" id="ao">–</pre></div></div>`;
},mount(){$('main').querySelector('table').onclick=async e=>{const t=e.target.closest('[data-i]');if(!t)return;let p=EPS[+t.dataset.i][0];if(p.startsWith('POST'))return;
 if(p.endsWith('ids='))p+=encodeURIComponent((D.routes.find(r=>r.pabt>0)||D.routes[0]||{}).id||'');
 if(p.endsWith('id=')){const v=D.live&&D.live.vehicles.find(v=>v.next&&v.next.length);p+=encodeURIComponent(v?v.next[0].id:'');}
 $('au').textContent='GET '+p;$('ao').textContent='Loading…';try{const r=await fetch(p);const t2=await r.text();let o=t2;try{o=JSON.stringify(JSON.parse(t2),null,2);}catch(e){}$('ao').textContent=o.length>8000?o.slice(0,8000)+'\n… (truncated)':o;}catch(e){$('ao').textContent=String(e);}};}};

/* Settings */
V.admin={html(){
 const ro=role!=='admin';
 return head('Settings','Configuration that shapes every screen.',OK('delay thresholds apply from the next poll (not saved after restart — use --early-tol/--late-tol/--severe-tol)')+PH('users and roles (OIDC sign-in), provider management, multi-agency'))+
 `<div class="grid g2"><div class="card"><h2>Delay thresholds</h2>
  <div style="display:grid;gap:10px;max-width:360px">${[['se','On time if early by at most (min)',D.tol.early/60],['sl','Late after (min)',D.tol.late/60],['ss','Severe after (min)',D.tol.severe/60]].map(([id,l,v])=>`<label class="mute" style="font-size:13px">${l}<input class="inp" type="number" min="0" step="0.5" id="${id}" value="${v}" ${ro?'disabled':''}></label>`).join('')}
  <div class="ctl"><button class="btn pri" id="sv" ${ro?'disabled':''}>Apply</button><span class="faint" id="sm">${ro?'Only the Platform administrator can change thresholds.':''}</span></div></div>
  <div class="fx">These are local working values, not NJ TRANSIT's official on-time definition (open question in the requirements).</div></div>
 <div class="card"><h2>Sources</h2><dl class="kv"><dt>Static GTFS</dt><dd>NJT bus G2 zip · loaded</dd><dt>Realtime</dt><dd>NJT GTFS-RT G2 · polling every ${INTERVAL}s</dd><dt>History</dt><dd>${D.dash&&D.dash.log?'CSV to ./logs':'off'}</dd><dt>Weather</dt><dd class="faint">NOAA/NWS — placeholder</dd><dt>Traffic</dt><dd class="faint">Licensing review — placeholder</dd></dl></div></div>
 <div class="grid g2 mt">${phbox('Users & roles','The "View as" menu simulates personas. Real sign-in (OIDC) and role-based access arrive with the API layer (NFR-05).')}${phbox('Agencies','NJ TRANSIT Bus is the reference implementation. Agency adapters and tenant config are Horizon 3.')}</div>`;
},mount(){const b=$('sv');if(!b||b.disabled)return;b.onclick=async()=>{const body={early:Math.round(+$('se').value*60),late:Math.round(+$('sl').value*60),severe:Math.round(+$('ss').value*60)};
 const r=await (await fetch('/api/settings',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)})).json();
 if(r.ok){D.tol=r.tol;$('sm').textContent='Applied. KPIs update on the next poll.';}else $('sm').textContent='Error: '+r.error;};}};

/* Passenger preview (Phase 2) */
V.passenger={html(){
 return head('Passenger app preview','Phase 2 concept on the same APIs: pick a stop, see live departures.',OK('departures from live NJT predictions via /api/stop_arrivals')+PH('location-based nearby stops, trip tracking, notifications, leave-now advice — Phase 2'))+
 `<div class="grid g12"><div class="phone"><div class="ph"><div style="font-size:12px;color:#9ca3af">Departures from</div><div style="font-weight:700;font-size:17px" id="pn">Choose a stop</div>
  <input class="inp" id="pq" placeholder="Search stop" style="margin-top:8px;background:#1f2937;border-color:#374151;color:#fff"></div><div class="pb" id="pb"><div class="empty">Search for a stop above.</div></div></div>
 <div class="card"><h2>Scope</h2><p class="mute" style="margin:0">Passenger features are Phase 2 and gated on measured ETA accuracy. This preview proves the APIs are reusable: the phone uses the same stop search and arrivals endpoints as the operations screens.</p></div></div>`;
},mount(){let t;const pb=$('pb');
 $('pq').oninput=e=>{clearTimeout(t);t=setTimeout(async()=>{const q=e.target.value;if(q.trim().length<2)return;const r=await (await fetch('/api/stops?q='+encodeURIComponent(q))).json();
  pb.innerHTML=r.map(s=>`<div class="prow" style="cursor:pointer" data-s="${esc(s.id)}"><span></span><span>${esc(s.name)}</span><span style="color:#9ca3af">›</span></div>`).join('')||'<div class="empty">No stops.</div>';},250);};
 pb.onclick=e=>{const s=e.target.closest('[data-s]');if(s){ctx.ps=s.dataset.s;V.passenger.load();}};},
async load(){if(!ctx.ps||!$('pb'))return;const d=await (await fetch('/api/stop_arrivals?id='+encodeURIComponent(ctx.ps))).json();$('pn').textContent=d.stop?d.stop.name:ctx.ps;
 $('pb').innerHTML=d.arrivals.length?d.arrivals.slice(0,12).map(a=>{const m=Math.max(0,Math.round((a.pred-Date.now()/1000)/60));return `<div class="prow">${rc(a.route,a.short)}<span><b style="font-size:14px">${esc(a.head)}</b><br><span style="font-size:12px;color:#6b7280">Scheduled ${a.sched?fT(a.sched):'–'}${a.delay>D.tol.late?` · <span style="color:${C.severe}">${mn(a.delay)} min late</span>`:''}</span></span><span style="text-align:right"><b style="font-size:18px">${m}</b><br><span style="font-size:11px;color:#6b7280">min</span></span></div>`;}).join(''):'<div class="empty">No predicted departures right now.</div>';},
update(){V.passenger.load();},live:1};

/* Scope & roadmap */
const FR=[['FR-01','GTFS static ingestion','part','Loads zip into a local SQLite cache; version register pending'],['FR-02','Realtime ingestion','part',`VehiclePositions, TripUpdates, Alerts every ${INTERVAL}s; raw archive pending`],
 ['FR-03','Network map','ok','Live map'],['FR-04','Filtering','part','Route, direction, delay status; area/time pending'],['FR-05','Vehicle detail','ok','Click any bus'],
 ['FR-06','Schedule adherence','ok','Feed delay, or predicted − scheduled'],['FR-07','ETA','part','Feed predictions; error tracking pending'],['FR-08','Historical telemetry','part','CSV logs in ./logs; no history query yet'],
 ['FR-09','Delay classification','ok','Configurable thresholds in Settings'],['FR-10','Route/stop/segment analytics','part','Live and session only; baselines pending'],['FR-11','Delay hotspot map','part','Session snapshot; persistence pending'],
 ['FR-12','KPI dashboard','part','Live KPIs; baseline comparison pending'],['FR-13','Context enrichment','part','NJT alerts; weather/traffic pending'],['FR-14','PABT corridor','part','Live PABT arrivals; travel-time baseline pending'],
 ['FR-15','Headway/bunching','part','Live bunching and gaps on frequent routes; session time–distance chart; baselines pending'],['FR-16','Data health','ok','Data health screen'],['FR-17','Common APIs','part','Local JSON endpoints; /v1 pending'],['FR-18','Evidence export','part','CSV/text/JSON; PDF pending']];
V.roadmap={html(){
 const lab={ok:['Functional','fr-ok'],part:['Partial','fr-part'],ph:['Placeholder','fr-ph']};
 return head('Scope & roadmap','What this build does against the requirements baseline (v1.1), and what comes next.')+
 `<div class="stage">${[['0','Data feasibility'],['1','Data foundation'],['2','Live operations map'],['3','Delay intelligence'],['4','Contextual intelligence'],['5','Demo & hardening'],['6','Passenger pilot'],['7','Product expansion']].map(([n,l],i)=>`<div class="${i===2?'now':''}"><b>Stage ${n}</b>${l}</div>`).join('')}</div>
 <div class="grid g21 mt"><div class="card"><h2>Functional requirements</h2><div class="tw"><table><tr><th>ID</th><th>Requirement</th><th>Status</th><th>In this build</th></tr>${FR.map(([id,n,s,w])=>`<tr><td class="mute">${id}</td><td>${n}</td><td class="${lab[s][1]}" style="font-weight:600">${lab[s][0]}</td><td class="mute">${w}</td></tr>`).join('')}</table></div></div>
 <div><div class="card"><h2>Personas</h2><dl class="kv">${Object.values(ROLES).map(r=>`<dt>${r.n}</dt><dd class="mute" style="font-weight:400">${r.v.length} screens</dd>`).join('')}</dl><div class="fx">Personas are simulated with "View as"; no sign-in yet.</div></div>
 <div class="card mt"><h2>Gated future modules</h2><div class="faint" style="font-size:13px;line-height:1.8">Multi-agency platform · advanced prediction · operations workflows · paratransit · driver/fleet · payments — each behind its own stage gate.</div></div></div></div>`;
}};

/* ---------------- shell ---------------- */
function cleanup(){maps.forEach(m=>{try{m.remove()}catch(e){}});maps=[];ctx={vq:ctx.vq,vs:ctx.vs,rtq:ctx.rtq,rtp:ctx.rtp,rtl:ctx.rtl,aq:ctx.aq,ae:ctx.ae,ap:ctx.ap,ai:ctx.ai,sq:ctx.sq,sp:ctx.sp,sa:ctx.sa,ss:ctx.ss};}
function render(){
 const {v,a}=parse(),main=$('main');nav(v);$('role').value=role;
 cleanup();$('main').onclick=null;
 const view=V[v];
 if(!view)main.innerHTML=head('Not found')+`<a href="#${ROLES[role].v[0]}">Go to start</a>`;
 else if(!allowed(v))main.innerHTML=head('Not available for this role',`${ROLES[role].n} does not have access to ${VIEWS[base(v)]}.`)+`<a class="btn" href="#${ROLES[role].v[0]}">Go to ${VIEWS[ROLES[role].v[0]]}</a>`;
 else{main.innerHTML=view.html(a);view.mount&&view.mount(a);}
 if(lastHash!==location.hash){window.scrollTo(0,0);if(lastHash!==null)closeVeh();}lastHash=location.hash;
}
function header(){
 const l=D.live,el=$('live'),b=$('banner');if(!l)return;
 const stale=l.age_s==null||l.age_s>60;el.className='live'+(stale?' bad':!l.tu_ok?' warn':'');
 el.querySelector('span').textContent=l.age_s==null?'Waiting for first data…':stale?`Feed stale · last update ${Math.round(l.age_s)} s ago`:`Live · ${l.vehicles.length.toLocaleString()} buses · updated ${l.age_s}s ago`;
 if(stale&&l.age_s!=null){b.className='banner red';b.textContent='Vehicle positions are not live: the last successful update was '+l.age_s+' s ago.'+(l.errors[0]?' '+l.errors[0]:'');}
 else if(!l.tu_ok&&l.age_s!=null){b.className='banner amber';b.textContent='Trip updates unavailable: delays and ETAs are missing until the feed recovers.';}
 else b.className='banner';
}
async function refresh(){
 if(busy)return;busy=true;
 try{const [l,d]=await Promise.all([fetch('/api/live').then(r=>r.json()),fetch('/api/dashboard').then(r=>r.json())]);
  D.live=l;D.dash=d;if(l.tol)D.tol=l.tol;header();
  const {v,a}=parse(),view=V[v];
  if(view&&allowed(v)&&view.live){
   if(view.update)view.update(a);
   else{const ae=document.activeElement;if(!(ae&&$('main').contains(ae)&&['INPUT','SELECT','TEXTAREA'].includes(ae.tagName))&&!window.getSelection().toString()){const y=window.scrollY;render();window.scrollTo(0,y);}}
  }
  if(selVeh)drawVeh();
  if(selStop)drawStop();
 }catch(e){const el=$('live');el.className='live bad';el.querySelector('span').textContent='Cannot reach the local server';}
 finally{busy=false;}
}
$('role').onchange=e=>{role=e.target.value;save();closeVeh();const {v}=parse();if(!allowed(v))location.hash=ROLES[role].v[0];else render();};
window.addEventListener('hashchange',render);
document.addEventListener('click',e=>{const g=e.target.closest('[data-go]');if(g&&!e.defaultPrevented&&!$('main').onclick){location.hash=g.dataset.go;}});
(async function init(){
 try{D.routes=await (await fetch('/api/routes')).json();}catch(e){D.routes=[];}
 D.routes.forEach(r=>D.byId[r.id]=r);
 const qp=new URLSearchParams(location.search).get('routes');
 if(qp){F.routes=new Set(qp.split(',').filter(id=>D.byId[id]));history.replaceState(null,'','/#map');}
 await refresh();render();setInterval(refresh,INTERVAL*1000);
})();
}
</script></body></html>"""

DASH_HTML = r"""<!doctype html><html lang="en"><head><meta charset="utf-8"><title>NJT Bus: Details</title>
<link rel="icon" type="image/png" href="__FAVICON__">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>__CSS__
main{padding:12px;max-width:1500px;margin:0 auto}
h2{font-size:14px;margin:18px 0 8px}h3{font-size:12px;margin:0 0 6px}
.grid{display:grid;gap:10px}.g3{grid-template-columns:repeat(auto-fit,minmax(300px,1fr))}.g2{grid-template-columns:repeat(auto-fit,minmax(460px,1fr))}
.g6{grid-template-columns:repeat(auto-fit,minmax(150px,1fr))}
.card{background:var(--card);border:1px solid var(--bd);border-radius:8px;padding:10px 12px;overflow:auto}
.kpi .v{font-size:24px;font-weight:700}.kpi .l{color:var(--mut);font-size:11px;text-transform:uppercase}.kpi .s{color:var(--mut);font-size:11px}
.bar{display:flex;align-items:center;gap:6px;margin:2px 0}.bar i{display:block;height:12px;background:var(--blue);border-radius:3px}
.bar span.l{width:86px;color:var(--mut)}
.note{color:var(--mut);font-size:11px;margin-top:6px}
svg text{fill:var(--mut);font-size:10px}
#err{color:var(--bad);font-size:12px}
</style></head><body>
<nav><b>NJT Bus</b><a href="/">&larr; Live dashboard</a><a class="on" href="/details">Details</a><span class="mut" id="status" style="margin-left:auto">loading...</span></nav>
<main id="m"><div class="mut">Waiting for first poll...</div></main>
<script>
const $=id=>document.getElementById(id);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fD=d=>d==null?'n/a':(Math.abs(d)<60?'on time':(d>0?'+':'-')+(Math.abs(d)>=3600?(Math.abs(d)/3600).toFixed(1)+' h':Math.round(Math.abs(d)/60)+' min'));
const fT=e=>e?new Date(e*1000).toLocaleTimeString('en-US',{timeZone:'America/New_York',hour:'numeric',minute:'2-digit'})+' ET':'';
const dc=d=>d==null?'mut':(d>600?'bad':(d>300?'warn':'ok'));
const rl=(id,s)=>`<a href="/?routes=${encodeURIComponent(id)}">${esc(s)}</a>`;
const num=(v,u='')=>v==null?'n/a':v+u;
function tbl(head,rows,empty){if(!rows.length)return `<div class="mut">${empty||'Not enough data yet.'}</div>`;
 return '<table><tr>'+head.map(h=>`<th class="${h[1]||''}">${h[0]}</th>`).join('')+'</tr>'+rows.map(r=>'<tr>'+r.map((c,i)=>`<td class="${head[i][1]||''}">${c}</td>`).join('')+'</tr>').join('')+'</table>';}
function line(vals,ts,fmt){const v=vals.map(x=>x==null?null:x),ok=v.filter(x=>x!=null);if(ok.length<2)return '<div class="mut">Collecting history (needs 2+ polls)...</div>';
 const W=420,H=110,P=30,mn=Math.min(0,...ok),mx=Math.max(...ok,mn+1),X=i=>P+i*(W-P-6)/(v.length-1),Y=y=>H-16-(y-mn)*(H-30)/(mx-mn);
 let d='',pen=false;v.forEach((y,i)=>{if(y==null){pen=false;return;}d+=(pen?'L':'M')+X(i).toFixed(1)+' '+Y(y).toFixed(1);pen=true;});
 const t0=new Date(ts[0]*1000).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'}),t1=new Date(ts[ts.length-1]*1000).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'});
 return `<svg viewBox="0 0 ${W} ${H}" width="100%"><line x1="${P}" y1="${Y(mn)}" x2="${W-6}" y2="${Y(mn)}" stroke="currentColor" opacity=".2"/>
 <path d="${d}" fill="none" stroke="#2f6fed" stroke-width="2"/><text x="2" y="${Y(mx)+4}">${fmt(mx)}</text><text x="2" y="${Y(mn)+4}">${fmt(mn)}</text>
 <text x="${P}" y="${H-3}">${t0}</text><text x="${W-40}" y="${H-3}">${t1}</text></svg>`;}
function kpi(l,v,s,c){return `<div class="card kpi"><div class="l">${l}</div><div class="v ${c||''}">${v}</div><div class="s">${s||''}</div></div>`;}

function render(d){
 if(d.error){$('m').innerHTML='<div class="mut">'+esc(d.error)+'</div>';return;}
 const k=d.kpi,H=d.hot,F=d.feeds,cv=d.coverage,pb=d.pabt,al=d.alerts,tol=d.tol;
 let h='';
 h+='<h2>Data health</h2><div class="grid g3">'+[['vp','Vehicle positions'],['tu','Trip updates'],['al','Service alerts']].map(([key,name])=>{const f=F[key];
  return `<div class="card"><h3>${name} <span class="pill ${f.status==='ok'?'ok':(f.status==='stale'?'warn':'bad')}">${f.status.toUpperCase()}</span></h3>
  <table><tr><td>Entities</td><td class="n">${f.entities}</td></tr><tr><td>Last success</td><td class="n">${num(f.last_ok_age,' s ago')}</td></tr>
  <tr><td>Source header age</td><td class="n">${num(f.header_age,' s')}</td></tr><tr><td>Source update cadence (median)</td><td class="n">${num(f.cadence,' s')}</td></tr>
  <tr><td>Download time / size</td><td class="n">${num(f.fetch_ms,' ms')} / ${num(f.kb,' KB')}</td></tr>
  <tr><td>Polls ok / failed (session)</td><td class="n">${f.ok} / ${f.fail}</td></tr></table>${f.err?'<div class="bad note">'+esc(f.err)+'</div>':''}</div>`;}).join('')+'</div>';
 h+='<div class="card" style="margin-top:10px"><h3>Data quality checks</h3>'+tbl([['Check'],['Value','n'],['Status'],['Note']],
  d.quality.map(q=>[esc(q.label),esc(q.value),`<span class="pill ${q.level}">${q.level.toUpperCase()}</span>`,`<span class="mut">${esc(q.hint)}</span>`]))+'</div>';
 if(d.errors.length)h+='<div class="card" style="margin-top:10px"><h3>Recent errors</h3><div id="err">'+d.errors.map(esc).join('<br>')+'</div></div>';

 h+='<h2>Right now</h2><div class="grid g6">'+kpi('Buses on GPS',k.vehicles)+kpi('Trips with predictions',k.trips_pred,k.trips_delay+' with a delay value')
  +kpi('Median delay',fD(k.median),'mean '+fD(k.mean)+' · p90 '+fD(k.p90),dc(k.median))+kpi('Worst delay',fD(k.max),'',dc(k.max))
  +kpi('On time',num(k.ontime,'%'),'within -'+tol.early/60+' / +'+tol.late/60+' min (your setting)','ok')
  +kpi('Late',num(k.late,'%'),'> '+tol.late/60+' min · '+num(k.severe,'%')+' > 10 min','warn')+kpi('Active alerts',k.alerts_active,k.alerts_info+' informational / '+(k.alerts_active-k.alerts_info)+' service-related')+'</div>';

 h+='<h2>Delay hotspots (top 5)</h2><div class="grid g2">';
 const busRow=r=>[rl(r.route,r.short),esc(r.id),esc(r.head||''),`<span class="${dc(r.delay)}">${fD(r.delay)}</span>`,fD(r.avg),fD(r.max),r.n];
 h+='<div class="card"><h3>Buses: most delayed now</h3>'+tbl([['Route'],['Bus'],['To'],['Now','n'],['Session avg','n'],['Session max','n'],['Polls','n']],H.buses_now.map(busRow))+'</div>';
 h+='<div class="card"><h3>Buses: highest average delay this session (4+ observations)</h3>'+tbl([['Route'],['Bus'],['To'],['Now','n'],['Session avg','n'],['Session max','n'],['Polls','n']],H.buses_avg.map(busRow))+'</div>';
 const tripRow=r=>[rl(r.route,r.short),esc(r.trip),esc(r.head||''),esc(r.vehicle||'no GPS'),`<span class="${dc(r.delay)}">${fD(r.delay)}</span>`,esc(r.next)];
 h+='<div class="card"><h3>Trips: most delayed now</h3>'+tbl([['Route'],['Trip'],['To'],['Bus'],['Delay','n'],['Next stop']],H.trips_now.map(tripRow))+'</div>';
 h+='<div class="card"><h3>Trips: delay growing fastest since first seen</h3>'+tbl([['Route'],['Trip'],['To'],['First','n'],['Now','n'],['Growth','n'],['Over','n']],
  H.trips_growth.map(r=>[rl(r.route,r.short),esc(r.trip),esc(r.head||''),fD(r.first),fD(r.delay),`<span class="bad">+${Math.round(r.growth/60)} min</span>`,r.mins+' min']),'Needs trips observed 3+ times over 2+ minutes with growing delay.')+'</div>';
 h+='<div class="card"><h3>Routes: highest average delay (3+ trips)</h3>'+tbl([['Route'],['Name'],['Trips','n'],['Mean','n'],['Median','n'],['% late','n']],
  H.routes.map(r=>[rl(r.id,r.short),esc(r.long),r.n,`<span class="${dc(r.mean)}">${fD(r.mean)}</span>`,fD(r.median),r.pct_late+'%']))+'</div>';
 h+='<div class="card"><h3>Stops: most delayed upcoming arrivals (3+ buses)</h3>'+tbl([['Stop'],['Buses','n'],['Mean delay','n'],['Max','n']],
  H.stops.map(r=>[esc(r.stop),r.n,`<span class="${dc(r.mean)}">${fD(r.mean)}</span>`,fD(r.max)]))+'</div>';
 h+='<div class="card"><h3>Segments where delay accumulates (predicted growth between stops)</h3>'+tbl([['From'],['To'],['Routes'],['Buses','n'],['Mean growth','n'],['Max','n']],
  H.segments.map(r=>[esc(r.from),esc(r.to),esc(r.routes.join(', ')),r.n,`<span class="bad">+${(r.mean/60).toFixed(1)} min</span>`,'+'+(r.max/60).toFixed(1)+' min']),
  'No segment shows growing predicted delay (NJT predictions may carry delay forward unchanged).')+'</div></div>';
 h+='<div class="note">Delay = predicted/actual time minus schedule; positive is late. "Derived" delays come from predicted time minus static stop_times. Hotspots are snapshots of NJT predictions plus session history since this app started, not official on-time metrics.</div>';

 h+='<h2>Distribution and trends (session)</h2><div class="grid g3"><div class="card"><h3>Delay distribution (trips now)</h3>'+(()=>{const mx=Math.max(1,...d.buckets.map(b=>b.n));
  return d.buckets.map(b=>`<div class="bar"><span class="l">${b.label}</span><i style="width:${Math.round(b.n/mx*200)}px"></i><span>${b.n}</span></div>`).join('');})()+'</div>';
 const hs=d.hist,ts=hs.map(x=>x.t);
 h+='<div class="card"><h3>Median delay (seconds)</h3>'+line(hs.map(x=>x.median),ts,v=>Math.round(v))+'</div>';
 h+='<div class="card"><h3>% of trips late (&gt; '+tol.late/60+' min)</h3>'+line(hs.map(x=>x.late),ts,v=>Math.round(v)+'%')+'</div>';
 h+='<div class="card"><h3>Buses on GPS</h3>'+line(hs.map(x=>x.veh),ts,v=>Math.round(v))+'</div>';
 h+='<div class="card"><h3>Vehicle feed age (s)</h3>'+line(hs.map(x=>x.lag),ts,v=>Math.round(v))+'</div>';
 h+='<div class="card"><h3>Scheduled trips not seen in realtime</h3>'+line(hs.map(x=>x.unseen),ts,v=>Math.round(v))+'</div></div>';

 h+='<h2>Schedule coverage (is everything that should be running visible?)</h2>';
 if(!cv.available)h+='<div class="card mut">Unavailable (install tzdata).</div>';
 else h+='<div class="grid g2"><div class="card"><div class="grid g6">'+kpi('Scheduled in progress',cv.scheduled)+kpi('Seen on GPS',cv.observed,cv.scheduled?Math.round(100*cv.observed/cv.scheduled)+'%':'')
  +kpi('Have predictions',cv.with_prediction)+kpi('Not seen (5+ min past start)',cv.unseen,'',cv.unseen?'warn':'ok')+kpi('PABT-origin not seen',cv.pabt_origin_unseen,'start at PABT',cv.pabt_origin_unseen?'warn':'ok')
  +kpi('On GPS but not scheduled now',cv.observed_not_scheduled,'running late/early/added')+`</div>
  <div class="note">Not-seen trips may be cancelled, not yet reporting, or missing GPS. The realtime feed only covers trips that have left their origin.</div></div>
  <div class="card"><h3>Longest overdue trips not in either feed</h3>`+tbl([['Route'],['To'],['Sched start'],['Overdue','n'],['PABT origin']],
  cv.rows.map(r=>[rl(r.route,r.short),esc(r.head),r.start+' ET',r.mins+' min',r.pabt_origin?'<span class="pill warn">yes</span>':'']),'None.')+'</div></div>';

 h+='<h2>PABT</h2><div class="grid g2"><div class="card"><div class="grid g6">'+kpi('PABT stops matched',pb.stops)+kpi('Trips heading to PABT',pb.heading)
  +kpi('Mean delay at PABT ETA',fD(pb.mean),'',dc(pb.mean))+kpi('Active PABT alerts',pb.alerts,'',pb.alerts?'warn':'ok')+`</div></div>
  <div class="card"><h3>Next buses due at PABT</h3>`+tbl([['Route'],['From/to'],['Stop'],['ETA','n'],['Delay','n']],pb.rows.map(r=>[rl(r.route,r.short),esc(r.head),esc(r.stop),fT(r.pred),
  `<span class="${dc(r.delay)}">${fD(r.delay)}</span>`]),'No live predictions include a PABT stop right now.')+'</div></div>';

 h+='<h2>Service alerts</h2><div class="grid g2"><div class="card"><div class="grid g6">'+kpi('Active',al.active,al.info+' informational (no effect/cause set)')+'</div>'
  +'<h3 style="margin-top:8px">By effect</h3>'+tbl([['Effect'],['Count','n']],al.by_effect.map(x=>[esc(x[0].replace(/_/g,' ')),x[1]]),'No active alerts.')
  +'<h3 style="margin-top:8px">By cause</h3>'+tbl([['Cause'],['Count','n']],al.by_cause.map(x=>[esc(x[0].replace(/_/g,' ')),x[1]]),'-')
  +'<h3 style="margin-top:8px">Routes with most alerts</h3>'+tbl([['Route'],['Alerts','n']],al.top_routes.map(r=>[rl(r.id,r.short),r.n]),'-')+'</div>'
  +'<div class="card"><h3>Active alerts</h3>'+tbl([['Effect'],['Header'],['Routes']],al.list.map(a=>[a.info?'<span class="pill">INFO</span>':esc(a.effect.replace(/_/g,' ')),esc(a.header)+(a.desc?' <span class="mut">'+esc(a.desc)+'</span>':'')+(a.pabt?' <span class="pill warn">PABT</span>':''),esc(a.route_names.slice(0,6).join(', '))||'<span class="mut">'+esc(a.scope)+'</span>']),'None.')+'</div></div>';
 h+='<div class="note">'+(d.log?'History is being written to ./logs/ as CSV (vehicles_*.csv, trip_delays_*.csv). ':'CSV logging is off. ')+'Session charts reset when the app restarts. Uptime '+Math.round(d.uptime_s/60)+' min, '+d.polls+' polls.</div>';
 $('m').innerHTML=h;
 $('status').textContent='updated '+new Date(d.updated*1000).toLocaleTimeString()+' · '+Math.round(Date.now()/1000-d.updated)+' s ago';
}
async function tick(){try{render(await (await fetch('/api/dashboard')).json());}catch(e){$('status').textContent='connection error: '+e;}}
tick();setInterval(tick,__INTERVAL__*1000);
</script></body></html>"""


# ASB Resources logo (white/colour version for the dark header), embedded so the script stays one file
LOGO_URI = "data:image/png;base64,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"


# ASB Resources mark as the browser-tab icon (64 px PNG)
FAVICON_URI = "data:image/png;base64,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"

APP_KEY = os.getenv("APP_KEY") or None  # optional shared access key for hosted copies


def make_handler(app):
    map_page = MAIN_HTML.replace("__INTERVAL__", str(app.interval)).replace("__LOGO__", LOGO_URI).replace("__FAVICON__", FAVICON_URI).encode()
    dash_page = DASH_HTML.replace("__CSS__", CSS).replace("__INTERVAL__", str(app.interval)).replace("__FAVICON__", FAVICON_URI).encode()

    class H(BaseHTTPRequestHandler):
        def _send(self, body, ctype, code=200):
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _json(self, obj):
            self._send(json.dumps(obj).encode(), "application/json")

        def _authed(self, u, q):
            """True when no APP_KEY is set, or the visitor has the key (cookie, or ?key= which sets the cookie)."""
            if not APP_KEY:
                return True
            if q.get("key", [""])[0] == APP_KEY:
                self.send_response(302)
                self.send_header("Set-Cookie", f"tiq_key={APP_KEY}; Path=/; Max-Age=2592000; HttpOnly; Secure; SameSite=None")
                self.send_header("Location", "/")
                self.end_headers()
                return False
            for part in (self.headers.get("Cookie") or "").split(";"):
                k, _, v = part.strip().partition("=")
                if k == "tiq_key" and v == APP_KEY:
                    return True
            self._send(b"<!doctype html><meta charset=utf-8><title>TransitIQ</title><body style='font:16px system-ui;padding:40px'>"
                       b"<h2>TransitIQ demo</h2><p>This link needs an access key. Ask the person who shared it for the full link.</p>",
                       "text/html; charset=utf-8", 401)
            return False

        def do_GET(self):
            try:
                u = urlparse(self.path)
                q = parse_qs(u.query, keep_blank_values=True)
                if not self._authed(u, q):
                    return
                if u.path in ("/", "/index.html"):
                    self._send(map_page, "text/html; charset=utf-8")
                elif u.path in ("/details", "/dashboard"):
                    self._send(dash_page, "text/html; charset=utf-8")
                elif u.path == "/api/routes":
                    self._json(app.routes_payload())
                elif u.path == "/api/route_geo":
                    ids = [i for i in q.get("ids", [""])[0].split(",") if i]
                    self._json({i: app.S.route_geo(i) for i in ids if i in app.S.routes})
                elif u.path == "/api/live":
                    r = q.get("routes")
                    self._json(app.live_payload(None if r is None else [i for i in r[0].split(",") if i]))
                elif u.path == "/api/stops":
                    self._json(app.stop_search(q.get("q", [""])[0]))
                elif u.path == "/api/stop_list":
                    self._json(app.stop_list())
                elif u.path == "/api/stop_live":
                    self._json(app.stop_live())
                elif u.path == "/api/headway_traj":
                    self._json(app.headway_traj(q.get("route", [""])[0], q.get("dir", [""])[0]))
                elif u.path == "/api/approach":
                    self._json(app.approach(q.get("trip", [""])[0], q.get("stop", [""])[0]))
                elif u.path == "/api/stop_arrivals":
                    self._json(app.stop_arrivals(q.get("id", [""])[0]))
                elif u.path == "/api/export/vehicles.csv":
                    body = app.vehicles_csv()
                    self.send_response(200)
                    self.send_header("Content-Type", "text/csv; charset=utf-8")
                    self.send_header("Content-Disposition", f'attachment; filename="njt_vehicles_{local_now():%Y%m%d_%H%M}.csv"')
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                elif u.path == "/api/dashboard":
                    self._json(app.dash_payload())
                else:
                    self._send(b"not found", "text/plain", 404)
            except (BrokenPipeError, ConnectionResetError):
                pass
            except Exception as ex:
                try:
                    self._send(json.dumps({"error": repr(ex)}).encode(), "application/json", 500)
                except Exception:
                    pass

        def do_POST(self):
            try:
                if not self._authed(urlparse(self.path), {}):
                    return
                if urlparse(self.path).path != "/api/settings":
                    self._send(b"not found", "text/plain", 404)
                    return
                n = int(self.headers.get("Content-Length") or 0)
                d = json.loads(self.rfile.read(n) or b"{}")
                self._json({"ok": True, "tol": app.set_tol(d)})
            except Exception as ex:
                self._send(json.dumps({"ok": False, "error": str(ex)}).encode(), "application/json", 400)

        def log_message(self, *a):
            pass

    return H


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--user", default=os.getenv("NJT_USER"))
    ap.add_argument("--password", default=os.getenv("NJT_PASS"))
    ap.add_argument("--prod", action="store_true", default=os.getenv("NJT_PROD") == "1")
    ap.add_argument("--gtfs-zip", default="gtfs_static.zip")
    ap.add_argument("--cache", default="gtfs_cache.sqlite")
    ap.add_argument("--rebuild-cache", action="store_true")
    ap.add_argument("--stop-regex", default=r"port authority|pabt")
    ap.add_argument("--routes", nargs="+", help="routes ticked by default (short name or route_id)")
    ap.add_argument("--default-routes", type=int, default=3)
    ap.add_argument("--early-tol", type=int, default=60)
    ap.add_argument("--late-tol", type=int, default=300)
    ap.add_argument("--severe-tol", type=int, default=600, help="seconds late counted as severe")
    ap.add_argument("--interval", type=int, default=15)
    ap.add_argument("--port", type=int, default=int(os.getenv("PORT", 8000)))
    ap.add_argument("--host", default=os.getenv("HOST", "127.0.0.1"), help="0.0.0.0 to accept connections from other machines (hosting)")
    ap.add_argument("--no-log", action="store_true")
    args = ap.parse_args()
    if not args.user or not args.password:
        sys.exit("Set NJT_USER and NJT_PASS (or --user/--password).")

    api = NJT(PROD_BASE if args.prod else TEST_BASE, args.user, args.password)
    if not os.path.exists(args.gtfs_zip):
        print("[static] downloading getGTFS ...")
        with open(args.gtfs_zip, "wb") as fh:
            fh.write(api.post("getGTFS"))
    if not zipfile.is_zipfile(args.gtfs_zip):
        sys.exit(f"{args.gtfs_zip} is not a valid ZIP (it may be an error message; delete it and retry).")

    S = Static(args.gtfs_zip, args.stop_regex, args.cache, args.rebuild_cache)
    app = App(api, S, args)
    print("[app] first realtime poll...")
    try:
        app.poll_once()
    except Exception as ex:
        print("first poll failed:", repr(ex))
    threading.Thread(target=poll_loop, args=(app,), daemon=True).start()
    threading.Thread(target=S.stop_routes, daemon=True).start()  # pre-build the stop list in the background

    server = ThreadingHTTPServer((args.host, args.port), make_handler(app))
    url = f"http://localhost:{args.port}"
    print(f"\nLive dashboard: {url}/\nDetails:        {url}/details\n(Ctrl+C to stop)")
    if args.host in ("127.0.0.1", "localhost"):
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()