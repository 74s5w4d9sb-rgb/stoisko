#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Stoisko - sprzedaż i raporty (wersja 1.7)

Program do zapisywania sprzedaży ze stoiska na targu i tworzenia raportów:
dziennych, miesięcznych i rocznych - z porównaniami z wcześniejszymi okresami, wykresami, zapisem do PDF i drukowaniem.

Wymaga tylko Pythona 3.8 lub nowszego (biblioteka standardowa: tkinter, sqlite3).
Dane zapisują się w folderze "Dane" obok programu.
"""

import base64
import calendar
import csv
import datetime as dt
import hashlib
import json
import math
import os
import re
import sqlite3
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import unicodedata
import urllib.request
import uuid
import zipfile
import zlib
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP

try:
    import tkinter as tk
    from tkinter import ttk, messagebox, filedialog
    import tkinter.font as tkfont
except ImportError:  # pozwala testować część obliczeniową bez okienek
    tk = None
    ttk = messagebox = filedialog = tkfont = None


APP_NAME = "Stoisko – sprzedaż i raporty"
VERSION = "1.7"
DB_NAME = "sprzedaz.db"
KEEP_BACKUPS = 30

UNITS = ["szt.", "kg", "dag", "g", "l", "op.", "pęczek", "kpl."]

MONTHS = ["styczeń", "luty", "marzec", "kwiecień", "maj", "czerwiec", "lipiec",
          "sierpień", "wrzesień", "październik", "listopad", "grudzień"]
MONTHS_SHORT = ["sty", "lut", "mar", "kwi", "maj", "cze", "lip", "sie", "wrz",
                "paź", "lis", "gru"]
WEEKDAYS = ["poniedziałek", "wtorek", "środa", "czwartek", "piątek", "sobota",
            "niedziela"]
WEEKDAYS_SHORT = ["pon", "wt", "śr", "czw", "pt", "sob", "nd"]

# Kolory: markiza, białe kartki, żółty pasek z ceną. Tu jest zestaw zielony, a pozostałe są
# w PALETTES. Wybrany w Ustawieniach zestaw wstawia do tych stałych funkcja use_palette.
COL_BAND = "#0f4a36"        # pas z szyldem i tablica z utargiem
COL_BAND_HI = "#1d6049"
COL_ON_BAND = "#cfe4d9"     # drobny napis na tablicy
COL_STRIPE = "#1f7d5a"      # kolorowe pasy falbany
COL_MAIN = "#17694c"        # przyciski, zaznaczenia, słupki wykresu
COL_PAGE = "#e9efea"        # tło okna
COL_SHEET = "#ffffff"       # białe kartki
COL_LINE = "#d3ddd6"
COL_FIELD = "#98ab9f"       # ramki pól i przycisków
COL_TAG = "#ffd95a"         # żółty pasek cenówki, kwota utargu
COL_TAG_HI = "#ffcb2e"
COL_TAG_EDGE = "#d9a91c"
COL_TAG_TEXT = "#5b4a12"
COL_SELECT = "#d3e8dc"
COL_NEW = "#fff0bd"         # dopiero co dodana sprzedaż
COL_TEXT = "#1b2a22"
COL_TEXT2 = "#4d5f56"
COL_MUTED = "#5b6c63"
COL_GRID = "#dfe7e2"
COL_AXIS = "#b4c3ba"
COL_SURFACE = "#fbfdfb"
COL_PREV = "#a7bbb0"
COL_GOOD = "#1b8a3f"
COL_BAD = "#c23b22"
COL_ZEBRA = "#f5f9f6"
COL_HEAD = "#ebf2ed"
COL_HOVER = "#f0f6f2"       # przycisk pod kursorem
COL_PRESS = "#ddeae2"       # wciśnięty przycisk
COL_SHADOW = "#c3cfc7"      # dolna krawędź cenówki

# Odcienie w każdym zestawie mają tę samą jasność, więc wszystko jest równie czytelne. Żółte
# cenówki oraz kolory wzrostu i spadku są wspólne.
PALETTES = {
    "granatowy": {
        "COL_BAND": "#133149", "COL_BAND_HI": "#22435f", "COL_ON_BAND": "#d0e0ef",
        "COL_STRIPE": "#26557b", "COL_MAIN": "#1d4667", "COL_PAGE": "#e8eef3",
        "COL_LINE": "#d3dbe3", "COL_FIELD": "#98a8b6", "COL_SELECT": "#d4e4f4",
        "COL_TEXT": "#1c2732", "COL_TEXT2": "#4e5c68", "COL_MUTED": "#5c6975",
        "COL_GRID": "#dfe6ec", "COL_AXIS": "#b4c0cc", "COL_SURFACE": "#fbfdff",
        "COL_PREV": "#a8b8c6", "COL_ZEBRA": "#f5f8fc", "COL_HEAD": "#ebf1f6",
        "COL_HOVER": "#f0f5fa", "COL_PRESS": "#dde8f2", "COL_SHADOW": "#c3cdd6",
    },
    "buraczkowy": {
        "COL_BAND": "#431826", "COL_BAND_HI": "#582737", "COL_ON_BAND": "#ecd8dd",
        "COL_STRIPE": "#722d44", "COL_MAIN": "#5f2337", "COL_PAGE": "#f2ebed",
        "COL_LINE": "#e1d7da", "COL_FIELD": "#b3a0a5", "COL_SELECT": "#f0dce1",
        "COL_TEXT": "#2f2226", "COL_TEXT2": "#655559", "COL_MUTED": "#726267",
        "COL_GRID": "#eae2e4", "COL_AXIS": "#c9babe", "COL_SURFACE": "#fefcfc",
        "COL_PREV": "#c3b0b5", "COL_ZEBRA": "#fbf6f8", "COL_HEAD": "#f5eef0",
        "COL_HOVER": "#f9f2f4", "COL_PRESS": "#efe2e6", "COL_SHADOW": "#d4c8cb",
    },
}
PALETTES["zielony"] = dict((name, globals()[name]) for name in PALETTES["granatowy"])
COLOR_CHOICES = (("zielony", "Zielony"), ("granatowy", "Granatowy"), ("buraczkowy", "Buraczkowy"))


def use_palette(name):
    """Przełącza kolory okna, wykresów i raportów. Zwraca nazwę użytego zestawu."""
    if name not in PALETTES:
        name = COLOR_CHOICES[0][0]
    globals().update(PALETTES[name])
    return name


ONE_DAY = dt.timedelta(days=1)


# --------------------------------------------------------------------------
# Formatowanie i odczyt liczb oraz dat
# --------------------------------------------------------------------------

def parse_dec(text):
    """'12,50' / '12.50' / '1 200' / '12 zł' -> Decimal albo None."""
    s = (text or "").strip().lower()
    for junk in ("zł", "zl", " ", "\u00a0"):
        s = s.replace(junk, "")
    s = s.replace(",", ".")
    if not s:
        return None
    try:
        d = Decimal(s)
    except InvalidOperation:
        return None
    if not d.is_finite():
        return None
    return d


def to_gr(amount):
    """Kwota w złotych (Decimal) -> liczba groszy (int)."""
    return int((amount * 100).quantize(Decimal("1"), rounding=ROUND_HALF_UP))


def _thousands(n):
    return "{:,}".format(n).replace(",", " ")


def fmt_money(gr, unit=True):
    gr = int(gr)
    sign = "-" if gr < 0 else ""
    zl, g = divmod(abs(gr), 100)
    s = "%s%s,%02d" % (sign, _thousands(zl), g)
    return s + " zł" if unit else s


def fmt_signed_money(gr):
    return ("+" if gr > 0 else "") + fmt_money(gr)


def fmt_dec_input(gr):
    """Grosze -> tekst do pola edycji, np. 1250 -> '12,50'."""
    gr = int(gr)
    sign = "-" if gr < 0 else ""
    zl, g = divmod(abs(gr), 100)
    return "%s%d,%02d" % (sign, zl, g)


def fmt_axis(zl):
    if abs(zl - round(zl)) < 1e-6:
        return _thousands(int(round(zl)))
    return ("%.2f" % zl).replace(".", ",")


def fmt_qty(qty, unit=""):
    s = ("%.3f" % float(qty)).rstrip("0").rstrip(".").replace(".", ",")
    return (s + " " + unit) if unit else s


def fmt_pct(x):
    return ("%.1f%%" % x).replace(".", ",")


def fmt_signed_pct(x):
    x = round(x, 1) + 0.0  # bez "-0,0%"
    return ("+" if x > 0 else "") + fmt_pct(x)


def plural(n, one, few, many):
    if n == 1:
        return one
    if 2 <= n % 10 <= 4 and not 12 <= n % 100 <= 14:
        return few
    return many


def plural_sales(n):
    return "%d %s" % (n, plural(n, "sprzedaż", "sprzedaże", "sprzedaży"))


def cap(s):
    return s[:1].upper() + s[1:]


def parse_date(text):
    s = (text or "").strip().replace(" ", "")
    for fmt in ("%d.%m.%Y", "%Y-%m-%d", "%d-%m-%Y", "%d/%m/%Y", "%d,%m,%Y"):
        try:
            return dt.datetime.strptime(s, fmt).date()
        except ValueError:
            pass
    # krótkie formy: 14.11.26 albo 14.11 (bieżący rok)
    parts = s.replace("-", ".").replace("/", ".").replace(",", ".").split(".")
    try:
        if len(parts) == 3 and len(parts[2]) == 2:
            return dt.date(2000 + int(parts[2]), int(parts[1]), int(parts[0]))
        if len(parts) == 2:
            return dt.date(dt.date.today().year, int(parts[1]), int(parts[0]))
    except ValueError:
        pass
    return None


def parse_iso(s):
    return dt.datetime.strptime(s, "%Y-%m-%d").date()


def fmt_date(d):
    return d.strftime("%d.%m.%Y")


def fmt_day_short(d):
    return "%s %s" % (WEEKDAYS_SHORT[d.weekday()], d.strftime("%d.%m"))


def safe_date(y, m, d):
    return dt.date(y, m, min(d, calendar.monthrange(y, m)[1]))


def add_months(d, n):
    y, m = divmod(d.month - 1 + n, 12)
    return safe_date(d.year + y, m + 1, d.day)


def period_bounds(mode, anchor):
    if mode == "day":
        return anchor, anchor + ONE_DAY
    if mode == "month":
        s = anchor.replace(day=1)
        return s, add_months(s, 1)
    return dt.date(anchor.year, 1, 1), dt.date(anchor.year + 1, 1, 1)


def period_label(mode, start):
    if mode == "day":
        return "%s, %s" % (WEEKDAYS[start.weekday()], fmt_date(start))
    if mode == "month":
        return "%s %d" % (MONTHS[start.month - 1], start.year)
    return "rok %d" % start.year


_PL_ORDER = "aąbcćdeęfghijklłmnńoópqrsśtuvwxyzźż"
_PL_IDX = dict((c, 1000 + i) for i, c in enumerate(_PL_ORDER))


def pl_key(s):
    """Klucz sortowania alfabetycznego po polsku."""
    return [_PL_IDX.get(c, ord(c)) for c in s.lower()]


def change_parts(prev, cur):
    """Zwraca (kierunek, '+12,3%', '+345,00 zł')."""
    diff = cur - prev
    pct = diff * 100.0 / prev if prev else 0.0
    if diff > 0:
        direction = "up"
    elif diff < 0:
        direction = "down"
    else:
        direction = "same"
    return direction, fmt_signed_pct(pct), fmt_signed_money(diff)


# --------------------------------------------------------------------------
# Baza danych
# --------------------------------------------------------------------------

class Database(object):
    def __init__(self, path):
        self.path = path
        self.con = sqlite3.connect(path)
        self.con.row_factory = sqlite3.Row
        self._init_schema()

    def _init_schema(self):
        self.con.executescript("""
            CREATE TABLE IF NOT EXISTS products(
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE COLLATE NOCASE,
                price_gr INTEGER NOT NULL DEFAULT 0,
                unit TEXT NOT NULL DEFAULT 'szt.',
                active INTEGER NOT NULL DEFAULT 1
            );
            CREATE TABLE IF NOT EXISTS sales(
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                sale_date TEXT NOT NULL,
                sale_time TEXT NOT NULL DEFAULT '',
                product TEXT NOT NULL,
                qty REAL NOT NULL,
                unit TEXT NOT NULL DEFAULT 'szt.',
                price_gr INTEGER NOT NULL,
                total_gr INTEGER NOT NULL,
                payment TEXT NOT NULL,
                created_at TEXT NOT NULL,
                uid TEXT
            );
            CREATE INDEX IF NOT EXISTS idx_sales_date ON sales(sale_date);
            CREATE TABLE IF NOT EXISTS settings(
                key TEXT PRIMARY KEY,
                value TEXT
            );
        """)
        self.con.execute(
            "INSERT OR IGNORE INTO settings(key, value) VALUES('schema_version', '1')")
        # stały identyfikator każdej sprzedaży (potrzebny do importu z telefonu)
        cols = [r[1] for r in self.con.execute("PRAGMA table_info(sales)")]
        if "uid" not in cols:
            self.con.execute("ALTER TABLE sales ADD COLUMN uid TEXT")
        self.con.execute("UPDATE sales SET uid = lower(hex(randomblob(16))) "
                         "WHERE uid IS NULL OR uid = ''")
        self.con.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_sales_uid ON sales(uid)")
        self.con.commit()

    def close(self):
        try:
            self.con.close()
        except sqlite3.Error:
            pass

    # --- ustawienia ---
    def get_setting(self, key, default=""):
        r = self.con.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        return r[0] if r and r[0] is not None else default

    def set_setting(self, key, value):
        self.con.execute("INSERT OR REPLACE INTO settings(key, value) VALUES(?, ?)",
                         (key, value))
        self.con.commit()

    # --- produkty ---
    def products(self):
        rows = self.con.execute("SELECT * FROM products").fetchall()
        return sorted(rows, key=lambda r: pl_key(r["name"]))

    def product_by_name(self, name):
        return self.con.execute("SELECT * FROM products WHERE name=?",
                                (name.strip(),)).fetchone()

    def product_by_id(self, pid):
        return self.con.execute("SELECT * FROM products WHERE id=?", (pid,)).fetchone()

    def add_product(self, name, price_gr, unit, active=1):
        self.con.execute("INSERT INTO products(name, price_gr, unit, active) VALUES(?,?,?,?)",
                         (name.strip(), int(price_gr), unit, int(active)))
        self.con.commit()

    def ensure_product(self, name, price_gr, unit):
        """Dodaje produkt, jeśli go nie ma. Zwraca True, gdy dodano."""
        if self.product_by_name(name):
            return False
        self.add_product(name, price_gr, unit)
        return True

    def update_product(self, pid, name, price_gr, unit, active):
        self.con.execute("UPDATE products SET name=?, price_gr=?, unit=?, active=? WHERE id=?",
                         (name.strip(), int(price_gr), unit, int(active), pid))
        self.con.commit()

    def delete_product(self, pid):
        self.con.execute("DELETE FROM products WHERE id=?", (pid,))
        self.con.commit()

    def count_sales_with_product(self, name):
        return self.con.execute("SELECT COUNT(*) FROM sales WHERE product=?",
                                (name,)).fetchone()[0]

    def rename_in_sales(self, old, new):
        self.con.execute("UPDATE sales SET product=? WHERE product=?", (new, old))
        self.con.commit()

    # --- sprzedaż ---
    def add_sale(self, day, time_s, product, qty, unit, price_gr, total_gr, payment=""):
        cur = self.con.execute(
            "INSERT INTO sales(sale_date, sale_time, product, qty, unit, price_gr, "
            "total_gr, payment, created_at, uid) VALUES(?,?,?,?,?,?,?,?,?,?)",
            (day.isoformat(), time_s, product, float(qty), unit, int(price_gr),
             int(total_gr), payment, dt.datetime.now().isoformat(timespec="seconds"),
             uuid.uuid4().hex))
        self.con.commit()
        return cur.lastrowid

    def update_sale(self, sid, day, product, qty, unit, price_gr, total_gr):
        self.con.execute(
            "UPDATE sales SET sale_date=?, product=?, qty=?, unit=?, price_gr=?, "
            "total_gr=? WHERE id=?",
            (day.isoformat(), product, float(qty), unit, int(price_gr), int(total_gr), sid))
        self.con.commit()

    def delete_sale(self, sid):
        self.con.execute("DELETE FROM sales WHERE id=?", (sid,))
        self.con.commit()

    def get_sale(self, sid):
        return self.con.execute("SELECT * FROM sales WHERE id=?", (sid,)).fetchone()

    def sales_between(self, start, end):
        return self.con.execute(
            "SELECT * FROM sales WHERE sale_date >= ? AND sale_date < ? "
            "ORDER BY sale_date, sale_time, id",
            (start.isoformat(), end.isoformat())).fetchall()

    def total_between(self, start, end):
        return self.con.execute(
            "SELECT COALESCE(SUM(total_gr), 0) FROM sales "
            "WHERE sale_date >= ? AND sale_date < ?",
            (start.isoformat(), end.isoformat())).fetchone()[0]

    def prev_trading_day(self, day):
        r = self.con.execute("SELECT MAX(sale_date) FROM sales WHERE sale_date < ?",
                             (day.isoformat(),)).fetchone()[0]
        return parse_iso(r) if r else None

    def monthly_totals(self, year):
        res = [0] * 12
        rows = self.con.execute(
            "SELECT CAST(substr(sale_date, 6, 2) AS INTEGER) AS m, SUM(total_gr) "
            "FROM sales WHERE sale_date >= ? AND sale_date < ? GROUP BY m",
            ("%04d-01-01" % year, "%04d-01-01" % (year + 1))).fetchall()
        for m, total in rows:
            if 1 <= m <= 12:
                res[m - 1] = total or 0
        return res

    # --- import z telefonu ---
    def import_transfer(self, data):
        """Wczytuje plik z aplikacji na Androida. Zwraca słownik z liczbami zmian.

        Każda sprzedaż ma stały identyfikator (uid): nowe są dodawane, zmienione na telefonie
        poprawiane, a usunięte na telefonie - usuwane. Ten sam plik można wczytać wiele razy.
        """
        if not isinstance(data, dict) or data.get("format") != "stoisko-eksport":
            raise ValueError("To nie jest plik z aplikacji Stoisko na telefon.")
        if int(data.get("version", 1)) > 1:
            raise ValueError("Plik pochodzi z nowszej wersji aplikacji - zaktualizuj program.")
        res = {"added": 0, "updated": 0, "deleted": 0, "products": 0, "skipped": 0}
        c = self.con
        try:
            for p in data.get("products", []):
                name = " ".join(str(p.get("name", "")).split())
                if name and c.execute("SELECT 1 FROM products WHERE name=?",
                                      (name,)).fetchone() is None:
                    c.execute("INSERT INTO products(name, price_gr, unit, active) VALUES(?,?,?,?)",
                              (name, int(p.get("price_gr", 0)), p.get("unit") or "szt.",
                               1 if p.get("active", 1) else 0))
                    res["products"] += 1
            for s in data.get("sales", []):
                uid = str(s.get("uid") or "").strip()
                try:
                    vals = (parse_iso(s["sale_date"]).isoformat(), str(s.get("sale_time") or ""),
                            " ".join(str(s["product"]).split()), float(s["qty"]),
                            str(s.get("unit") or "szt."), int(s["price_gr"]), int(s["total_gr"]),
                            str(s.get("payment") or ""))
                except (KeyError, TypeError, ValueError):
                    res["skipped"] += 1
                    continue
                if not uid or not vals[2]:
                    res["skipped"] += 1
                    continue
                row = c.execute("SELECT sale_date, sale_time, product, qty, unit, price_gr, "
                                "total_gr, payment FROM sales WHERE uid=?", (uid,)).fetchone()
                if row is None:
                    c.execute("INSERT INTO sales(sale_date, sale_time, product, qty, unit, "
                              "price_gr, total_gr, payment, created_at, uid) "
                              "VALUES(?,?,?,?,?,?,?,?,?,?)",
                              vals + (str(s.get("created_at") or
                                          dt.datetime.now().isoformat(timespec="seconds")), uid))
                    res["added"] += 1
                elif tuple(row) != vals:
                    c.execute("UPDATE sales SET sale_date=?, sale_time=?, product=?, qty=?, "
                              "unit=?, price_gr=?, total_gr=?, payment=? WHERE uid=?",
                              vals + (uid,))
                    res["updated"] += 1
            for uid in data.get("deleted", []):
                res["deleted"] += c.execute("DELETE FROM sales WHERE uid=?",
                                            (str(uid),)).rowcount
            stall = " ".join(str(data.get("stall_name") or "").split())
            if stall and not self.get_setting("stall_name", ""):
                c.execute("INSERT OR REPLACE INTO settings(key, value) VALUES('stall_name', ?)",
                          (stall,))
            c.commit()
        except Exception:
            c.rollback()
            raise
        return res

    # --- kopie zapasowe ---
    def backup_to(self, path):
        dest = sqlite3.connect(path)
        try:
            self.con.backup(dest)
        finally:
            dest.close()

    def restore_from(self, path):
        src = sqlite3.connect(path)
        try:
            src.backup(self.con)
        finally:
            src.close()
        self._init_schema()


def inspect_backup(path):
    """Sprawdza plik kopii. Zwraca (liczba_sprzedaży, ostatnia_data) albo None."""
    try:
        con = sqlite3.connect(path)
        try:
            n, last = con.execute("SELECT COUNT(*), MAX(sale_date) FROM sales").fetchone()
        finally:
            con.close()
        return n, last
    except sqlite3.Error:
        return None


# --------------------------------------------------------------------------
# Raporty
# --------------------------------------------------------------------------

class Report(object):
    def __init__(self, mode, start, end):
        self.mode = mode
        self.start = start
        self.end = end
        self.kind_title = {"day": "Raport dzienny", "month": "Raport miesięczny",
                           "year": "Raport roczny"}[mode]
        self.period_label = period_label(mode, start)
        self.total = 0
        self.count = 0
        self.stats = []          # [(etykieta, wartość)]
        self.comparisons = []    # [(etykieta, wtedy_grosze, teraz_grosze)]
        self.partial_note = ""
        self.chart = None
        self.tables = []         # [{title, columns, rows, total}]
        self.rows = []           # surowe sprzedaże (do CSV)


def build_report(db, mode, anchor, today=None):
    today = today or dt.date.today()
    start, end = period_bounds(mode, anchor)
    rows = db.sales_between(start, end)
    rep = Report(mode, start, end)
    rep.rows = rows

    total = sum(r["total_gr"] for r in rows)
    count = len(rows)
    rep.total = total
    rep.count = count

    prods = {}
    days = {}
    for r in rows:
        pd = prods.setdefault(r["product"], {"qty": 0.0, "total": 0, "count": 0,
                                              "unit": r["unit"]})
        pd["qty"] += r["qty"]
        pd["total"] += r["total_gr"]
        pd["count"] += 1
        dd = days.setdefault(r["sale_date"], {"total": 0, "count": 0})
        dd["total"] += r["total_gr"]
        dd["count"] += 1

    prod_sorted = sorted(prods.items(), key=lambda kv: (-kv[1]["total"], pl_key(kv[0])))

    # --- najważniejsze liczby ---
    stats = [("Liczba sprzedaży", str(count)),
             ("Średnia wartość sprzedaży",
              fmt_money(int(round(float(total) / count))) if count else "–")]
    if mode == "day":
        times = sorted(r["sale_time"] for r in rows if r["sale_time"])
        if times:
            stats.append(("Godziny sprzedaży", "%s – %s" % (times[0], times[-1])))
    else:
        nd = len(days)
        stats.append(("Dni handlowe", str(nd)))
        stats.append(("Średnio na dzień handlowy",
                      fmt_money(int(round(float(total) / nd))) if nd else "–"))
        if days:
            bd = max(days.items(), key=lambda kv: kv[1]["total"])
            stats.append(("Najlepszy dzień", "%s – %s" % (
                fmt_day_short(parse_iso(bd[0])), fmt_money(bd[1]["total"]))))
    if prod_sorted:
        stats.append(("Najlepszy produkt", prod_sorted[0][0]))

    # --- porównania ---
    comps = []
    if mode == "day":
        prev = db.prev_trading_day(start)
        if prev:
            comps.append(("Poprzedni dzień handlowy (%s %s)" % (
                WEEKDAYS[prev.weekday()], fmt_date(prev)),
                db.total_between(prev, prev + ONE_DAY), total))
        week = start - dt.timedelta(days=7)
        if week != prev:
            wt = db.total_between(week, week + ONE_DAY)
            if wt:
                comps.append(("Ten sam dzień tydzień wcześniej (%s)" % fmt_date(week),
                              wt, total))
    elif mode == "month":
        partial = start <= today < end
        cut = today.day if partial else None
        cur_cmp = db.total_between(start, today + ONE_DAY) if partial else total

        def span(s):
            e = add_months(s, 1)
            if cut:
                return s, min(s + dt.timedelta(days=cut), e)
            return s, e

        pm = add_months(start, -1)
        a, b = span(pm)
        comps.append(("Poprzedni miesiąc (%s)" % period_label("month", pm),
                      db.total_between(a, b), cur_cmp))
        ly = dt.date(start.year - 1, start.month, 1)
        a, b = span(ly)
        comps.append(("Ten sam miesiąc rok wcześniej (%s)" % period_label("month", ly),
                      db.total_between(a, b), cur_cmp))
        if partial:
            rep.partial_note = ("Miesiąc jeszcze trwa – porównania obejmują dni 1–%d "
                                "każdego miesiąca." % cut)
    else:
        y = start.year
        partial = start <= today < end
        if partial:
            cur_cmp = db.total_between(start, today + ONE_DAY)
            pe = safe_date(y - 1, today.month, today.day) + ONE_DAY
            rep.partial_note = ("Rok jeszcze trwa – porównanie obejmuje okres od 1 stycznia "
                                "do %s w obu latach." % today.strftime("%d.%m"))
        else:
            cur_cmp = total
            pe = dt.date(y, 1, 1)
        comps.append(("Poprzedni rok (%d)" % (y - 1),
                      db.total_between(dt.date(y - 1, 1, 1), pe), cur_cmp))
    rep.comparisons = comps

    # --- wykres ---
    if mode == "day":
        top = prod_sorted[:10]
        rep.chart = {"kind": "hbar",
                     "title": "Sprzedaż wg produktów" +
                              (" (10 najlepszych)" if len(prod_sorted) > 10 else ""),
                     "labels": [k for k, _ in top],
                     "values": [v["total"] for _, v in top]}
    elif mode == "month":
        nd = (end - start).days
        vals = [0] * nd
        for k, v in days.items():
            vals[(parse_iso(k) - start).days] = v["total"]
        rep.chart = {"kind": "bar", "title": "Utarg dzień po dniu",
                     "labels": [str(i + 1) for i in range(nd)],
                     "series": [("Utarg", vals, COL_MAIN)]}
    else:
        y = start.year
        cur_m = [0] * 12
        for k, v in days.items():
            cur_m[int(k[5:7]) - 1] += v["total"]
        prev_m = db.monthly_totals(y - 1)
        series = [(str(y), cur_m, COL_MAIN)]
        title = "Utarg miesięczny"
        if any(prev_m):
            series.insert(0, (str(y - 1), prev_m, COL_PREV))
            title += " – porównanie z rokiem %d" % (y - 1)
        rep.chart = {"kind": "bar", "title": title, "labels": MONTHS_SHORT,
                     "series": series}

    # --- tabele ---
    prod_table = {
        "title": "Produkty",
        "columns": [("Lp.", 4, "e"), ("Produkt", 30, "w"), ("Ilość", 11, "e"),
                    ("Sprzedaży", 9, "e"), ("Wartość", 12, "e"), ("Udział", 8, "e")],
        "rows": [[str(i + 1), name, fmt_qty(v["qty"], v["unit"]), str(v["count"]),
                  fmt_money(v["total"]),
                  fmt_pct(100.0 * v["total"] / total if total else 0)]
                 for i, (name, v) in enumerate(prod_sorted)],
        "total": ["", "Razem", "", str(count), fmt_money(total), fmt_pct(100.0)] if count else None,
    }

    if mode == "day":
        rep.tables.append(prod_table)
        rep.tables.append({
            "title": "Lista sprzedaży",
            "columns": [("Godz.", 6, "center"), ("Produkt", 34, "w"), ("Ilość", 12, "e"),
                        ("Cena", 12, "e"), ("Wartość", 13, "e")],
            "rows": [[r["sale_time"] or "–", r["product"], fmt_qty(r["qty"], r["unit"]),
                      fmt_money(r["price_gr"]), fmt_money(r["total_gr"])]
                     for r in rows],
            "total": ["", "Razem", "", "", fmt_money(total)] if count else None,
        })
    elif mode == "month":
        drows = []
        for k in sorted(days):
            v = days[k]
            d = parse_iso(k)
            drows.append([fmt_date(d), WEEKDAYS[d.weekday()], str(v["count"]),
                          fmt_money(v["total"])])
        rep.tables.append({
            "title": "Dzień po dniu",
            "columns": [("Data", 12, "w"), ("Dzień tygodnia", 16, "w"),
                        ("Sprzedaży", 10, "e"), ("Utarg", 14, "e")],
            "rows": drows,
            "total": ["Razem", "%d dni" % len(days), str(count),
                      fmt_money(total)] if count else None,
        })
        rep.tables.append(prod_table)
    else:
        y = start.year
        prev_m = db.monthly_totals(y - 1)
        m_days = [set() for _ in range(12)]
        m_cnt = [0] * 12
        m_tot = [0] * 12
        for k, v in days.items():
            mi = int(k[5:7]) - 1
            m_days[mi].add(k)
            m_cnt[mi] += v["count"]
            m_tot[mi] += v["total"]
        mrows = []
        for mi in range(12):
            future = (y == today.year and mi + 1 > today.month) or y > today.year
            if prev_m[mi] and not future:
                change = fmt_signed_pct((m_tot[mi] - prev_m[mi]) * 100.0 / prev_m[mi])
            else:
                change = "–"
            mrows.append([cap(MONTHS[mi]), str(len(m_days[mi])), str(m_cnt[mi]),
                          fmt_money(m_tot[mi]), fmt_money(prev_m[mi]), change])
        prev_total = sum(prev_m)
        rep.tables.append({
            "title": "Miesiąc po miesiącu",
            "columns": [("Miesiąc", 14, "w"), ("Dni handl.", 9, "e"), ("Sprzedaży", 10, "e"),
                        ("Utarg", 14, "e"), ("Rok %d" % (y - 1), 14, "e"), ("Zmiana", 9, "e")],
            "rows": mrows,
            "total": ["Razem", str(len(days)), str(count), fmt_money(total),
                      fmt_money(prev_total), "–"],
        })
        if days:
            bm = max(range(12), key=lambda i: m_tot[i])
            stats.insert(len(stats) - (1 if prod_sorted else 0),
                         ("Najlepszy miesiąc", "%s – %s" % (MONTHS[bm], fmt_money(m_tot[bm]))))
        rep.tables.append(prod_table)

    rep.stats = stats
    return rep


def report_filename(rep, ext):
    if rep.mode == "day":
        base = "Raport_dzienny_%s" % rep.start.isoformat()
    elif rep.mode == "month":
        base = "Raport_miesieczny_%s" % rep.start.strftime("%Y-%m")
    else:
        base = "Raport_roczny_%d" % rep.start.year
    return base + "." + ext


def export_csv(rep, path):
    with open(path, "w", newline="", encoding="cp1250", errors="replace") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(["Data", "Godzina", "Produkt", "Ilość", "Jednostka", "Cena", "Wartość"])
        for r in rep.rows:
            w.writerow([fmt_date(parse_iso(r["sale_date"])), r["sale_time"], r["product"],
                        fmt_qty(r["qty"]), r["unit"], fmt_dec_input(r["price_gr"]),
                        fmt_dec_input(r["total_gr"])])


# --------------------------------------------------------------------------
# Wykresy - wspólny kod dla okna programu i dla PDF
# --------------------------------------------------------------------------

def nice_step(maxv, n=4):
    if maxv <= 0:
        return 1.0
    raw = maxv / float(n)
    mag = 10 ** math.floor(math.log10(raw))
    for m in (1, 2, 2.5, 5, 10):
        if m * mag >= raw - 1e-12:
            return m * mag
    return 10 * mag


def fit_text(p, s, maxw, size, bold=False):
    if p.text_width(s, size, bold) <= maxw:
        return s
    while s and p.text_width(s + "…", size, bold) > maxw:
        s = s[:-1]
    return (s.rstrip() + "…") if s else ""


def draw_empty(p, x, y, w, h):
    p.text(x + w / 2.0, y + h / 2.0, "Brak sprzedaży w tym okresie", 12 * p.unit,
           COL_MUTED, "center")


def draw_bar_chart(p, x, y, w, h, labels, series):
    """Słupki pionowe; series = [(nazwa, wartości_w_groszach, kolor)]."""
    u = p.unit
    fs = 11 * u
    all_vals = [v for s in series for v in s[1]]
    maxv = max(all_vals) if all_vals else 0
    if maxv <= 0:
        draw_empty(p, x, y, w, h)
        return
    max_zl = maxv / 100.0
    step = nice_step(max_zl)
    nt = max(1, int(math.ceil(max_zl / step - 1e-9)))
    top = step * nt
    ticks = [fmt_axis(step * i) for i in range(nt + 1)]
    axis_w = max(p.text_width(t, fs) for t in ticks) + 8 * u
    legend_h = 22 * u if len(series) > 1 else 0
    px0, px1 = x + axis_w, x + w
    py0, py1 = y + legend_h + 18 * u, y + h - 20 * u
    pw, ph = px1 - px0, py1 - py0
    if pw < 40 * u or ph < 20 * u:
        return

    if len(series) > 1:
        lx = px0
        for name, _, col in series:
            p.rect(lx, y + 4 * u, 10 * u, 10 * u, col)
            p.text(lx + 14 * u, y + 9 * u, name, fs, COL_TEXT2, "w")
            lx += 14 * u + p.text_width(name, fs) + 18 * u

    for i in range(1, nt + 1):
        gy = py1 - ph * i / float(nt)
        p.line(px0, gy, px1, gy, COL_GRID, 1 * u)
    for i in range(nt + 1):
        p.text(px0 - 6 * u, py1 - ph * i / float(nt), ticks[i], fs, COL_MUTED, "e")

    n = len(labels)
    ns = len(series)
    band = pw / float(n)
    gap = 2 * u
    bw = max(1 * u, min((band * 0.75 - gap * (ns - 1)) / ns, 24 * u))
    gw = bw * ns + gap * (ns - 1)
    for i in range(n):
        gx = px0 + band * (i + 0.5) - gw / 2.0
        for j, (_, vals, col) in enumerate(series):
            v = vals[i]
            if v > 0:
                bh = ph * (v / 100.0) / top
                p.bar_top(gx + j * (bw + gap), py1 - bh, bw, bh, col, 4 * u)
    p.line(px0, py1, px1, py1, COL_AXIS, 1 * u)

    # podpis tylko przy najwyższym słupku bieżącego okresu
    last = series[-1][1]
    mi = max(range(n), key=lambda i: last[i])
    if last[mi] > 0:
        cx = px0 + band * (mi + 0.5) - gw / 2.0 + (ns - 1) * (bw + gap) + bw / 2.0
        bh = ph * (last[mi] / 100.0) / top
        txt = fmt_money(last[mi])
        tw = p.text_width(txt, fs, True)
        tx = min(max(cx, px0 + tw / 2.0), px1 - tw / 2.0)
        p.text(tx, py1 - bh - 9 * u, txt, fs, COL_TEXT, "center", True)

    lw = max(p.text_width(l, fs) for l in labels) + 6 * u
    k = 1
    while k * band < lw and k < n:
        k += 1
    for i in range(0, n, k):
        p.text(px0 + band * (i + 0.5), py1 + 11 * u, labels[i], fs, COL_MUTED, "center")


def draw_hbar_chart(p, x, y, w, h, labels, values, color):
    """Słupki poziome (ranking produktów)."""
    u = p.unit
    fs = 11 * u
    if not values or max(values) <= 0:
        draw_empty(p, x, y, w, h)
        return
    n = len(values)
    row = min(h / float(n), 30 * u)
    bh = min(row * 0.62, 18 * u)
    vtexts = [fmt_money(v) for v in values]
    vw = max(p.text_width(t, fs) for t in vtexts) + 10 * u
    lw = min(max(p.text_width(l, fs) for l in labels) + 10 * u, w * 0.38)
    bx0 = x + lw
    bmax = max(w - lw - vw, 10 * u)
    maxv = float(max(values))
    for i in range(n):
        cy = y + row * (i + 0.5)
        p.text(x, cy, fit_text(p, labels[i], lw - 10 * u, fs), fs, COL_TEXT2, "w")
        length = max(bmax * values[i] / maxv, 2 * u)
        p.bar_right(bx0, cy - bh / 2.0, length, bh, color, 4 * u)
        p.text(bx0 + length + 6 * u, cy, vtexts[i], fs, COL_TEXT, "w")
    p.line(bx0, y, bx0, y + row * n, COL_AXIS, 1 * u)


def draw_chart_spec(p, spec, x, y, w, h):
    if not spec:
        return
    fs = 12 * p.unit
    p.text(x, y + fs * 0.6, spec["title"], fs * 1.05, COL_TEXT, "w", True)
    top = y + fs * 2.0
    if spec["kind"] == "hbar":
        draw_hbar_chart(p, x, top, w, h - (top - y), spec["labels"], spec["values"], COL_MAIN)
    else:
        draw_bar_chart(p, x, top, w, h - (top - y), spec["labels"], spec["series"])


class CanvasPainter(object):
    """Rysowanie na tk.Canvas (współrzędne w pikselach)."""

    def __init__(self, canvas, unit, family, cache):
        self.c = canvas
        self.unit = unit
        self.family = family
        self.cache = cache          # czcionki i końce słupków

    def _font(self, size, bold):
        key = (max(6, int(round(size))), bool(bold))
        f = self.cache.get(key)
        if f is None:
            f = tkfont.Font(root=self.c, family=self.family, size=-key[0],
                            weight="bold" if bold else "normal")
            self.cache[key] = f
        return f

    def text_width(self, s, size, bold=False):
        return self._font(size, bold).measure(s)

    def text(self, x, y, s, size, color=None, anchor="w", bold=False):
        self.c.create_text(x, y, text=s, anchor=anchor, font=self._font(size, bold),
                           fill=color or COL_TEXT)

    def rect(self, x, y, w, h, fill):
        self.c.create_rectangle(x, y, x + w, y + h, fill=fill, outline="", width=0)

    def line(self, x1, y1, x2, y2, color, width=1):
        self.c.create_line(x1, y1, x2, y2, fill=color, width=max(1, int(round(width))))

    def _cap(self, w, h, radii, fill):
        """Zaokrąglony koniec słupka jako mały, gładki obrazek."""
        key = ("cap", w, h, radii, fill)
        if key not in self.cache:
            self.cache[key] = Picture(w, h, COL_SHEET).fill(round_rect(0, 0, w, h, radii),
                                                            fill).photo(self.c)
        return self.cache[key]

    def bar_top(self, x, y, w, h, fill, r):
        x, w, bottom, y = (int(round(v)) for v in (x, w, y + h, y))
        r = min(r, w / 2.0, bottom - y)
        if r < 1.5:
            self.rect(x, y, max(w, 1), max(bottom - y, 1), fill)
            return
        n = int(math.ceil(r))
        self.rect(x, y + n, w, bottom - y - n, fill)
        self.c.create_image(x, y, anchor="nw", image=self._cap(w, n, (r, r, 0, 0), fill))

    def bar_right(self, x, y, w, h, fill, r):
        x, w, y, h = (int(round(v)) for v in (x, w, y, h))
        r = min(r, h / 2.0, w)
        if r < 1.5:
            self.rect(x, y, max(w, 1), max(h, 1), fill)
            return
        n = int(math.ceil(r))
        self.rect(x, y, w - n, h, fill)
        self.c.create_image(x + w - n, y, anchor="nw",
                            image=self._cap(n, h, (0, r, r, 0), fill))


# --------------------------------------------------------------------------
# Prosty generator PDF (bez dodatkowych bibliotek), z polskimi znakami
# --------------------------------------------------------------------------

_HELV = [278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278,
         556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 278, 278, 584, 584, 584, 556,
         1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778,
         667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278, 469, 556,
         333, 556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556,
         556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584]
_HELVB = [278, 333, 474, 556, 556, 889, 722, 238, 333, 333, 389, 584, 278, 333, 278, 278,
          556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 333, 333, 584, 584, 584, 611,
          975, 722, 722, 722, 722, 667, 611, 778, 722, 278, 556, 722, 611, 833, 722, 778,
          667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 333, 278, 333, 584, 556,
          333, 556, 611, 556, 611, 556, 333, 611, 611, 278, 278, 556, 278, 889, 611, 611,
          611, 611, 389, 556, 333, 611, 556, 778, 556, 556, 500, 389, 280, 389, 584]

# polskie litery: znak -> (nazwa glifu, litera bazowa do szerokości)
_PL_GLYPHS = {
    "ą": ("aogonek", "a"), "ć": ("cacute", "c"), "ę": ("eogonek", "e"),
    "ł": ("lslash", None), "ń": ("nacute", "n"), "ó": ("oacute", "o"),
    "ś": ("sacute", "s"), "ź": ("zacute", "z"), "ż": ("zdotaccent", "z"),
    "Ą": ("Aogonek", "A"), "Ć": ("Cacute", "C"), "Ę": ("Eogonek", "E"),
    "Ł": ("Lslash", None), "Ń": ("Nacute", "N"), "Ó": ("Oacute", "O"),
    "Ś": ("Sacute", "S"), "Ź": ("Zacute", "Z"), "Ż": ("Zdotaccent", "Z"),
}


def _width_table(base, lslash, lslash_cap):
    t = dict((chr(32 + i), w) for i, w in enumerate(base))
    for ch, (_, b) in _PL_GLYPHS.items():
        if b:
            t[ch] = t[b]
    t["ł"] = lslash
    t["Ł"] = lslash_cap
    t["–"] = 556
    t["…"] = 1000
    t["·"] = 278
    t["\u00a0"] = 278
    return t


_W_REG = _width_table(_HELV, 222, 556)
_W_BOLD = _width_table(_HELVB, 278, 611)

_DIFFS = b" ".join(b"%d /%s" % (ch.encode("cp1250")[0], name.encode("ascii"))
                   for ch, (name, _) in sorted(_PL_GLYPHS.items(),
                                               key=lambda kv: kv[0].encode("cp1250")[0]))


def _rgb(hex_color):
    h = hex_color.lstrip("#")
    return tuple(int(h[i:i + 2], 16) / 255.0 for i in (0, 2, 4))


def _pdf_str(s):
    b = str(s).replace("\r", " ").replace("\n", " ").encode("cp1250", "replace")
    return b.replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)")


class PdfDoc(object):
    W = 595.28
    H = 841.89
    TOP = 40.0
    BOTTOM = 44.0
    K = 0.5523

    def __init__(self, title=""):
        self.title = title
        self.footer_left = ""
        self.pages = []
        self.new_page()

    def new_page(self):
        self.cur = []
        self.pages.append(self.cur)

    def ensure(self, y, needed):
        """Zwraca y; jeśli brakuje miejsca na stronie - zaczyna nową."""
        if y + needed > self.H - self.BOTTOM:
            self.new_page()
            return self.TOP
        return y

    @staticmethod
    def text_width(s, size, bold=False):
        t = _W_BOLD if bold else _W_REG
        return sum(t.get(ch, 556) for ch in str(s)) * size / 1000.0

    def text(self, x, y, s, size=10, color=None, anchor="w", bold=False):
        color = color or COL_TEXT
        s = "" if s is None else str(s)
        if not s:
            return
        w = self.text_width(s, size, bold)
        if anchor == "e":
            x -= w
        elif anchor == "center":
            x -= w / 2.0
        r, g, b = _rgb(color)
        self.cur.append(b"BT /%s %.2f Tf %.3f %.3f %.3f rg %.2f %.2f Td (%s) Tj ET\n" % (
            b"F2" if bold else b"F1", size, r, g, b, x, self.H - (y + size * 0.35),
            _pdf_str(s)))

    def rect(self, x, y, w, h, fill):
        r, g, b = _rgb(fill)
        self.cur.append(b"%.3f %.3f %.3f rg %.2f %.2f %.2f %.2f re f\n" % (
            r, g, b, x, self.H - y - h, w, h))

    def line(self, x1, y1, x2, y2, color, width=0.5):
        r, g, b = _rgb(color)
        self.cur.append(b"%.3f %.3f %.3f RG %.2f w %.2f %.2f m %.2f %.2f l S\n" % (
            r, g, b, width, x1, self.H - y1, x2, self.H - y2))

    def poly(self, points, fill):
        r, g, b = _rgb(fill)
        ops = [b"%.3f %.3f %.3f rg" % (r, g, b)]
        for i, (px, py) in enumerate(points):
            ops.append(b"%.2f %.2f %s" % (px, self.H - py, b"m" if i == 0 else b"l"))
        ops.append(b"h f\n")
        self.cur.append(b" ".join(ops))

    def round_top(self, x, y, w, h, r, fill):
        k = self.K
        cr, cg, cb = _rgb(fill)
        bottom, top = self.H - (y + h), self.H - y
        x0, x1 = x, x + w
        self.cur.append(
            b"%.3f %.3f %.3f rg %.2f %.2f m %.2f %.2f l "
            b"%.2f %.2f %.2f %.2f %.2f %.2f c %.2f %.2f l "
            b"%.2f %.2f %.2f %.2f %.2f %.2f c %.2f %.2f l h f\n" % (
                cr, cg, cb, x0, bottom, x0, top - r,
                x0, top - r + k * r, x0 + r - k * r, top, x0 + r, top, x1 - r, top,
                x1 - r + k * r, top, x1, top - r + k * r, x1, top - r, x1, bottom))

    def round_right(self, x, y, w, h, r, fill):
        k = self.K
        cr, cg, cb = _rgb(fill)
        bottom, top = self.H - (y + h), self.H - y
        left, right = x, x + w
        self.cur.append(
            b"%.3f %.3f %.3f rg %.2f %.2f m %.2f %.2f l "
            b"%.2f %.2f %.2f %.2f %.2f %.2f c %.2f %.2f l "
            b"%.2f %.2f %.2f %.2f %.2f %.2f c %.2f %.2f l h f\n" % (
                cr, cg, cb, left, bottom, right - r, bottom,
                right - r + k * r, bottom, right, bottom + r - k * r, right, bottom + r,
                right, top - r,
                right, top - r + k * r, right - r + k * r, top, right - r, top, left, top))

    def _font_obj(self, base):
        return (b"<< /Type /Font /Subtype /Type1 /BaseFont /" + base +
                b" /Encoding << /Type /Encoding /BaseEncoding /WinAnsiEncoding"
                b" /Differences [" + _DIFFS + b"] >> >>")

    def save(self, path):
        n = len(self.pages)
        for i, page in enumerate(self.pages):
            self.cur = page
            y = self.H - 22
            self.line(40, y - 10, self.W - 40, y - 10, COL_GRID, 0.6)
            self.text(40, y, self.footer_left, 7.5, COL_MUTED)
            self.text(self.W - 40, y, "Strona %d z %d" % (i + 1, n), 7.5, COL_MUTED, "e")

        objs = [None] * (5 + 2 * n)
        kids = b" ".join(b"%d 0 R" % (6 + 2 * i) for i in range(n))
        objs[0] = b"<< /Type /Catalog /Pages 2 0 R >>"
        objs[1] = b"<< /Type /Pages /Kids [" + kids + b"] /Count %d >>" % n
        objs[2] = self._font_obj(b"Helvetica")
        objs[3] = self._font_obj(b"Helvetica-Bold")
        title_hex = ("\ufeff" + self.title).encode("utf-16-be").hex().encode("ascii")
        objs[4] = (b"<< /Title <" + title_hex + b"> /Producer (Stoisko " +
                   VERSION.encode("ascii") + b") /CreationDate (D:" +
                   dt.datetime.now().strftime("%Y%m%d%H%M%S").encode("ascii") + b") >>")
        for i, page in enumerate(self.pages):
            data = zlib.compress(b"".join(page))
            objs[5 + 2 * i] = (
                b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %.2f %.2f] "
                b"/Resources << /Font << /F1 3 0 R /F2 4 0 R >> >> /Contents %d 0 R >>" % (
                    self.W, self.H, 7 + 2 * i))
            objs[6 + 2 * i] = (b"<< /Length %d /Filter /FlateDecode >>\nstream\n" % len(data) +
                               data + b"\nendstream")

        out = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
        offsets = []
        for i, body in enumerate(objs):
            offsets.append(len(out))
            out += b"%d 0 obj\n" % (i + 1) + body + b"\nendobj\n"
        xref = len(out)
        out += b"xref\n0 %d\n0000000000 65535 f \n" % (len(objs) + 1)
        for off in offsets:
            out += b"%010d 00000 n \n" % off
        out += (b"trailer\n<< /Size %d /Root 1 0 R /Info 5 0 R >>\nstartxref\n%d\n%%%%EOF\n" %
                (len(objs) + 1, xref))
        with open(path, "wb") as f:
            f.write(bytes(out))


class PdfPainter(object):
    """Ten sam interfejs co CanvasPainter, ale rysuje w PDF (jednostka: punkty)."""
    unit = 0.75

    def __init__(self, doc):
        self.doc = doc

    def text_width(self, s, size, bold=False):
        return self.doc.text_width(s, size, bold)

    def text(self, x, y, s, size, color=None, anchor="w", bold=False):
        self.doc.text(x, y, s, size, color, anchor, bold)

    def rect(self, x, y, w, h, fill):
        self.doc.rect(x, y, w, h, fill)

    def line(self, x1, y1, x2, y2, color, width=1):
        self.doc.line(x1, y1, x2, y2, color, width * 0.6)

    def bar_top(self, x, y, w, h, fill, r):
        r = min(r, w / 2.0, h)
        if r < 0.8:
            self.doc.rect(x, y, w, h, fill)
        else:
            self.doc.round_top(x, y, w, h, r, fill)

    def bar_right(self, x, y, w, h, fill, r):
        r = min(r, h / 2.0, w)
        if r < 0.8:
            self.doc.rect(x, y, w, h, fill)
        else:
            self.doc.round_right(x, y, w, h, r, fill)


def _pdf_heading(doc, x, y, text, needed=40):
    y = doc.ensure(y, needed)
    doc.text(x, y + 6, text, 11, COL_TEXT, "w", True)
    return y + 20


def _pdf_cell(doc, x, y, w, h, text, align, size, color, bold):
    s = fit_text(doc, text, w - 8, size, bold)
    cy = y + h / 2.0
    if align == "e":
        doc.text(x + w - 4, cy, s, size, color, "e", bold)
    elif align == "center":
        doc.text(x + w / 2.0, cy, s, size, color, "center", bold)
    else:
        doc.text(x + 4, cy, s, size, color, "w", bold)


def _pdf_table(doc, x, y, w, tb):
    hh, rh, fs = 17.0, 14.5, 8.3
    cols = tb["columns"]
    tw = float(sum(c[1] for c in cols))
    widths = [w * c[1] / tw for c in cols]
    limit = doc.H - doc.BOTTOM

    def header(y, cont):
        doc.text(x, y + 6, tb["title"] + (" (cd.)" if cont else ""), 11, COL_TEXT, "w", True)
        y += 16
        doc.rect(x, y, w, hh, COL_HEAD)
        cx = x
        for (name, _, al), cw in zip(cols, widths):
            _pdf_cell(doc, cx, y, cw, hh, name, al, fs, COL_TEXT2, True)
            cx += cw
        return y + hh

    def row_cells(y, values, bold):
        cx = x
        for (_, _, al), cw, val in zip(cols, widths, values):
            _pdf_cell(doc, cx, y, cw, rh, val, al, fs, COL_TEXT, bold)
            cx += cw

    y = doc.ensure(y, 16 + hh + rh * 3)
    y = header(y, False)
    if not tb["rows"]:
        doc.text(x + 4, y + rh / 2.0, "Brak danych", fs, COL_MUTED)
        y += rh
    last = len(tb["rows"]) - 1
    for i, values in enumerate(tb["rows"]):
        # ostatni wiersz przenosimy razem z podsumowaniem, żeby "Razem" nie zostało samo
        need = rh + (rh + 1 if (i == last and tb.get("total")) else 0)
        if y + need > limit:
            doc.new_page()
            y = header(doc.TOP, True)
        if i % 2 == 1:
            doc.rect(x, y, w, rh, COL_ZEBRA)
        row_cells(y, values, False)
        y += rh
    if tb.get("total"):
        if y + rh + 2 > limit:
            doc.new_page()
            y = header(doc.TOP, True)
        doc.line(x, y, x + w, y, COL_AXIS, 0.8)
        row_cells(y + 1, tb["total"], True)
        y += rh + 1
    return y + 18


def _draw_triangle(doc, x, cy, direction, size=7.0):
    if direction == "up":
        doc.poly([(x, cy + size / 2), (x + size, cy + size / 2), (x + size / 2, cy - size / 2)],
                 COL_GOOD)
    elif direction == "down":
        doc.poly([(x, cy - size / 2), (x + size, cy - size / 2), (x + size / 2, cy + size / 2)],
                 COL_BAD)
    else:
        doc.rect(x + 1, cy - size / 2 + 1, size - 2, size - 2, COL_MUTED)


def render_report_pdf(rep, stall, path):
    doc = PdfDoc(title="%s – %s" % (rep.kind_title, rep.period_label))
    doc.footer_left = "%s · %s · wygenerowano %s" % (
        stall, rep.kind_title, dt.datetime.now().strftime("%d.%m.%Y, %H:%M"))
    p = PdfPainter(doc)
    M = 40.0
    W = doc.W - 2 * M
    y = M

    doc.text(M, y + 8, stall, 16, COL_TEXT, "w", True)
    doc.text(M + W, y + 8, rep.kind_title, 10, COL_TEXT2, "e")
    y += 24
    doc.text(M, y + 6, cap(rep.period_label), 12, COL_TEXT2)
    y += 18
    doc.line(M, y, M + W, y, COL_AXIS, 0.8)
    y += 20

    # utarg + najważniejsze liczby
    doc.text(M, y, "Utarg", 9, COL_TEXT2)
    doc.text(M, y + 22, fmt_money(rep.total), 22, COL_TEXT, "w", True)
    gx = M + 200
    ncol = 2
    cw = (W - 200) / ncol
    rowh = 28
    for i, (label, value) in enumerate(rep.stats):
        cx = gx + (i % ncol) * cw
        cy = y + (i // ncol) * rowh
        doc.text(cx, cy, label, 8, COL_MUTED)
        size = 10.5
        while size > 7 and doc.text_width(value, size, True) > cw - 8:
            size -= 0.5
        doc.text(cx, cy + 12, fit_text(doc, value, cw - 8, size, True), size, COL_TEXT,
                 "w", True)
    y += max(44, ((len(rep.stats) + ncol - 1) // ncol) * rowh) + 10

    # porównania
    if rep.comparisons:
        y = _pdf_heading(doc, M, y, "Porównanie", 30 + 18 * len(rep.comparisons))
        for label, prev, cur in rep.comparisons:
            doc.text(M, y, fit_text(doc, label, 250, 9.5), 9.5, COL_TEXT)
            if prev > 0:
                doc.text(M + 255, y, "wtedy: " + fmt_money(prev), 9, COL_TEXT2)
                direction, pct_s, diff_s = change_parts(prev, cur)
                _draw_triangle(doc, M + 375, y, direction)
                doc.text(M + 387, y, "%s  (%s)" % (pct_s, diff_s), 9.5, COL_TEXT, "w", True)
            else:
                doc.text(M + 255, y, "brak sprzedaży w tamtym okresie", 9, COL_MUTED)
            y += 18
        if rep.partial_note:
            doc.text(M, y, rep.partial_note, 8, COL_MUTED)
            y += 14
        y += 8

    # wykres
    if rep.chart:
        ch = 215.0
        y = doc.ensure(y, ch + 20)
        doc.rect(M, y, W, ch, COL_SURFACE)
        draw_chart_spec(p, rep.chart, M + 8, y + 6, W - 16, ch - 10)
        y += ch + 20

    for tb in rep.tables:
        y = _pdf_table(doc, M, y, W, tb)

    doc.save(path)


# --------------------------------------------------------------------------
# Raport w formacie Word (.docx) - bez dodatkowych bibliotek
# --------------------------------------------------------------------------

DOCX_PAGE_W, DOCX_PAGE_H, DOCX_MARGIN = 11906, 16838, 1134   # A4, marginesy 2 cm (twipy)
DOCX_TEXT_W = DOCX_PAGE_W - 2 * DOCX_MARGIN
_EMU_PER_TWIP = 635
_XML_BAD = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f]")
_DOCX_NS = ('xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" '
            'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships" '
            'xmlns:wp="http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing" '
            'xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" '
            'xmlns:c="http://schemas.openxmlformats.org/drawingml/2006/chart"')
_XML_HEAD = '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'


def _x(s):
    s = _XML_BAD.sub("", "" if s is None else str(s))
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            .replace('"', "&quot;"))


def _hx(color):
    return color.lstrip("#").upper()


def _w_run(text, size=None, bold=False, color=None):
    props = ""
    if bold:
        props += "<w:b/><w:bCs/>"
    if color:
        props += '<w:color w:val="%s"/>' % _hx(color)
    if size:
        props += '<w:sz w:val="%d"/><w:szCs w:val="%d"/>' % (round(size * 2), round(size * 2))
    rpr = "<w:rPr>%s</w:rPr>" % props if props else ""
    return '<w:r>%s<w:t xml:space="preserve">%s</w:t></w:r>' % (rpr, _x(text))


def _w_para(runs, align=None, before=0, after=0, keep_next=False, border_color=None, tabs=None):
    ppr = ""
    if keep_next:
        ppr += "<w:keepNext/>"
    if border_color:
        ppr += ('<w:pBdr><w:bottom w:val="single" w:sz="6" w:space="4" w:color="%s"/></w:pBdr>'
                % _hx(border_color))
    if tabs:
        ppr += "<w:tabs>%s</w:tabs>" % "".join('<w:tab w:val="%s" w:pos="%d"/>' % t for t in tabs)
    ppr += '<w:spacing w:before="%d" w:after="%d"/>' % (before, after)
    if align:
        ppr += '<w:jc w:val="%s"/>' % align
    return "<w:p><w:pPr>%s</w:pPr>%s</w:p>" % (ppr, "".join(runs))


def _w_cell(paras, width, shade=None, top_border=None):
    tcpr = '<w:tcW w:w="%d" w:type="dxa"/>' % width
    if top_border:
        tcpr += ('<w:tcBorders><w:top w:val="single" w:sz="8" w:space="0" w:color="%s"/>'
                 '</w:tcBorders>' % _hx(top_border))
    if shade:
        tcpr += '<w:shd w:val="clear" w:color="auto" w:fill="%s"/>' % _hx(shade)
    tcpr += '<w:vAlign w:val="center"/>'
    return "<w:tc><w:tcPr>%s</w:tcPr>%s</w:tc>" % (tcpr, "".join(paras))


def _w_row(cells, header=False):
    return "<w:tr><w:trPr><w:cantSplit/>%s</w:trPr>%s</w:tr>" % (
        "<w:tblHeader/>" if header else "", "".join(cells))


def _w_table(widths, rows, bottom_line=True):
    borders = ('<w:tblBorders><w:bottom w:val="single" w:sz="6" w:space="0" w:color="%s"/>'
               '</w:tblBorders>' % _hx(COL_AXIS)) if bottom_line else ""
    tblpr = ('<w:tblPr><w:tblW w:w="%d" w:type="dxa"/>%s<w:tblLayout w:type="fixed"/>'
             '<w:tblCellMar><w:left w:w="85" w:type="dxa"/><w:right w:w="85" w:type="dxa"/>'
             '</w:tblCellMar></w:tblPr>' % (sum(widths), borders))
    grid = "".join('<w:gridCol w:w="%d"/>' % w for w in widths)
    return "<w:tbl>%s<w:tblGrid>%s</w:tblGrid>%s</w:tbl>" % (tblpr, grid, "".join(rows))


def _w_heading(text):
    return _w_para([_w_run(text, 12, True, COL_TEXT)], before=280, after=100, keep_next=True)


_W_ALIGN = {"w": "left", "e": "right", "center": "center"}


def _docx_table(tb):
    cols = tb["columns"]
    total_w = float(sum(c[1] for c in cols))
    widths = [int(DOCX_TEXT_W * c[1] / total_w) for c in cols]
    widths[-1] = DOCX_TEXT_W - sum(widths[:-1])
    aligns = [_W_ALIGN[c[2]] for c in cols]

    def cells(values, size, bold, color, shade=None, top=None):
        return [_w_cell([_w_para([_w_run(v, size, bold, color)], align=al, before=30, after=30)],
                        w, shade, top)
                for v, w, al in zip(values, widths, aligns)]

    rows = [_w_row(cells([c[0] for c in cols], 8.5, True, COL_TEXT2, COL_HEAD), header=True)]
    if not tb["rows"]:
        rows.append(_w_row(cells(["Brak danych"] + [""] * (len(cols) - 1), 9, False, COL_MUTED)))
    for i, values in enumerate(tb["rows"]):
        rows.append(_w_row(cells(values, 9, False, COL_TEXT, COL_ZEBRA if i % 2 else None)))
    if tb.get("total"):
        rows.append(_w_row(cells(tb["total"], 9, True, COL_TEXT, None, COL_AXIS)))
    return _w_heading(tb["title"]) + _w_table(widths, rows)


def _docx_chart_xml(spec):
    """Wykres Worda (można go potem zmieniać w Wordzie) z danymi zapisanymi w pliku."""
    if spec["kind"] == "hbar":
        labels = list(reversed(spec["labels"]))   # największy na górze
        series = [("Wartość", list(reversed(spec["values"])), COL_MAIN)]
        bar_dir, cat_pos, val_pos = "bar", "l", "b"
    else:
        labels = list(spec["labels"])
        series = spec["series"]
        bar_dir, cat_pos, val_pos = "col", "b", "l"
    cat = '<c:cat><c:strLit><c:ptCount val="%d"/>%s</c:strLit></c:cat>' % (
        len(labels), "".join('<c:pt idx="%d"><c:v>%s</c:v></c:pt>' % (i, _x(l))
                             for i, l in enumerate(labels)))
    labels_xml = ""
    if spec["kind"] == "hbar":
        labels_xml = ('<c:dLbls><c:numFmt formatCode="#,##0.00 &quot;zł&quot;" sourceLinked="0"/>'
                      '<c:spPr><a:noFill/><a:ln><a:noFill/></a:ln></c:spPr>'
                      '<c:dLblPos val="outEnd"/><c:showLegendKey val="0"/><c:showVal val="1"/>'
                      '<c:showCatName val="0"/><c:showSerName val="0"/><c:showPercent val="0"/>'
                      '<c:showBubbleSize val="0"/></c:dLbls>')
    sers = ""
    for i, (name, vals, color) in enumerate(series):
        pts = "".join('<c:pt idx="%d"><c:v>%.2f</c:v></c:pt>' % (j, v / 100.0)
                      for j, v in enumerate(vals))
        sers += ('<c:ser><c:idx val="%d"/><c:order val="%d"/><c:tx><c:v>%s</c:v></c:tx>'
                 '<c:spPr><a:solidFill><a:srgbClr val="%s"/></a:solidFill></c:spPr>'
                 '<c:invertIfNegative val="0"/>%s%s<c:val><c:numLit><c:formatCode>#,##0.00'
                 '</c:formatCode><c:ptCount val="%d"/>%s</c:numLit></c:val></c:ser>') % (
            i, i, _x(name), _hx(color), labels_xml, cat, len(vals), pts)
    legend = ('<c:legend><c:legendPos val="t"/><c:overlay val="0"/></c:legend>'
              if len(series) > 1 else "")
    text_props = ('<c:txPr><a:bodyPr/><a:lstStyle/><a:p><a:pPr><a:defRPr sz="900">'
                  '<a:solidFill><a:srgbClr val="%s"/></a:solidFill></a:defRPr></a:pPr>'
                  '<a:endParaRPr lang="pl-PL"/></a:p></c:txPr>' % _hx(COL_TEXT2))
    no_line = "<c:spPr><a:ln><a:noFill/></a:ln></c:spPr>"
    grid = ("" if spec["kind"] == "hbar" else
            '<c:majorGridlines><c:spPr><a:ln w="6350"><a:solidFill><a:srgbClr val="%s"/>'
            '</a:solidFill></a:ln></c:spPr></c:majorGridlines>' % _hx(COL_GRID))
    return (_XML_HEAD +
            '<c:chartSpace xmlns:c="http://schemas.openxmlformats.org/drawingml/2006/chart" '
            'xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" '
            'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
            '<c:roundedCorners val="0"/><c:chart><c:autoTitleDeleted val="1"/><c:plotArea>'
            '<c:layout/><c:barChart><c:barDir val="%s"/><c:grouping val="clustered"/>'
            '<c:varyColors val="0"/>%s<c:gapWidth val="60"/><c:overlap val="-5"/>'
            '<c:axId val="50010"/><c:axId val="50020"/></c:barChart>'
            '<c:catAx><c:axId val="50010"/><c:scaling><c:orientation val="minMax"/></c:scaling>'
            '<c:delete val="0"/><c:axPos val="%s"/><c:numFmt formatCode="General" sourceLinked="0"/>'
            '<c:majorTickMark val="none"/><c:minorTickMark val="none"/><c:tickLblPos val="nextTo"/>'
            '<c:spPr><a:ln w="9525"><a:solidFill><a:srgbClr val="%s"/></a:solidFill></a:ln></c:spPr>'
            '<c:crossAx val="50020"/><c:crosses val="autoZero"/><c:auto val="1"/>'
            '<c:lblAlgn val="ctr"/><c:lblOffset val="100"/><c:noMultiLvlLbl val="0"/></c:catAx>'
            '<c:valAx><c:axId val="50020"/><c:scaling><c:orientation val="minMax"/></c:scaling>'
            '<c:delete val="%d"/><c:axPos val="%s"/>%s'
            '<c:numFmt formatCode="#,##0" sourceLinked="0"/><c:majorTickMark val="none"/>'
            '<c:minorTickMark val="none"/><c:tickLblPos val="nextTo"/>%s<c:crossAx val="50010"/>'
            '<c:crosses val="autoZero"/><c:crossBetween val="between"/></c:valAx></c:plotArea>'
            '%s<c:plotVisOnly val="1"/><c:dispBlanksAs val="gap"/></c:chart>'
            '<c:spPr><a:noFill/><a:ln><a:noFill/></a:ln></c:spPr>%s</c:chartSpace>') % (
        bar_dir, sers, cat_pos, _hx(COL_AXIS), 1 if spec["kind"] == "hbar" else 0, val_pos,
        grid, no_line, legend, text_props)


def _chart_has_data(spec):
    if not spec:
        return False
    if spec["kind"] == "hbar":
        return any(v > 0 for v in spec["values"])
    return any(v > 0 for s in spec["series"] for v in s[1])


def render_report_docx(rep, stall, path):
    """Zapisuje raport jako dokument Word (.docx)."""
    now = dt.datetime.now()
    body = []
    body.append(_w_para([_w_run(stall, 18, True, COL_TEXT)]))
    body.append(_w_para([_w_run("%s · %s" % (rep.kind_title, cap(rep.period_label)), 12, False,
                                COL_TEXT2)], after=240, border_color=COL_AXIS))
    body.append(_w_para([_w_run("Utarg", 9, False, COL_TEXT2)]))
    body.append(_w_para([_w_run(fmt_money(rep.total), 22, True, COL_TEXT)], after=160))

    # najważniejsze liczby: po dwie w wierszu
    half = DOCX_TEXT_W // 2
    stat_rows = []
    for i in range(0, len(rep.stats), 2):
        cells = []
        for label, value in rep.stats[i:i + 2]:
            cells.append(_w_cell([_w_para([_w_run(label, 8, False, COL_MUTED)], before=40),
                                  _w_para([_w_run(value, 10.5, True, COL_TEXT)], after=40)], half))
        if len(cells) == 1:
            cells.append(_w_cell([_w_para([])], DOCX_TEXT_W - half))
        stat_rows.append(_w_row(cells))
    if stat_rows:
        body.append(_w_table([half, DOCX_TEXT_W - half], stat_rows, bottom_line=False))

    # porównania
    if rep.comparisons:
        body.append(_w_heading("Porównanie"))
        widths = [int(DOCX_TEXT_W * 0.5), int(DOCX_TEXT_W * 0.22)]
        widths.append(DOCX_TEXT_W - sum(widths))
        rows = [_w_row([_w_cell([_w_para([_w_run(h, 8.5, True, COL_TEXT2)], align=al,
                                         before=30, after=30)], w, COL_HEAD)
                        for h, w, al in zip(("Okres", "Wtedy", "Zmiana"), widths,
                                            ("left", "right", "right"))], header=True)]
        for label, prev, cur in rep.comparisons:
            if prev > 0:
                direction, pct_s, diff_s = change_parts(prev, cur)
                icon, color = {"up": ("▲ ", COL_GOOD), "down": ("▼ ", COL_BAD),
                               "same": ("■ ", COL_MUTED)}[direction]
                change = [_w_run(icon, 9, True, color),
                          _w_run("%s (%s)" % (pct_s, diff_s), 9, True, COL_TEXT)]
                then = fmt_money(prev)
            else:
                change = [_w_run("brak sprzedaży w tamtym okresie", 9, False, COL_MUTED)]
                then = "–"
            rows.append(_w_row([
                _w_cell([_w_para([_w_run(label, 9, False, COL_TEXT)], before=30, after=30)],
                        widths[0]),
                _w_cell([_w_para([_w_run(then, 9, False, COL_TEXT2)], align="right", before=30,
                                 after=30)], widths[1]),
                _w_cell([_w_para(change, align="right", before=30, after=30)], widths[2])]))
        body.append(_w_table(widths, rows))
        if rep.partial_note:
            body.append(_w_para([_w_run(rep.partial_note, 8, False, COL_MUTED)], before=60))

    # wykres
    chart_xml = None
    if rep.chart:
        body.append(_w_heading(rep.chart["title"]))
        if _chart_has_data(rep.chart):
            chart_xml = _docx_chart_xml(rep.chart)
            if rep.chart["kind"] == "hbar":
                height_cm = 1.6 + 0.75 * max(1, len(rep.chart["values"]))
            else:
                height_cm = 7.5
            cx = DOCX_TEXT_W * _EMU_PER_TWIP
            cy = int(height_cm * 360000)
            body.append(
                '<w:p><w:pPr><w:spacing w:before="0" w:after="0"/></w:pPr><w:r><w:drawing>'
                '<wp:inline distT="0" distB="0" distL="0" distR="0">'
                '<wp:extent cx="%d" cy="%d"/><wp:effectExtent l="0" t="0" r="0" b="0"/>'
                '<wp:docPr id="1" name="Wykres 1"/><wp:cNvGraphicFramePr/>'
                '<a:graphic><a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/chart">'
                '<c:chart r:id="rIdChart1"/></a:graphicData></a:graphic></wp:inline>'
                '</w:drawing></w:r></w:p>' % (cx, cy))
        else:
            body.append(_w_para([_w_run("Brak sprzedaży w tym okresie.", 10, False, COL_MUTED)]))

    for tb in rep.tables:
        body.append(_docx_table(tb))

    sect = ('<w:sectPr><w:footerReference w:type="default" r:id="rIdFooter1"/>'
            '<w:pgSz w:w="%d" w:h="%d"/><w:pgMar w:top="%d" w:right="%d" w:bottom="%d" '
            'w:left="%d" w:header="567" w:footer="567" w:gutter="0"/></w:sectPr>') % (
        DOCX_PAGE_W, DOCX_PAGE_H, DOCX_MARGIN, DOCX_MARGIN, DOCX_MARGIN, DOCX_MARGIN)
    document = (_XML_HEAD + "<w:document %s><w:body>%s%s</w:body></w:document>" %
                (_DOCX_NS, "".join(body), sect))

    footer_text = "%s · %s · wygenerowano %s" % (stall, rep.kind_title,
                                                  now.strftime("%d.%m.%Y, %H:%M"))
    small = '<w:rPr><w:color w:val="%s"/><w:sz w:val="15"/><w:szCs w:val="15"/></w:rPr>' % \
        _hx(COL_MUTED)
    footer = (_XML_HEAD + '<w:ftr %s>' % _DOCX_NS +
              '<w:p><w:pPr><w:pBdr><w:top w:val="single" w:sz="4" w:space="4" w:color="%s"/>'
              '</w:pBdr><w:tabs><w:tab w:val="right" w:pos="%d"/></w:tabs></w:pPr>' % (
                  _hx(COL_GRID), DOCX_TEXT_W) +
              '<w:r>%s<w:t xml:space="preserve">%s</w:t></w:r>' % (small, _x(footer_text)) +
              '<w:r>%s<w:tab/><w:t xml:space="preserve">Strona </w:t></w:r>' % small +
              '<w:fldSimple w:instr=" PAGE "><w:r>%s<w:t>1</w:t></w:r></w:fldSimple>' % small +
              '<w:r>%s<w:t xml:space="preserve"> z </w:t></w:r>' % small +
              '<w:fldSimple w:instr=" NUMPAGES "><w:r>%s<w:t>1</w:t></w:r></w:fldSimple>' % small +
              "</w:p></w:ftr>")

    styles = (_XML_HEAD +
              '<w:styles xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main">'
              '<w:docDefaults><w:rPrDefault><w:rPr><w:rFonts w:ascii="Arial" w:hAnsi="Arial" '
              'w:eastAsia="Arial" w:cs="Arial"/><w:sz w:val="20"/><w:szCs w:val="20"/>'
              '<w:lang w:val="pl-PL" w:eastAsia="en-US" w:bidi="ar-SA"/></w:rPr></w:rPrDefault>'
              '<w:pPrDefault><w:pPr><w:spacing w:after="0" w:line="240" w:lineRule="auto"/>'
              '</w:pPr></w:pPrDefault></w:docDefaults>'
              '<w:style w:type="paragraph" w:default="1" w:styleId="Normalny">'
              '<w:name w:val="Normal"/><w:qFormat/></w:style>'
              '<w:style w:type="table" w:default="1" w:styleId="Standardowy">'
              '<w:name w:val="Normal Table"/><w:uiPriority w:val="99"/><w:semiHidden/>'
              '<w:unhideWhenUsed/><w:tblPr><w:tblInd w:w="0" w:type="dxa"/><w:tblCellMar>'
              '<w:top w:w="0" w:type="dxa"/><w:left w:w="108" w:type="dxa"/>'
              '<w:bottom w:w="0" w:type="dxa"/><w:right w:w="108" w:type="dxa"/>'
              '</w:tblCellMar></w:tblPr></w:style></w:styles>')
    settings = (_XML_HEAD +
                '<w:settings xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main">'
                '<w:defaultTabStop w:val="708"/><w:characterSpacingControl w:val="doNotCompress"/>'
                '<w:compat><w:compatSetting w:name="compatibilityMode" '
                'w:uri="http://schemas.microsoft.com/office/word" w:val="15"/></w:compat>'
                '</w:settings>')
    rels_doc = [
        ("rIdStyles", "styles", "styles.xml"),
        ("rIdSettings", "settings", "settings.xml"),
        ("rIdFooter1", "footer", "footer1.xml"),
    ]
    if chart_xml:
        rels_doc.append(("rIdChart1", "chart", "charts/chart1.xml"))
    doc_rels = (_XML_HEAD +
                '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">' +
                "".join('<Relationship Id="%s" Type="http://schemas.openxmlformats.org/'
                        'officeDocument/2006/relationships/%s" Target="%s"/>' % r
                        for r in rels_doc) +
                "</Relationships>")
    root_rels = (_XML_HEAD +
                 '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                 '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/'
                 '2006/relationships/officeDocument" Target="word/document.xml"/>'
                 '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/package/2006/'
                 'relationships/metadata/core-properties" Target="docProps/core.xml"/>'
                 '<Relationship Id="rId3" Type="http://schemas.openxmlformats.org/officeDocument/'
                 '2006/relationships/extended-properties" Target="docProps/app.xml"/>'
                 "</Relationships>")
    ct = "application/vnd.openxmlformats-officedocument."
    overrides = [("/word/document.xml", ct + "wordprocessingml.document.main+xml"),
                 ("/word/styles.xml", ct + "wordprocessingml.styles+xml"),
                 ("/word/settings.xml", ct + "wordprocessingml.settings+xml"),
                 ("/word/footer1.xml", ct + "wordprocessingml.footer+xml"),
                 ("/docProps/core.xml", "application/vnd.openxmlformats-package.core-properties+xml"),
                 ("/docProps/app.xml", ct + "extended-properties+xml")]
    if chart_xml:
        overrides.append(("/word/charts/chart1.xml", ct + "drawingml.chart+xml"))
    content_types = (_XML_HEAD +
                     '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
                     '<Default Extension="rels" ContentType="application/vnd.openxmlformats-'
                     'package.relationships+xml"/><Default Extension="xml" '
                     'ContentType="application/xml"/>' +
                     "".join('<Override PartName="%s" ContentType="%s"/>' % o for o in overrides) +
                     "</Types>")
    stamp = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    core = (_XML_HEAD +
            '<cp:coreProperties xmlns:cp="http://schemas.openxmlformats.org/package/2006/'
            'metadata/core-properties" xmlns:dc="http://purl.org/dc/elements/1.1/" '
            'xmlns:dcterms="http://purl.org/dc/terms/" '
            'xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">'
            '<dc:title>%s</dc:title><dc:creator>%s</dc:creator>'
            '<dcterms:created xsi:type="dcterms:W3CDTF">%s</dcterms:created>'
            '<dcterms:modified xsi:type="dcterms:W3CDTF">%s</dcterms:modified>'
            '</cp:coreProperties>') % (_x("%s – %s" % (rep.kind_title, rep.period_label)),
                                       _x(stall), stamp, stamp)
    app = (_XML_HEAD +
           '<Properties xmlns="http://schemas.openxmlformats.org/officeDocument/2006/'
           'extended-properties"><Application>Stoisko %s</Application></Properties>' % VERSION)

    parts = [("[Content_Types].xml", content_types), ("_rels/.rels", root_rels),
             ("docProps/core.xml", core), ("docProps/app.xml", app),
             ("word/document.xml", document), ("word/_rels/document.xml.rels", doc_rels),
             ("word/styles.xml", styles), ("word/settings.xml", settings),
             ("word/footer1.xml", footer)]
    if chart_xml:
        parts.append(("word/charts/chart1.xml", chart_xml))
    tmp = path + ".tmp"
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data in parts:
            z.writestr(name, data.encode("utf-8"))
    os.replace(tmp, path)


# --------------------------------------------------------------------------
# Pomocnicze: folder danych, kopie, otwieranie plików, dziennik błędów
# --------------------------------------------------------------------------

def app_dir():
    if getattr(sys, "frozen", False):
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


def _writable(folder):
    try:
        os.makedirs(folder, exist_ok=True)
        test = os.path.join(folder, ".test_zapisu")
        with open(test, "w") as f:
            f.write("ok")
        os.remove(test)
        return True
    except OSError:
        return False


def choose_data_dir():
    d = os.path.join(app_dir(), "Dane")
    if _writable(d):
        return d
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    d = os.path.join(base, "Stoisko", "Dane")
    os.makedirs(d, exist_ok=True)
    return d


def log_error(data_dir, text):
    try:
        with open(os.path.join(data_dir, "bledy.log"), "a", encoding="utf-8") as f:
            f.write("[%s]\n%s\n\n" % (dt.datetime.now().isoformat(timespec="seconds"), text))
    except OSError:
        pass


def auto_backup(db, data_dir, keep=KEEP_BACKUPS):
    folder = os.path.join(data_dir, "Kopie")
    try:
        os.makedirs(folder, exist_ok=True)
        target = os.path.join(folder, "sprzedaz_%s.db" % dt.date.today().isoformat())
        if not os.path.exists(target):
            db.backup_to(target)
        files = sorted(f for f in os.listdir(folder)
                       if f.startswith("sprzedaz_") and f.endswith(".db"))
        for f in files[:-keep]:
            os.remove(os.path.join(folder, f))
    except (OSError, sqlite3.Error) as e:
        log_error(data_dir, "Automatyczna kopia nie powiodła się: %r" % (e,))


def open_file(path):
    if sys.platform == "win32":
        os.startfile(path)
    elif sys.platform == "darwin":
        subprocess.Popen(["open", path])
    else:
        subprocess.Popen(["xdg-open", path])


def set_dpi_awareness():
    if sys.platform != "win32":
        return
    try:
        import ctypes
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass


# --------------------------------------------------------------------------
# Aktualizacje programu (nowe wersje publikowane na GitHubie)
# --------------------------------------------------------------------------

UPDATE_REPO = "74s5w4d9sb-rgb/stoisko"   # konto/repozytorium na GitHubie z wydaniami programu
UPDATE_PAGE = "https://github.com/%s/releases/latest" % UPDATE_REPO
UPDATE_MANIFEST_URL = "https://github.com/%s/releases/latest/download/wersja.json" % UPDATE_REPO


def updates_configured():
    return "TU-WPISZ" not in UPDATE_REPO


def version_tuple(v):
    parts = []
    for part in str(v).strip().lstrip("vV").split("."):
        digits = "".join(ch for ch in part if ch.isdigit())
        parts.append(int(digits) if digits else 0)
    while len(parts) < 3:
        parts.append(0)
    return tuple(parts)


def is_newer(remote, local=None):
    return version_tuple(remote) > version_tuple(local or VERSION)


def _ssl_context():
    try:
        import certifi  # dołączony do pliku .exe - pewne certyfikaty także na starszym Windows
        return ssl.create_default_context(cafile=certifi.where())
    except Exception:
        return ssl.create_default_context()


def http_get(url, timeout=20, max_bytes=None, progress=None):
    req = urllib.request.Request(url, headers={"User-Agent": "Stoisko/" + VERSION,
                                               "Cache-Control": "no-cache"})
    ctx = _ssl_context() if url.lower().startswith("https:") else None
    with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
        total = int(resp.headers.get("Content-Length") or 0)
        chunks = []
        got = 0
        while True:
            block = resp.read(65536)
            if not block:
                break
            chunks.append(block)
            got += len(block)
            if max_bytes and got > max_bytes:
                raise ValueError("Pobierany plik jest za duży.")
            if progress:
                progress(got, total)
        return b"".join(chunks)


def fetch_manifest(url=None):
    """Pobiera informację o najnowszej wersji (plik wersja.json z GitHuba)."""
    data = http_get(url or UPDATE_MANIFEST_URL, timeout=15, max_bytes=256 * 1024)
    m = json.loads(data.decode("utf-8-sig"))
    if not isinstance(m, dict) or not m.get("version") or not isinstance(m.get("files"), dict):
        raise ValueError("Nieprawidłowy plik z informacją o wersji.")
    return m


def running_kind():
    return "exe" if getattr(sys, "frozen", False) else "pyw"


def running_path():
    if getattr(sys, "frozen", False):
        return os.path.abspath(sys.executable)
    return os.path.abspath(__file__)


def update_supported_os(m):
    need = m.get("min_windows")
    if not need or sys.platform != "win32":
        return True
    try:
        cur = sys.getwindowsversion()
        return (cur.major, cur.minor) >= version_tuple(need)[:2]
    except Exception:
        return True


def download_update(m, kind, target, progress=None):
    """Pobiera nowy plik obok obecnego (target + '.nowa') i sprawdza sumę kontrolną."""
    info = m["files"].get(kind)
    if not isinstance(info, dict) or not info.get("url") or not info.get("sha256"):
        raise ValueError("Nowa wersja nie zawiera pliku dla tego komputera (%s)." % kind)
    data = http_get(info["url"], timeout=60, max_bytes=300 * 1024 * 1024, progress=progress)
    if hashlib.sha256(data).hexdigest().lower() != str(info["sha256"]).strip().lower():
        raise ValueError("Pobrany plik jest niekompletny albo uszkodzony. Spróbuj ponownie później.")
    if kind == "exe" and not data.startswith(b"MZ"):
        raise ValueError("Pobrany plik nie jest programem dla Windows.")
    if kind == "pyw":
        compile(data.decode("utf-8"), "stoisko.pyw", "exec")
    tmp = target + ".nowa"
    with open(tmp, "wb") as f:
        f.write(data)
    return tmp


def install_update(new_file, target):
    """Podmienia program. Działającego pliku .exe nie można nadpisać, ale można zmienić mu nazwę."""
    old = target + ".stara"
    if os.path.exists(old):
        try:
            os.remove(old)
        except OSError:
            old = "%s.stara_%d" % (target, int(time.time()))
    os.rename(target, old)
    try:
        os.rename(new_file, target)
    except OSError:
        os.rename(old, target)
        raise
    return old


def cleanup_after_update(data_dir):
    """Po aktualizacji: poprzednią wersję odkłada do Dane\\Kopie, resztki usuwa."""
    target = running_path()
    folder = os.path.dirname(target)
    base = os.path.basename(target)
    try:
        names = os.listdir(folder)
    except OSError:
        return
    for name in names:
        path = os.path.join(folder, name)
        if name.startswith(base + ".stara"):
            dest_dir = os.path.join(data_dir, "Kopie")
            dest = os.path.join(dest_dir, "poprzednia_wersja_" + base)
            try:
                os.makedirs(dest_dir, exist_ok=True)
                if os.path.exists(dest):
                    os.remove(dest)
                os.rename(path, dest)
                continue
            except OSError:
                pass
            try:
                os.remove(path)
            except OSError:
                pass  # stara wersja jeszcze się zamyka - usunie się przy następnym starcie
        elif name == base + ".nowa":
            try:
                os.remove(path)
            except OSError:
                pass


def restart_program(target):
    env = dict(os.environ)
    for k in list(env):
        if k.startswith("_MEI") or k.startswith("_PYI"):
            env.pop(k, None)
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        for k in ("TCL_LIBRARY", "TK_LIBRARY", "TKPATH"):
            if env.get(k, "").startswith(meipass):
                env.pop(k, None)
        env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    if getattr(sys, "frozen", False):
        cmd = [target]
    else:
        cmd = [sys.executable, target]
    subprocess.Popen(cmd, cwd=os.path.dirname(target), env=env, close_fds=True)


# --------------------------------------------------------------------------
# Oprawa graficzna: rysowanie
#
# Markizę, szyld, cenówki, przyciski i ikony rysuje sam program. Nie ma więc osobnych plików
# z obrazkami, a grafika jest ostra przy każdym powiększeniu ekranu w Windows (100-200%).
# --------------------------------------------------------------------------

class _ShapeReader(object):
    """Odczytuje kontury zapisane w _SIGN_GLYPHS i _ICON_SHAPES (liczby o zmiennej długości)."""

    def __init__(self, text):
        self.data = zlib.decompress(base64.b85decode(text))
        self.pos = 0

    def more(self):
        return self.pos < len(self.data)

    def num(self):
        value = shift = 0
        while True:
            b = self.data[self.pos]
            self.pos += 1
            value |= (b & 127) << shift
            if b < 128:
                break
            shift += 7
        return -((value + 1) // 2) if value & 1 else value // 2

    def shape(self):
        contours = []
        x = y = 0
        for _ in range(self.num()):
            points = []
            for _ in range(self.num()):
                x += self.num()
                y += self.num()
                points.append((x, y))
            contours.append(points)
        return contours


def _edge_table(contours, h):
    """Dla każdego wiersza pikseli: słownik {kolumna: zmiana krycia}. Krycie liczone jest
    z dokładnego pola wielokątów, dzięki czemu krawędzie są gładkie."""
    rows = [None] * h
    for points in contours:
        ax, ay = points[-1]
        for bx, by in points:
            if ay != by:
                if ay < by:
                    sign, x, y, x2, y2 = 1.0, ax, ay, bx, by
                else:
                    sign, x, y, x2, y2 = -1.0, bx, by, ax, ay
                slope = (x2 - x) / float(y2 - y)
                if y < 0:
                    x -= y * slope
                    y = 0.0
                row = int(y)
                while row < h and y < y2:
                    nexty = min(row + 1.0, y2)
                    nextx = x + slope * (nexty - y)
                    d = (nexty - y) * sign
                    lo, hi = (x, nextx) if x < nextx else (nextx, x)
                    lo = max(lo, 0.0)
                    hi = max(hi, 0.0)
                    cells = rows[row]
                    if cells is None:
                        cells = rows[row] = {}
                    col = int(lo)
                    if hi - lo < 1e-9:      # krawędź pionowa
                        prev = col + 1.0 - lo
                        cells[col] = cells.get(col, 0.0) + d * prev
                        col += 1
                    else:
                        prev = 0.0
                        while col < hi:     # średnie krycie kolumny przez tę część krawędzi
                            left, right = max(float(col), lo), min(col + 1.0, hi)
                            c = ((right - left) * (col + 1.0 - 0.5 * (left + right)) +
                                 (left - lo)) / (hi - lo)
                            cells[col] = cells.get(col, 0.0) + d * (c - prev)
                            prev = c
                            col += 1
                    cells[col] = cells.get(col, 0.0) + d * (1.0 - prev)
                    x, y = nextx, nexty
                    row += 1
            ax, ay = bx, by
    return rows


def _rgb255(color):
    return int(color[1:3], 16), int(color[3:5], 16), int(color[5:7], 16)


def mix(a, b, t):
    """Kolor pośredni: t=0 daje a, t=1 daje b."""
    return "#%02x%02x%02x" % tuple(int(round(p + (q - p) * t))
                                   for p, q in zip(_rgb255(a), _rgb255(b)))


def round_rect(x, y, w, h, r):
    """Kontur prostokąta z zaokrąglonymi rogami; r = promień albo (lg, pg, pd, ld)."""
    radii = r if isinstance(r, tuple) else (r, r, r, r)
    points = []
    for (px, py, sx, sy, start), rad in zip(
            ((x, y, 1, 1, 180), (x + w, y, -1, 1, 270), (x + w, y + h, -1, -1, 0),
             (x, y + h, 1, -1, 90)), radii):
        if rad <= 0:
            points.append((px, py))
            continue
        n = max(4, int(rad) + 2)
        for i in range(n + 1):
            a = math.radians(start + 90.0 * i / n)
            points.append((px + sx * rad + rad * math.cos(a), py + sy * rad + rad * math.sin(a)))
    return points


def ellipse(cx, cy, rx, ry=None):
    ry = rx if ry is None else ry
    n = max(12, int(4 * max(rx, ry)))
    return [(cx + rx * math.cos(2 * math.pi * i / n), cy + ry * math.sin(2 * math.pi * i / n))
            for i in range(n)]


class Picture(object):
    """Mały obrazek RGBA, na którym rysuje się wielokątami. bg=None oznacza przezroczyste tło."""

    def __init__(self, w, h, bg=None):
        self.w, self.h = int(w), int(h)
        if bg is None:
            self.px = bytearray(4 * self.w * self.h)
        else:
            self.px = bytearray(bytes(_rgb255(bg) + (255,)) * (self.w * self.h))

    def fill(self, contours, color, alpha=1.0):
        w, px = self.w, self.px
        if contours and not isinstance(contours[0], list):
            contours = [contours]
        r, g, b = _rgb255(color)
        solid = bytes((r, g, b, 255))
        for row, cells in enumerate(_edge_table(contours, self.h)):
            if not cells:
                continue
            cols = sorted(cells)
            run = 0.0
            for i, col in enumerate(cols):
                run += cells[col]
                a = run if run >= 0 else -run
                if a <= 0.003 or col >= w:
                    continue
                a = alpha if a >= 1.0 else a * alpha
                end = min(cols[i + 1], w) if i + 1 < len(cols) else col + 1
                o = (row * w + col) * 4
                if a > 0.997:
                    px[o:o + 4 * (end - col)] = solid * (end - col)
                    continue
                for o in range(o, o + 4 * (end - col), 4):
                    under = px[o + 3] / 255.0 * (1.0 - a)
                    out = a + under
                    px[o] = int((r * a + px[o] * under) / out + 0.5)
                    px[o + 1] = int((g * a + px[o + 1] * under) / out + 0.5)
                    px[o + 2] = int((b * a + px[o + 2] * under) / out + 0.5)
                    px[o + 3] = int(out * 255.0 + 0.5)
        return self

    def png(self):
        def chunk(kind, data):
            return (struct.pack(">I", len(data)) + kind + data +
                    struct.pack(">I", zlib.crc32(kind + data) & 0xffffffff))
        line = self.w * 4
        raw = b"".join(b"\x00" + bytes(self.px[i:i + line])
                       for i in range(0, line * self.h, line))
        return (b"\x89PNG\r\n\x1a\n" +
                chunk(b"IHDR", struct.pack(">IIBBBBB", self.w, self.h, 8, 6, 0, 0, 0)) +
                chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))

    def data(self):
        return base64.b64encode(self.png()).decode("ascii")

    def photo(self, master):
        return tk.PhotoImage(master=master, format="png", data=self.data())


def _move(contours, k, dx, dy, flip=False):
    ky = -k if flip else k
    return [[(x * k + dx, y * ky + dy) for x, y in c] for c in contours]


class SignLettering(object):
    """Napis szyldu składany z konturów liter (jednakowy na każdym komputerze)."""
    letters = None
    kern = None

    @classmethod
    def load(cls):
        if cls.letters is None:
            rd = _ShapeReader(_SIGN_GLYPHS)
            letters = {}
            for ch in _SIGN_CHARS:
                adv = rd.num()
                letters[ch] = (adv, rd.shape())
            rk = _ShapeReader(_SIGN_KERN)
            kern = {}
            while rk.more():
                pair = rk.data[rk.pos:rk.pos + 2].decode("ascii")
                rk.pos += 2
                kern[pair] = rk.num()
            cls.letters, cls.kern = letters, kern

    @staticmethod
    def _base(ch):
        """Litera bez znaku diakrytycznego - odstępy są takie same jak dla litery podstawowej."""
        if ch in "łŁ":
            return "l" if ch == "ł" else "L"
        return unicodedata.normalize("NFD", ch)[0]

    @classmethod
    def layout(cls, text):
        """Zwraca (kontury, szerokość) w jednostkach 1000/firet albo None, gdy brakuje znaku."""
        cls.load()
        text = text.replace("'", "’").replace('"', "”")
        if any(ch not in cls.letters for ch in text):
            return None
        x = 0
        shapes = []
        for i, ch in enumerate(text):
            adv, contours = cls.letters[ch]
            shapes.extend([(px + x, py) for px, py in c] for c in contours)
            x += adv
            if i + 1 < len(text):
                x += cls.kern.get(cls._base(ch) + cls._base(text[i + 1]), 0)
        return shapes, x

# Kontury liter szyldu: na podstawie kroju Berkshire Swash, Copyright (c) 2012 Brian J.
# Bonislawsky DBA Astigmatic (AOETI), licencja SIL Open Font License 1.1 (scripts.sil.org/OFL).
_SIGN_CHARS = " !\"#$%&'()*+,-./0123456789:;=?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[]_abcdefghijklmnopqrstuvwxyząćęłńóśźżĄĆĘŁŃÓŚŹŻ–—„”’‘“«»…·°©®äöüßÄÖÜéèáíúýčřšžěůÉÁŠŽČôçñ"
_SIGN_GLYPHS = (
    "c-rlJ37A~Pb?&XZFMXHZ_uIGkec!j~?wRSC?%DTM8fiuv?Gh3oAr^rULIxodHUq{W))+xB5Ws{FV~jCg;=~DdFfmw<_u"
    ">%ZmpD%1XOrbQ_Ny5dvq<0_?7Z)TR;yLF?x|C!PM!0gzv^iWd6B@CuYl`-s_w~UJatu_%eg&SRgJ5;(^+SYuL)_FI}^f"
    "w!r&H-D`N4mF*F7|RKjd<;CB8VApRjxe*&mK3ZnO*y-56CRC^`R-VD?y!1Dy|xgPx<MVYm{p3ov%L{Dl3%HlqPkv4<Dr"
    "HbGY%*7e>q}6o|dMU=3)o->_3(Q;F4T%OVX}^QQ3kUIo_@4lzaVfSHsUN|v1_-k2E`a2oLT_04dM`jKFQGe-^8Y{|``O"
    "p4;6LrW9U$4yq1Uf`z5DeJ=;a?`kF7ooyZj+V9s`fyPqJE|2FMlISpU@M$av3eY*DkB7}d8OwQxQkt~uMraR#{^EhESs"
    "Xg}LDoK>G3%C{6tEZ&)&3T{z*P#1|jg`I!qx%-oy!A@(78ld}39ll&FQt;GGM}Y}>1XK{@VX#}h;IEf8ZZb$X)ponyOL"
    "%d!AQ}i8s~B`96)SKSyDln7+&3vABu2^;$lsza#S)TI!e4_QkYrd2md26C&|+5fpXAv3RoIh6m8|OWax&u2IqKR0YJ#5"
    "9^(mc!Tq;tKJ9Hgnov3IF_Eb2ORT{cBIZ2Fb`yI7lHW|*_%i2QiA;L|mdC|)InLO17i|8WVX0w7{GHQ4aVL}ap!KNvwr"
    "qBY~4VI`rroabyn_8ehNwhk>x0APW4PX5_(pw|Tt8xTa<sc@=RXIYrRH&d-bak?W=+G7%sbFAL4tkPWmBYU(M^#&>zD1"
    "5K)&Hg(UdgQCJd}r)RFXyTu{pXAU4n89FgZRT+C<?x4!sF|ocu01jg5*;dpQ^{x_kB0)Mk8EGp!6K8a>fDu|y{f14EH*"
    "!fs~3UWxk3LXFppgjUeHc$ZO#6K<{9F1m>@>yWh}Dn{oFA(ty;+2OiScY$t)Eo5@p3_d!+#f&;PZU$OPP3bW`u9tWd;S"
    "oB0v6Ll4PpRwSKvmVmYJ4#}J6YZ9PfV)vc!L=>4~F~8UBmfx(LMHy0doeu*)$&*%v8JMWA+7R8#y3#7tS1;T2o)+8_~H"
    "{QA5%dO*re^2wl+?T(L-CU#?r~!^f~5rlgMPJ!XqTa^h~xt#;bYK_)1veN2kW*nLKo6EBMKxU-j=mnKuaBkA4d+c5O!U"
    "6(hL=-g%G-=p_{`fzM8*IRG2$`k21|0c(7?SA4gAP)oGdCIQ9rp#PrqO;Yi9|s%n1$87`_In+Ee=r@a`up9}j%DLs@lr"
    "tC0LUAFbSW_HRW^I31MN^Xlnw-a_KJVyMY_+Rm4HtUghH86N2t#;BX6<nla2uVMu6Q2#3R7G&%Vh$6C4P31T+4CS1AXO"
    "$O%xp4Qy!DI(sYQnc2XyvQu|1c?lpc0orpMXZV-Xv*qzdZ*OfdI~u(k)c&17*F1tf&O8QoXmA~&(`p<lFJd;^UjWsc!R"
    ">%n11)c~njKm*;nbY*6gcB^z^OKq4xQD)n}Cki+yw3be+@d!GGbBrG>T5ABQ?;8Y&U)t;2J@)us+;}nHZIbs~@6J)Bd}"
    "NV<>_gL!oCvu0U75-vh2dSH9l^R(^-yKZ&EUU0+61Ii;ehkOiWoO=XApkWdI@a)D0CMab$v)zDA(5)E~=x@YZ%ox@KMD"
    "82Cq_zy7z`A6`7FywI@RrbH17k?2x^fdl2+-~p3@sF#{2)s(;^~Z5>nO<vvlaZ^oqBHhw%mwTP^0wGqN2@P4<6AIoqBl"
    "|NjZ@x%Y^66bD{p1bXU?~8jZc?*`?Hh&b^6xw3Cc?ZweGOm$p^VCQzHh!EILaLvNcs&2x=Uja7gXL0(d~<i)a)fq{^^$"
    "asXWe=7=E%O3H`SE^oxIyOKaNNAQDyX;{NabCYV)NsBeYbRx$HVBt)9$w_-Dr`l~aDrb&u$*osr*cj#0o4j=XN($Zb7u"
    "c)RWk6lgryL=_lGatpCXp87#rg5!#oop0bowhOk|JFiouY~a5YQxs`9W(V8h7ws><<Y9DYy(FWz*P>O-uV)=NT$wg&A;"
    "HioQu<l50Bh(QwvmvBW&7rG-PFHKaRAq1S=?;4AAy2VXEI9HF3`Ho$jcdAQu#jdat25WBrA9xj&kG)%+vJTvcHEU%p$-"
    "J9<fhp}^o4W8jtwG=J6Q?eyjt%O_V31&u$86t`&q!e`B^cYbWE9Qbb77vu=rf!r)0%Jlel4%JsGQ$knd-55t5GK=9Q0u"
    "ij{B~3K#8~H2=o%VN9mE4)gSIjECF~$+2`HX~ty9%vVrGk<P9i@do`$A3`+4|r5Bi3-d+GS9wn^kLhCGdb4gEa+AcY<R"
    "Um}mw*aq#gHf(nXjd|)*7*c%zO(`9=mS%|D#q4mbFOH06&JY@SKef}kE;ycVc4Y_slg4=p8iA%^$t&ZnVvlT#L<`<-;}"
    "DZ0Gg875^0^YWiqs;<uo1D-Sa8I=p0Ft{rSV=SYxO#fj-cu?a3Apx7?L3s4J$uF<1^nOj&Q@tMloLtw##<{>t{jCS5jK"
    "0IXZ>q#DX>Fj}-%L%UXI5v&Xs|p3L_)^H3D?EVY)MwGAhloyDo}7V8DfRe)TO*4Wl~rk3skhruy$GuS;7TH{K69$ZWGb"
    "4e@Kj|}3s0^wp{T9$hQ;TW%w7M)4ag`|wCPG1MG38p1NV>9}!7Q6Hl5*<1LUM8BnUN3t6h%h6xgpwwrahVKt>4!Mt!Az"
    "W>CXHP9YH%%j;C3{AHSm87n6CxY)qts5!*Odb^M=K<8*MvcXIIW^9RgFAfv3Q6^d}U#=|9Os3^(j-SDVw#rP+xMm9wN8"
    "*~@IOPKVq1ax*^Y9M{iM+v#~z+gDD63yuzTH_<6<i)`|wVyQx+CpFyH7>lk^?_$R+J)ue_*5T{1^a%rG57sGGj5%i{=z"
    "=!v`8#kqg;m5terb4Wek43;ofqe^ap7FwWGUUP_K}K^Dkvk$-+-4XX*|~7**nsd2ZSEHj-;p_eI3q$Cd~z%=Hz`eK6M!"
    "VCv+szli78_&~+ejKbQ`e`6kgtcNwa#d?MQ6ZRw||_4GE|LTIee-JKZ-Ou^|~&&-*}qOEFWG`7KZ4*L;6tkuptW`mRI("
    "Q5zI;BxRsVC!1{I(y<6`Y(8$PHEVE_<7i2!0*ye**m<xu*ykUwPuGts?Kr^<`#fYs=73JQ`q9LX<x;0<$4(N3U$|My`?"
    "jw@XrxKrz?|j)rC5rb9&OM25gaqEjZ}eT+ZBU{hT1*yH!m60G%qhO46!pSEust;o9dnoH6_mh118tSIL`*m966A1VSUX"
    "gE#;342_@n1a^{*Vqv}=k9VmD>9EFV-~`~KEs{>K&<4yTYRqI%%zA@aW04sYsu6EDw?L2Bx&x(LtnO)9280oEju_MS+2"
    "K~2^i@q=bU!t$Z??}`T)TOCa;+n)t_~v7nZ8Y_rPL<h*>D%;wmC<tIlrLX1HQn#_dat%z~xt|;{>mGRb@UNba!#{^r$W"
    "?TRl`n<*}JUY~p6Lahw>!x|xzTVGX!#Q7KP0kpIBQv}8B%7Equwrc@vTUt$~5%#j<JW59V~epmm(V&6H1j{?`N02&2%G"
    "4P&K-a0<Lxp^S`2Y|m52zP?W)u8jh%+@WV`>Kb5`!c|dpd)NcC>WG<uYFuQ&#lGw(A#y(%DUKOVYst7RGf$}xHsx|5WD"
    "GphTWbmiKWU+&&XKMTxlt`#kE_vkG>ahHv<0=P(5>UZhQAdp=(#(L+sQpJLltr<yt#FZC_^Asd_!hoV`_Sbj1hlgUq<l"
    "4kZV~6jq^Iriv$#@a^w71~L(otVkZx$8?wzVWrF#sjz4@az;U`aI#(qQch^LS~n4;ofe~yO3^7pXsEu!^Bjji3vQxr#{"
    "L;ag6BjxCnxjGa=zj1)sIrMbiXO<5_On~^azT{q_6@Zh;lR*cZm@qMaDESB@_#l0)4(Y-?qPlet+s9igcU=rRPEFDWIE"
    ">TE>{&<`vTTc5yk{-_}Q|B%Rb*4V(l5v`u5uSZEVr5_JwbDt39JFjb(&rCP$@&5z+7nnG!5ZfJMuLf2uSn!;LKMV&JD^"
    "hY*-1ALu$4!&*jGXNR*DWI*aUd0=T6dTe=?y$A$=r_(XWjwB`hMXBOp}GRSgYw@3yw?Kv6~KGZlPGeB3h#cDydU5}joY"
    "KIFc~^w8W>9L(CjBB)X;jpnP@00S9J|mml{)fG>U8s=rTelJ|gb$j^tA{jURKUjdm)2CD1(r?gPwGVBZ$+>xxWDo0)!N"
    "&5`!{H&+pUN(*=UXr|$t7tUc8t&`FIT5UAB!Mj)g5kQ@buT!-Rd7Iy545>FE_tBJW)C9?$;$pbn&<3gCyLDv|HLvR`Yp"
    "<^8D&p_t$LIk=r>B%kRRS&7y&&;bV0xNHkAUwJ|BJ0MZqaRayWLSo)jnumtKP$30<cd292(mJ-FDNg(sq@7(SS2#42VO"
    "_5IbON#p;zvxY=IUbxyKZ9K_C7?eQ$vXJ>l%<*xzGhXD61P<;t_?gOQ3z`*`B3tPJP1uhV70%E7OV2wCkK|`F(Qh94S?"
    "62~1!R%q6v0^1YWB0tO!p}R2UB(hNwI(TT73aeZI8fr}9;mb{HrMJ|pF7ic7?`dB@TK_ufVl~nkAnD_y=&I?oD;el2oC"
    "`MVGz9qG(Q5?o^i(XC7=d3#g7AS9okP9g`mzZi#{d>O1Y;|ii~R<iaJE}(4D4IB+(t1llSSa1LUIsyMWuKo-_7YI~*ye"
    "$1Qg$WjafFwR%5MeT79I0mw00+7_D`=vyl7i(Cfe>w)GDK;8tvQGjhD0+@x684XXXQ6n%jX1Ie>B5Box4Ng^9m1P^`Fu"
    "4{*{uRF-22_(DgCGBe3WI@c#WBKcWEU(Wo{G;GY-FPj=mG6*^SF8~(T`6GvvPkXJ0|9c4&(^70!~cb2tQuId%02lxVs%"
    "sS9vGleNTm2tITT({Q(1ki-(xoh>PLtZ^fC0{mq!oz7iqdhX0B$fHU@P4INw6(Ah)?v;BM;I)ovQvglucJJ=WTE1)c&#"
    "kupH+tahX?djs?;2z@vY8^dn%DW)MVR*w+=@`kXbIQ(;xz6>_9lD$ninwx?y3is=kjf~(7Q2W&SKgjk+c&sW-0!^#aQ6"
    "c8Ji~5fQ)EqMtlra8=}V3ICTug(9C;jw-P(#Z;q*b%rr$JeH)+<`OX83Sm$+TyC;P>)K5P#MgGqnc-D@2+t`oOnd-02e"
    "ow`{|TP}K{K4-u<Vr&r|WJW-~kNwe#a-YSKFY)MA=#%L8h=<@0_u-g}*Xda^nk5?gUPm<=&8xe9-UUL|H5EDIODqjtP&"
    "x*btAMHp%W*!@rZt6eKk_;JyD&$59%HWq%7uw7m9d_Vq0pFVjNV4g7%M@^O4>0iXH={8gk5E}7(G^(!xm<<lpn^;`mES"
    "XO=26s9^~J!XIA|07vRU&aaGhOzUF(Ac4(=_(G}k-xM6B*?W9_8Kz|S4`F9w1zI%Idw%wjDZuRdqpK8uDjOMjDv(}j&v"
    "SLUmfryfWfi5(_C-6T8$TJkW<3VyIm3xPw-pKsslm=gVBY2Q}5d3Nbc=9(W;>#-Z6)58O$%%afTe|1!L#57KE)z+4mO`"
    "6UEh=OcqQFSlMZJ+Rvkp_(lvTMYzc%cM2bZ^RzXUA&6`1-w82S|G`#9*n6m*<bSu73bs+n-coS|&EiM9wjZ`9ajp4Kii"
    "y=0fBDpzCGN^zjNP~F`)44OBA_I+UZOTe2)Uci5=vvZt9uY^N?39wzVKc(#<&KBluopMN!Io1iBgx+CZYu&2e%UuevRs"
    "XMw>R_zyVPaSbd7l2w3HH2*K8AjudI|lX=o19@kAV3zAbt*b?*{gEu$oPGc_)pV-!LH^VLG)56?6%hwaY6e)W=TH3-lb"
    "lhFoH=1aJ}HThK9k&g`-aemqW<wN+;}>d*7<65j#?tQGP3F8|xaS1owPay{LpvB;dVq*)^SunIR9u2e()htMnV^-qAA6"
    "JY2X(02%Q@2an<43s(wv651NP*RNWi6$%U<!Yi<OIQW1tXKSkmx-F=;b7T3N-W|Ha!`5zXube6Uj(|(00}~14Kh!MakC"
    "V5soxo?MFpqEY_ev!6jfmA+8crTlR*3=;BEp$H&)8d$7kb<>7B((K=T&xk_vqkeHpu#0uZ0?0VR+^e87UJ!cr0$73ZUa"
    "r;IXBrv!FE8B6ulO9PP^WkIu^90PSG1CgUb)RRB^pTLg41)IJJ)<Zvc3?TQT_;H}Q4n!_ga*^0;Da0Cb4b{>noSHD^<n"
    "4OBo#Am_vd7{vrw}E3;j~1Z-mtZ(ZfI`@*g0S?axQW?Ko-$yq>YwmJ_177P(0)gSR-PHu;2#Ppi;bkBUGY(12xFDZOvG"
    "-(&(#Bobxo;`7N;g5?K2jn0^u<d(m@|PodZ?Kz%g`U*yOJqgi*u-Y?D*^JK3f?ovl^MNkX|dBviPI*05C8B0tHI;EJ)7"
    "qOKzow_>!z8^gsx!^d5eigim|Ac1qHn+>{(%Ouyn}Ff1m3Lrv+$u#gjuCD>-XWDtIae$c$jB8<H@QtLLBzil%q3IRNZU"
    "7Q+n_mvJiy%vyjO$jfx)e7$G2DadJk|1RC|@3g>^%NTdEg&Zv^~9fISA}gCKThWm9WvqGwHMeZUpW7Q;>Vv~@4jCdRR~"
    "U?<$@ReLq-Ory4%oOHPrYu#EPa%A16*c6YPvegY^n)RxE_%VQ;NA2L}!~uO>pE3u`a@Lb%t70^2twPNHE^x~I;wt9X7i"
    "zx*RuZ`@fqNGOtP-20bBTHFu)XOoN0V7E%xKi-a(fIysFTaFAz6u;D#8H!2oNEr2=P6u&uQ~&ykwfO>qQ4)zmda_fIlZ"
    "hJ8DJu2akf{m7sAMC|?j>QrGE#!D3-$nb2>I&kk0TVv#744c!f(<4!OJ|N9u|sOj=#l5=?NEGcV3wn!*YkXyo{Jf9fv="
    "p8FAh0nGgUWu1g4}rjqpmO2RmW81mg?-9}stdS%j$QeM!J*BS1HK!8@W+7vW8l33ln)GUUOTumzt=Hx{y)G#pk{a29bQ"
    "M;+|ZAz7rDLI<p94NsLs+X8ip-3C8>B<rYiTwRQXn?YGie)V9<9IaQoCt`Y~&#J>&2><eGe+3I=vxB_HAL0L*2;u_Hay"
    "8=IB3Llm{kn0G|Sd$&ge+JHBd4%H@Z08{sXnY+Q<AAm?P7LHhBjE|Njoi}c5m?yQHsaavv*Q}Q(cK$io`Yo{a8({lWfD"
    "Yt{n93(B0aH%u6mA6EF85r%;*?gD?tn_i?8v3eZ`48#)9C%+UhJb_K=9}ko6Tp42^GAD8L<yVhw^=wfa}4^|M{Wlh<$>"
    "Yq9;rPf$mhU66;Zh3}fUJHXwHDbJmDk4(g(0oQi9sUT2zjkb23O6I<#YZ_XhF$ut*tJIeetS=8h^cg}6!wsXs#xpO)%2"
    "AU?>W;Q$4CI=gh!SuX$*|?QjOO9%KS7OqLGo{TC1u|twc|0j8!Q1?ryinEE6bJ(!W6;CkMM7Lb5LeamEoP8gr(gEYrW-"
    "Y__ZLXqw#C*A3@ml*OI!wA*8|-<6D3}wrOl}MXK8?5@|zlluqsd2=s_HLVReS$=3_kiJopYPj<RW!-NXAD!G7nsaUC^D"
    "4(ocAYAoI19Wbt;cAz%_`XFG>X3wS%0kjX9ATnaaDQ8uK{A{@0Ydj?oak_0@s&s6e8`@Rcuk2TKU^!;Qol44CA&NS{)q"
    "py{>}Ad+E?r5g$#qh{p(qCxyGyKdyENNU$oFV2=9Q96P%U~Ya-TeA8evOVjF;6Wqb`jnk^iDqVc+XJV%geuj2gehq4$9"
    "&=x0&Sdf&Fz%OLj>kT#KPK#79!jW$8KAl7B@NFKbC^Z98z?m(@G9*Z+Iv0po${XD3C4K)4?RR0862aQdAmiO!3cD<Vkf"
    "*S4D=`D=uU(utCzF_rvbx^x}mp5M%gGBsv`uN$FS&n%-`4M(O9*gvpN<EPwWlS?g&QL9V!5Irywg&b*E}`EAC+O$V*af"
    "kpAao`0T?N)YiefTpaRo}I7G1(3oMO}kZ$vMp5{E$S8W6i4_^tz{D*<~RC=sh8WZ(!baD={hjgarxkEcHe%3lMu)e)M9"
    "jZN*!2)%ag8za=hqR!{RPw>XqLG`o1I&ALM=0&g33(+se|E3PUy{ZGV&;M)J!SyWqBzTTENtGT4J_u2#3YAEwrH@^p28"
    "<b}DGc1u?HKKhnuU>~%jybSs;WF(y5YRH*EwljjK2WBg8mfOISodOXu}FZ$Y!!9gAM<%eU_VK2Nk!??Q<ram8-$cXzdH"
    "YKN)Rj%hhPpI>@Y}$4zCI+CUjlk4n**WS9r*tR|<+8H4d;K?S4LQfR<4r)<f*0zQp?2iLmvCZk{{^L)^1lvAP3z=%Ajn"
    "xclBF!l3#;;!<24Ei7pwZ4q?uytD{QmEuwnTa*efaZ5V?>9jEY0&#1XdVa6qaZ(*@67wM!W(_{1lGvARNcgYb|C6;dV-"
    "nZ%!b0=!bd>m6QJW$pz<iF+z%?B1oi7c&mrK0uxw08Sqeh^%>a|H@i4%&!vNC=1I!|y4kl~S@!)d!tkKKS>D$o_x1)P5"
    "N4xg+E{~4S))xIc`E~RttTeo)0LXTDQvr%IVTI1@d2kugy^G!=59CZfI`&4LT~EPEJFK&7CGjnF_8E0Y&{q@M%(SC7S!"
    "{&I9UJs}xC79S<9q07p`nQytR~)qS;&~7;Oi-^`7U;hGzCmPh{M_lgIX%;y2vcDliBJRE*kw*TopEHJ(va8(Xil)YA~H"
    "B8EH3Pb3@0LrY1Gjn74!LChNL_obm-WcAOVD2y_>cJHQ%hfa?%rYPfQYq@4(gX=hh@`roimk<Kcg72FX$M8L5ec$Ppt2"
    "Z_H&{{}^(sFMxLY8PfhuH<pqpg@id8N*M)RJ{MoFm3-F{}q6|4BL-<0)^j@r}&j$2jIWQFc*<9>mUsW`6!QB)y}Zp$wU"
    "F{^DYvlkxzrWNCf#JxRXR)rf}sU{68_#;};rYHtKHko6$5GG!$J9AC(XSkiEiYj)G6XIztuiS`IU3mh=jwLP$}{YqUGG"
    "ek#d&ZRQYFpbMs$#}`q~gku)20b*TWawPnow5d$Dk-KqJi)&XfUYB68n6%DtGTP;y6^m@z;!PMkYt3e~Y3`+FrQw*}V~"
    "+6!qMIJEbcQmS&>_%y9Vn%2N<bGOV@#(bl~k^y@x*P!D;RYf;Cf(bH)HiVOnw@=2{%OdtjL`xevxXkZqSnUI71AqEhx5"
    "}W=OSV?(_IbichE|GifEvqSlo1RFodW5Szk6d?skhl4;~&Ot!?7Zp(tIgX+*%+_`L|>6tcdr4LY>^^5N5I7EO4<MWQK%"
    "o*%jxg9IR3axcQTtlosPNC<$Lfl0pS*J<uA_8~{iSUY=w&HHW&AW|GuQhHg^S#6*xhPDVhLu_*oAFnSEvime3>hWiGZ~"
    "AG@vgJdun<g))1#LDKqFV|369y<Q#;5hX{h4}nAx#o;Oy9$63nZ(lr~_L?FOf&O=R_9xBW1U=WZmf!4V0ufj(l5IFrsf"
    "A+Qx?yiRLgJIF0#7twbERZ}SIk|wvTcTowI&nI^nri9&Fs7LYiqrg2B?v5AofvT-RH<`TNYu2mHu2P{d2C+0)c@_7?H}"
    ";P$*AK*Q0Jc8@>}LUW12A3!{AXn6yLyMy^NwYvpYGSSU0s<x<kZ-AFoywswq;XbF4yWP^+kp(6Lf`$aW3_73ZHlteF|f"
    "{EbU0MQtk`RiFHV+NxWMVrhXsPM0aq)zL7ecoOn$WTc9Q)uWLdLHDNV4peDjvZ?mR+7T67vN<*7aACXfR9FeHTL0I`<-"
    "q_|RiBZsXlz;&HN&G$zmL$FQ2D1+NXYf2+LCtT%kBdp_BJ)|{t<~w__PXpI=Oqw(epjadCPE24bBqiLorTz#ZIg61z7K"
    "hXd>Ho910iPQOmal%u~g*LNNXlGV;CSWVCG;wTF~Q0XcP{k(ZOg{YMVY__4#c-rpQOY$SXJv;p0$GrcjTx<RRSzIYtbL"
    "EqmQBS5zH@N0cFMNg_6%N~Ue3j06Z-uW^!LzUa({lX1T%X)8+&vY%ON9``rX<yy4YIjn_QJw0nN+c_`oFzG#FjM>K=0m"
    "KnFqy88qW0<luBu1#?)xr7VPVYJTJ=9u!oNNnKP0|8Q#YaV?dLUB@b$Y@Uug936I#k`RLL?URv`fVS_d?({d_S>EyWZb"
    "z*SSeIVb}V5wTr|V<R0B(pjXy<2oEV60)4tok(<E35wL<_swuOYWp)EON&6iRH}tSU(kWR>{t4|S;vi71ce!A~B-!qzA"
    "ye-J_5?Y$CIlG^IYWi+APU-;Gmuo8hG}6Ze(5T)XODHAcQo9HXVd<)W7$2<F@cceF)2PvNjD^If`KG{2f%hyQ(Rq4Xcf"
    "ICs!H-+x7Dk*BUca@j6lL>Hx<RAxSNi?=6b)!@Cgy3s&Dre1?VjlwQe>3yC2634`DMHjL@R5KkcMncicZ9_>@{OpW<m*"
    "ZCHI;`BU^DrpmY?DY?#eFe$q$tV(lfXE156GBq{{tqZ<D+43Co-i_94zKOoyyO4(o23mFS7q#lhn7nG$pQK?RaRU1u(Y"
    "G)$vA(_nB&8tzu#$CE=^``jpSMR>nO*L=PlFkl>RmLpd1SCJ+vn)!Ot^tGuo@>UEa->Dox~m?ugS~BP%%^NERR)}YG*f"
    "&fUcXtL}$GtR&Zqu5mkV$1A)+pf|Yi|y{6e;T^C*lacih(XY|c!3jVy)bQg{mPGD2N<kNqyLLUcDQ1Ef}TOJR~+Lgy2A"
    "}||gQR}Q^nvc7^UOn7*SFFhyerL<m*aK9etT$M7WjwpICgI80N`?}hAtHQd(p6UF-}akW&w2(`lgPJmL`$kw5WH3d8{A"
    "Rd(QLHWJ1h39(y}wc6d*b3ol-rrvWy;syC#53fPeob@N*0O?qw-AP4BrZbB0*R(-Kmu3fn_Y;Oh@U##!Zu7`@-NB{EZJ"
    "b(V$#6Q&t@hMLe1c)PQOW@ys3%$~!XW8E5@&$qkE{lRhbG&4<)TLuG-LcSHAvu;T|iys2S^+0<FXd#f~v;^re<+Pgp>a"
    "6yX*GY!DOMxbB3A(HiD#W^MmXI!|I|`np@r_3yh;gcc_VGD~>=)dzRLR$E>SOz;Zez)x%0rhnso6lD1xIMy>6{Purt?L"
    "2RbQjls+yLhVz(gQ##W8M>W0DB&-9tN5B)AqS`B`myC4Q=#RSoWjHaUMp>G3VJu||0sxvFxA%_4xI_I@pA#D??=MeZM^"
    "g|%~gGWI57^p!Y>ca3gF+=)P27_Rc3FC5nu$_$ZNvuKk>OKxSZU<wxfU#>qN0+YrIs_%eJe7Jbq|4A<CP>POB}>q^4{7"
    "HT-@teOQhL6LL>C^yPLM;Je7=Y)Vo0zN%B9!2={Ql-wylUYWtQA{nS=E?chrsi2mTAJq8691%0VeihF@LT*&o49P(eu7"
    "h1+YK_UgPngLC6^^WDpaB3Xu<nxZxB4<?;OV}oxKHL@tIi?u7!g3F{hB94?Eg4lG%;tH`P!l(9C$A+hd7phC@3`E6Bx<"
    "u#DLS&b;pIhUulqD}7U1e!&z0^Bd+LTGJyMsVCJ&N5yAzvrRumIBynTQD<mz<D!XIHjsJewDr#Hi2=B)fT-0U*y2J7M7"
    "9!b5CIm$Ic`BIE0T%m!H9MQ;O01hufVzzBL;FENTH6p>`gpcbsSgUOpARjkQ8PotNCXDP@keVcpmM$>P150T~hq&sgd>"
    "dRD?j7nWO_YgOQoWy|+({PfWbnsTQQRj)}VlCgC)W_xQ3dC}tkHD=evq38p1tH@K1S~S7n7;QjkHe^V{gb4&^6scRLxl"
    "KJQm(10mWP4mV?f@kjJwhS(ZwnjIRba>9?gjG7yuOrEA(kolt*Q<NeXMjLzK==JMkdC$owI2JPfiA0OxS9884@!Wf;r#"
    "t7@KnF52xKvCo8`0M>^9GxQRNJ_BxJpCTX(lTi0)V-SWpRd3dZLHq&W81^^Au(u-YEe-WESSim%ccss$O%Il%Vw@;Kpd"
    "l)IL)9J8L%?wi=#K&ZLT=N04^neEkj~XC>n3##L)>JQ8OVH1C<C@7^)_x3GspB{Bf3(;H3BPsF|(3q{d62YqB&o)RX43"
    "`8j_Hs#wZX!wj>N4nwBv3G==WJAHR&)aR)F&q!8RPWsAo|yYK)dnK6gxO;3LsT!Q`t+>L3hl3JoPz(ATLoiXapJ8Jr22"
    "4<|GXwI4YDEK}EFuw@&K{3qvDZANiq@0+a7A=}iNPbN{3r?W_8yv;-3QXl+A6!A{HVm*se9rBQ%gLuGxVIdpPLk9Ez<f"
    "6d-VU-ifW{SI_`u{D>((y!Z!PY0pTWWEozCgvBBV!Jscg_1OyEsHmmjVQY>lu!vc6~ioPCpXcl&!_^kv}R;-B*mxl8VV"
    "U1cSV@U0<NO6fK&uq7&^O?e|_x$J7z?*`pp2Hk%Ha)&_V7_eOhAPEzuK6Nohtj@5DwV?sdV5j5HlTgSPv2T!)g|<<Wp7"
    "oPm=rEVHIw88GhGZ)%tF>`1%m<ZZf;@grLMX7E^Z>dKTcBE8LG)=&Mkx!IyI1QF^&i9j31>t?Px3k@g7twM8e;2;FJuW"
    "B6pKpcbSs5DKVequt@<DYxw^PvYAx7+j?+yxD+M)HlPJUGS@6|i9{wn}9{VKqYfZAvcBf;utC;l1jd3bXCvD!4zCg{eC"
    "7tB<>$CbUv7ee$HI!h6?`AvYQX)}`MKxZVHKZ>6q6xV&ckBD02r$|EV3T9R71%S_QS>0{F?m=QWzp*#q*DwB?JuC$0w~"
    ">ur%y%8wedzR7!N!0O#3u?WE*lY!FNLnbF4C?NA%z~lC;7owsit-pi8At?-gJa`4QY9^^Vnu6uc#%eHz<Z4z{iXQ^;3{"
    "_X}+yefq;16&gN+{)AYWF_+1=I%5#Yb*jVu)fqcTlOJTrXt*1_iaeb)y-MI8o(RP70D2N!_NJsZsKpgY{q}D|NuMY252"
    "s5sJP!_1r<?l^t<=ho!BLuxnLIvAgoVXTv&qdynW)k2HAa~*>oply_`3i38|3S1V^+x5%|pKK=HC)ucRW3vZ}#e=D>2c"
    "#T%)?57>C5371s#SqDm%Hk2Ub5%BzEp`P9tbr)m7dNPIQ?2Y42|VUNn{D*Bl{LN@8i-wK<w8170ov*mKIp>DEC%R98)5"
    "C?y@5v?$fVu3)ODuQ1(>l9M9jze0;G4dg>CD48WT!j1?_RFxh?nkc%<Nm(K!4Bk0#BYws^^ywz|AeDoE8)oSGJ1$S-C{"
    "V-;lH13Bt!Z|^mK!Um6zX9hKK>XjX&L}jxqS}dBN3iEjY=YE{yyAAHK5l6%`w?_&jffD_%DIvv9?2GJC#D!2`uF;kUt("
    "@fX0YB=W2XOUN(b&x$L5|4R{pmpMd!jD8WMLP|^%AtMAl)0?mG@HnprF6<6fMs#^KaWYKg`D}i1bbPTZ@~@~X6>`O-_h"
    "=0d%f8<Fwf;|18Q8z{-u<WH6O*s?|9-7u|F5?`grSkZ`*;8L2VO+4;nG1zR16bgGN|+B%7TLry8UT;l}k%bpE^NA@Pd>"
    "nER9Vqb*~KJMf9p);EBi&P)8EBR<E|!cnha!O+o<fwbuVY;=+%?kFlq~PeHc$SMZtxr2ZWI%oT+b@TYhGyz;>J@gHNK0"
    "|(Ju={fY{C{p_?_?ayUcf+6F{qy}i`TnQKmHYAfTTf29vhebRn)9tEC-1}SZ|&oqE!>%v<LWnoXK^-T3x(tqn_)tBImo"
    "7&q&*n4!avv`geRWH@kHtw22Ti)%+Nq8CMEC$78CoDnL#0p$FVpcO}E?WC>JN<WK`9kN%!$FWp`>NVhWfOOo9zqEIu~H"
    "B+LQ7CC<hfzuD}6nI~tCfoBMEqi#u=3r*!lI(l05k=#URjk2WMNNyySv~!NB;7GQoR&Qp8Ba_OkZjszTY|t(`X2X-|VF"
    ";SkhO?8wS;wMw1Mx8+Tmd2nx_7Rb-O+Vn_!t<Nx*m|zno-NJuf6eNa0qPZ^NyIu)H5r!&hvb`DhoqH>nl5a=cx_?VoIE"
    "_j(Gbv90C`Ejcw1cZCo?Caw&&;*xGhq3^r_lM;zPcVfFa#lf=^~yy1cOn&DCJtg%;|#<r82;cFVMI6SYS9}v6g4nt0f_"
    "++cm;jmA_BR6M>^Yo-)&<9KO-N7;Q60@7#B`?LsDxH0~3EvvSdinxx!QD}m+$6kwMD!c24$dp-Lt;*wvxiPHbbaG(6uU"
    ")UO3if)4Ao~+8|5wRHfG5_lN_kk`xCRuBD)#7vBmgwt-rrE9bbfWiOuW=WjZlfuMQ+<>`V2LZS<sNG|<je>)Ag4n0bnt"
    "qQ@+KfsS0RBhY6Vqu~$cF@ImSUd^-vqn1f{7s#l&?XRWNHGkVYI`ac`1M;_ku!`y;Ulc?QVM9)0K*y6tOieL{fK-qMR1"
    "5e<rpF$M3k{}d47%YV7z3v<!ow08tBsRzmQ-njS|<~R@QG6h$NIkl7>Oe})Z#jU>M@=nc)%gw1|`~Kf$ptN#CV_H@-jv"
    "LZt`Z7{|jD0Ar0B(GKJ^><uaO_G_1NC9nO{FJMA>-73Enp^xiEF()0(3yeM~KH&b-L1SJeW2|Y%`s)YJg0)Zb&XncJPu"
    "eAtK%9~?w7=y33c%CLdWMvZNPl+3`Uv+Apq~Y~O7yLVow}g(=QmbbwGG~~h;e8s~PJ7NDNy<e{4PJlIFILTQyT2=0)gv"
    "ODHGe6a8uV-xE(gS-e%jF=uBDSzZ`0VOmQ}NmsOsZfz(XpMMTXZL<k)U<1YHl2lo7F84?#+=5;f#m#MdWBDux;IOlr4v"
    "#Ggt^PKcO@b|Q@Y3H^4!FPOD&@QyQY0)7by__bC5KXmtV9R1($G_!Im_5^bZlXgNj+ls*&jIPs|w9}yvzTV<ENB(~1UC"
    "IOC6>Mef%G>SU>C~^-z2i;oylZ8=-ok0nyN>bX?>+Ba`55^K|EntMI7NPNq&$P_W&CuY?*}W`z35l)7vR-CL0OEDE}dd"
    "AxM&aKF&;&K3a>jMe>cMc!$mKi7Snu<*EaUn`qD4JYcpJo-G&}LUD1KYKV+M);cNJ@(_%YMQTT_ywr%(_{w?qx)y)sK_"
    "A1<i-iv)3-d7~cuY$Y5tKbBX?cWBspf{2DZ-EgcOkatf>g^w@I-T&B;A!x}+oZI?>*sDkKeW{@;W6|T@>F{LKwY)4>#O"
    "*wg!&MM{2wJA!=#BsPfub(nh<;9v8HBRJsxc~<KyDE)J(*Cl!Xa8XmEOrAu2?>OePl${z68V(-fqGl-sCxzQW?a4;Psj"
    "ZX&*mpUwe4$C3XHlLEt?=!5j>Jo@i$y+K$w!k=n+{{DmQLh@<uR3rb8R=kB9z@y+)@_xX~8)5Px`Xm&?ZvPP!=|@mByL"
    "=Lg2~S@=2!4H04uNQgckl!LNLH#5S#`Kt9d%5?lT9@#Y4Vyh%9wqEDzOoR>|+aj-5bgq%CvGA^y->2?6(l@bPvG`43~b"
    "6;OIllz{=c;{($r{4!F^9!7yUj5g5os3KF~((vfqdMChtb@Lu3h1krB~_NT*Hu_2X}tn&W=Qi0&L")
_SIGN_KERN = (
    "c-jroy>g>S5C`zW7hm+B)CoxwNUD<cT|+XKja(~fK^Oz$j2%XJ*RG=YkPyU|`2jB6VAIX^0WS2t!#%{l!V&zc|J_knw<"
    "%on)-q*kwiXGOZY`22wboF)8$;*2F?{$ihQV)R82<QU81>>`#!!A3<1xk)jHehcF<#+jg2@<@8+$Uxbj+tW)^vvHoTe+"
    "9-B`0ZW-H9cm{0h8$`=zXrtijLMvEmaR#=X)oX~QL<qXUDpUVYSW2`2$nvyX8GX(YeRmASy5Z*6C_<aug*;8M`--d{Kv"
    "JoeUvnv``w65sbZHC(xYtvqny%y<O(>kYhL3a}OKEH3tF+GPoXYgS-qn?2C2~Gk>!}$g$hf`o9yp7K{3EQM>quC~Bn}R"
    "(Itp}eTp48UG_JFOzHpNzBn`3*zwxMln?ac4Sj(Yv&cHuu)yQnAoK4H7I*>%=lVXv{zu+OnCu&=Oh@!9<A>NE8c<_fqm"
    "xsu!j-r(;mZ`8ZDy@b3k%v0p0<Z1FU^1d=JC$FG`z#*oCq(cJVd^ddRt(kwveHZ=#zVG^h>pyWn;=Z)~g!vkNgGZA;5`"
    "R47vCka~%u7I*V4#AL3WOc_c98Hu@j&w+=Rv`Pl7fl{Ckh%KTqtNM==f8H(6mCb!oj-{j(Wlh@2qg=g}xUi*P*@+^Xss"
    "<4l4>fM5Yyy6%Cqb)I`FH?(AsiMZOm$h*CrvQHCf-R3NGln|4fgtPpF&IpP9wjrfGPg*1O&N$T}altak=k5Z)a!IC>BU"
    "0WV(nJB50)JkTq%#|#ZthhXJdFHYq+3{zSKNEj$De0Jcg?fYPSeig9Xbqh~zd*l2zu{>9YaFSU;HYraIDWH_IkE(=8u<"
    "lz$I1kyqB5mYQ<+iug7OvR8_FDIfhs|jp?X2}imF0Yqc**oy!wk(E7TfwhWab3bJPXu6RSIR%5Wa=^N61loHd#OZ$|v0"
    "a7l5|xa7DLxU^^oydCj2L7SmFvaV+T1FT#Uh5")

# Kontury ikon: Phosphor Icons, Copyright (c) 2023 Phosphor Icons, licencja MIT.
_ICON_NAMES = (
    "sale", "chart", "tag", "gear", "edit", "trash", "left", "right", "down", "calendar", "pdf",
    "word", "excel", "print", "plus", "check", "folder", "copy", "restore", "phone", "refresh",
    "store", "x", "download", "data", "palette", "tri_up", "tri_down",)
_ICON_SHAPES = (
    "c-pO3Yiu0V6~6DeyEEQ-KlVNLuGbr{AG;3mBk^P7IFL9Yb_t{^v6@JrsywP#RV!#Ez&|PlBt%?V(MLkOLi{L2m0gMoQY"
    "*ZorJxci5Y!6wWs9nmLaL;dXe%V*-tnxRHATsvYNXvWckVrN?{~iQoij>miOdmDgVfUvm$_8esS6e$a}C|29y5&07oLa"
    "2(+n?4fI|(H+u8!euBy8cm*`r=%Pb=hadp+jZd5g}r_~^L49#H#co9t}ZvWHdF&IhdjvGs|lN2PW+oIc%<gQ;}WJYyOw"
    "(t)jxBxG~z_f^_T!5FM7z)g&fh_h4*>Mqqubzbbee@oDi-H^G@I?an#AP<mz$HRmU3cjU1TNDJ>VbK<*kqsDv@b)oVKU"
    "D!JT}LGM-5#Zd))!Q1eeJi1fWhH0(=Foq2Oi?i<@P*43CQk@EBmlbL3$d*R%8=Xv6V85%Z12qxeyrGBPYf6Z!@8CNknI"
    "P1AZZ`Uw6P`dD1xXXxh$TtQcm|2O=1fw}D1N`Sg8%Qh8;VmopGyQ3%$FTaLgM7>tY&vuz*X^;<EWxuP-FI&Qt%4S#AFI"
    "l~OKpHT6v!znD*Bp?FppJ4ht-7w7ra6|=(w>`9^EA&gn&)X5CQLQsdTH(W8T=Mh<r8Dz0c^_ZO_iyf2~BpQdSc9^CYs9"
    "M)F*4$f)9SFs>UQkI>L`|OH*d6;6Y+3+P=Q&yoD?}J2qRjm<6YE`zne`Oz^<$nAXB|ew%dLtw+BB?;6z&NueJ6dPkz<+"
    "%w|R77%CmjF#+<IJi%WOR}!tHG;cI_uV6g&Sma`uNC86_PwJXi-82accjZHCcynX!4<=}dzAFB&Ufh-<GKKrC5;d8MXV"
    ">N51xY}0G?;~>^TU0f&WGP0XCBB_{XEqk|)S%5z5o>4RjuzfoC9}*mD}5hLih)o9Of^s|Pdzy)>t$T{o@f=rRO3meyQP"
    "&Con3Z;~ivjs`%DY`jt=kRRqx7Az30iBsBN@eU#@xDJ6rhyu!jqkI)zCMy_#Q)Cr`)IvbAIkYAJ)|&D!^(*LI>p3buMb"
    "9$D0U?=yEia>G6j8BG^r%`FwxARU2o=nD5}ie;_zr!FETcLK=gT$_#5;?gT))D*a7|sziE6~a!CS~XRE-L!Sd9d4Xr6Z"
    "#1=o{X-oy@Grn5i|Gpms%+5!Tf9GU{z@Gw4@qnn7*tB9@<n$=xb<Xe7`91r0S5w0Q7d|L(J_zD5w7ze8aEMV~iYB)AnW"
    "AnmY83bsFsq1cg0Vr>Qbfp2Q2uAa~o;B>#qMlEtaz+PJ0nk2mRTUIj-bkg4yz#jrR%KbmVs2Ff8dl`Ox3MPm*<HDO$*J"
    "%$@IPz&c$bsUJ6+Ca`=~41w(L@|dJYCma%9D>K7(IC;1pt6!}WBZ&S78>ExHO<VGtcKy=70TU~a=)hKmC5X7aH2@t+}>"
    "nE|oF99$xeAgsa=N3j*D%g*PV60b-VyOhh7?26=w=VCt(iS4WlQ-DptwOf8kS-_2mmh@U<Io2(;+u591k}A9+R4Z4od!"
    "#&Ti>15`cE+J8w*=H=suFRqN4%(`DF)MUEMmzC=qSZ+;`6YZw>#Oq*(LSyKC8>m7n~m6BNc2vXRU9{EM;@;w%`3W)Tt^"
    "*Z0r&@YHPAVg)1fM5D$A1M^&nCqGwRZ4UsZSDA4clpdufE*32C+h4qNK0#~3K(eWC(O3HZ@%wuok58=$rQ4lT6(K-tOJ"
    "@Ls<hRgv=u)0p7i3Ri_)S=E>l#ZPpLuODSxoTmLd&9Txx>XYA*DP^^EwwmQ+-YfIK+;U&O75=1!-tuUbV-+6W`2!lbCG"
    "l;hCPrV9<T%@fZ&NK_ewj+Hp4brJSl|)&<QUS^P@2mV+w&pLMjrPj^n^qWDx<yabi_o#6{IIHJ2x0t|c9JtFO>U{(s~;"
    "31`63qtWT#v3ax&fD>V^ui=eCIlB$Cv#b^mRke=77|a4N+o;H-p`PHx?1r_B0#%N?S(TqBduu{Ds|y(L8m<xX4;~UD`5"
    "MfQZA#14*J)x<98FZR=PA$#Q~a^x*RHy#Ixo$U@Jzw^mbNPIA`*k49fmw$)gsy&ek2AP(u`kb8=@JIt64N(f-k{8;XmR"
    "nqB;DAw1i#R#X_LQHgxY40(VUXgTH}Sd08hRV&^EZuqH><FTa9FT&%UdOXSD!D@PQrp?R^p^1m@?WpPVQB@cmbA^wqQ`"
    "2Iq`=TD*c2w*p?qS;UBl;+4M<8cbk!wq{4Z#GPI8pL1$iy#<v!I@(L;NerTZE#GCll&5?Bk(kQ7~Zn3tO;EU09}B`8br"
    "DZ-{bJUMR>s3QyA&nJ_yoVN=2=ayfwI`Ya0OLd;3en>G76vP>qeI`a8P@Gs9XHjLYN6(QW-ZdPXv1+HSC0-jy8au;n-~"
    "V?jE^tl{!_+l|&fzK`zHCt62KeLD&xsXeiqz<&8aa&P-cWnieZJG<9BAn|gYmW3)bbp&<F@><68GFqOAoXOLS>bY8)<-"
    "juC=py(}@JBEpYz+&PG);7uxX}m%sPz(AdldhH3db_WGUyGama#%^7aYVP?>6%-#ONT%X1m)f@gaSPLNLSzwC$<xd~+Q"
    "iu1vH}+J__r4)IB6qA*<ceQ=<eptrBUpOWpV0d0s07j#J99xt_Lvj?}Jy1Yq+4b5!C{($cfmnRC7&LJ*dAx+v7t;3a2k"
    "VN4UQlktmiQU7Np;w{ETC-I;Pe3ad{L2iz24M_T`3+7_TLFBxk^G|8H(Y-QwY59ld^>-gUV<+Yke`EV;-h089~WiU*FD"
    "$BiiR#8Y%dGc#P8uPrY_q;-_%;5=NnUm;?lO~$q&$iXaJT)6)n?Fvyd)iI;}Emwl$EbE<&7;9n+9loX252V(Kk!!y~G`"
    "%&ySp&gx?rTvuQ--dA8a+ML=~U~qj5n^QYjN6Pb3oos66G6kQ~&<O>30|vdz`KH0aXYo!gYKU^HMQU&XHUob1A@Dldk}"
    "2oV%{Pb7Lfz-X^XxG=)q2#tL%M?>wWiv36goQNWvNem-SECdx!BoXm~NY~?&Nn$Gv;(_e|vFTqL){|8j>pU-i~c$`y7%"
    "oW-6EJb_T35Wk1=E$K(OC+s-A;q?87&zSZo&HwPEdkI*EkDuY&!lTTSGp1GC-p0<+tWRE>)R^{^K8G1eUpsm@Pa_Ay`0"
    "`700at}*~`DYUQi@W=`S34%%Y3T@?v~KjrJ9qZ?jdt$ydw7>%fS<KGcy|czi%@huMb~e&x_JdvB8T0nj{O6>4{DENHD;"
    "3+An4{DRyt!Ar5@_E7&f=zNP3{X)Z02>kI~(1k2R7R=&Y2t4W_H+xJ1AN8?^@gzG7!zX3!et6R<!F{z>#bbnVjPKLhW-"
    "&J6aS>wGl&@1j?)GX-TXu<uiyiPX}m+yWb42~kOb3X1Zu=Z6N${FXg|gRg`Lmyrx3Qutkgbfv|hB54h##E|h{BOFy>")

# Pełne teksty obu licencji (Ustawienia -> Pokaż licencje)
_LICENSES = (
    "c-pO4+j84D5`D*4bopV+uA-I1v$I>3r==|_=0>J85}j=3jUpilW0K$kq!rC?%_q!{?P-9z+S$s^Y$}zIAkdf7-KQIx8o"
    "e@EMe|lG`=sefn_suK&FEJuHoyOtuc^pPr8iqVHAep;pW5Gl+YD&ZYEoD$RW9rN7fBn^X1h{#R?2}8;@yCfa2n6?FU^1"
    "cG9LaMN8+Qd+s<rpsFjB5j2c})*G5Ttg6xhOWvh&CrFpVzWhBivnO#HNoo=>9t=27F=2vv{_T3FFwsdP$R?|NRbgOG+%"
    "WPwxwlusADYUIxRavWYx(p{#8eh?6=GXp_?Y|9jU0nsVQSF*$(n|9z3mU;hO0r7Q#hDowLZoYD{f@a_wwnx}u;3uDINQ"
    "|)+-lc25RYln$l7ln`wanolEx}s)4RdDffv@FWih#K6of2fsW$;-b-{~SX*FffnJTkIDZQ;3jl!QOYu}4?+cxjtys^1a"
    "O=|~Ml>=>7ZziKLB5?i3{|IOQG)ibRNm3fecTqBrj?JfQy7?Q8<id0r0($fI?ce{DLNT31;lu4X0xXhN8h(>rIxJt{NS"
    "AQ%iWq$)A;MX8W!3^5ZOUS!3MmTt3>2G6;t-_dx&(aMAn4DMmMqGpa^Bj&iRhX}o7QP_Uvnd|SJy%=m-ygJ$?~j_6*7t"
    "=Q>uE^Da#3lB&xbvwMtqaH3)?CXV`&AEsd1CDl~hsM5RfX`9!Lw&6?|n^;xR2Edoz=4W|kp`-+9&1v{I}v^B6_t46pC("
    "6H3lfpA~}45SH?#ySV~+2|$18VK&N5CE#KQ2bEoLM@foB%l$V7`5nHJ_UozEoDeeU9b3m2;DlcYu%F7Wx=I~#mdU^S=s"
    "@?2;r0kFg7otgAdkQLN%yo4>~)I?>Xuf<}6StB^x5Eg)9m@omm09-e}{s`J9J1yQ{e#UO>IhTKCEH<tu6cZ1>i(+idN*"
    "A<pI=AO`#J-3DT<H%K4jjAbFP*T_<4hYDwnE(FwW8_CJhgYK~~^4}d;!(|`R=MV_2WeDevCXUL#(6E}7Wld9V1@=1pbl"
    "y2BE+1LFWoX;I?b@-8GRF=eD~8c1PU1A4By(|bLRS~CVTsgXYgmkxu0WQmg#NvkKEAXkU2%^%NONhgUbCG6%yH5nZK}*"
    "Xari81Dqk}k$|bk(i2;SWGr9B%1LT21fP4D#k?37^<p)<TUJ~=M4~&uzxou?L=d@Q&*|PO)Eb@K#K(lFGVBiZ&pJ16=)"
    "{ffF@nPlwO)%*Jrc>re;WxULE{Ci*&fatUXpbN3eApG=D>~1rrUK=#w5)J7)#?CWOWEQj5L_SK0vyzKyg=92JFeioa0H"
    "{#GO+COb=f<#H`=d=a|i-fn6I;X#X^z4=#?(hu*@vE%fM4G*mhCN4axdh8C^5R>}=SzYi(Y-Xw|Cb8k4L>@>Amnk&2&N"
    "nXhY=XQkK}H!48AFSrI$v~vxv)O*DHaGlr$_0wqf5YOi*1o{izO_E_>6jNy`WnC{renPH<bI@M5OiGTkxov=rS2EZc-K"
    "*A%7DWscM8++9kL-zVcc|l*&z!pr+)nVWbOIgg^(?$Sr9R(6z^vs7Nu%!euWnAT$7;nvEi!`p+76JV=ElGw16qaRM7Hl"
    "SoLx~Om1nRQp{%vpWsE}P70!WeJ7mZqc>)wP?K1}l&XXF&z3XXx$ABzZE)kTQtN(uTRX}&rcAevY=@-FS!;l%+fde8qg"
    "%C{NI58nSOFD1`=ok#=Tlx{-IgSVI`Bt_gwt{**nSENExz5l(Q5W)SyJNd`S7r4zsJw8q+!_yD6WTDC&VmMpHW+GK_BU"
    "UnG7j4-+2RR<Ilw9l>)hmXtN<bwz!QU*XY!Not*zXh>Dw<@UV*HimE0WI3fXE9oga`I`bAK_9TOaLUru;hFi-n-0dp+L"
    "uMN;sEpa)w7=)UW0_-bqXGyLN`gy|%iz+*3(Y~o*2cq9obIlVAIw#jfpZS2Xa)7YK+#;By8=e#DBf?;(xnutI%1s1yZ+"
    "7qPD+J!RT=KkjwD+VAd5}W|_tS%$Li|)%X)bYD7uo<fF0=xpMyp&K-HLPAvGr>%8&}R*{#5G?a(^XzlzRHZzJnd&HJg1"
    "3pBQa?nfU49JUrqM9$@pM$L5UR_H+bM2XYEtYe9jiI_r=)E?L9@LlOe_a-{Gi=ni=ZPrB>*40c?X^sU)TeDCZ<-<Z9`V"
    "fH%jGAVbNB;?j|dZ}ATFeVG{kPPh7vsM`Bm&Xlx$2vQ9=Gj%SHK=zU<>L9>IE){nnMm&=e;u1oM(O8p77=dO)7j)xJdB"
    "2P5zg^`5zyy2y`Ma$gdMXmNx$HJKw<KQKE}x~5YfMI(VEX`GNbrmI*y}ZKyh+6ejLWh2fD?%WWpD|hd71MbmEToqT&eW"
    "Mgq3n-QzX9jmL5NC7@B9CM<IVp&?DfSsLFxj>8#EA7|4E?u}tGgxDlbMl)!M9-<@_u<C9y{W6O`+@}E!rC1CoorS~bA)"
    "I{-*un{1o{`%!fR&Iz(Wi(JxDUr;!dJ1ELHCpK5W8<9SRdjd>CJ)l4!?kg;Y0W#njhryHt&HrAixJcL`gIY#{tc!(Ot|"
    "BfG(azcd5e)aKrhrvk)`IJo@Po3)m-m6^Oxo<W#`s5P$DDHOP6Kz(bakPG;%el+W=z3Mib#bC@7TvkA=Q5aI*}{Sgpyy"
    "prBt4hyfnObG1a)51GAjKVPl&e@C?d-*q-8=(4el6(<UG>Hb(Kyl6~c-i#tieKH&B-oCW*xkTi{vdPn1Dy&H|DPd?{E#"
    "JFwLr}N4#?${S*vs9Zbm2fhQ144a(!LwuRd2!Ng**+_WgEG*UW{wYmb}C@m+TJxm1<vHSlrgzZJVluOIRJP`4ZPnr=}l"
    "yAJ4h#IwA3U^+LsVB!;}lih)9cfTqypluJ4YjmL3>eLfu#j-Q_HEivBPJv%H^!JX1>32*)N1eO><a-_1eLo5T-t5So{+"
    "@!sD~x>Z4skT*9TO>%^iPl*9mq|5AGxu@6LO<-aua`q+`dIt;Ulb{%{_6P^49$OiAx-a>rWAlql!TEMB@mC&n1zU!cfy"
    "mM6l(Ej$Y*$aiEv~08@^72>")


class Skin(object):
    """Czcionki, obrazki i style okna, dopasowane do powiększenia ekranu."""

    def __init__(self, root, scale, dense=False):
        self.root = root
        self.scale = scale
        self.dense = dense        # mały ekran: ciaśniejszy układ
        self.images = {}          # Tk usuwa obrazki, do których nie ma odwołania
        self._elements = set()    # utworzone elementy ttk (można je utworzyć tylko raz)
        self._shapes = None
        self._sign_drawn = None
        self._fonts()
        self._styles()

    def px(self, v):
        return int(round(v * self.scale))

    def recolor(self):
        """Po zmianie zestawu kolorów przerysowuje obrazki i style. Obrazki zostają te same,
        zmienia się ich treść, więc przyciski i napisy nie muszą być budowane od nowa."""
        for key in list(self.images):
            if key[0] == "icon":
                self._draw_icon(key)
        self._draw_valance()
        self.forget_tags()
        self._sign_drawn = None
        self._styles()

    def _keep(self, key, pic):
        """Zapamiętuje obrazek pod nazwą key albo podmienia treść już zapamiętanego."""
        if key in self.images:
            self.images[key].configure(data=pic.data())
        else:
            self.images[key] = pic.photo(self.root)
        return self.images[key]

    # ---------- czcionki ----------
    def _fonts(self):
        base = tkfont.nametofont("TkDefaultFont")
        families = set(tkfont.families(self.root))
        self.family = "Segoe UI" if "Segoe UI" in families else base.actual("family")
        semi = self.family + " Semibold"
        has_semi = semi in families
        for name in ("TkDefaultFont", "TkTextFont", "TkHeadingFont", "TkMenuFont"):
            try:
                tkfont.nametofont(name).configure(family=self.family, size=10)
            except tk.TclError:
                pass

        def font(size, strong=False):
            if strong and has_semi:
                return tkfont.Font(root=self.root, family=semi, size=size)
            return tkfont.Font(root=self.root, family=self.family, size=size,
                               weight="bold" if strong else "normal")

        self.f_small = font(9)
        self.f_normal = font(10)
        self.f_bold = font(10, True)
        self.f_nav = font(11, True)
        self.f_mid = font(12)
        self.f_mid_b = font(12, True)
        self.f_head = font(13, True)
        self.f_big = font(15, True)
        self.f_hero = font(22 if self.dense else 27, True)
        self.f_link = font(9)
        self.f_link.configure(underline=True)

    # ---------- obrazki ----------
    def icon(self, name, size=16, color="COL_MAIN", bg=None):
        """Ikona o boku size (przed powiększeniem). Kolor podaje się nazwą stałej, np.
        "COL_BAD", żeby zmieniał się razem z zestawem, albo wprost: "#FFFFFF"."""
        key = ("icon", name, size, color, bg)
        return self.images.get(key) or self._draw_icon(key)

    def _draw_icon(self, key):
        def tone(color):
            return globals()[color] if color and color[0] != "#" else color
        name, size, color, bg = key[1:]
        n = self.px(size)
        pic = Picture(n, n, tone(bg))
        pic.fill(_move(self._icon_shape(name), n / 512.0, 0, 0), tone(color))
        return self._keep(key, pic)

    def _icon_shape(self, name):
        if self._shapes is None:
            rd = _ShapeReader(_ICON_SHAPES)
            self._shapes = dict((n, rd.shape()) for n in _ICON_NAMES)
        return self._shapes[name]

    def sign(self, text, max_width, color="#FFFFFF"):
        """Nazwa stoiska jako szyld. Długą nazwę zmniejsza, a w ostateczności skraca.
        Zwraca None, gdy nazwa zawiera znak, którego nie ma w szyldzie."""
        size = float(self.px(27 if self.dense else 31))
        laid = SignLettering.layout(text)
        if laid is None:
            return None
        smallest = size * 0.6
        while laid[1] * size / 1000.0 > max_width and size > smallest:
            size -= 1.0
        while laid[1] * size / 1000.0 > max_width and len(text) > 1:
            text = text[:-2].rstrip() + "…"
            laid = SignLettering.layout(text)
        if self._sign_drawn != (text, size):        # przy zmianie okna zwykle bez zmian
            pic = Picture(int(laid[1] * size / 1000.0) + self.px(6), int(size * 1.36), COL_BAND)
            pic.fill(_move(laid[0], size / 1000.0, self.px(2), size * 0.99, True), color)
            self.images["sign"] = pic.photo(self.root)
            self._sign_drawn = (text, size)
        return self.images["sign"]

    def valance(self):
        """Powtarzalny kawałek falbany markizy: kolorowy i biały pas z cieniem."""
        return self.images.get("valance") or self._draw_valance()

    def _draw_valance(self):
        sw = self.px(28)
        top, drop = self.px(5 if self.dense else 7), self.px(9 if self.dense else 11)
        shadow = self.px(4)

        def flap(x, dy):
            mid, rx = x + sw / 2.0, sw / 2.0
            points = [(x, -2.0), (x + sw, -2.0)]
            n = 28
            for i in range(n + 1):
                a = math.pi * i / n
                points.append((mid + rx * math.cos(a), top + dy + drop * math.sin(a)))
            return points

        pic = Picture(sw * 2, top + drop + shadow, COL_PAGE)
        for dy, a in ((0.85, 0.05), (0.6, 0.07), (0.35, 0.09)):
            for k in (0, 1):
                pic.fill(flap(k * sw, dy * shadow), COL_BAND, a)
        pic.fill(flap(0, 0), COL_STRIPE)
        pic.fill(flap(sw, 0), "#FFFFFF")
        edge = max(1.0, 1.5 * self.scale)
        pic.fill([(0, 0), (sw * 2, 0), (sw * 2, edge), (0, edge)], COL_BAND, 0.35)
        return self._keep("valance", pic)

    def tag(self, state, w, h, strip):
        """Cenówka: biała kartka z żółtym paskiem na cenę."""
        key = ("tag", state, w, h, strip)
        if key not in self.images:
            r, t = self.px(5), max(1, self.px(2))
            paper, band, edge = COL_SHEET, COL_TAG, COL_SHADOW
            if state == "hover":
                band, edge = COL_TAG_HI, COL_MAIN
            elif state == "press":
                paper, band, edge = COL_HOVER, COL_TAG_HI, COL_MAIN
            elif state == "chosen":
                band, edge = COL_TAG_HI, COL_MAIN
            pic = Picture(w, h, COL_PAGE)
            pic.fill(round_rect(0, t, w, h - t, r), edge)
            if state == "chosen":
                pic.fill(round_rect(0, 0, w, h - t, r), COL_MAIN)
                pic.fill(round_rect(t, t, w - 2 * t, h - 3 * t, r - t), paper)
                pic.fill(round_rect(t, h - t - strip, w - 2 * t, strip - t,
                                    (0, 0, r - t, r - t)), band)
            else:
                pic.fill(round_rect(0, 0, w, h - t, r), paper)
                pic.fill(round_rect(0, h - t - strip, w, strip, (0, 0, r, r)), band)
            self.images[key] = pic.photo(self.root)
        return self.images[key]

    def forget_tags(self):
        """Usuwa cenówki w starym rozmiarze (po zmianie szerokości okna)."""
        for key in [k for k in self.images if k[0] == "tag"]:
            del self.images[key]

    def app_icon(self, size, palette=None):
        """Ikona okna: mały stragan z pasiastą markizą (w kolorach podanego zestawu)."""
        colors = palette or globals()
        main, stripe = colors["COL_BAND"], colors["COL_STRIPE"]
        s = size / 32.0
        pic = Picture(size, size)

        def box(x, y, w, h, r=0.0):
            return round_rect(x * s, y * s, w * s, h * s, r * s)

        pic.fill(box(4, 14, 24, 16.5, 2), main)
        pic.fill(box(6.5, 16, 19, 8), colors["COL_ZEBRA"])
        pic.fill(box(2.5, 23, 27, 3.4, 1), COL_TAG_HI)
        for i in range(5):
            x, w = 1 + 6 * i, 6.0
            color = stripe if i % 2 == 0 else "#FFFFFF"
            points = [(x * s, 2.5 * s), ((x + w) * s, 2.5 * s)]
            for j in range(17):
                a = math.pi * j / 16
                points.append(((x + w / 2 + w / 2 * math.cos(a)) * s,
                               (12.5 + 3.6 * math.sin(a)) * s))
            pic.fill(points, main if i % 2 else mix(stripe, main, 0.5))
            inner = [(px, py - (0.9 * s if py > 12 * s else 0)) for px, py in points]
            pic.fill(inner, color)
        pic.fill(box(1, 1.5, 30, 3, 1.4), main)
        return pic

    def color_sample(self, name, size):
        """Mały stragan w kolorach zestawu name (do wyboru w Ustawieniach)."""
        key = "sample/%s/%d" % (name, size)
        if key not in self.images:
            self._keep(key, self.app_icon(self.px(size), PALETTES[name]))
        return self.images[key]

    def _box(self, name, fill, border=None, r=7, line=1, core=(96, 14), corners=None,
             open_end=False, bg=None):
        """Rozciągliwe tło: rogi zostają bez zmian, środek (core) się powiela.
        Obrazek nie jest przezroczysty, w rogach ma kolor podłoża bg: takie obrazki Windows
        rysuje wielokrotnie szybciej. Duży środek to z kolei mniej powtórzeń.
        open_end=True oznacza kształt bez dolnej krawędzi (zakładka przechodząca w kartkę)."""
        rad = r * self.scale
        t = max(1, self.px(line)) if border else 0
        edge = int(math.ceil(max(rad, t))) + 1
        w, h = 2 * edge + self.px(core[0]), 2 * edge + self.px(core[1])
        pic = Picture(w, h, bg or COL_PAGE)

        def shape(inset):
            k = max(rad - inset, 0.0)
            radii = tuple(k if on else 0 for on in (corners or (1, 1, 1, 1)))
            return round_rect(inset, inset, w - 2 * inset,
                              h - inset + (t if open_end else -inset), radii)

        if border:
            pic.fill(shape(0), border)
        if fill:
            pic.fill(shape(t), fill)
        return self._keep(name, pic), edge

    def _create(self, name, *args, **kw):
        """Tworzy element ttk, jeśli jeszcze go nie ma."""
        if name not in self._elements:
            self._elements.add(name)
            self.style.element_create(name, "image", *args, **kw)

    def _element(self, name, states, **kw):
        """Tworzy element ttk z obrazków: states = [(stan, wypełnienie, ramka, grubość)]."""
        images = []
        for state, fill, border, line in states:
            img, edge = self._box("%s/%s" % (name, state), fill, border, line=line, **kw)
            images.append((state, img, edge))
        specs = [tuple(state.split()) + (img,) for state, img, _ in images[:-1]]
        edge = max(e for _, _, e in images)
        self._create(name, images[-1][1], *specs, border=edge, padding=0, width=2 * edge,
                     height=2 * edge, sticky="nsew")

    # ---------- style ----------
    def _styles(self):
        st = self.style = ttk.Style(self.root)
        st.theme_use("clam")      # jedyny motyw, w którym Windows pozwala zmienić wszystkie kolory
        px = self.px
        hover, press = COL_HOVER, COL_PRESS
        st.configure(".", background=COL_PAGE, foreground=COL_TEXT, font=self.f_normal,
                     bordercolor=COL_LINE, lightcolor=COL_SHEET, darkcolor=COL_SHEET,
                     troughcolor=COL_PAGE, focuscolor=COL_MAIN, insertcolor=COL_TEXT,
                     selectbackground=COL_MAIN, selectforeground="#FFFFFF")

        # powierzchnie: strona, biała kartka ("S."), tablica z utargiem ("B.")
        self._element("Sheet.bg", [("", COL_SHEET, COL_LINE, 1)], r=10, core=(240, 200))
        self._element("Board.bg", [("", COL_BAND, None, 0)], r=10, core=(240, 60))
        st.layout("Sheet.TFrame", [("Sheet.bg", {"sticky": "nsew"})])
        st.layout("Board.TFrame", [("Board.bg", {"sticky": "nsew"})])
        st.configure("S.TFrame", background=COL_SHEET)
        st.configure("B.TFrame", background=COL_BAND)
        st.configure("Line.TFrame", background=COL_LINE)

        # napisy
        st.configure("Muted.TLabel", foreground=COL_TEXT2)
        st.configure("Small.TLabel", foreground=COL_MUTED, font=self.f_small)
        st.configure("Bold.TLabel", font=self.f_bold)
        st.configure("Head.TLabel", font=self.f_head, space=px(8))
        st.configure("Hidden.TLabel", foreground=COL_PAGE, font=self.f_small)
        for name in ("TLabel", "Muted.TLabel", "Small.TLabel", "Bold.TLabel", "Head.TLabel"):
            st.configure("S." + name, background=COL_SHEET)
        st.configure("S.Hidden.TLabel", background=COL_SHEET, foreground=COL_SHEET)
        st.configure("B.TLabel", background=COL_BAND, foreground=COL_ON_BAND, font=self.f_nav)
        st.configure("B.Count.TLabel", background=COL_BAND, foreground="#FFFFFF",
                     font=self.f_mid_b)
        st.configure("B.Hero.TLabel", background=COL_BAND, foreground=COL_TAG,
                     font=self.f_hero)

        # przyciski
        for name, surface in (("Plain.bg", COL_PAGE), ("S.Plain.bg", COL_SHEET)):
            self._element(name, [
                ("disabled", COL_PAGE, COL_LINE, 1), ("pressed", press, COL_MAIN, 1),
                ("active", hover, COL_MAIN, 1), ("focus", COL_SHEET, COL_MAIN, 2),
                ("", COL_SHEET, COL_FIELD, 1)], bg=surface)
        self._element("Main.bg", [
            ("disabled", mix(COL_MAIN, "#FFFFFF", 0.55), None, 0), ("pressed", COL_BAND, None, 0),
            ("active", mix(COL_MAIN, COL_BAND, 0.5), None, 0), ("focus", COL_MAIN, COL_BAND, 2),
            ("", COL_MAIN, None, 0)], bg=COL_SHEET)
        self._element("Quiet.bg", [
            ("pressed", press, None, 0), ("active", hover, None, 0),
            ("focus", COL_SHEET, COL_FIELD, 1), ("", None, None, 0)], bg=COL_SHEET)

        def button(name, element, **options):
            st.layout(name, [(element, {"sticky": "nsew", "children": [
                ("Button.padding", {"sticky": "nsew", "children": [
                    ("Button.label", {"sticky": "nsew"})]})]})])
            st.configure(name, anchor="center", space=px(6), relief="flat", width=0, **options)

        pad = (px(11), px(5))
        button("TButton", "Plain.bg", background=COL_PAGE, padding=pad)
        button("S.TButton", "S.Plain.bg", background=COL_SHEET, padding=pad)
        button("Icon.TButton", "Plain.bg", background=COL_PAGE, padding=(px(7), px(7)))
        button("S.Icon.TButton", "S.Plain.bg", background=COL_SHEET, padding=(px(7), px(7)))
        button("S.Quiet.TButton", "Quiet.bg", background=COL_SHEET, padding=pad)
        button("S.Main.TButton", "Main.bg", background=COL_SHEET, foreground="#FFFFFF",
               font=self.f_mid_b, padding=(px(14), px(8)))
        for name in ("TButton", "S.TButton", "S.Quiet.TButton"):
            st.map(name, foreground=[("disabled", COL_MUTED)], background=[])
        for name in ("S.Main.TButton", "Icon.TButton", "S.Icon.TButton"):
            st.map(name, foreground=[], background=[])

        st.layout("Link.TButton", [("Button.padding", {"sticky": "nsew", "children": [
            ("Button.label", {"sticky": "nsew"})]})])
        st.configure("Link.TButton", background=COL_PAGE, foreground=COL_MAIN, relief="flat",
                     font=self.f_link, width=0, padding=(px(5), px(2)))
        st.map("Link.TButton", background=[],
               foreground=[("active", COL_BAND), ("focus", COL_BAND)])

        # przycisk „Dziś”, gdy wybrany jest inny dzień
        self._element("Today.bg", [
            ("pressed", mix(COL_TAG_HI, COL_TEXT, 0.12), COL_TAG_EDGE, 1),
            ("active", COL_TAG_HI, COL_TAG_EDGE, 1), ("focus", COL_TAG, COL_TAG_EDGE, 2),
            ("", COL_TAG, COL_TAG_EDGE, 1)], bg=COL_SHEET)
        button("S.Today.TButton", "Today.bg", background=COL_SHEET, padding=pad)
        st.map("S.Today.TButton", foreground=[], background=[])

        # zakładki na markizie
        self._element("Nav.bg", [
            ("selected", "#FFFFFF", None, 0), ("pressed", COL_MAIN, None, 0),
            ("active", COL_BAND_HI, None, 0), ("focus", COL_BAND, COL_STRIPE, 1),
            ("", None, None, 0)], r=8, bg=COL_BAND)

        def toolbutton(name, element, **options):
            st.layout(name, [(element, {"sticky": "nsew", "children": [
                ("Toolbutton.padding", {"sticky": "nsew", "children": [
                    ("Toolbutton.label", {"sticky": "nsew"})]})]})])
            st.configure(name, anchor="center", relief="flat", width=0, **options)

        toolbutton("Nav.Toolbutton", "Nav.bg", background=COL_BAND, font=self.f_nav,
                   space=px(7), padding=(px(12), px(5 if self.dense else 6)))
        st.map("Nav.Toolbutton", background=[], relief=[],
               foreground=[("selected", COL_MAIN), ("", "#FFFFFF")])

        # przełącznik Dzienny / Miesięczny / Roczny
        for part, corners in (("L", (1, 0, 0, 1)), ("M", (0, 0, 0, 0)), ("R", (0, 1, 1, 0))):
            self._element("Seg%s.bg" % part, [
                ("selected", COL_MAIN, COL_MAIN, 1), ("pressed", press, COL_FIELD, 1),
                ("active", hover, COL_FIELD, 1), ("focus", COL_SHEET, COL_MAIN, 1),
                ("", COL_SHEET, COL_FIELD, 1)], corners=corners)
            name = "Seg%s.Toolbutton" % part
            toolbutton(name, "Seg%s.bg" % part, background=COL_PAGE, font=self.f_bold,
                       padding=(px(14), px(6)))
            st.map(name, background=[], relief=[],
                   foreground=[("selected", "#FFFFFF"), ("", COL_TEXT)])

        # kafelki z kolorami w Ustawieniach
        self._element("Color.bg", [
            ("selected", COL_SELECT, COL_MAIN, 2), ("pressed", press, COL_MAIN, 1),
            ("active", hover, COL_MAIN, 1), ("focus", COL_SHEET, COL_MAIN, 1),
            ("", COL_SHEET, COL_FIELD, 1)], bg=COL_SHEET)
        toolbutton("Color.Toolbutton", "Color.bg", background=COL_SHEET, foreground=COL_TEXT,
                   space=px(7), padding=(px(8), px(4 if self.dense else 7)))
        st.map("Color.Toolbutton", background=[], relief=[], foreground=[])

        # pola do wpisywania
        for name, element, surface in (("TEntry", "Field.bg", COL_SHEET),
                                       ("Page.TEntry", "Page.Field.bg", COL_PAGE)):
            self._element(element, [
                ("disabled", COL_PAGE, COL_LINE, 1), ("focus", COL_SHEET, COL_MAIN, 2),
                ("", COL_SHEET, COL_FIELD, 1)], r=6, core=(192, 14), bg=surface)
            st.layout(name, [(element, {"sticky": "nsew", "children": [
                ("Entry.padding", {"sticky": "nsew", "children": [
                    ("Entry.textarea", {"sticky": "nsew"})]})]})])
        self._create("Field.arrow", self.icon("down", 12, "COL_TEXT2", "COL_SHEET"),
                     padding=0, sticky="", width=px(26))
        st.layout("TCombobox", [("Field.bg", {"sticky": "nsew", "children": [
            ("Field.arrow", {"side": "right", "sticky": "ns"}),
            ("Combobox.padding", {"expand": "1", "sticky": "nsew", "children": [
                ("Combobox.textarea", {"sticky": "nsew"})]})]})])
        for name in ("TEntry", "TCombobox"):
            st.configure(name, background=COL_SHEET, foreground=COL_TEXT,
                         padding=(px(8), px(4), px(8), px(5)), insertwidth=max(1, px(1)))
            st.map(name, background=[], foreground=[("disabled", COL_MUTED)], bordercolor=[],
                   lightcolor=[], darkcolor=[], fieldbackground=[], arrowcolor=[],
                   selectbackground=[], selectforeground=[])
        st.configure("Page.TEntry", background=COL_PAGE)
        for option, value in (("background", COL_SHEET), ("foreground", COL_TEXT),
                              ("selectBackground", COL_MAIN), ("selectForeground", "#FFFFFF"),
                              ("borderWidth", px(5)), ("relief", "flat"),
                              ("highlightThickness", 0), ("activeStyle", "none"),
                              ("font", self.f_mid)):
            self.root.option_add("*TCombobox*Listbox." + option, value)

        # pole wyboru
        n = px(18)
        marks = {}
        for state in ("on", "on_hover", "off", "off_hover"):
            pic = Picture(n, n, COL_SHEET)
            t = max(1, px(1))
            if state.startswith("on"):
                fill = COL_MAIN if state == "on" else mix(COL_MAIN, COL_BAND, 0.5)
                pic.fill(round_rect(0, 0, n, n, px(4)), fill)
                k = n * 0.72
                pic.fill(_move(self._icon_shape("check"), k / 512.0, (n - k) / 2.0,
                               (n - k) / 2.0), "#FFFFFF")
            else:
                pic.fill(round_rect(0, 0, n, n, px(4)),
                         COL_FIELD if state == "off" else COL_MAIN)
                pic.fill(round_rect(t, t, n - 2 * t, n - 2 * t, px(4) - t), COL_SHEET)
            marks[state] = self._keep("check/" + state, pic)
        self._create("Check.mark", marks["off"], ("selected", "active", marks["on_hover"]),
                     ("selected", marks["on"]), ("active", marks["off_hover"]), width=n + px(8),
                     sticky="w", padding=0)
        st.layout("S.TCheckbutton", [("Checkbutton.padding", {"sticky": "nsew", "children": [
            ("Check.mark", {"side": "left", "sticky": ""}),
            ("Checkbutton.label", {"side": "left", "sticky": "nsew"})]})])
        st.configure("S.TCheckbutton", background=COL_SHEET, padding=(0, px(2)))
        st.map("S.TCheckbutton", background=[], foreground=[], indicatorcolor=[])

        # suwaki
        for name, part, surface in (("Vertical.TScrollbar", "Slim", COL_SHEET),
                                    ("Page.Vertical.TScrollbar", "Page.Slim", COL_PAGE)):
            self._element(part + ".thumb", [
                ("disabled", None, None, 0), ("pressed", COL_TEXT2, None, 0),
                ("active", COL_MUTED, None, 0), ("", COL_FIELD, None, 0)],
                r=4, core=(2, 120), bg=surface)
            self._element(part + ".trough", [("", None, None, 0)], r=4, core=(2, 120), bg=surface)
            st.layout(name, [(part + ".trough", {"sticky": "ns", "children": [
                (part + ".thumb", {"expand": "1", "sticky": "nsew"})]})])
            st.configure(name, background=surface, troughcolor=surface, bordercolor=surface,
                         lightcolor=surface, darkcolor=surface)
            st.map(name, background=[], arrowcolor=[], bordercolor=[], lightcolor=[],
                   darkcolor=[], troughcolor=[])

        # tabele
        st.layout("Treeview", [("Treeview.treearea", {"sticky": "nsew"})])
        st.configure("Treeview", background=COL_SHEET, fieldbackground=COL_SHEET,
                     foreground=COL_TEXT, borderwidth=0, font=self.f_normal,
                     rowheight=px(26 if self.dense else 28))
        # bez wpisów „!disabled !selected” - w Tk 8.6.9 psują kolory wierszy
        st.map("Treeview", background=[("selected", COL_SELECT)],
               foreground=[("selected", COL_TEXT)])
        st.layout("Treeview.Heading", [
            ("Treeheading.cell", {"sticky": "nsew"}),
            ("Treeheading.padding", {"sticky": "nsew", "children": [
                ("Treeheading.image", {"side": "right", "sticky": ""}),
                ("Treeheading.text", {"sticky": "we"})]})])
        st.configure("Treeview.Heading", background=COL_HEAD, foreground=COL_TEXT2,
                     font=self.f_bold, relief="flat", borderwidth=0,
                     padding=(px(4), px(5), px(4), px(6)))
        st.map("Treeview.Heading", background=[], relief=[], foreground=[])

        # strony programu (zakładki są na markizie) i tabele raportu
        st.layout("Pages.TNotebook", [("Notebook.client", {"sticky": "nsew"})])
        st.layout("Pages.TNotebook.Tab", [])
        st.configure("Pages.TNotebook", background=COL_PAGE, borderwidth=0, padding=0,
                     tabmargins=0, bordercolor=COL_PAGE, lightcolor=COL_PAGE, darkcolor=COL_PAGE)
        self._element("Tables.tab", [
            ("selected", COL_SHEET, COL_LINE, 1), ("active", hover, COL_LINE, 1),
            ("", mix(COL_PAGE, COL_LINE, 0.55), COL_LINE, 1)], r=8, corners=(1, 1, 0, 0),
            open_end=True)
        img, edge = self._box("Tables.client", COL_SHEET, COL_LINE, r=10, core=(240, 200),
                              corners=(0, 1, 1, 1))
        self._create("Tables.client", img, border=edge, padding=px(5), sticky="nsew")
        st.layout("Tables.TNotebook", [("Tables.client", {"sticky": "nsew"})])
        st.layout("Tables.TNotebook.Tab", [("Tables.tab", {"sticky": "nsew", "children": [
            ("Notebook.padding", {"sticky": "nsew", "children": [
                ("Notebook.label", {"sticky": ""})]})]})])
        st.configure("Tables.TNotebook", background=COL_PAGE, padding=0, tabmargins=0)
        st.configure("Tables.TNotebook.Tab", background=COL_PAGE, font=self.f_bold,
                     padding=(px(14), px(6)))
        st.map("Tables.TNotebook.Tab", background=[], padding=[], lightcolor=[], bordercolor=[],
               foreground=[("selected", COL_MAIN), ("", COL_TEXT2)],
               expand=[("selected", (0, 0, 0, max(1, px(1))))])

        # pasek pobierania
        self._element("Load.trough", [("", COL_LINE, None, 0)], r=5, core=(200, 4), bg=COL_SHEET)
        self._element("Load.pbar", [("", COL_MAIN, None, 0)], r=5, core=(200, 4), bg=COL_LINE)
        st.layout("Horizontal.TProgressbar", [("Load.trough", {"sticky": "nsew", "children": [
            ("Load.pbar", {"side": "left", "sticky": "ns"})]})])
        st.configure("Horizontal.TProgressbar", background=COL_SHEET, borderwidth=0)


class Hint(object):
    """Podpowiedź pokazywana po najechaniu myszą na przycisk."""

    def __init__(self, widget, text):
        self.widget, self.text = widget, text
        self.job = self.win = None
        widget.bind("<Enter>", self._wait, add="+")
        for event in ("<Leave>", "<Button-1>", "<Destroy>"):
            widget.bind(event, self._hide, add="+")

    def _wait(self, event=None):
        self._hide()
        self.job = self.widget.after(600, self._show)

    def _show(self):
        self.job = None
        w = self.widget
        self.win = tk.Toplevel(w, bg=COL_BAND)
        self.win.withdraw()
        self.win.overrideredirect(True)
        tk.Label(self.win, text=self.text, bg=COL_BAND, fg="#ffffff", padx=8, pady=4).pack()
        self.win.update_idletasks()
        x = w.winfo_rootx() + (w.winfo_width() - self.win.winfo_reqwidth()) // 2
        x = max(4, min(x, w.winfo_screenwidth() - self.win.winfo_reqwidth() - 4))
        self.win.geometry("+%d+%d" % (x, w.winfo_rooty() + w.winfo_height() + 5))
        self.win.deiconify()
        self.win.lift()

    def _hide(self, event=None):
        if self.job is not None:
            self.widget.after_cancel(self.job)
            self.job = None
        if self.win is not None:
            self.win.destroy()
            self.win = None


# --------------------------------------------------------------------------
# Okno programu
# --------------------------------------------------------------------------

class App(object):
    def __init__(self, root, db, data_dir):
        self.root = root
        self.db = db
        self.data_dir = data_dir
        self.editing_sale_id = None
        self.editing_sale_time = ""
        self.editing_product_id = None
        self.last_product = None
        self.report = None
        self.rep_anchor = dt.date.today()
        self.sale_list_date = dt.date.today()
        self.products_cache = []
        self.product_names = []
        self.rep_tab_frames = []
        self._fonts = {}
        self._tags = []             # cenówki: (x, y, x2, y2, produkt, element obrazka, wiersze)
        self._tag_hover = None
        self._tag_pressed = None
        self._tag_chosen = None
        self._tag_looks = {}        # numer cenówki: jej obecny wygląd
        self._new_sale_id = None    # dopiero co dodana sprzedaż (podświetlana na liście)

        self.color = use_palette(db.get_setting("color", ""))

        root.title(APP_NAME)
        try:
            self.scale = max(1.0, float(root.winfo_fpixels("1i")) / 96.0)
        except Exception:
            self.scale = 1.0
        screen_w, screen_h = root.winfo_screenwidth(), root.winfo_screenheight()
        # mały ekran albo duże powiększenie w Windows: ciaśniejszy układ
        self.dense = screen_h / self.scale < 740
        self.tiny = screen_h / self.scale < 560
        self.narrow = screen_w / self.scale < 980
        self.slim = screen_w / self.scale < 870
        self._setup_style()
        px = self.skin.px
        root.configure(bg=COL_PAGE)
        self._set_window_icon()
        root.geometry("%dx%d" % (min(px(1200), screen_w), min(px(780), screen_h)))
        # przy tym rozmiarze nic nie jest ucięte; okno nie może być jednak większe niż ekran
        root.minsize(min(px(980), screen_w),
                     min(px(520 if self.dense else 660), int(screen_h * 0.86)))
        if sys.platform == "win32":
            try:
                root.state("zoomed")
            except tk.TclError:
                pass
        root.report_callback_exception = self._on_tk_error
        root.protocol("WM_DELETE_WINDOW", self.on_close)

        self._build_header()
        self.v_status = tk.StringVar()
        ttk.Label(root, textvariable=self.v_status, style="Muted.TLabel",
                  padding=(px(16), px(4), px(16), px(6))).pack(side="bottom", fill="x")

        self.nb = ttk.Notebook(root, style="Pages.TNotebook", takefocus=0)
        self.nb.pack(fill="both", expand=True)
        pad = (px(14), px(4), px(14), px(2))
        self.tab_sale = ttk.Frame(self.nb, padding=pad)
        self.tab_rep = ttk.Frame(self.nb, padding=pad)
        self.tab_prod = ttk.Frame(self.nb, padding=pad)
        self.tab_set = ttk.Frame(self.nb, padding=pad)
        for page in (self.tab_sale, self.tab_rep, self.tab_prod, self.tab_set):
            self.nb.add(page)

        self._build_sale_tab()
        self._build_report_tab()
        self._build_products_tab()
        self._build_settings_tab()
        self.nb.bind("<<NotebookTabChanged>>", self._on_tab_changed)

        self.refresh_products()
        self.refresh_sales_list()
        if not self.products_cache:
            self.set_status("Witaj! Wpisz pierwszą sprzedaż – nowe produkty zapiszą się same. "
                            "Możesz też dodać je wcześniej w zakładce „Produkty”.")
        else:
            self.set_status("Gotowe. Dane: %s" % self.data_dir)
        self.cb_product.focus_set()
        self._update_busy = False
        if updates_configured() and self.db.get_setting("auto_update", "1") == "1":
            self.root.after(2500, lambda: self.check_updates(manual=False))

    # ---------- wygląd ----------
    def _setup_style(self):
        self.skin = Skin(self.root, self.scale, self.dense)
        for name in ("f_small", "f_normal", "f_bold", "f_mid", "f_mid_b", "f_big", "f_hero"):
            setattr(self, name, getattr(self.skin, name))
        self.family = self.skin.family

    def set_color(self, name):
        """Zmienia kolory całego programu od razu. To, co jest wpisane w polach, zostaje."""
        self.color = use_palette(name)
        self.db.set_setting("color", self.color)
        self.v_color.set(self.color)
        self.skin.recolor()
        for w in (self.header, self.nav, self.lbl_sign):
            w.configure(bg=COL_BAND)
        for w in (self.root, self.valance, self.quick_canvas, self.tag_view):
            w.configure(bg=COL_PAGE)
        for tree in (self.tree_sales, self.tree_prod):
            self._color_rows(tree)
        for box in (self.cb_product, self.cb_unit, self.cb_punit):
            self.root.tk.call("destroy", "%s.popdown" % box)    # listę Tk zbuduje od nowa
        self._set_window_icon()
        self._sign_shown = None
        self.refresh_sign()
        self._layout_tags()
        self._draw_tag_view()
        if self.nb.select() == str(self.tab_rep):       # inaczej odświeży się po wejściu
            self.refresh_report()
        self.set_status("Kolor programu: %s" % dict(COLOR_CHOICES)[self.color].lower())

    def _gap(self, tiny, small, normal):
        """Odstęp zależny od wielkości ekranu (najmniejszy, mały, zwykły)."""
        return self.skin.px(tiny if self.tiny else small if self.dense else normal)

    def _set_window_icon(self):
        """Ikona okna i paska zadań (rysowana, bez dodatkowego pliku)."""
        try:
            self._window_icons = [self.skin.app_icon(n).photo(self.root)
                                  for n in (256, 64, 48, 32, 24, 16)]
            self.root.iconphoto(True, *self._window_icons)
        except tk.TclError:
            pass

    # ---------- markiza: szyld i zakładki ----------
    def _build_header(self):
        px = self.skin.px
        self.header = tk.Frame(self.root, bg=COL_BAND, height=px(44 if self.dense else 52))
        self.header.pack(side="top", fill="x")
        self.header.pack_propagate(False)
        self.nav = tk.Frame(self.header, bg=COL_BAND)
        self.nav.pack(side="right", padx=(0, px(14)))
        self.v_nav = tk.IntVar(value=0)
        for i, (text, icon) in enumerate((("Sprzedaż", "sale"), ("Raporty", "chart"),
                                          ("Produkty", "tag"), ("Ustawienia", "gear"))):
            ttk.Radiobutton(self.nav, text=text, value=i, variable=self.v_nav,
                            style="Nav.Toolbutton", compound="left", cursor="hand2",
                            image=(self.skin.icon(icon, 18, "#FFFFFF"),
                                   "selected", self.skin.icon(icon, 18)),
                            command=lambda n=i: self.nb.select(n)).pack(side="left",
                                                                       padx=(px(4), 0))
        self.lbl_sign = tk.Label(self.header, bg=COL_BAND, fg="#FFFFFF", bd=0, padx=0, pady=0,
                                 font=self.f_big)
        self.lbl_sign.pack(side="left", padx=(px(16), 0))
        self._sign_shown = None
        self.header.bind("<Configure>", self.refresh_sign)

        flap = self.skin.valance()
        self.valance = tk.Canvas(self.root, height=flap.height(), bg=COL_PAGE, bd=0,
                                 highlightthickness=0)
        self.valance.pack(side="top", fill="x")
        self.valance.bind("<Configure>", self._draw_valance)

    def _draw_valance(self, event):
        flap = self.skin.valance()
        step = flap.width()
        self.valance.delete("all")
        x = -((step - event.width % step) // 2)     # tak samo ucięta z lewej i z prawej
        while x < event.width:
            self.valance.create_image(x, 0, image=flap, anchor="nw")
            x += step

    def refresh_sign(self, event=None):
        """Rysuje nazwę stoiska na markizie."""
        room = self.header.winfo_width() - self.nav.winfo_reqwidth() - self.skin.px(56)
        if room < self.skin.px(80):
            return
        shown = (self.stall_name(), room)
        if shown == self._sign_shown:
            return
        self._sign_shown = shown
        image = self.skin.sign(*shown)
        if image is not None:
            self.lbl_sign.configure(image=image, text="")
        else:       # nietypowe znaki w nazwie: zwykła czcionka
            self.lbl_sign.configure(image="", text=shown[0])

    def set_status(self, msg):
        self.v_status.set("%s   %s" % (dt.datetime.now().strftime("%H:%M"), msg))

    def _on_tk_error(self, exc, val, tb):
        text = "".join(traceback.format_exception(exc, val, tb))
        log_error(self.data_dir, text)
        messagebox.showerror(APP_NAME, "Wystąpił nieoczekiwany błąd:\n%s\n\nSzczegóły zapisano "
                             "w pliku bledy.log w folderze z danymi." % (val,))

    def on_close(self):
        self.db.close()
        self.root.destroy()

    def stall_name(self):
        return self.db.get_setting("stall_name", "Moje stoisko") or "Moje stoisko"

    def _on_tab_changed(self, event=None):
        current = self.nb.select()
        self.v_nav.set(self.nb.index(current))
        if current == str(self.tab_rep):
            self.refresh_report()
        elif current == str(self.tab_sale):
            self.refresh_sales_list()
            self.cb_product.focus_set()

    # ---------- zakładka: Sprzedaż ----------
    def _build_sale_tab(self):
        t = self.tab_sale
        px = self.skin.px
        gap = px(8 if self.dense else 12)
        t.columnconfigure(1, weight=1)
        t.rowconfigure(0, weight=1)
        # szerokość lewej kolumny zależy tylko od okna, a nie od tego, co w niej jest
        left = ttk.Frame(t, width=px(394))
        left.pack_propagate(False)
        left.grid(row=0, column=0, sticky="nsew", padx=(0, px(14)))
        t.bind("<Configure>", lambda e: left.configure(
            width=min(max(px(394), int(e.width * 0.44)), px(620))))
        right = ttk.Frame(t)
        right.grid(row=0, column=1, sticky="nsew")

        self.v_date = tk.StringVar(value=fmt_date(dt.date.today()))
        self.v_product = tk.StringVar()
        self.v_qty = tk.StringVar(value="1")
        self.v_unit = tk.StringVar(value="szt.")
        self.v_price = tk.StringVar()
        self.v_value = tk.StringVar()

        # --- formularz ---
        f = self.form_frame = ttk.Frame(left, style="Sheet.TFrame",
                                        padding=(px(14), px(8 if self.dense else 11), px(14),
                                                 px(10 if self.dense else 13)))
        f.pack(fill="x")
        f.columnconfigure(4, weight=1)
        head = ttk.Frame(f, style="S.TFrame")
        head.grid(row=0, column=0, columnspan=5, sticky="ew")
        self.lbl_form = ttk.Label(head, text="Nowa sprzedaż", style="S.Head.TLabel")
        self.lbl_form.pack(side="left")
        b_prev = ttk.Button(head, image=self.skin.icon("left", 14), style="S.Icon.TButton",
                            command=lambda: self.shift_sale_date(-1))
        self.e_date = ttk.Entry(head, textvariable=self.v_date, width=10, font=self.f_normal,
                                justify="center")
        b_next = ttk.Button(head, image=self.skin.icon("right", 14), style="S.Icon.TButton",
                            command=lambda: self.shift_sale_date(1))
        self.btn_today = ttk.Button(head, text="Dziś", style="S.TButton",
                                    command=self.sale_date_today)
        self.btn_today.pack(side="right", padx=(px(5), 0))
        b_next.pack(side="right")
        self.e_date.pack(side="right", padx=px(3))
        b_prev.pack(side="right")
        Hint(b_prev, "Poprzedni dzień")
        Hint(b_next, "Następny dzień")
        self.e_date.bind("<Return>", self._on_sale_date_entered)
        self.e_date.bind("<KP_Enter>", self._on_sale_date_entered)
        self.e_date.bind("<FocusOut>", self._on_sale_date_entered)

        row_gap = px(6 if self.dense else 9)
        ttk.Label(f, text="Produkt", style="S.Small.TLabel").grid(
            row=1, column=0, columnspan=5, sticky="w", pady=(row_gap, px(2)))
        self.cb_product = ttk.Combobox(f, textvariable=self.v_product, width=20,
                                       font=self.f_mid)
        self.cb_product.grid(row=2, column=0, columnspan=5, sticky="ew")
        self.cb_product.bind("<<ComboboxSelected>>", self._on_product_chosen)
        self.cb_product.bind("<Return>", self._on_product_return)
        self.cb_product.bind("<KP_Enter>", self._on_product_return)
        self.cb_product.bind("<FocusOut>", self._on_product_chosen)
        self.cb_product.bind("<KeyRelease>", self._on_product_typing)

        for c, text in enumerate(("Ilość", "Jednostka", "Cena (zł)", "Wartość (zł)")):
            ttk.Label(f, text=text, style="S.Small.TLabel").grid(
                row=3, column=c, sticky="w", pady=(row_gap, px(2)), padx=(px(8) if c else 0, 0))
        self.e_qty = ttk.Entry(f, textvariable=self.v_qty, width=5, font=self.f_mid,
                               justify="right")
        self.cb_unit = ttk.Combobox(f, textvariable=self.v_unit, values=UNITS, width=6,
                                    font=self.f_mid)
        self.e_price = ttk.Entry(f, textvariable=self.v_price, width=7, font=self.f_mid,
                                 justify="right")
        self.e_value = ttk.Entry(f, textvariable=self.v_value, width=8, font=self.f_big,
                                 justify="right")
        for c, w in enumerate((self.e_qty, self.cb_unit, self.e_price, self.e_value)):
            w.grid(row=4, column=c, sticky="nsew", padx=(px(8) if c else 0, 0))
        for key in ("<Return>", "<KP_Enter>"):
            self.e_qty.bind(key, self._on_qty_return)
            self.e_price.bind(key, self.save_sale)
            self.e_value.bind(key, self.save_sale)
        self.btn_add = ttk.Button(f, text="Dodaj sprzedaż", style="S.Main.TButton",
                                  image=self.skin.icon("plus", 16, "#FFFFFF"), compound="left",
                                  command=self.save_sale)
        self.btn_cancel = ttk.Button(f, text="Anuluj poprawianie", style="S.Quiet.TButton",
                                     image=self.skin.icon("x", 14, "COL_TEXT2"), compound="left",
                                     command=self.reset_sale_form)
        self.lbl_hint = ttk.Label(f, text="Wybierz produkt, wpisz ilość i naciśnij Enter. "
                                          "Wartość liczy się sama – można ją zmienić, np. przy "
                                          "rabacie.", style="S.Small.TLabel", justify="left",
                                  wraplength=px(340))
        if not self.dense:
            self.lbl_hint.grid(row=7, column=0, columnspan=5, sticky="ew", pady=(px(9), 0))
            self._wrap_to(self.lbl_hint, f, px(28))
        self._form_wide = None
        f.bind("<Configure>", self._fit_form, add="+")

        self.v_qty.trace_add("write", self._recalc_value)
        self.v_price.trace_add("write", self._recalc_value)

        # --- szybki wybór: cenówki w przewijanym polu (suwak, kółko myszy) ---
        ttk.Label(left, text="Szybki wybór produktu", style="Bold.TLabel").pack(
            anchor="w", pady=(gap, px(5)))
        self.quick_frame = ttk.Frame(left)
        self.quick_frame.pack(fill="both", expand=True)
        self.quick_frame.rowconfigure(0, weight=1)
        self.quick_frame.columnconfigure(0, weight=1)
        self.quick_canvas = tk.Canvas(self.quick_frame, highlightthickness=0, bd=0, bg=COL_PAGE,
                                      width=px(340), height=px(60), yscrollincrement=px(20))
        self.quick_canvas.grid(row=0, column=0, sticky="nsew")
        self.quick_sb = ttk.Scrollbar(self.quick_frame, orient="vertical",
                                      style="Page.Vertical.TScrollbar",
                                      command=self.quick_canvas.yview)
        self.quick_sb.grid(row=0, column=1, sticky="ns", padx=(px(6), 0))
        self.quick_sb.grid_remove()
        self.quick_canvas.configure(yscrollcommand=self.quick_sb.set)
        self.quick_frame.bind("<Configure>", self._layout_tags)
        self.quick_canvas.bind("<Motion>", self._on_tag_motion)
        self.quick_canvas.bind("<Leave>", self._on_tag_motion)
        self.quick_canvas.bind("<Button-1>", self._on_tag_press)
        self.quick_canvas.bind("<ButtonRelease-1>", self._on_tag_release)
        self.root.bind_all("<MouseWheel>", self._on_quick_wheel, add="+")
        self.root.bind_all("<Button-4>", self._on_quick_wheel, add="+")
        self.root.bind_all("<Button-5>", self._on_quick_wheel, add="+")

        # --- tablica z utargiem dnia ---
        right.columnconfigure(0, weight=1)
        right.rowconfigure(1, weight=1)
        board = ttk.Frame(right, style="Board.TFrame",
                          padding=(px(18), px(7 if self.dense else 11), px(18),
                                   px(7 if self.dense else 10)))
        board.grid(row=0, column=0, sticky="ew")
        board.columnconfigure(0, weight=1)
        self.lbl_sale_day = ttk.Label(board, style="B.TLabel")
        self.lbl_sale_day.grid(row=0, column=0, columnspan=2, sticky="w")
        self.lbl_day_total = ttk.Label(board, style="B.Hero.TLabel")
        self.lbl_day_total.grid(row=1, column=0, sticky="w")
        self.lbl_day_count = ttk.Label(board, style="B.Count.TLabel")
        self.lbl_day_count.grid(row=1, column=1, sticky="se", pady=(0, px(6)))

        # --- lista sprzedaży dnia ---
        sheet = ttk.Frame(right, style="Sheet.TFrame", padding=px(8))
        sheet.grid(row=1, column=0, sticky="nsew", pady=(gap, 0))
        sheet.columnconfigure(0, weight=1)
        sheet.rowconfigure(0, weight=1)
        self.tree_sales = self._table(sheet, (
            ("time", "Godz.", 58, "center", False), ("product", "Produkt", 150, "w", True),
            ("qty", "Ilość", 92, "e", False), ("price", "Cena", 92, "e", False),
            ("value", "Wartość", 108, "e", False)))
        self.tree_sales.bind("<Double-1>", lambda e: self.edit_selected_sale())
        self.tree_sales.bind("<Delete>", lambda e: self.delete_selected_sale())
        self.lbl_empty = ttk.Label(self.tree_sales, style="S.Muted.TLabel", justify="center",
                                   image=self.skin.icon("sale", 40, "COL_FIELD"), compound="top",
                                   text="Tego dnia nie ma jeszcze sprzedaży.\n"
                                        "Wpisz ją w polach po lewej.")

        foot = ttk.Frame(sheet, style="S.TFrame")
        foot.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(px(8), 0))
        which = "" if self.narrow else " zaznaczoną"
        ttk.Button(foot, text="Popraw" + which, style="S.TButton", compound="left",
                   image=self.skin.icon("edit"), command=self.edit_selected_sale).pack(
            side="left")
        ttk.Button(foot, text="Usuń" + which, style="S.TButton", compound="left",
                   image=self.skin.icon("trash", 16, "COL_BAD"),
                   command=self.delete_selected_sale).pack(side="left", padx=px(6))

    def _fit_form(self, event):
        """Przycisk „Dodaj” stoi obok pól, a na wąskim oknie - pod nimi."""
        px = self.skin.px
        fields = sum(w.winfo_reqwidth() for w in (self.e_qty, self.cb_unit, self.e_price,
                                                  self.e_value))
        button = self.f_mid_b.measure("Zapisz poprawkę") + px(16 + 6 + 2 * 14 + 4)
        wide = event.width >= fields + button + px(4 * 8 + 2 * 16)
        if wide == self._form_wide:
            return
        self._form_wide = wide
        for c, weight in enumerate((4, 5, 5, 6)):
            self.form_frame.columnconfigure(c, weight=0 if wide else weight)
        if wide:
            self.btn_add.grid(row=4, column=4, columnspan=1, sticky="nsew", padx=(px(8), 0),
                              pady=0)
        else:
            self.btn_add.grid(row=5, column=0, columnspan=5, sticky="ew", padx=0,
                              pady=(px(8 if self.dense else 10), 0))

    def _table(self, parent, columns, **kw):
        """Tabela z suwakiem: columns = [(id, nagłówek, szerokość, wyrównanie, rozciągana)]."""
        tree = ttk.Treeview(parent, columns=[c[0] for c in columns], show="headings",
                            selectmode="browse", **kw)
        px = self.skin.px
        for c, text, width, anchor, stretch in columns:
            tree.heading(c, text=text, anchor=anchor)
            tree.column(c, width=px(width), minwidth=px(30), anchor=anchor, stretch=stretch)
        free = [(c, px(width)) for c, _, width, _, stretch in columns if stretch]
        fixed = []                  # (kolumna, zwykła szerokość, najmniejsza szerokość)
        for c, text, width, _, stretch in columns:
            if not stretch:
                least = self.f_bold.measure(text) + px(9)
                fixed.append((c, max(px(width), least), max(least, int(px(width) * 0.78))))

        def fit(event):             # wszystkie kolumny mają się zmieścić w tabeli
            room = event.width - px(104) * len(free)
            lack = sum(w for _, w, _ in fixed) - room
            spare = sum(w - least for _, w, least in fixed)
            part = min(1.0, lack / float(spare)) if lack > 0 and spare else 0.0
            left = event.width
            for c, w, least in fixed:
                w -= int((w - least) * part)
                tree.column(c, width=w)
                left -= w
            for c, w in free:
                tree.column(c, width=max(px(30), left * w // sum(v for _, v in free)))
        tree.bind("<Configure>", fit)
        sb = ttk.Scrollbar(parent, orient="vertical", command=tree.yview)
        tree.grid(row=0, column=0, sticky="nsew")
        sb.grid(row=0, column=1, sticky="ns", padx=(px(5), 0))
        sb.grid_remove()

        def show(first, last):              # suwak widać tylko, gdy jest co przewijać
            sb.set(first, last)
            if float(first) <= 0 and float(last) >= 1:
                sb.grid_remove()
            else:
                sb.grid()
        tree.configure(yscrollcommand=show)
        self._color_rows(tree)
        return tree

    def _color_rows(self, tree):
        tree.tag_configure("odd", background=COL_ZEBRA)
        tree.tag_configure("new", background=COL_NEW)       # dopiero co dodana sprzedaż
        tree.tag_configure("off", foreground=COL_MUTED)     # produkt ukryty przy sprzedaży
        tree.tag_configure("total", font=self.f_bold, background=COL_HEAD)

    def _wrap_to(self, label, parent, margin):
        """Łamie długi tekst do bieżącej szerokości okienka."""
        parent.bind("<Configure>", lambda e: label.configure(
            wraplength=max(self.skin.px(160), e.width - margin - self.skin.px(4))), add="+")

    def _whole_or_hidden(self, label):
        """Dopisek, na który brakuje miejsca, znika w całości (zamiast pokazywać pół wiersza)."""
        shown = str(label.cget("style"))
        hidden = shown.replace("Small", "Hidden")
        label.bind("<Configure>", lambda e: label.configure(
            style=shown if e.height >= label.winfo_reqheight() - 2 else hidden), add="+")

    def _recalc_value(self, *args):
        q = parse_dec(self.v_qty.get())
        pr = parse_dec(self.v_price.get())
        if q is None or pr is None:
            return
        self.v_value.set(fmt_dec_input(to_gr(q * pr)))

    def _on_product_typing(self, event=None):
        if event is not None and event.keysym in (
                "Up", "Down", "Return", "KP_Enter", "Tab", "Escape", "Left", "Right",
                "Home", "End", "Shift_L", "Shift_R", "Control_L", "Control_R"):
            return
        text = self.v_product.get().strip().lower()
        names = self.product_names
        if text:
            match = [n for n in names if text in n.lower()]
            self.cb_product["values"] = match or names
        else:
            self.cb_product["values"] = names
        self._choose_tag(next((n for n in names if n.lower() == text), None))

    def _on_product_chosen(self, event=None):
        name = self.v_product.get().strip()
        if not name or name == self.last_product:
            return
        p = self.db.product_by_name(name)
        self.last_product = name
        if p:
            if p["name"] != name:
                self.v_product.set(p["name"])
                self.last_product = p["name"]
            self.v_unit.set(p["unit"])
            self.v_price.set(fmt_dec_input(p["price_gr"]))
        self._choose_tag(self.last_product)

    def _on_product_return(self, event=None):
        self._on_product_chosen()
        self.e_qty.focus_set()
        self.e_qty.select_range(0, "end")
        return "break"

    def _on_qty_return(self, event=None):
        if not self.v_price.get().strip():
            self.e_price.focus_set()
            return "break"
        return self.save_sale()

    def quick_pick(self, name):
        self.v_product.set(name)
        self._on_product_chosen()
        self.v_qty.set("1")
        self.e_qty.focus_set()
        self.e_qty.select_range(0, "end")
        self.e_qty.icursor("end")

    def shift_sale_date(self, days):
        d = parse_date(self.v_date.get()) or self.sale_list_date
        self.v_date.set(fmt_date(d + dt.timedelta(days=days)))
        self.refresh_sales_list()

    def sale_date_today(self):
        self.v_date.set(fmt_date(dt.date.today()))
        self.refresh_sales_list()

    def _on_sale_date_entered(self, event=None):
        d = parse_date(self.v_date.get())
        if d is None:
            self.v_date.set(fmt_date(self.sale_list_date))
            messagebox.showwarning(APP_NAME, "Nieprawidłowa data. Wpisz np. %s" %
                                   fmt_date(dt.date.today()))
            return
        self.v_date.set(fmt_date(d))
        if d != self.sale_list_date:
            self.refresh_sales_list()

    def save_sale(self, event=None):
        d = parse_date(self.v_date.get())
        if d is None:
            messagebox.showwarning(APP_NAME, "Nieprawidłowa data sprzedaży.")
            self.e_date.focus_set()
            return "break"
        name = " ".join(self.v_product.get().split())
        if not name:
            messagebox.showwarning(APP_NAME, "Wpisz albo wybierz produkt.")
            self.cb_product.focus_set()
            return "break"
        self._on_product_chosen()
        name = " ".join(self.v_product.get().split())
        qty = parse_dec(self.v_qty.get())
        if qty is None or qty <= 0:
            messagebox.showwarning(APP_NAME, "Wpisz ilość większą od zera, np. 1 albo 2,5.")
            self.e_qty.focus_set()
            return "break"
        price = parse_dec(self.v_price.get())
        if price is None or price < 0:
            messagebox.showwarning(APP_NAME, "Wpisz cenę za jednostkę, np. 12,50.")
            self.e_price.focus_set()
            return "break"
        value = parse_dec(self.v_value.get())
        if value is None:
            value = qty * price
        total_gr = to_gr(value)
        if total_gr <= 0:
            messagebox.showwarning(APP_NAME, "Wartość sprzedaży musi być większa od zera.")
            self.e_value.focus_set()
            return "break"
        if total_gr > 500000 and not messagebox.askyesno(
                APP_NAME, "Wartość tej sprzedaży to %s.\nCzy to na pewno dobra kwota?" %
                fmt_money(total_gr)):
            return "break"
        unit = self.v_unit.get().strip() or "szt."
        price_gr = to_gr(price)

        if self.editing_sale_id:
            self.db.update_sale(self.editing_sale_id, d, name, qty, unit, price_gr, total_gr)
            self._new_sale_id = self.editing_sale_id
            msg = "Zapisano poprawkę: %s – %s" % (name, fmt_money(total_gr))
        else:
            time_s = dt.datetime.now().strftime("%H:%M") if d == dt.date.today() else ""
            self._new_sale_id = self.db.add_sale(d, time_s, name, qty, unit, price_gr, total_gr)
            msg = "Dodano: %s, %s – %s" % (name, fmt_qty(qty, unit), fmt_money(total_gr))
            if self.db.ensure_product(name, price_gr, unit):
                msg += " · nowy produkt dopisany do listy"
                self.refresh_products()
        self.set_status(msg)
        self.reset_sale_form()
        self.v_date.set(fmt_date(d))
        self.refresh_sales_list()
        return "break"

    def reset_sale_form(self):
        self.editing_sale_id = None
        self.last_product = None
        self.v_product.set("")
        self.v_price.set("")
        self.v_qty.set("1")
        self.v_value.set("")
        self.v_unit.set("szt.")
        self.cb_product["values"] = self.product_names
        self.lbl_form.configure(text="Nowa sprzedaż")
        self.btn_add.configure(text="Dodaj sprzedaż",
                               image=self.skin.icon("plus", 16, "#FFFFFF"))
        self.btn_cancel.grid_forget()
        self._choose_tag(None)
        self.e_qty.selection_clear()
        self.cb_product.focus_set()

    def _selected_sale_id(self):
        sel = self.tree_sales.selection()
        if not sel:
            messagebox.showinfo(APP_NAME, "Najpierw kliknij sprzedaż na liście.")
            return None
        return int(sel[0])

    def edit_selected_sale(self):
        sid = self._selected_sale_id()
        if sid is None:
            return
        r = self.db.get_sale(sid)
        if r is None:
            return
        self.editing_sale_id = sid
        self.v_date.set(fmt_date(parse_iso(r["sale_date"])))
        self.v_product.set(r["product"])
        self.last_product = r["product"]
        self.v_unit.set(r["unit"])
        self.v_qty.set(fmt_qty(r["qty"]))
        self.v_price.set(fmt_dec_input(r["price_gr"]))
        self.v_value.set(fmt_dec_input(r["total_gr"]))
        self.lbl_form.configure(text="Poprawka")
        self.btn_add.configure(text="Zapisz poprawkę",
                               image=self.skin.icon("check", 16, "#FFFFFF"))
        self.btn_cancel.grid(row=6, column=0, columnspan=5, sticky="ew",
                             pady=(self.skin.px(6), 0))
        self._choose_tag(r["product"])
        self.e_qty.focus_set()
        self.e_qty.select_range(0, "end")

    def delete_selected_sale(self):
        sid = self._selected_sale_id()
        if sid is None:
            return
        r = self.db.get_sale(sid)
        if r is None:
            return
        if not messagebox.askyesno(APP_NAME, "Usunąć tę sprzedaż?\n\n%s, %s – %s" % (
                r["product"], fmt_qty(r["qty"], r["unit"]), fmt_money(r["total_gr"]))):
            return
        self.db.delete_sale(sid)
        if self.editing_sale_id == sid:
            self.reset_sale_form()
        self.set_status("Usunięto sprzedaż: %s – %s" % (r["product"], fmt_money(r["total_gr"])))
        self.refresh_sales_list()

    def refresh_sales_list(self):
        d = parse_date(self.v_date.get()) or dt.date.today()
        self.sale_list_date = d
        rows = self.db.sales_between(d, d + ONE_DAY)
        tree = self.tree_sales
        tree.delete(*tree.get_children())
        total = 0
        fresh, self._new_sale_id = self._new_sale_id, None
        for i, r in enumerate(rows):
            plain = ("odd",) if i % 2 else ()
            tree.insert("", "end", iid=str(r["id"]),
                        tags=("new",) if r["id"] == fresh else plain,
                        values=(r["sale_time"] or "–", r["product"],
                                fmt_qty(r["qty"], r["unit"]), fmt_money(r["price_gr"]),
                                fmt_money(r["total_gr"])))
            total += r["total_gr"]
            if r["id"] == fresh:
                self.root.after(1800, self._calm_row, str(fresh), plain)
        if rows:
            tree.see(str(fresh) if fresh and tree.exists(str(fresh)) else str(rows[-1]["id"]))
            self.lbl_empty.place_forget()
        else:
            self.lbl_empty.place(relx=0.5, rely=0.45, anchor="center")
        today = d == dt.date.today()
        self.lbl_sale_day.configure(text="Utarg %s, %s %s" % (
            "dziś" if today else "z dnia", WEEKDAYS[d.weekday()], fmt_date(d)))
        self.lbl_day_total.configure(text=fmt_money(total))
        self.lbl_day_count.configure(text=plural_sales(len(rows)))
        # żółty przycisk przypomina, że sprzedaż trafi na inny dzień niż dzisiejszy
        self.btn_today.configure(style="S.TButton" if today else "S.Today.TButton")

    def _calm_row(self, iid, tags):
        """Gasi podświetlenie dopiero co dodanej sprzedaży."""
        try:
            if self.tree_sales.exists(iid):
                self.tree_sales.item(iid, tags=tags)
        except tk.TclError:
            pass

    def refresh_quick_buttons(self):
        self.quick_canvas.yview_moveto(0)
        self._layout_tags()

    def _plan_tags(self, prods, width):
        """Układ cenówek na podaną szerokość: (kolumny, szerokość cenówki, rzędy, wysokość).
        Rząd to (y, liczba wierszy nazwy, nazwy podzielone na wiersze)."""
        px = self.skin.px
        gap = px(7)
        cols = max(2, (width + gap) // (px(128) + gap))
        w = (width - gap * (cols - 1)) // cols
        rows, y = [], 0
        for start in range(0, len(prods), cols):
            names = [self._tag_lines(p["name"], w - px(18)) for p in prods[start:start + cols]]
            lines = max(len(n) for n in names)
            rows.append((y, lines, names))
            y += self._tag_size(lines)[0] + gap
        return cols, w, rows, y - gap

    def _layout_tags(self, event=None):
        """Rozkłada cenówki aktywnych produktów w tylu kolumnach, ile się zmieści."""
        c = self.quick_canvas
        px = self.skin.px
        box = event or self.quick_frame
        width = box.width if event else box.winfo_width()
        height = box.height if event else box.winfo_height()
        c.delete("all")
        self._tags = []
        self._tag_looks = {}
        self._tag_hover = self._tag_pressed = None
        if width < px(100):
            return
        prods = [p for p in self.products_cache if p["active"]]
        if not prods:
            c.create_text(px(2), px(4), anchor="nw", width=width - px(8), font=self.f_normal,
                          fill=COL_TEXT2,
                          text="Tu pojawią się cenówki z produktami. Produkty dopisują się same "
                               "przy sprzedaży albo dodasz je w zakładce „Produkty”.")
            c.configure(scrollregion=(0, 0, width, 1))
            self.quick_sb.grid_remove()
            c.yview_moveto(0)
            return
        cols, w, rows, total = self._plan_tags(prods, width)
        if total > height:                  # nie mieszczą się: miejsce na suwak
            width -= self.quick_sb.winfo_reqwidth() + px(6)
            cols, w, rows, total = self._plan_tags(prods, width)
            self.quick_sb.grid()
        else:
            self.quick_sb.grid_remove()
        if w != getattr(self, "_tag_width", None):
            self._tag_width = w
            self.skin.forget_tags()
        prods = iter(prods)
        for y, lines, names in rows:
            for i, name in enumerate(names):
                p, x = next(prods), i * (w + px(7))
                item, h = self._draw_tag(c, x, y, w, name, p["price_gr"], p["unit"], lines)
                self._tags.append((x, y, x + w, y + h, p["name"], item, lines))
        c.configure(scrollregion=(0, 0, width, max(total, height)))
        if total <= height:
            c.yview_moveto(0)
        if self._tag_chosen:
            self._paint_tags()

    def _tag_lines(self, name, width):
        """Dzieli nazwę na najwyżej dwa wiersze, możliwie równe."""
        measure = self.f_normal.measure

        def cut(s):
            while s and measure(s + "…") > width:
                s = s[:-1]
            return s.rstrip() + "…"

        if measure(name) <= width:
            return [name]
        words = name.split(" ")
        best = None
        for i in range(1, len(words)):
            pair = [" ".join(words[:i]), " ".join(words[i:])]
            longest = max(measure(s) for s in pair)
            if longest <= width and (best is None or longest < best[0]):
                best = (longest, pair)
        if best:
            return best[1]
        first = words.pop(0)
        if measure(first) > width:
            return [cut(name)]
        while words and measure(first + " " + words[0]) <= width:
            first += " " + words.pop(0)
        return [first, cut(" ".join(words))]

    def _tag_size(self, lines):
        """Wysokość cenówki i jej żółtego paska."""
        px = self.skin.px
        strip = px(25)
        return px(12) + lines * self.f_normal.metrics("linespace") + strip + px(2), strip

    def _draw_tag(self, canvas, x, y, w, name_lines, price_gr, unit, lines, state=""):
        """Rysuje jedną cenówkę. Zwraca (element obrazka, wysokość)."""
        px = self.skin.px
        h, strip = self._tag_size(lines)
        item = canvas.create_image(x, y, anchor="nw", image=self.skin.tag(state, w, h, strip))
        canvas.create_text(x + px(9), y + px(6), anchor="nw", text="\n".join(name_lines),
                           font=self.f_normal, fill=COL_TEXT)
        base = y + h - px(2) - strip // 2
        price, unit = fmt_money(price_gr), "/ " + unit
        room = w - px(9 + 5 + 3) - self.f_small.measure(unit)
        font = self.f_mid_b if self.f_mid_b.measure(price) <= room else self.f_bold
        canvas.create_text(x + px(9), base, anchor="w", text=price, font=font, fill=COL_TEXT)
        left = px(9 + 3) + font.measure(price)
        if left + self.f_small.measure(unit) <= w - px(3):      # bardzo długą jednostkę pomija
            canvas.create_text(x + left, base + px(1), anchor="w", text=unit,
                               font=self.f_small, fill=COL_TAG_TEXT)
        return item, h

    def _paint_tags(self):
        for i, (x, y, x2, y2, name, item, lines) in enumerate(self._tags):
            if i == self._tag_pressed and i == self._tag_hover:
                state = "press"
            elif i == self._tag_hover:
                state = "hover"
            else:
                state = "chosen" if name == self._tag_chosen else ""
            if state != self._tag_looks.get(i, ""):
                self._tag_looks[i] = state
                h, strip = self._tag_size(lines)
                self.quick_canvas.itemconfigure(item,
                                                image=self.skin.tag(state, x2 - x, h, strip))

    def _choose_tag(self, name):
        """Zaznacza ramką cenówkę produktu, który jest teraz w formularzu."""
        if name != self._tag_chosen:
            self._tag_chosen = name
            self._paint_tags()

    def _tag_at(self, event):
        x, y = self.quick_canvas.canvasx(event.x), self.quick_canvas.canvasy(event.y)
        for i, tag in enumerate(self._tags):
            if tag[0] <= x < tag[2] and tag[1] <= y < tag[3]:
                return i
        return None

    def _on_tag_motion(self, event):
        i = None if str(event.type) in ("8", "Leave") else self._tag_at(event)
        if i != self._tag_hover:
            self._tag_hover = i
            self.quick_canvas.configure(cursor="hand2" if i is not None else "")
            self._paint_tags()

    def _on_tag_press(self, event):
        self._tag_pressed = self._tag_hover = self._tag_at(event)
        self._paint_tags()

    def _on_tag_release(self, event):
        i, self._tag_pressed = self._tag_pressed, None
        if i is not None and i == self._tag_at(event):
            self.quick_pick(self._tags[i][4])
        self._paint_tags()

    def _quick_needs_scroll(self):
        region = str(self.quick_canvas.cget("scrollregion")).split()
        return len(region) == 4 and float(region[3]) > self.quick_canvas.winfo_height() + 1

    def _on_quick_wheel(self, event):
        """Kółko myszy przewija przyciski, gdy kursor jest nad polem szybkiego wyboru."""
        try:
            w = self.root.winfo_containing(event.x_root, event.y_root)
        except (KeyError, tk.TclError):
            return None
        qp = str(self.quick_frame)
        if w is None or not (str(w) == qp or str(w).startswith(qp + ".")):
            return None
        if not self._quick_needs_scroll():
            return "break"
        if event.num == 4:
            step = -1
        elif event.num == 5:
            step = 1
        else:
            step = -1 if event.delta > 0 else 1
        self.quick_canvas.yview_scroll(step * 3, "units")
        return "break"

    # ---------- zakładka: Raporty ----------
    def _build_report_tab(self):
        t = self.tab_rep
        px = self.skin.px
        gap = px(8 if self.dense else 12)
        bar = ttk.Frame(t)
        bar.pack(fill="x")
        self.v_mode = tk.StringVar(value="day")
        for text, m, part in (("Dzienny", "day", "L"), ("Miesięczny", "month", "M"),
                              ("Roczny", "year", "R")):
            ttk.Radiobutton(bar, text=text, value=m, variable=self.v_mode,
                            style="Seg%s.Toolbutton" % part, cursor="hand2",
                            command=self.refresh_report).pack(side="left")
        prev = ttk.Button(bar, image=self.skin.icon("left", 14), style="Icon.TButton",
                          command=lambda: self.shift_report(-1))
        prev.pack(side="left", padx=(px(9 if self.narrow else 16), 0))
        self.lbl_period = ttk.Label(bar, style="Bold.TLabel" if self.narrow else "Head.TLabel",
                                    anchor="center", width=23 if self.narrow else 21)
        self.lbl_period.pack(side="left", padx=px(4))
        nxt = ttk.Button(bar, image=self.skin.icon("right", 14), style="Icon.TButton",
                         command=lambda: self.shift_report(1))
        nxt.pack(side="left")
        Hint(prev, "Poprzedni okres")
        Hint(nxt, "Następny okres")
        self.btn_current = ttk.Button(bar, text="Bieżący", command=self.report_current)
        if self.narrow:
            self.btn_current.configure(image=self.skin.icon("calendar"), compound="image")
        Hint(self.btn_current, "Wróć do bieżącego okresu")
        self.btn_current.pack(side="left", padx=(px(8), 0))
        self.v_rep_date = tk.StringVar(value=fmt_date(self.rep_anchor))
        e = ttk.Entry(bar, textvariable=self.v_rep_date, width=10, justify="center",
                      style="Page.TEntry")
        if not self.slim:           # na najwęższych ekranach zostają same strzałki
            e.pack(side="left", padx=(px(8), 0))
        Hint(e, "Wpisz datę, żeby przejść do jej raportu")
        e.bind("<Return>", self._on_rep_date)
        e.bind("<KP_Enter>", self._on_rep_date)
        e.bind("<FocusOut>", self._on_rep_date)

        # zapis i druk; gdy brakuje miejsca, zostają same ikony z podpowiedzią
        self.export_buttons = []
        for text, icon, command, hint in (
                ("PDF", "pdf", self.save_pdf, "Zapisz raport jako PDF"),
                ("Word", "word", self.save_docx, "Zapisz raport jako dokument Word"),
                ("Excel", "excel", self.export_csv, "Zapisz sprzedaż do pliku dla Excela"),
                ("Drukuj", "print", self.print_report, "Wydrukuj raport")):
            b = ttk.Button(bar, text=text, image=self.skin.icon(icon, 18), compound="left",
                           command=command)
            self.export_buttons.append(b)
            Hint(b, hint)
        for b in reversed(self.export_buttons):
            b.pack(side="right", padx=(px(6), 0))
        self._export_full = None
        bar.bind("<Configure>", self._fit_export_buttons)

        body = ttk.Frame(t)
        body.pack(fill="both", expand=True, pady=(gap, 0))
        body.columnconfigure(1, weight=1)
        body.rowconfigure(0, weight=1)
        self.rep_left = ttk.Frame(body, width=px(294 if self.slim else 356))
        self.rep_left.grid(row=0, column=0, sticky="nsew", padx=(0, px(14)))
        self.rep_left.pack_propagate(False)
        right = ttk.Frame(body)
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        right.rowconfigure(0, weight=9, minsize=px(170))
        right.rowconfigure(1, weight=11, minsize=px(150))
        sheet = ttk.Frame(right, style="Sheet.TFrame", padding=px(3))
        sheet.grid(row=0, column=0, sticky="nsew")
        self.chart = tk.Canvas(sheet, height=px(150), width=px(300), bg=COL_SHEET, bd=0,
                               highlightthickness=0)
        self.chart.pack(fill="both", expand=True)
        self.chart.bind("<Configure>", lambda e: self.draw_chart())
        self.rep_nb = ttk.Notebook(right, style="Tables.TNotebook", height=px(120))
        self.rep_nb.grid(row=1, column=0, sticky="nsew", pady=(gap, 0))

    def _fit_export_buttons(self, event):
        """Na wąskim oknie przyciski zapisu pokazują same ikony, żeby żaden nie był ucięty."""
        if self._export_full is None:
            self._export_full = sum(w.winfo_reqwidth() for w in event.widget.winfo_children())
            self._export_full += self.skin.px(72)       # odstępy między przyciskami
        compound = "left" if event.width >= self._export_full else "image"
        for b in self.export_buttons:
            if str(b.cget("compound")) != compound:
                b.configure(compound=compound)

    def _on_rep_date(self, event=None):
        d = parse_date(self.v_rep_date.get())
        if d is None:
            self.v_rep_date.set(fmt_date(self.rep_anchor))
            messagebox.showwarning(APP_NAME, "Nieprawidłowa data. Wpisz np. %s" %
                                   fmt_date(dt.date.today()))
            return
        if d != self.rep_anchor:
            self.rep_anchor = d
            self.refresh_report()

    def shift_report(self, step):
        m = self.v_mode.get()
        a = self.rep_anchor
        if m == "day":
            a = a + dt.timedelta(days=step)
        elif m == "month":
            a = add_months(a.replace(day=1), step)
        else:
            a = safe_date(a.year + step, a.month, a.day)
        self.rep_anchor = a
        self.refresh_report()

    def report_current(self):
        self.rep_anchor = dt.date.today()
        self.refresh_report()

    def refresh_report(self):
        rep = build_report(self.db, self.v_mode.get(), self.rep_anchor)
        self.report = rep
        self.lbl_period.configure(text=cap(rep.period_label))
        self.v_rep_date.set(fmt_date(self.rep_anchor))
        self._fill_report_left(rep)
        self.draw_chart()
        self._fill_report_tables(rep)

    def _fill_report_left(self, rep):
        L = self.rep_left
        px = self.skin.px
        for w in L.winfo_children():
            w.destroy()
        v = self._gap(2, 5, 11)
        board = ttk.Frame(L, style="Board.TFrame", padding=(px(18), v, px(18), v))
        board.pack(fill="x")
        label = ttk.Label(board, text="Utarg", style="B.TLabel")
        value = ttk.Label(board, text=fmt_money(rep.total), style="B.Hero.TLabel")
        if self.dense:              # na małym ekranie w jednym wierszu
            label.pack(side="left")
            value.pack(side="right")
        else:
            label.pack(anchor="w")
            value.pack(anchor="w")

        side = px(12 if self.slim else 16)
        sheet = ttk.Frame(L, style="Sheet.TFrame",
                          padding=(side, px(4 if self.dense else 10), side,
                                   px(4 if self.dense else 12)))
        sheet.pack(fill="both", expand=True, pady=(px(6 if self.dense else 12), 0))
        line = self._gap(0, 1, 4)
        room = px(262 if self.slim else 316)
        for label, value in rep.stats:
            # opis bierze tyle miejsca, ile potrzebuje, a wartość resztę (co najmniej połowę)
            value_w = min(self.f_bold.measure(value) + px(2), room // 2)
            label_w = min(self.f_normal.measure(label) + px(2), room - value_w)
            row = ttk.Frame(sheet, style="S.TFrame")
            row.pack(fill="x", pady=line)
            ttk.Label(row, text=label, style="S.Muted.TLabel", wraplength=label_w).pack(
                side="left", anchor="n")
            ttk.Label(row, text=value, style="S.Bold.TLabel", wraplength=room - label_w,
                      justify="right").pack(side="right", anchor="n")

        if rep.comparisons:
            ttk.Frame(sheet, style="Line.TFrame", height=max(1, px(1))).pack(
                fill="x", pady=self._gap(2, 3, 10))
            head = ttk.Label(sheet, text="Porównanie",
                             style="S.Bold.TLabel" if self.tiny else "S.Head.TLabel")
            head.pack(anchor="w")
            for label, prev, cur in rep.comparisons:
                ttk.Label(sheet, text=label, style="S.Muted.TLabel",
                          wraplength=px(266 if self.slim else 320)).pack(
                    anchor="w", pady=(self._gap(0, 2, 7), 0))
                row = ttk.Frame(sheet, style="S.TFrame")
                row.pack(fill="x")
                if prev <= 0:
                    ttk.Label(row, text="brak sprzedaży w tamtym okresie",
                              style="S.TLabel").pack(side="left")
                    continue
                direction, pct_s, diff_s = change_parts(prev, cur)
                if direction != "same":
                    icon, color = {"up": ("tri_up", "COL_GOOD"),
                                   "down": ("tri_down", "COL_BAD")}[direction]
                    ttk.Label(row, image=self.skin.icon(icon, 16, color),
                              style="S.TLabel").pack(side="left")
                ttk.Label(row, text="%s  (%s)" % (pct_s, diff_s), style="S.Bold.TLabel").pack(
                    side="left", padx=(px(3), 0))
                ttk.Label(row, text="wtedy %s" % fmt_money(prev), style="S.Small.TLabel").pack(
                    side="right")
            if rep.partial_note:
                Hint(head, rep.partial_note)
                note = ttk.Label(sheet, text=rep.partial_note, style="S.Small.TLabel",
                                 wraplength=px(266 if self.slim else 320), justify="left")
                note.pack(anchor="w", pady=(px(1 if self.dense else 10), 0))
                self._whole_or_hidden(note)

    def draw_chart(self):
        c = self.chart
        c.delete("all")
        if self.report is None:
            return
        w, h = c.winfo_width(), c.winfo_height()
        if w < 60 or h < 60:
            return
        pad = 14 * self.scale
        painter = CanvasPainter(c, self.scale, self.family, self._fonts)
        draw_chart_spec(painter, self.report.chart, pad, pad, w - 2 * pad, h - 2 * pad)

    def _fill_report_tables(self, rep):
        try:
            sel = self.rep_nb.index(self.rep_nb.select()) if self.rep_tab_frames else 0
        except tk.TclError:
            sel = 0
        for fr in self.rep_tab_frames:
            self.rep_nb.forget(fr)
            fr.destroy()
        self.rep_tab_frames = []
        px = self.skin.px
        for tb in rep.tables:
            fr = ttk.Frame(self.rep_nb, style="S.TFrame", padding=px(6))
            fr.columnconfigure(0, weight=1)
            fr.rowconfigure(0, weight=1)
            ids = ["c%d" % i for i in range(len(tb["columns"]))]
            tv = self._table(fr, [(cid, name, weight * 8, align, align == "w")
                                  for cid, (name, weight, align) in zip(ids, tb["columns"])],
                             height=4)
            if not tb["rows"]:
                tv.insert("", "end", values=["", "Brak danych"] + [""] * (len(ids) - 2))
            for i, values in enumerate(tb["rows"]):
                tv.insert("", "end", values=values, tags=("odd",) if i % 2 else ())
            if tb.get("total"):
                tv.insert("", "end", values=tb["total"], tags=("total",))
            self.rep_nb.add(fr, text=tb["title"])
            self.rep_tab_frames.append(fr)
        if self.rep_tab_frames:
            self.rep_nb.select(min(sel, len(self.rep_tab_frames) - 1))

    def _reports_dir(self):
        d = os.path.join(self.data_dir, "Raporty")
        try:
            os.makedirs(d, exist_ok=True)
        except OSError:
            d = self.data_dir
        return d

    def save_pdf(self):
        self.refresh_report()
        rep = self.report
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Zapisz raport jako PDF", initialdir=self._reports_dir(),
            initialfile=report_filename(rep, "pdf"), defaultextension=".pdf",
            filetypes=[("Plik PDF", "*.pdf")])
        if not path:
            return
        try:
            render_report_pdf(rep, self.stall_name(), path)
        except (IOError, OSError) as e:
            messagebox.showerror(APP_NAME, "Nie udało się zapisać pliku:\n%s\n\nJeśli ten plik "
                                 "jest otwarty w innym programie, zamknij go i spróbuj "
                                 "ponownie." % (e,))
            return
        self.set_status("Zapisano raport: %s" % path)
        if messagebox.askyesno(APP_NAME, "Raport zapisany.\n\nOtworzyć go teraz?"):
            try:
                open_file(path)
            except OSError as e:
                messagebox.showerror(APP_NAME, "Nie udało się otworzyć pliku:\n%s" % (e,))

    def save_docx(self):
        self.refresh_report()
        rep = self.report
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Zapisz raport jako dokument Word",
            initialdir=self._reports_dir(), initialfile=report_filename(rep, "docx"),
            defaultextension=".docx", filetypes=[("Dokument Word", "*.docx")])
        if not path:
            return
        try:
            render_report_docx(rep, self.stall_name(), path)
        except (IOError, OSError) as e:
            messagebox.showerror(APP_NAME, "Nie udało się zapisać pliku:\n%s\n\nJeśli ten plik "
                                 "jest otwarty w Wordzie, zamknij go i spróbuj ponownie." % (e,))
            return
        self.set_status("Zapisano raport: %s" % path)
        if messagebox.askyesno(APP_NAME, "Raport zapisany jako dokument Word.\n\nOtworzyć go "
                               "teraz?"):
            try:
                open_file(path)
            except OSError as e:
                messagebox.showerror(APP_NAME, "Nie udało się otworzyć pliku:\n%s" % (e,))

    def print_report(self):
        self.refresh_report()
        path = os.path.join(tempfile.gettempdir(), "Stoisko_%s_%s" % (
            dt.datetime.now().strftime("%H%M%S"), report_filename(self.report, "pdf")))
        try:
            render_report_pdf(self.report, self.stall_name(), path)
        except (IOError, OSError) as e:
            messagebox.showerror(APP_NAME, "Nie udało się przygotować wydruku:\n%s" % (e,))
            return
        if sys.platform == "win32":
            try:
                os.startfile(path, "print")
                self.set_status("Raport wysłany do drukarki.")
                messagebox.showinfo(APP_NAME, "Raport został wysłany do domyślnej drukarki.\n\n"
                                    "Jeśli nic się nie wydrukowało, użyj przycisku „PDF”, "
                                    "otwórz plik i wydrukuj go (Ctrl+P).")
                return
            except OSError:
                pass
        try:
            open_file(path)
            messagebox.showinfo(APP_NAME, "Raport otworzył się w przeglądarce PDF.\n"
                                "Aby wydrukować, wybierz Drukuj (Ctrl+P).")
        except OSError as e:
            messagebox.showerror(APP_NAME, "Nie udało się otworzyć raportu:\n%s" % (e,))

    def export_csv(self):
        self.refresh_report()
        rep = self.report
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Zapisz sprzedaż do pliku dla Excela",
            initialdir=self._reports_dir(), initialfile=report_filename(rep, "csv"),
            defaultextension=".csv", filetypes=[("Plik CSV (Excel)", "*.csv")])
        if not path:
            return
        try:
            export_csv(rep, path)
        except (IOError, OSError) as e:
            messagebox.showerror(APP_NAME, "Nie udało się zapisać pliku:\n%s" % (e,))
            return
        self.set_status("Zapisano %s do pliku: %s" % (plural_sales(len(rep.rows)), path))
        messagebox.showinfo(APP_NAME, "Zapisano %s.\nPlik otworzysz w Excelu." %
                            plural_sales(len(rep.rows)))

    # ---------- zakładka: Produkty ----------
    def _build_products_tab(self):
        t = self.tab_prod
        px = self.skin.px
        t.columnconfigure(0, weight=1)
        t.rowconfigure(0, weight=1)
        sheet = ttk.Frame(t, style="Sheet.TFrame", padding=px(8))
        sheet.grid(row=0, column=0, sticky="nsew")
        sheet.columnconfigure(0, weight=1)
        sheet.rowconfigure(0, weight=1)
        self.tree_prod = self._table(sheet, (
            ("name", "Nazwa", 260, "w", True), ("price", "Cena", 100, "e", False),
            ("unit", "Jednostka", 100, "center", False),
            ("active", "Przy sprzedaży", 124, "center", False)))
        self.tree_prod.bind("<<TreeviewSelect>>", self._on_product_select)

        side = ttk.Frame(t, width=px(320))
        side.grid(row=0, column=1, sticky="ns", padx=(px(14), 0))
        form = self.prod_form = ttk.Frame(side, style="Sheet.TFrame",
                                          padding=(px(16), self._gap(5, 7, 12),
                                                   px(16), self._gap(7, 10, 16)))
        form.pack(fill="x")
        gap = self._gap(3, 5, 9)
        form.columnconfigure((0, 1), weight=1, uniform="prod")
        self.pv_name = tk.StringVar()
        self.pv_price = tk.StringVar()
        self.pv_unit = tk.StringVar(value="szt.")
        self.pv_active = tk.BooleanVar(value=True)
        self.lbl_prod_form = ttk.Label(form, text="Nowy produkt", style="S.Head.TLabel")
        self.lbl_prod_form.grid(row=0, column=0, columnspan=2, sticky="w")
        ttk.Label(form, text="Nazwa", style="S.Small.TLabel").grid(
            row=1, column=0, sticky="w", pady=(px(5 if self.dense else 8), px(2)))
        self.e_pname = ttk.Entry(form, textvariable=self.pv_name, width=26, font=self.f_mid)
        self.e_pname.grid(row=2, column=0, columnspan=2, sticky="ew")
        ttk.Label(form, text="Cena (zł)", style="S.Small.TLabel").grid(
            row=3, column=0, sticky="w", pady=(gap, px(2)))
        ttk.Label(form, text="Jednostka", style="S.Small.TLabel").grid(
            row=3, column=1, sticky="w", padx=(px(8), 0), pady=(gap, px(2)))
        ttk.Entry(form, textvariable=self.pv_price, width=8, font=self.f_mid,
                  justify="right").grid(row=4, column=0, sticky="ew")
        self.cb_punit = ttk.Combobox(form, textvariable=self.pv_unit, values=UNITS, width=8,
                                     font=self.f_mid)
        self.cb_punit.grid(row=4, column=1, sticky="ew", padx=(px(8), 0))
        ttk.Checkbutton(form, text="Pokazuj przy sprzedaży", variable=self.pv_active,
                        style="S.TCheckbutton").grid(row=5, column=0, columnspan=2, sticky="w",
                                                     pady=(gap + px(3), 0))
        # podgląd cenówki na żywo
        self.tag_view = tk.Canvas(form, width=px(280), height=self._gap(66, 78, 98),
                                  bg=COL_PAGE, bd=0, highlightthickness=0)
        self.tag_view.grid(row=6, column=0, columnspan=2, sticky="ew", pady=gap + px(2))
        self.tag_view.bind("<Configure>", self._draw_tag_view)
        for v in (self.pv_name, self.pv_price, self.pv_unit):
            v.trace_add("write", self._draw_tag_view)
        ttk.Button(form, text="Zapisz produkt", style="S.Main.TButton", compound="left",
                   image=self.skin.icon("check", 16, "#FFFFFF"),
                   command=self.save_product).grid(row=7, column=0, columnspan=2, sticky="ew")
        ttk.Button(form, text="Nowy", style="S.TButton", compound="left",
                   image=self.skin.icon("plus"), command=self.new_product_form).grid(
            row=8, column=0, sticky="ew", pady=(px(8), 0))
        ttk.Button(form, text="Usuń", style="S.TButton", compound="left",
                   image=self.skin.icon("trash", 16, "COL_BAD"), command=self.delete_product).grid(
            row=8, column=1, sticky="ew", padx=(px(8), 0), pady=(px(8), 0))
        note = ttk.Label(side, style="Small.TLabel", justify="left", wraplength=px(300),
                         text="Nowe produkty dopisują się tu same przy sprzedaży. "
                              "Usunięcie produktu nie zmienia raportów.")
        note.pack(fill="x", padx=px(4), pady=(px(3 if self.dense else 10), 0))
        self._whole_or_hidden(note)
        self._wrap_to(note, side, px(10))

    def _draw_tag_view(self, *args):
        """Pokazuje, jak będzie wyglądać cenówka edytowanego produktu."""
        c = self.tag_view
        px = self.skin.px
        c.delete("all")
        name = " ".join(self.pv_name.get().split())
        price = parse_dec(self.pv_price.get() or "0")
        w = px(126)
        lines = self._tag_lines(name or "Nazwa produktu", w - px(18))
        h = self._tag_size(len(lines))[0]
        x = max(0, (c.winfo_width() - w) // 2)
        y = max(0, (int(c.cget("height")) - h) // 2)
        self._draw_tag(c, x, y, w, lines, to_gr(price) if price is not None else 0,
                       self.pv_unit.get().strip() or "szt.", len(lines), "view")

    def refresh_products(self):
        self.products_cache = self.db.products()
        self.product_names = [p["name"] for p in self.products_cache if p["active"]]
        self.cb_product["values"] = self.product_names
        tree = self.tree_prod
        tree.delete(*tree.get_children())
        for i, p in enumerate(self.products_cache):
            tags = []
            if i % 2:
                tags.append("odd")
            if not p["active"]:
                tags.append("off")
            tree.insert("", "end", iid=str(p["id"]), tags=tuple(tags),
                        values=(p["name"], fmt_money(p["price_gr"]), p["unit"],
                                "tak" if p["active"] else "nie"))
        self.refresh_quick_buttons()

    def _on_product_select(self, event=None):
        sel = self.tree_prod.selection()
        if not sel:
            return
        p = self.db.product_by_id(int(sel[0]))
        if p is None:
            return
        self.editing_product_id = p["id"]
        self.pv_name.set(p["name"])
        self.pv_price.set(fmt_dec_input(p["price_gr"]))
        self.pv_unit.set(p["unit"])
        self.pv_active.set(bool(p["active"]))
        self.lbl_prod_form.configure(text="Edycja produktu")

    def new_product_form(self):
        self.editing_product_id = None
        self.pv_name.set("")
        self.pv_price.set("")
        self.pv_unit.set("szt.")
        self.pv_active.set(True)
        self.lbl_prod_form.configure(text="Nowy produkt")
        if self.tree_prod.selection():
            self.tree_prod.selection_remove(*self.tree_prod.selection())
        self.e_pname.focus_set()

    def save_product(self):
        name = " ".join(self.pv_name.get().split())
        if not name:
            messagebox.showwarning(APP_NAME, "Wpisz nazwę produktu.")
            return
        price = parse_dec(self.pv_price.get() or "0")
        if price is None or price < 0:
            messagebox.showwarning(APP_NAME, "Wpisz poprawną cenę, np. 12,50.")
            return
        unit = self.pv_unit.get().strip() or "szt."
        active = 1 if self.pv_active.get() else 0
        try:
            if self.editing_product_id:
                old = self.db.product_by_id(self.editing_product_id)
                self.db.update_product(self.editing_product_id, name, to_gr(price), unit, active)
                if old is not None and old["name"] != name:
                    n = self.db.count_sales_with_product(old["name"])
                    if n and messagebox.askyesno(
                            APP_NAME, "Zmieniono nazwę z „%s” na „%s”.\n\nZmienić ją także "
                            "w zapisanej historii sprzedaży (liczba pozycji: %d)?\n"
                            "W raportach będą wtedy liczone razem." % (old["name"], name, n)):
                        self.db.rename_in_sales(old["name"], name)
                msg = "Zapisano produkt: %s" % name
            else:
                self.db.add_product(name, to_gr(price), unit, active)
                msg = "Dodano produkt: %s" % name
        except sqlite3.IntegrityError:
            messagebox.showwarning(APP_NAME, "Produkt „%s” już jest na liście." % name)
            return
        self.refresh_products()
        self.new_product_form()
        self.set_status(msg)

    def delete_product(self):
        if not self.editing_product_id:
            messagebox.showinfo(APP_NAME, "Najpierw kliknij produkt na liście.")
            return
        p = self.db.product_by_id(self.editing_product_id)
        if p is None:
            return
        if not messagebox.askyesno(APP_NAME, "Usunąć produkt „%s” z listy?\n\nZapisane sprzedaże "
                                   "tego produktu zostaną w historii i raportach." % p["name"]):
            return
        self.db.delete_product(p["id"])
        self.refresh_products()
        self.new_product_form()
        self.set_status("Usunięto produkt: %s" % p["name"])

    # ---------- zakładka: Ustawienia ----------
    def _build_settings_tab(self):
        t = self.tab_set
        px = self.skin.px
        t.columnconfigure(0, weight=1, uniform="settings")
        t.columnconfigure(1, weight=1, uniform="settings")
        t.rowconfigure(1, weight=1)
        sheets = []
        for c in (0, 1):
            sheet = ttk.Frame(t, style="Sheet.TFrame",
                              padding=(px(20), self._gap(6, 10, 14),
                                       px(20), px(8 if self.dense else 16)))
            sheet.grid(row=0, column=c, sticky="nsew",
                       padx=(0, px(7)) if c == 0 else (px(7), 0))
            sheet.columnconfigure(0, weight=1)
            sheets.append(sheet)
        left, right = sheets

        def section(parent, icon, title, first=False, note=""):
            if not first:
                ttk.Frame(parent, style="Line.TFrame", height=max(1, px(1))).pack(
                    fill="x", pady=self._gap(5, 7, 16))
            row = ttk.Frame(parent, style="S.TFrame")
            row.pack(fill="x", pady=(0, self._gap(2, 3, 6)))
            ttk.Label(row, text=title, style="S.Head.TLabel", compound="left",
                      image=self.skin.icon(icon, 20)).pack(side="left")
            ttk.Label(row, text=note, style="S.Muted.TLabel").pack(side="right")

        def text(parent, value, style="S.Muted.TLabel"):
            lab = ttk.Label(parent, text=value, style=style, justify="left", wraplength=px(320))
            lab.pack(fill="x", anchor="w", pady=(0, self._gap(2, 4, 6)))
            self._wrap_to(lab, parent, px(42))
            return lab

        def buttons(parent, *specs):
            row = None
            for label, icon, command in specs:
                if row is None or self.slim:        # na bardzo wąskim ekranie jeden pod drugim
                    row = ttk.Frame(parent, style="S.TFrame")
                    row.pack(fill="x", pady=(px(4), 0))
                ttk.Button(row, text=label, style="S.TButton", compound="left",
                           image=self.skin.icon(icon), command=command).pack(
                    side="left", padx=(0, px(6)))

        section(left, "store", "Nazwa stoiska", first=True)
        text(left, "Widać ją na markizie u góry i na raportach.")
        row = ttk.Frame(left, style="S.TFrame")
        row.pack(fill="x")
        self.v_stall = tk.StringVar(value=self.stall_name())
        e = ttk.Entry(row, textvariable=self.v_stall, width=24, font=self.f_mid)
        e.pack(side="left", fill="x", expand=True)
        e.bind("<Return>", lambda ev: self.save_settings())
        ttk.Button(row, text="Zapisz", style="S.TButton", compound="left",
                   image=self.skin.icon("check"), command=self.save_settings).pack(
            side="left", fill="y", padx=(px(8), 0))

        section(left, "palette", "Kolor programu")
        row = ttk.Frame(left, style="S.TFrame")
        row.pack(fill="x")
        self.v_color = tk.StringVar(value=self.color)
        for c, (name, label) in enumerate(COLOR_CHOICES):
            row.columnconfigure(c, weight=1, uniform="color")
            size = 16 if self.slim else 22 if self.dense else 28
            ttk.Radiobutton(row, text=label, value=name, variable=self.v_color, cursor="hand2",
                            style="Color.Toolbutton", compound="left",
                            image=self.skin.color_sample(name, size),
                            command=lambda n=name: self.set_color(n)).grid(
                row=0, column=c, sticky="ew", padx=(px(4 if self.slim else 8) if c else 0, 0))

        section(left, "phone", "Sprzedaż z telefonu")
        if self.dense:
            text(left, "W telefonie wybierz: Więcej → „Przenieś na komputer”, wyślij sobie plik "
                       "i wczytaj go tutaj. Ten sam plik można wczytać wiele razy.")
        else:
            text(left, "W aplikacji Stoisko na telefonie wybierz: Więcej → „Przenieś na komputer” "
                       "i wyślij sobie plik (e-mailem, przez Dysk Google albo kablem). Potem "
                       "wczytaj go tutaj. Każda sprzedaż zostanie dodana tylko raz – ten sam plik "
                       "można wczytać wiele razy. Poprawki i usunięcia z telefonu też się "
                       "przeniosą.")
        buttons(left, ("Importuj sprzedaż z telefonu…", "download", self.import_from_phone))

        section(right, "data", "Dane i kopie zapasowe", first=True)
        if self.dense:
            text(right, "Folder: " + self.data_dir, "S.Bold.TLabel")
        else:
            text(right, "Dane programu są zapisane w folderze:").pack_configure(pady=0)
            text(right, self.data_dir, "S.Bold.TLabel")
        text(right, "Przy każdym uruchomieniu program sam robi kopię danych w podfolderze „Kopie” "
                    "(zostają kopie z ostatnich %d dni). Warto co jakiś czas skopiować cały folder "
                    "„Dane” na pendrive." % KEEP_BACKUPS)
        buttons(right, ("Otwórz folder z danymi", "folder", self.open_data_dir))
        buttons(right, ("Zrób kopię zapasową…", "copy", self.manual_backup),
                ("Przywróć dane z kopii…", "restore", self.restore_backup))

        section(right, "refresh", "Aktualizacje programu", note="Masz wersję %s" % VERSION)
        self.v_auto_update = tk.BooleanVar(value=self.db.get_setting("auto_update", "1") == "1")
        ttk.Checkbutton(right, text="Sprawdzaj nowe wersje przy uruchomieniu programu",
                        variable=self.v_auto_update, style="S.TCheckbutton",
                        command=self._save_auto_update).pack(anchor="w", pady=(0, px(6)))
        if not (self.tiny or self.slim):
            text(right, "Nowa wersja instaluje się po potwierdzeniu, a zapisane dane zostają bez "
                        "zmian. Poprzednia wersja programu trafia do folderu „Kopie”.")
        buttons(right, ("Sprawdź aktualizacje", "refresh", self.check_updates))

        foot = ttk.Frame(t)
        foot.grid(row=1, column=0, columnspan=2, sticky="sw", padx=px(4),
                  pady=(px(2 if self.dense else 6), 0))
        ttk.Label(foot, text="Napis na szyldzie na podstawie kroju Berkshire Swash (SIL OFL), "
                             "ikony Phosphor (MIT).", style="Small.TLabel").pack(side="left")
        ttk.Button(foot, text="Pokaż licencje", style="Link.TButton", cursor="hand2",
                   command=self.show_licenses).pack(side="left")

    def show_licenses(self):
        px = self.skin.px
        win = tk.Toplevel(self.root, bg=COL_SHEET)
        win.withdraw()
        win.title("Licencje")
        win.transient(self.root)
        box = tk.Text(win, width=86, height=26, wrap="word", font=self.f_small, bg=COL_SHEET,
                      fg=COL_TEXT, bd=0, highlightthickness=0, padx=px(18), pady=px(14))
        sb = ttk.Scrollbar(win, orient="vertical", command=box.yview)
        box.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y", padx=px(4), pady=px(6))
        box.pack(side="left", fill="both", expand=True)
        box.insert("1.0", zlib.decompress(base64.b85decode(_LICENSES)).decode("utf-8"))
        box.configure(state="disabled")
        win.bind("<Escape>", lambda e: win.destroy())
        self._center_on_screen(win)
        win.deiconify()
        box.focus_set()

    # ---------- aktualizacje ----------
    def _save_auto_update(self):
        self.db.set_setting("auto_update", "1" if self.v_auto_update.get() else "0")

    def _run_async(self, fn, done):
        """Uruchamia fn w tle (bez zamrażania okna), a potem done(wynik, błąd) w oknie."""
        box = {}

        def work():
            try:
                box["result"] = fn()
            except Exception as e:  # przekazywany do okna
                box["error"] = e

        th = threading.Thread(target=work, daemon=True)
        th.start()

        def poll():
            if th.is_alive():
                self.root.after(150, poll)
            else:
                done(box.get("result"), box.get("error"))

        self.root.after(150, poll)

    def check_updates(self, manual=True):
        if self._update_busy:
            return
        if not updates_configured():
            if manual:
                messagebox.showinfo(APP_NAME, "Automatyczne aktualizacje nie są jeszcze włączone "
                                    "w tej wersji programu.")
            return
        self._update_busy = True
        if manual:
            self.set_status("Sprawdzanie aktualizacji…")
        self._run_async(fetch_manifest, lambda m, err: self._on_manifest(m, err, manual))

    def _on_manifest(self, m, err, manual):
        self._update_busy = False
        if err is not None:
            log_error(self.data_dir, "Sprawdzanie aktualizacji: %r" % (err,))
            if manual:
                messagebox.showwarning(APP_NAME, "Nie udało się sprawdzić aktualizacji:\n%s\n\n"
                                       "Sprawdź połączenie z internetem. Nową wersję można też "
                                       "pobrać ze strony:\n%s" % (err, UPDATE_PAGE))
            return
        if not is_newer(m["version"]):
            if manual:
                self.set_status("Masz najnowszą wersję programu (%s)." % VERSION)
                messagebox.showinfo(APP_NAME, "Masz najnowszą wersję programu (%s)." % VERSION)
            return
        if not update_supported_os(m):
            self.set_status("Nowa wersja %s wymaga nowszego systemu Windows." % m["version"])
            if manual:
                messagebox.showwarning(APP_NAME, "Nowa wersja %s wymaga nowszego systemu Windows "
                                       "i nie zostanie zainstalowana." % m["version"])
            return
        changes = str(m.get("changes") or "").strip()
        if len(changes) > 1200:
            changes = changes[:1200] + "…"
        msg = "Jest nowa wersja programu: %s (teraz masz %s).\n\n" % (m["version"], VERSION)
        if changes:
            msg += "Co nowego:\n%s\n\n" % changes
        msg += ("Zainstalować teraz?\nProgram uruchomi się ponownie, zapisane dane zostaną "
                "bez zmian.")
        if messagebox.askyesno("Aktualizacja programu", msg):
            self._start_update(m)
        else:
            self.set_status("Nowa wersja %s czeka na instalację (Ustawienia → Sprawdź "
                            "aktualizacje)." % m["version"])

    def _start_update(self, m):
        kind = running_kind()
        target = running_path()
        px = self.skin.px
        win = tk.Toplevel(self.root, bg=COL_SHEET)
        win.withdraw()  # pokażemy je dopiero na środku ekranu
        win.title("Aktualizacja programu")
        win.transient(self.root)
        win.resizable(False, False)
        win.protocol("WM_DELETE_WINDOW", lambda: None)
        ttk.Label(win, text="Pobieranie wersji %s…" % m["version"], style="S.Head.TLabel",
                  image=self.skin.icon("download", 20), compound="left",
                  padding=(px(24), px(20), px(24), px(12))).pack(anchor="w")
        bar = ttk.Progressbar(win, length=px(380), mode="determinate", maximum=100)
        bar.pack(padx=px(24), pady=(0, px(26)))
        self._center_on_screen(win)
        win.deiconify()
        win.lift()
        try:
            win.focus_force()
            win.grab_set()
        except tk.TclError:
            pass
        state = {"pct": 0, "open": True}

        def progress(got, total):
            if total:
                state["pct"] = min(100, got * 100 // total)

        def tick():
            if state["open"]:
                try:
                    bar.configure(value=state["pct"])
                except tk.TclError:
                    return
                self.root.after(200, tick)

        def done(path, err):
            state["open"] = False
            try:
                win.grab_release()
                win.destroy()
            except tk.TclError:
                pass
            self._finish_update(m, path, err, target)

        def work():
            started = time.time()
            path = download_update(m, kind, target, progress)
            rest = 1.0 - (time.time() - started)
            if rest > 0:
                time.sleep(rest)  # okno widać co najmniej sekundę, żeby nie mignęło
            return path

        self._update_busy = True
        tick()
        self._run_async(work, done)

    def _center_on_screen(self, win):
        """Ustawia okno na środku ekranu."""
        win.update_idletasks()
        w = max(win.winfo_reqwidth(), 1)
        h = max(win.winfo_reqheight(), 1)
        x = max(0, (win.winfo_screenwidth() - w) // 2)
        y = max(0, (win.winfo_screenheight() - h) // 2)
        win.geometry("+%d+%d" % (x, y))

    def _finish_update(self, m, path, err, target):
        self._update_busy = False
        if err is not None:
            log_error(self.data_dir, "Pobieranie aktualizacji: %r" % (err,))
            messagebox.showerror(APP_NAME, "Nie udało się pobrać nowej wersji:\n%s\n\nProgram "
                                 "działa dalej w obecnej wersji." % (err,))
            return
        try:
            folder = os.path.join(self.data_dir, "Kopie")
            os.makedirs(folder, exist_ok=True)
            self.db.backup_to(os.path.join(folder, "przed_aktualizacja_%s.db" %
                                           dt.datetime.now().strftime("%Y-%m-%d_%H%M%S")))
        except (OSError, sqlite3.Error) as e:
            log_error(self.data_dir, "Kopia przed aktualizacją: %r" % (e,))
        try:
            install_update(path, target)
        except OSError as e:
            try:
                os.remove(path)
            except OSError:
                pass
            log_error(self.data_dir, "Instalacja aktualizacji: %r" % (e,))
            messagebox.showerror(APP_NAME, "Nie udało się zainstalować nowej wersji:\n%s\n\n"
                                 "Program działa dalej w obecnej wersji." % (e,))
            return
        messagebox.showinfo(APP_NAME, "Zainstalowano wersję %s.\nProgram uruchomi się "
                            "ponownie." % m["version"])
        try:
            restart_program(target)
        except OSError as e:
            log_error(self.data_dir, "Ponowne uruchomienie: %r" % (e,))
            messagebox.showwarning(APP_NAME, "Uruchom program ponownie ręcznie.")
        self.on_close()

    def save_settings(self):
        name = " ".join(self.v_stall.get().split()) or "Moje stoisko"
        self.db.set_setting("stall_name", name)
        self.v_stall.set(name)
        self.refresh_sign()
        self.set_status("Zapisano nazwę stoiska: %s" % name)

    def open_data_dir(self):
        try:
            open_file(self.data_dir)
        except OSError as e:
            messagebox.showerror(APP_NAME, "Nie udało się otworzyć folderu:\n%s" % (e,))

    def manual_backup(self):
        path = filedialog.asksaveasfilename(
            parent=self.root, title="Zapisz kopię zapasową",
            initialfile="kopia_sprzedaz_%s.db" % dt.date.today().isoformat(),
            defaultextension=".db", filetypes=[("Kopia danych", "*.db")])
        if not path:
            return
        try:
            self.db.backup_to(path)
        except (OSError, sqlite3.Error) as e:
            messagebox.showerror(APP_NAME, "Nie udało się zrobić kopii:\n%s" % (e,))
            return
        self.set_status("Zapisano kopię zapasową: %s" % path)
        messagebox.showinfo(APP_NAME, "Kopia zapasowa zapisana:\n%s" % path)

    def import_from_phone(self):
        path = filedialog.askopenfilename(
            parent=self.root, title="Wybierz plik z telefonu (stoisko_do_komputera…json)",
            filetypes=[("Plik z telefonu", "*.json"), ("Wszystkie pliki", "*.*")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8-sig") as f:
                data = json.load(f)
        except (OSError, ValueError) as e:
            messagebox.showerror(APP_NAME, "Nie udało się odczytać pliku:\n%s\n\nWybierz plik "
                                 "„stoisko_do_komputera_…json” z telefonu." % (e,))
            return
        folder = os.path.join(self.data_dir, "Kopie")
        try:
            os.makedirs(folder, exist_ok=True)
            self.db.backup_to(os.path.join(folder, "przed_importem_%s.db" %
                                           dt.datetime.now().strftime("%Y-%m-%d_%H%M%S")))
            res = self.db.import_transfer(data)
        except ValueError as e:
            messagebox.showerror(APP_NAME, str(e))
            return
        except (OSError, sqlite3.Error) as e:
            messagebox.showerror(APP_NAME, "Import nie powiódł się:\n%s" % (e,))
            return
        lines = ["Nowe sprzedaże: %d" % res["added"],
                 "Poprawione: %d" % res["updated"],
                 "Usunięte: %d" % res["deleted"],
                 "Nowe produkty: %d" % res["products"]]
        if res["skipped"]:
            lines.append("Pominięte (błędne dane): %d" % res["skipped"])
        if not (res["added"] or res["updated"] or res["deleted"] or res["products"]):
            lines.insert(0, "Wszystko z tego pliku było już wcześniej zaimportowane.\n")
        self.v_stall.set(self.stall_name())
        self.refresh_sign()
        self.refresh_products()
        self.refresh_sales_list()
        self.set_status("Import z telefonu: +%d nowych, %d poprawionych, %d usuniętych" % (
            res["added"], res["updated"], res["deleted"]))
        messagebox.showinfo(APP_NAME, "Import z telefonu zakończony.\n\n" + "\n".join(lines))

    def restore_backup(self):
        path = filedialog.askopenfilename(
            parent=self.root, title="Wybierz plik kopii zapasowej",
            initialdir=os.path.join(self.data_dir, "Kopie"),
            filetypes=[("Kopia danych", "*.db"), ("Wszystkie pliki", "*.*")])
        if not path:
            return
        if os.path.abspath(path) == os.path.abspath(self.db.path):
            messagebox.showinfo(APP_NAME, "To jest plik z bieżącymi danymi – wybierz kopię.")
            return
        info = inspect_backup(path)
        if info is None:
            messagebox.showerror(APP_NAME, "Ten plik nie jest kopią danych tego programu.")
            return
        n, last = info
        last_s = fmt_date(parse_iso(last)) if last else "brak"
        if not messagebox.askyesno(
                APP_NAME, "Przywrócić dane z tej kopii?\n\nKopia zawiera %s (ostatnia z dnia %s)."
                "\nObecne dane zostaną najpierw zapisane w folderze „Kopie”." %
                (plural_sales(n), last_s)):
            return
        folder = os.path.join(self.data_dir, "Kopie")
        try:
            os.makedirs(folder, exist_ok=True)
            self.db.backup_to(os.path.join(folder, "przed_przywroceniem_%s.db" %
                                           dt.datetime.now().strftime("%Y-%m-%d_%H%M%S")))
            self.db.restore_from(path)
        except (OSError, sqlite3.Error) as e:
            messagebox.showerror(APP_NAME, "Nie udało się przywrócić danych:\n%s" % (e,))
            return
        self.db.set_setting("color", self.color)        # kopia zmienia dane, a nie wygląd
        self.v_stall.set(self.stall_name())
        self.refresh_sign()
        self.reset_sale_form()
        self.refresh_products()
        self.refresh_sales_list()
        self.set_status("Przywrócono dane z kopii: %s" % path)
        messagebox.showinfo(APP_NAME, "Dane zostały przywrócone.")


def main():
    if tk is None:
        print("Brak modułu tkinter. Zainstaluj Pythona z python.org "
              "(z zaznaczoną opcją tcl/tk).")
        sys.exit(1)
    set_dpi_awareness()
    data_dir = choose_data_dir()
    try:
        db = Database(os.path.join(data_dir, DB_NAME))
    except sqlite3.Error as e:
        root = tk.Tk()
        root.withdraw()
        messagebox.showerror(APP_NAME, "Nie udało się otworzyć danych:\n%s" % (e,))
        return
    auto_backup(db, data_dir)
    cleanup_after_update(data_dir)
    root = tk.Tk()
    App(root, db, data_dir)
    root.mainloop()


if __name__ == "__main__":
    main()
