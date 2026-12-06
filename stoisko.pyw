#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Stoisko - sprzedaż i raporty (wersja 1.6)

Program do zapisywania sprzedaży ze stoiska na targu i tworzenia raportów:
dziennych, miesięcznych i rocznych - z porównaniami z wcześniejszymi okresami, wykresami, zapisem do PDF i drukowaniem.

Wymaga tylko Pythona 3.8 lub nowszego (biblioteka standardowa: tkinter, sqlite3).
Dane zapisują się w folderze "Dane" obok programu.
"""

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
import subprocess
import sys
import tempfile
import threading
import time
import traceback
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
VERSION = "1.6"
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

# Kolory
COL_TEXT = "#0b0b0b"
COL_TEXT2 = "#52514e"
COL_MUTED = "#898781"
COL_GRID = "#e1e0d9"
COL_AXIS = "#c3c2b7"
COL_SURFACE = "#fcfcfb"
COL_MAIN = "#2a78d6"
COL_PREV = "#b9b7ad"
COL_GOOD = "#0ca30c"
COL_BAD = "#d03b3b"
COL_ZEBRA = "#f6f5f2"
COL_HEAD = "#efeee9"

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

    def __init__(self, canvas, unit, family, font_cache):
        self.c = canvas
        self.unit = unit
        self.family = family
        self.fonts = font_cache

    def _font(self, size, bold):
        key = (max(6, int(round(size))), bool(bold))
        f = self.fonts.get(key)
        if f is None:
            f = tkfont.Font(root=self.c, family=self.family, size=-key[0],
                            weight="bold" if bold else "normal")
            self.fonts[key] = f
        return f

    def text_width(self, s, size, bold=False):
        return self._font(size, bold).measure(s)

    def text(self, x, y, s, size, color=COL_TEXT, anchor="w", bold=False):
        self.c.create_text(x, y, text=s, anchor=anchor, font=self._font(size, bold),
                           fill=color)

    def rect(self, x, y, w, h, fill):
        self.c.create_rectangle(x, y, x + w, y + h, fill=fill, outline="", width=0)

    def line(self, x1, y1, x2, y2, color, width=1):
        self.c.create_line(x1, y1, x2, y2, fill=color, width=max(1, int(round(width))))

    def bar_top(self, x, y, w, h, fill, r):
        r = min(r, w / 2.0, h)
        if r < 1.5:
            self.rect(x, y, w, h, fill)
            return
        c = self.c
        c.create_rectangle(x, y + r, x + w, y + h, fill=fill, outline="", width=0)
        c.create_rectangle(x + r, y, x + w - r, y + r + 1, fill=fill, outline="", width=0)
        c.create_oval(x, y, x + 2 * r, y + 2 * r, fill=fill, outline="", width=0)
        c.create_oval(x + w - 2 * r, y, x + w, y + 2 * r, fill=fill, outline="", width=0)

    def bar_right(self, x, y, w, h, fill, r):
        r = min(r, h / 2.0, w)
        if r < 1.5:
            self.rect(x, y, w, h, fill)
            return
        c = self.c
        c.create_rectangle(x, y, x + w - r, y + h, fill=fill, outline="", width=0)
        c.create_rectangle(x + w - r - 1, y + r, x + w, y + h - r, fill=fill, outline="",
                           width=0)
        c.create_oval(x + w - 2 * r, y, x + w, y + 2 * r, fill=fill, outline="", width=0)
        c.create_oval(x + w - 2 * r, y + h - 2 * r, x + w, y + h, fill=fill, outline="",
                      width=0)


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

    def text(self, x, y, s, size=10, color=COL_TEXT, anchor="w", bold=False):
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

    def text(self, x, y, s, size, color=COL_TEXT, anchor="w", bold=False):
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

        root.title(APP_NAME)
        try:
            self.scale = max(1.0, float(root.winfo_fpixels("1i")) / 96.0)
        except Exception:
            self.scale = 1.0
        self._setup_style()
        root.geometry("%dx%d" % (int(1200 * self.scale), int(780 * self.scale)))
        root.minsize(int(1000 * self.scale), int(640 * self.scale))
        if sys.platform == "win32":
            try:
                root.state("zoomed")
            except tk.TclError:
                pass
        root.report_callback_exception = self._on_tk_error
        root.protocol("WM_DELETE_WINDOW", self.on_close)

        self.nb = ttk.Notebook(root)
        self.nb.pack(fill="both", expand=True, padx=8, pady=(8, 0))
        self.tab_sale = ttk.Frame(self.nb, padding=12)
        self.tab_rep = ttk.Frame(self.nb, padding=12)
        self.tab_prod = ttk.Frame(self.nb, padding=12)
        self.tab_set = ttk.Frame(self.nb, padding=12)
        self.nb.add(self.tab_sale, text="   Sprzedaż   ")
        self.nb.add(self.tab_rep, text="   Raporty   ")
        self.nb.add(self.tab_prod, text="   Produkty   ")
        self.nb.add(self.tab_set, text="   Ustawienia   ")

        self.v_status = tk.StringVar()
        ttk.Label(root, textvariable=self.v_status, style="Muted.TLabel",
                  padding=(12, 4)).pack(fill="x")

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
        st = ttk.Style(self.root)
        if sys.platform != "win32" and "clam" in st.theme_names():
            st.theme_use("clam")
        self.style = st
        base = tkfont.nametofont("TkDefaultFont")
        base.configure(size=10)
        for name in ("TkTextFont", "TkHeadingFont", "TkMenuFont"):
            try:
                tkfont.nametofont(name).configure(size=10)
            except tk.TclError:
                pass
        self.family = base.actual("family")

        def F(size, bold=False):
            return tkfont.Font(root=self.root, family=self.family, size=size,
                               weight="bold" if bold else "normal")

        self.f_normal = F(10)
        self.f_bold = F(10, True)
        self.f_small = F(9)
        self.f_mid = F(12)
        self.f_mid_b = F(12, True)
        self.f_big = F(15, True)
        self.f_hero = F(22, True)

        st.configure("Treeview", rowheight=int(25 * self.scale), font=self.f_normal)
        st.configure("Treeview.Heading", font=self.f_bold)
        st.configure("Big.TButton", font=self.f_mid_b, padding=(12, 8))
        st.configure("Quick.TButton", font=self.f_normal, padding=(4, 6))
        st.configure("Muted.TLabel", foreground=COL_TEXT2)
        st.configure("Small.TLabel", foreground=COL_MUTED, font=self.f_small)
        st.configure("Bold.TLabel", font=self.f_bold)
        st.configure("Mid.TLabel", font=self.f_mid)
        st.configure("MidB.TLabel", font=self.f_mid_b)
        st.configure("H.TLabel", font=self.f_big)
        st.configure("Hero.TLabel", font=self.f_hero)
        st.configure("Toolbutton", font=self.f_mid, padding=(10, 4))

        # poprawka kolorów wierszy w Treeview dla Tk 8.6.9 (Python 3.8 na Windows)
        def _fixed(option):
            return [e for e in st.map("Treeview", query_opt=option)
                    if e[:2] != ("!disabled", "!selected")]
        st.map("Treeview", foreground=_fixed("foreground"), background=_fixed("background"))

        self.root.option_add("*TCombobox*Listbox.font", self.f_mid)
        self.bg = st.lookup("TFrame", "background") or ("SystemButtonFace"
                                                        if sys.platform == "win32"
                                                        else "#f0f0f0")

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
        if current == str(self.tab_rep):
            self.refresh_report()
        elif current == str(self.tab_sale):
            self.refresh_sales_list()
            self.cb_product.focus_set()

    # ---------- zakładka: Sprzedaż ----------
    def _build_sale_tab(self):
        t = self.tab_sale
        t.columnconfigure(1, weight=1)
        t.rowconfigure(0, weight=1)
        left = ttk.Frame(t)
        left.grid(row=0, column=0, sticky="nsw", padx=(0, 18))
        right = ttk.Frame(t)
        right.grid(row=0, column=1, sticky="nsew")

        self.form_frame = ttk.LabelFrame(left, text=" Nowa sprzedaż ", padding=12)
        self.form_frame.pack(fill="x")
        f = self.form_frame
        f.columnconfigure(1, weight=1)

        self.v_date = tk.StringVar(value=fmt_date(dt.date.today()))
        self.v_product = tk.StringVar()
        self.v_qty = tk.StringVar(value="1")
        self.v_unit = tk.StringVar(value="szt.")
        self.v_price = tk.StringVar()
        self.v_value = tk.StringVar()

        r = 0
        ttk.Label(f, text="Data").grid(row=r, column=0, sticky="w", pady=4, padx=(0, 10))
        df = ttk.Frame(f)
        df.grid(row=r, column=1, sticky="w", pady=4)
        ttk.Button(df, text="◄", width=3,
                   command=lambda: self.shift_sale_date(-1)).pack(side="left")
        self.e_date = ttk.Entry(df, textvariable=self.v_date, width=11, font=self.f_mid,
                                justify="center")
        self.e_date.pack(side="left", padx=3)
        ttk.Button(df, text="►", width=3,
                   command=lambda: self.shift_sale_date(1)).pack(side="left")
        ttk.Button(df, text="Dziś", width=6,
                   command=self.sale_date_today).pack(side="left", padx=(6, 0))
        self.e_date.bind("<Return>", self._on_sale_date_entered)
        self.e_date.bind("<KP_Enter>", self._on_sale_date_entered)
        self.e_date.bind("<FocusOut>", self._on_sale_date_entered)

        r += 1
        ttk.Label(f, text="Produkt").grid(row=r, column=0, sticky="w", pady=4, padx=(0, 10))
        self.cb_product = ttk.Combobox(f, textvariable=self.v_product, width=24,
                                       font=self.f_mid)
        self.cb_product.grid(row=r, column=1, sticky="ew", pady=4)
        self.cb_product.bind("<<ComboboxSelected>>", self._on_product_chosen)
        self.cb_product.bind("<Return>", self._on_product_return)
        self.cb_product.bind("<KP_Enter>", self._on_product_return)
        self.cb_product.bind("<FocusOut>", self._on_product_chosen)
        self.cb_product.bind("<KeyRelease>", self._on_product_typing)

        r += 1
        ttk.Label(f, text="Ilość").grid(row=r, column=0, sticky="w", pady=4, padx=(0, 10))
        qf = ttk.Frame(f)
        qf.grid(row=r, column=1, sticky="w", pady=4)
        self.e_qty = ttk.Entry(qf, textvariable=self.v_qty, width=8, font=self.f_mid,
                               justify="right")
        self.e_qty.pack(side="left")
        self.cb_unit = ttk.Combobox(qf, textvariable=self.v_unit, values=UNITS, width=7,
                                    font=self.f_mid)
        self.cb_unit.pack(side="left", padx=(6, 0))
        self.e_qty.bind("<Return>", self._on_qty_return)
        self.e_qty.bind("<KP_Enter>", self._on_qty_return)

        r += 1
        ttk.Label(f, text="Cena za jedn. (zł)").grid(row=r, column=0, sticky="w", pady=4,
                                                     padx=(0, 10))
        self.e_price = ttk.Entry(f, textvariable=self.v_price, width=10, font=self.f_mid,
                                 justify="right")
        self.e_price.grid(row=r, column=1, sticky="w", pady=4)
        self.e_price.bind("<Return>", self.save_sale)
        self.e_price.bind("<KP_Enter>", self.save_sale)

        r += 1
        ttk.Label(f, text="Wartość (zł)", style="Bold.TLabel").grid(row=r, column=0, sticky="w",
                                                                    pady=4, padx=(0, 10))
        self.e_value = ttk.Entry(f, textvariable=self.v_value, width=10, font=self.f_big,
                                 justify="right")
        self.e_value.grid(row=r, column=1, sticky="w", pady=4)
        self.e_value.bind("<Return>", self.save_sale)
        self.e_value.bind("<KP_Enter>", self.save_sale)

        r += 1
        bf = ttk.Frame(f)
        bf.grid(row=r, column=0, columnspan=2, sticky="ew", pady=(10, 0))
        self.btn_add = ttk.Button(bf, text="Dodaj sprzedaż   (Enter)", style="Big.TButton",
                                  command=self.save_sale)
        self.btn_add.pack(fill="x")
        self.btn_cancel = ttk.Button(bf, text="Anuluj poprawianie",
                                     command=self.reset_sale_form)
        r += 1
        ttk.Label(f, text="Wybierz produkt, wpisz ilość i naciśnij Enter.\n"
                          "Wartość liczy się sama – można ją zmienić (np. rabat).",
                  style="Small.TLabel", justify="left").grid(row=r, column=0, columnspan=2,
                                                             sticky="w", pady=(8, 0))

        self.v_qty.trace_add("write", self._recalc_value)
        self.v_price.trace_add("write", self._recalc_value)

        # szybki wybór: przyciski w przewijanym polu (suwak, kółko myszy)
        self.quick_frame = ttk.LabelFrame(left, text=" Szybki wybór produktu ",
                                          padding=(8, 8, 4, 8))
        self.quick_frame.pack(fill="both", expand=True, pady=(12, 0))
        self.quick_frame.rowconfigure(0, weight=1)
        self.quick_frame.columnconfigure(0, weight=1)
        self._quick_req_w = int(300 * self.scale)
        self.quick_canvas = tk.Canvas(self.quick_frame, highlightthickness=0, bd=0, bg=self.bg,
                                      width=self._quick_req_w, height=int(80 * self.scale),
                                      yscrollincrement=int(20 * self.scale))
        self.quick_canvas.grid(row=0, column=0, sticky="nsew")
        self.quick_sb = ttk.Scrollbar(self.quick_frame, orient="vertical",
                                      command=self.quick_canvas.yview)
        self.quick_sb.grid(row=0, column=1, sticky="ns", padx=(4, 0))
        self.quick_canvas.configure(yscrollcommand=self.quick_sb.set)
        self.quick_inner = ttk.Frame(self.quick_canvas)
        self.quick_win = self.quick_canvas.create_window(0, 0, window=self.quick_inner,
                                                         anchor="nw")
        self.quick_inner.bind("<Configure>", self._update_quick_scroll)
        self.quick_canvas.bind("<Configure>", self._on_quick_canvas_resize)
        self.root.bind_all("<MouseWheel>", self._on_quick_wheel, add="+")
        self.root.bind_all("<Button-4>", self._on_quick_wheel, add="+")
        self.root.bind_all("<Button-5>", self._on_quick_wheel, add="+")

        right.columnconfigure(0, weight=1)
        right.rowconfigure(1, weight=1)
        self.lbl_sale_day = ttk.Label(right, style="H.TLabel")
        self.lbl_sale_day.grid(row=0, column=0, sticky="w", pady=(0, 6))
        tf = ttk.Frame(right)
        tf.grid(row=1, column=0, sticky="nsew")
        cols = ("time", "product", "qty", "price", "value")
        self.tree_sales = ttk.Treeview(tf, columns=cols, show="headings", selectmode="browse")
        for c, text, width, anchor, stretch in (
                ("time", "Godz.", 60, "center", False), ("product", "Produkt", 230, "w", True),
                ("qty", "Ilość", 90, "e", False), ("price", "Cena", 95, "e", False),
                ("value", "Wartość", 120, "e", False)):
            self.tree_sales.heading(c, text=text, anchor=anchor)
            self.tree_sales.column(c, width=int(width * self.scale), anchor=anchor,
                                   stretch=stretch)
        sb = ttk.Scrollbar(tf, orient="vertical", command=self.tree_sales.yview)
        self.tree_sales.configure(yscrollcommand=sb.set)
        self.tree_sales.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.tree_sales.tag_configure("odd", background=COL_ZEBRA)
        self.tree_sales.bind("<Double-1>", lambda e: self.edit_selected_sale())
        self.tree_sales.bind("<Delete>", lambda e: self.delete_selected_sale())

        bf2 = ttk.Frame(right)
        bf2.grid(row=2, column=0, sticky="ew", pady=(8, 0))
        ttk.Button(bf2, text="Popraw zaznaczoną", command=self.edit_selected_sale).pack(
            side="left")
        ttk.Button(bf2, text="Usuń zaznaczoną", command=self.delete_selected_sale).pack(
            side="left", padx=6)

        sumf = ttk.Frame(right)
        sumf.grid(row=3, column=0, sticky="ew", pady=(12, 0))
        ttk.Label(sumf, text="Razem tego dnia", style="Muted.TLabel").grid(row=0, column=0,
                                                                          sticky="w")
        self.lbl_day_count = ttk.Label(sumf, style="Muted.TLabel")
        self.lbl_day_count.grid(row=0, column=1, sticky="w", padx=(30, 0))
        self.lbl_day_total = ttk.Label(sumf, style="Hero.TLabel")
        self.lbl_day_total.grid(row=1, column=0, sticky="w")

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
            msg = "Zapisano poprawkę: %s – %s" % (name, fmt_money(total_gr))
        else:
            time_s = dt.datetime.now().strftime("%H:%M") if d == dt.date.today() else ""
            self.db.add_sale(d, time_s, name, qty, unit, price_gr, total_gr)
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
        self.form_frame.configure(text=" Nowa sprzedaż ")
        self.btn_add.configure(text="Dodaj sprzedaż   (Enter)")
        self.btn_cancel.pack_forget()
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
        self.form_frame.configure(text=" Poprawianie sprzedaży ")
        self.btn_add.configure(text="Zapisz poprawkę   (Enter)")
        self.btn_cancel.pack(fill="x", pady=(6, 0))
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
        for i, r in enumerate(rows):
            tree.insert("", "end", iid=str(r["id"]), tags=("odd",) if i % 2 else (),
                        values=(r["sale_time"] or "–", r["product"],
                                fmt_qty(r["qty"], r["unit"]), fmt_money(r["price_gr"]),
                                fmt_money(r["total_gr"])))
            total += r["total_gr"]
        if rows:
            tree.see(str(rows[-1]["id"]))
        today = " (dziś)" if d == dt.date.today() else ""
        self.lbl_sale_day.configure(text="Sprzedaż: %s%s" % (period_label("day", d), today))
        self.lbl_day_total.configure(text=fmt_money(total))
        self.lbl_day_count.configure(text=plural_sales(len(rows)))

    def refresh_quick_buttons(self):
        qf = self.quick_inner
        for w in qf.winfo_children():
            w.destroy()
        prods = [p for p in self.products_cache if p["active"]]
        if not prods:
            ttk.Label(qf, text="Tu pojawią się przyciski z produktami.\n"
                               "Produkty dopisują się same przy sprzedaży\n"
                               "albo dodasz je w zakładce „Produkty”.",
                      style="Muted.TLabel", justify="left").grid(row=0, column=0, sticky="w")
        else:
            ncol = 3
            for i in range(ncol):
                qf.columnconfigure(i, weight=1, uniform="quick")
            for i, p in enumerate(prods):
                name = p["name"] if len(p["name"]) <= 16 else p["name"][:15] + "…"
                b = ttk.Button(qf, text="%s\n%s / %s" % (name, fmt_money(p["price_gr"]),
                                                        p["unit"]),
                               style="Quick.TButton",
                               command=lambda n=p["name"]: self.quick_pick(n))
                b.grid(row=i // ncol, column=i % ncol, sticky="ew", padx=2, pady=2)
        self.quick_canvas.yview_moveto(0)
        # rozmiar przycisków jest znany dopiero po ułożeniu ich przez Tk
        self.root.after_idle(self._update_quick_scroll)

    def _update_quick_scroll(self, event=None):
        """Dopasowuje przewijane pole do przycisków i pokazuje suwak tylko, gdy jest potrzebny."""
        c = self.quick_canvas
        req_w = self.quick_inner.winfo_reqwidth()
        if req_w > 1 and req_w != self._quick_req_w:
            self._quick_req_w = req_w
            c.configure(width=req_w)
        c.configure(scrollregion=(0, 0, req_w, self.quick_inner.winfo_reqheight()))
        self._toggle_quick_scrollbar()

    def _on_quick_canvas_resize(self, event):
        self.quick_canvas.itemconfigure(self.quick_win, width=event.width)
        self._toggle_quick_scrollbar()

    def _quick_needs_scroll(self):
        return self.quick_inner.winfo_reqheight() > self.quick_canvas.winfo_height() + 1

    def _toggle_quick_scrollbar(self):
        if self._quick_needs_scroll():
            self.quick_sb.grid()
        else:
            self.quick_sb.grid_remove()
            self.quick_canvas.yview_moveto(0)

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
        bar = ttk.Frame(t)
        bar.pack(fill="x")
        self.v_mode = tk.StringVar(value="day")
        for text, m in (("Dzienny", "day"), ("Miesięczny", "month"), ("Roczny", "year")):
            ttk.Radiobutton(bar, text=text, value=m, variable=self.v_mode, style="Toolbutton",
                            command=self.refresh_report).pack(side="left", padx=(0, 2))
        ttk.Button(bar, text="◄", width=3,
                   command=lambda: self.shift_report(-1)).pack(side="left", padx=(18, 2))
        self.lbl_period = ttk.Label(bar, style="MidB.TLabel", width=22, anchor="center")
        self.lbl_period.pack(side="left")
        ttk.Button(bar, text="►", width=3,
                   command=lambda: self.shift_report(1)).pack(side="left", padx=2)
        ttk.Button(bar, text="Bieżący", command=self.report_current).pack(side="left",
                                                                         padx=(8, 0))
        ttk.Label(bar, text="Data:").pack(side="left", padx=(16, 4))
        self.v_rep_date = tk.StringVar(value=fmt_date(self.rep_anchor))
        e = ttk.Entry(bar, textvariable=self.v_rep_date, width=11, justify="center")
        e.pack(side="left")
        e.bind("<Return>", self._on_rep_date)
        e.bind("<KP_Enter>", self._on_rep_date)
        e.bind("<FocusOut>", self._on_rep_date)
        ttk.Button(bar, text="Zapisz PDF", command=self.save_pdf).pack(side="right")
        ttk.Button(bar, text="Zapisz Word", command=self.save_docx).pack(side="right", padx=(0, 6))
        ttk.Button(bar, text="Drukuj", command=self.print_report).pack(side="right", padx=6)
        ttk.Button(bar, text="Do Excela (CSV)", command=self.export_csv).pack(side="right")

        body = ttk.Frame(t)
        body.pack(fill="both", expand=True, pady=(12, 0))
        body.columnconfigure(1, weight=1)
        body.rowconfigure(0, weight=1)
        self.rep_left = ttk.Frame(body)
        self.rep_left.grid(row=0, column=0, sticky="nsw", padx=(0, 18))
        right = ttk.Frame(body)
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        right.rowconfigure(1, weight=1)
        self.chart = tk.Canvas(right, height=int(280 * self.scale), bg=COL_SURFACE,
                               highlightthickness=1, highlightbackground=COL_GRID)
        self.chart.grid(row=0, column=0, sticky="ew")
        self.chart.bind("<Configure>", lambda e: self.draw_chart())
        self.rep_nb = ttk.Notebook(right)
        self.rep_nb.grid(row=1, column=0, sticky="nsew", pady=(12, 0))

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
        for w in L.winfo_children():
            w.destroy()
        s = self.scale
        wrap = int(330 * s)
        ttk.Label(L, text="Utarg", style="Muted.TLabel").pack(anchor="w")
        ttk.Label(L, text=fmt_money(rep.total), style="Hero.TLabel").pack(anchor="w")

        g = ttk.Frame(L)
        g.pack(fill="x", pady=(8, 0))
        g.columnconfigure(1, weight=1)
        for i, (label, value) in enumerate(rep.stats):
            ttk.Label(g, text=label, style="Muted.TLabel", wraplength=int(165 * s)).grid(
                row=i, column=0, sticky="nw", pady=2)
            ttk.Label(g, text=value, style="Bold.TLabel", wraplength=int(170 * s),
                      justify="right").grid(row=i, column=1, sticky="ne", padx=(10, 0), pady=2)

        if rep.comparisons:
            ttk.Label(L, text="Porównanie", style="MidB.TLabel").pack(anchor="w", pady=(16, 2))
            for label, prev, cur in rep.comparisons:
                ttk.Label(L, text=label, style="Muted.TLabel", wraplength=wrap).pack(
                    anchor="w", pady=(6, 0))
                row = ttk.Frame(L)
                row.pack(anchor="w")
                if prev <= 0:
                    ttk.Label(row, text="brak sprzedaży w tamtym okresie").pack(side="left")
                    continue
                direction, pct_s, diff_s = change_parts(prev, cur)
                icon, col = {"up": ("▲", COL_GOOD), "down": ("▼", COL_BAD),
                             "same": ("■", COL_MUTED)}[direction]
                tk.Label(row, text=icon, fg=col, bg=self.bg, font=self.f_bold).pack(side="left")
                ttk.Label(row, text="%s  (%s)" % (pct_s, diff_s), style="Bold.TLabel").pack(
                    side="left", padx=(4, 0))
                ttk.Label(row, text="   wtedy: %s" % fmt_money(prev),
                          style="Muted.TLabel").pack(side="left")
            if rep.partial_note:
                ttk.Label(L, text=rep.partial_note, style="Small.TLabel", wraplength=wrap,
                          justify="left").pack(anchor="w", pady=(10, 0))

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
        for tb in rep.tables:
            fr = ttk.Frame(self.rep_nb, padding=4)
            ids = ["c%d" % i for i in range(len(tb["columns"]))]
            tv = ttk.Treeview(fr, columns=ids, show="headings")
            for cid, (name, weight, align) in zip(ids, tb["columns"]):
                tv.heading(cid, text=name, anchor=align)
                tv.column(cid, width=int(weight * 9 * self.scale), anchor=align,
                          stretch=(align == "w"))
            sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
            tv.configure(yscrollcommand=sb.set)
            tv.pack(side="left", fill="both", expand=True)
            sb.pack(side="right", fill="y")
            tv.tag_configure("odd", background=COL_ZEBRA)
            tv.tag_configure("total", font=self.f_bold, background=COL_HEAD)
            if not tb["rows"]:
                tv.insert("", "end", values=["", "Brak danych"] + [""] * (len(ids) - 2))
            for i, values in enumerate(tb["rows"]):
                tv.insert("", "end", values=values, tags=("odd",) if i % 2 else ())
            if tb.get("total"):
                tv.insert("", "end", values=tb["total"], tags=("total",))
            self.rep_nb.add(fr, text="  %s  " % tb["title"])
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
                                    "Jeśli nic się nie wydrukowało, użyj „Zapisz PDF”, "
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
        t.columnconfigure(0, weight=1)
        t.rowconfigure(1, weight=1)
        ttk.Label(t, text="Produkty pojawiają się w polu „Produkt” i jako przyciski szybkiego "
                          "wyboru. Nowy produkt wpisany przy sprzedaży dopisuje się tu sam.",
                  style="Muted.TLabel").grid(row=0, column=0, columnspan=2, sticky="w",
                                             pady=(0, 8))
        tf = ttk.Frame(t)
        tf.grid(row=1, column=0, sticky="nsew")
        self.tree_prod = ttk.Treeview(tf, columns=("name", "price", "unit", "active"),
                                      show="headings", selectmode="browse")
        for c, text, width, anchor, stretch in (
                ("name", "Nazwa", 260, "w", True), ("price", "Cena", 100, "e", False),
                ("unit", "Jednostka", 90, "center", False),
                ("active", "Przy sprzedaży", 120, "center", False)):
            self.tree_prod.heading(c, text=text, anchor=anchor)
            self.tree_prod.column(c, width=int(width * self.scale), anchor=anchor,
                                  stretch=stretch)
        sb = ttk.Scrollbar(tf, orient="vertical", command=self.tree_prod.yview)
        self.tree_prod.configure(yscrollcommand=sb.set)
        self.tree_prod.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.tree_prod.tag_configure("odd", background=COL_ZEBRA)
        self.tree_prod.tag_configure("off", foreground=COL_MUTED)
        self.tree_prod.bind("<<TreeviewSelect>>", self._on_product_select)

        form = ttk.LabelFrame(t, text=" Produkt ", padding=12)
        form.grid(row=1, column=1, sticky="n", padx=(16, 0))
        self.prod_form = form
        self.pv_name = tk.StringVar()
        self.pv_price = tk.StringVar()
        self.pv_unit = tk.StringVar(value="szt.")
        self.pv_active = tk.BooleanVar(value=True)
        ttk.Label(form, text="Nazwa").grid(row=0, column=0, sticky="w")
        self.e_pname = ttk.Entry(form, textvariable=self.pv_name, width=28, font=self.f_mid)
        self.e_pname.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(2, 8))
        ttk.Label(form, text="Cena (zł)").grid(row=2, column=0, sticky="w")
        ttk.Label(form, text="Jednostka").grid(row=2, column=1, sticky="w", padx=(10, 0))
        ttk.Entry(form, textvariable=self.pv_price, width=10, font=self.f_mid,
                  justify="right").grid(row=3, column=0, sticky="w", pady=(2, 8))
        ttk.Combobox(form, textvariable=self.pv_unit, values=UNITS, width=8,
                     font=self.f_mid).grid(row=3, column=1, sticky="w", padx=(10, 0), pady=(2, 8))
        ttk.Checkbutton(form, text="Pokazuj przy sprzedaży", variable=self.pv_active).grid(
            row=4, column=0, columnspan=2, sticky="w", pady=(0, 10))
        ttk.Button(form, text="Zapisz produkt", style="Big.TButton",
                   command=self.save_product).grid(row=5, column=0, columnspan=2, sticky="ew")
        ttk.Button(form, text="Nowy produkt", command=self.new_product_form).grid(
            row=6, column=0, sticky="ew", pady=(6, 0))
        ttk.Button(form, text="Usuń produkt", command=self.delete_product).grid(
            row=6, column=1, sticky="ew", padx=(6, 0), pady=(6, 0))
        ttk.Label(form, text="Usunięcie produktu nie kasuje\njego sprzedaży z raportów.",
                  style="Small.TLabel", justify="left").grid(row=7, column=0, columnspan=2,
                                                             sticky="w", pady=(10, 0))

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
        self.prod_form.configure(text=" Edycja produktu ")

    def new_product_form(self):
        self.editing_product_id = None
        self.pv_name.set("")
        self.pv_price.set("")
        self.pv_unit.set("szt.")
        self.pv_active.set(True)
        self.prod_form.configure(text=" Nowy produkt ")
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
        t.columnconfigure(0, weight=1, uniform="settings")
        t.columnconfigure(1, weight=1, uniform="settings")
        col_l = ttk.Frame(t)
        col_l.grid(row=0, column=0, sticky="nsew", padx=(0, 8))
        col_r = ttk.Frame(t)
        col_r.grid(row=0, column=1, sticky="nsew", padx=(8, 0))
        wrap = int(440 * self.scale)
        box = ttk.LabelFrame(col_l, text=" Stoisko ", padding=12)
        box.pack(fill="x")
        ttk.Label(box, text="Nazwa stoiska (drukowana na raportach)").grid(row=0, column=0,
                                                                          sticky="w")
        self.v_stall = tk.StringVar(value=self.stall_name())
        ttk.Entry(box, textvariable=self.v_stall, width=30, font=self.f_mid).grid(
            row=1, column=0, sticky="w", pady=4)
        ttk.Button(box, text="Zapisz", command=self.save_settings).grid(row=1, column=1,
                                                                        padx=8)

        box2 = ttk.LabelFrame(col_l, text=" Dane i kopie zapasowe ", padding=12)
        box2.pack(fill="x", pady=12)
        ttk.Label(box2, text="Dane programu są zapisane w folderze:").grid(row=0, column=0,
                                                                          columnspan=3,
                                                                          sticky="w")
        ttk.Label(box2, text=self.data_dir, style="Bold.TLabel", wraplength=wrap).grid(row=1, column=0,
                                                                      columnspan=3, sticky="w",
                                                                      pady=(2, 8))
        ttk.Label(box2, text="Przy każdym uruchomieniu program sam robi kopię danych w podfolderze "
                             "„Kopie” (zostają kopie z ostatnich %d dni). Warto co jakiś czas "
                             "skopiować cały folder „Dane” na pendrive." % KEEP_BACKUPS,
                  style="Muted.TLabel", wraplength=wrap, justify="left").grid(
            row=2, column=0, columnspan=3, sticky="w", pady=(0, 10))
        ttk.Button(box2, text="Otwórz folder z danymi", command=self.open_data_dir).grid(
            row=3, column=0, sticky="ew")
        ttk.Button(box2, text="Zrób kopię zapasową…", command=self.manual_backup).grid(
            row=3, column=1, sticky="ew", padx=6)
        ttk.Button(box2, text="Przywróć dane z kopii…", command=self.restore_backup).grid(
            row=4, column=0, sticky="ew", pady=(6, 0))

        box3 = ttk.LabelFrame(col_r, text=" Telefon (aplikacja Stoisko na Androida) ", padding=12)
        box3.pack(fill="x")
        ttk.Label(box3, text="W telefonie wybierz: Więcej → „Przenieś na komputer” i wyślij sobie "
                             "plik (e-mailem, przez Dysk Google albo kablem). Potem wczytaj go tutaj. "
                             "Każda sprzedaż zostanie dodana tylko raz – ten sam plik można wczytać "
                             "wiele razy. Poprawki i usunięcia z telefonu też się przeniosą.",
                  style="Muted.TLabel", wraplength=wrap, justify="left").grid(
            row=0, column=0, sticky="w", pady=(0, 10))
        ttk.Button(box3, text="Importuj sprzedaż z telefonu…", style="Big.TButton",
                   command=self.import_from_phone).grid(row=1, column=0, sticky="w")

        box4 = ttk.LabelFrame(col_r, text=" Aktualizacje programu ", padding=12)
        box4.pack(fill="x", pady=12)
        ttk.Label(box4, text="Zainstalowana wersja: %s" % VERSION, style="Bold.TLabel").grid(
            row=0, column=0, sticky="w")
        self.v_auto_update = tk.BooleanVar(value=self.db.get_setting("auto_update", "1") == "1")
        ttk.Checkbutton(box4, text="Sprawdzaj nowe wersje przy uruchomieniu programu",
                        variable=self.v_auto_update, command=self._save_auto_update).grid(
            row=1, column=0, sticky="w", pady=(6, 0))
        ttk.Button(box4, text="Sprawdź aktualizacje", command=self.check_updates).grid(
            row=2, column=0, sticky="w", pady=(8, 0))
        ttk.Label(box4, text="Nowa wersja instaluje się po potwierdzeniu, a zapisane dane zostają "
                             "bez zmian. Poprzednia wersja programu trafia do folderu „Kopie”.",
                  style="Muted.TLabel", wraplength=wrap, justify="left").grid(
            row=3, column=0, sticky="w", pady=(8, 0))

        ttk.Label(t, text="%s · wersja %s" % (APP_NAME, VERSION), style="Small.TLabel").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(12, 0))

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
        win = tk.Toplevel(self.root)
        win.withdraw()  # pokażemy je dopiero na środku ekranu
        win.title("Aktualizacja programu")
        win.transient(self.root)
        win.resizable(False, False)
        win.protocol("WM_DELETE_WINDOW", lambda: None)
        ttk.Label(win, text="Pobieranie wersji %s…" % m["version"], padding=(16, 14, 16, 6)).pack(
            anchor="w")
        bar = ttk.Progressbar(win, length=int(340 * self.scale), mode="determinate", maximum=100)
        bar.pack(padx=16, pady=(0, 16))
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
        self.v_stall.set(self.stall_name())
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
