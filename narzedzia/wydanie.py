"""Przygotowuje plik wersja.json i opis wydania (uruchamiane przez GitHub Actions).

python narzedzia/wydanie.py --wersja      -> wypisuje numer wersji ze stoisko.pyw
python narzedzia/wydanie.py               -> tworzy wersja.json i notatki.txt
"""
import datetime
import hashlib
import json
import os
import re
import sys

SRC = open("stoisko.pyw", encoding="utf-8").read()
VER = re.search(r'^VERSION = "([^"]+)"', SRC, re.M).group(1)

if "--wersja" in sys.argv:
    print(VER)
    sys.exit(0)

repo = os.environ["GITHUB_REPOSITORY"]
declared = re.search(r'^UPDATE_REPO = "([^"]+)"', SRC, re.M).group(1)
if declared.lower() != repo.lower():
    sys.exit("UPDATE_REPO w stoisko.pyw (%s) nie zgadza się z repozytorium %s" % (declared, repo))


def changes_for(version):
    lines = open("ZMIANY.txt", encoding="utf-8").read().splitlines()
    out, inside = [], False
    for line in lines:
        head = re.match(r"^(\d+(?:\.\d+)+)\b", line)
        if head:
            if inside:
                break
            inside = head.group(1) == version
            continue
        if inside:
            out.append(line)
    text = "\n".join(out).strip()
    if not text:
        sys.exit("Brak opisu zmian dla wersji %s w ZMIANY.txt" % version)
    return text


def entry(path, name):
    data = open(path, "rb").read()
    return {"url": "https://github.com/%s/releases/download/v%s/%s" % (repo, VER, name),
            "sha256": hashlib.sha256(data).hexdigest(), "size": len(data)}


changes = changes_for(VER)
manifest = {
    "app": "stoisko",
    "version": VER,
    "date": datetime.date.today().isoformat(),
    "changes": changes,
    "min_windows": "6.1",  # Python 3.8 (32-bit) - działa od Windows 7
    "files": {"exe": entry("dist/Stoisko.exe", "Stoisko.exe"),
              "pyw": entry("stoisko.pyw", "stoisko.pyw")},
}
with open("wersja.json", "w", encoding="utf-8") as f:
    json.dump(manifest, f, ensure_ascii=False, indent=2)
with open("notatki.txt", "w", encoding="utf-8") as f:
    f.write(changes + "\n\nProgram zainstalowany u użytkownika pobierze tę wersję sam "
            "(zapyta przy uruchomieniu).\nInstalacja ręczna: pobierz Stoisko.exe i podmień nim "
            "stary plik – folder „Dane” zostaje bez zmian.\n")
print("wersja.json gotowy dla", VER)
