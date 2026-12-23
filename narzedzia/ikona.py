"""Tworzy stoisko.ico (ikonę pliku Stoisko.exe) z rysunku zapisanego w programie.

python narzedzia/ikona.py       (uruchamiać w głównym folderze, po zmianie rysunku ikony)
"""
import importlib.machinery
import importlib.util
import struct

loader = importlib.machinery.SourceFileLoader("stoisko", "stoisko.pyw")
S = importlib.util.module_from_spec(importlib.util.spec_from_loader("stoisko", loader))
loader.exec_module(S)


def bitmap(pic):
    """Obrazek w formacie starszych ikon Windows: BGRA od dołu i pusta maska."""
    rows = []
    for y in range(pic.h - 1, -1, -1):
        row = pic.px[y * pic.w * 4:(y + 1) * pic.w * 4]
        out = bytearray(len(row))
        out[0::4], out[1::4], out[2::4], out[3::4] = row[2::4], row[1::4], row[0::4], row[3::4]
        rows.append(bytes(out))
    data = b"".join(rows) + b"\0" * ((pic.w + 31) // 32 * 4 * pic.h)
    return struct.pack("<IiiHHIIiiII", 40, pic.w, pic.h * 2, 1, 32, 0, len(data), 0, 0, 0,
                       0) + data


images = []
for size in (16, 20, 24, 32, 40, 48, 64, 256):
    picture = S.Skin.app_icon(None, size)
    images.append((size, picture.png() if size == 256 else bitmap(picture)))

offset = 6 + 16 * len(images)
header = struct.pack("<HHH", 0, 1, len(images))
for size, data in images:
    header += struct.pack("<BBBBHHII", size % 256, size % 256, 0, 0, 1, 32, len(data), offset)
    offset += len(data)
with open("stoisko.ico", "wb") as f:
    f.write(header + b"".join(data for _, data in images))
print("stoisko.ico gotowy,", offset, "B")
