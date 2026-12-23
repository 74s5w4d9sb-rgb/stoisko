# Stoisko – sprzedaż i raporty

Program dla stoiska na targu: zapisywanie sprzedaży, raporty dzienne, miesięczne i roczne,
wykresy, PDF, druk, import z aplikacji na telefon.

## Jak działają aktualizacje

1. Nowa wersja = zmiana `VERSION` w `stoisko.pyw` + opis w `ZMIANY.txt`, wysłane do gałęzi `main`.
2. GitHub Actions (`.github/workflows/wydanie.yml`) buduje na Windows plik `Stoisko.exe`
   (Python 3.8, 32-bit – działa od Windows 7) i publikuje wydanie `vX.Y` z plikami
   `Stoisko.exe`, `stoisko.pyw` i `wersja.json`.
3. Program u użytkownika przy uruchomieniu czyta
   `https://github.com/74s5w4d9sb-rgb/stoisko/releases/latest/download/wersja.json`.
   Jeśli wersja jest nowsza – pyta i po potwierdzeniu pobiera plik, sprawdza sumę SHA-256,
   podmienia program (poprzednia wersja trafia do `Dane\Kopie`) i uruchamia się ponownie.

## Wygląd

Markizę, szyld, cenówki, przyciski i ikony rysuje sam program (klasy `Picture` i `Skin`
w `stoisko.pyw`), więc nie ma osobnych plików z obrazkami. Kolory to stałe `COL_…`, a zestawy
do wyboru w Ustawieniach są w `PALETTES` (na początku pliku). Ikonę pliku exe (`stoisko.ico`)
tworzy `python narzedzia/ikona.py`.
Litery szyldu pochodzą z kroju Berkshire Swash (SIL OFL 1.1), ikony z Phosphor Icons (MIT);
pełne licencje: Ustawienia → Pokaż licencje.

Najnowszą wersję można też pobrać ręcznie: https://github.com/74s5w4d9sb-rgb/stoisko/releases/latest
Dane sprzedaży nie są w repozytorium – zostają tylko na komputerze użytkownika (folder `Dane`).
