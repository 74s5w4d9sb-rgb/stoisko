@echo off
cd /d "%~dp0"
echo Tworzenie pliku Stoisko.exe (potrzebny internet, potrwa kilka minut)...
echo.
py -3 -m pip install pyinstaller==5.13.2 certifi
if errorlevel 1 goto blad
set IKONA=
if exist stoisko.ico set IKONA=--icon stoisko.ico
py -3 -m PyInstaller --noconfirm --onefile --windowed --name Stoisko %IKONA% stoisko.pyw
if errorlevel 1 goto blad
echo.
echo Gotowe! Plik Stoisko.exe jest w folderze "dist".
echo.
pause
exit /b

:blad
echo.
echo Cos poszlo nie tak - sprawdz komunikaty powyzej.
echo.
pause
