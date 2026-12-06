@echo off
cd /d "%~dp0"
where pyw >nul 2>nul && (start "" pyw -3 "stoisko.pyw" & exit /b)
where pythonw >nul 2>nul && (start "" pythonw "stoisko.pyw" & exit /b)
echo.
echo Nie znaleziono Pythona.
echo Zainstaluj Pythona - instrukcja jest w pliku INSTRUKCJA.txt (punkt 1).
echo.
pause
