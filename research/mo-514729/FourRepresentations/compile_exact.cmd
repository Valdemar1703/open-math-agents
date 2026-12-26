@echo off
setlocal
set "TEMP=%CD%"
set "TMP=%CD%"
call "%ProgramFiles%\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul
if errorlevel 1 exit /b 1
cl.exe /nologo /O2 /std:c++20 /EHsc middle_exact.cpp
