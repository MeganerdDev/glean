<#
.SYNOPSIS
    Native Windows (Win64) bootstrap & self-test script for glean 0.10.1 (Lean 4.35.0).
.DESCRIPTION
    Builds `.build\tools\build.exe` using Lean 4.35.0's bundled Clang (`<lean-prefix>\bin\clang.exe`),
    MSYS2 MinGW-w64 `gcc`, LLVM `clang`, or Zig (`zig cc -target x86_64-windows-gnu`), then runs
    `.build\tools\build.exe` to compile all Lean modules, check every pinned axiom report, and link
    native `.build\toolchain\bin\glean.exe` (and `lean.exe`).
.EXAMPLE
    .\build_windows.ps1
    .\build_windows.ps1 -RunLaws
    .\build_windows.ps1 -Compiler zig -RunLaws
#>
param(
    [ValidateSet("auto", "lean-clang", "mingw", "clang", "zig")]
    [string]$Compiler = "auto",
    [string]$ZigExe = "",
    [switch]$WithTools,
    [switch]$RunLaws,
    [int]$Jobs = 0
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"
$env:PYTHONUTF8 = "1"
try { [Console]::OutputEncoding = [System.Text.Encoding]::UTF8 } catch {}

$RepoRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location $RepoRoot
New-Item -ItemType Directory -Force -Path ".build\tools" | Out-Null

# Add common elan / MinGW / LLVM / Zig paths
$extra = @(
    (Join-Path $env:USERPROFILE ".elan\bin"),
    "C:\msys64\ucrt64\bin",
    "C:\msys64\mingw64\bin",
    "C:\Program Files\LLVM\bin",
    "C:\zig"
)
if ($env:LOCALAPPDATA) {
    $extra += (Join-Path $env:LOCALAPPDATA "Microsoft\WinGet\Links")
    $extra += (Join-Path $env:LOCALAPPDATA "Programs\zig")
}
if ($env:USERPROFILE) { $extra += (Join-Path $env:USERPROFILE "scoop\shims") }
foreach ($d in $extra) {
    if ((Test-Path $d) -and ($env:PATH -notlike "*$d*")) { $env:PATH = "$d;$env:PATH" }
}

if (-not (Get-Command lean.exe -ErrorAction SilentlyContinue)) {
    throw "lean.exe not found in PATH. Install elan (https://github.com/leanprover/elan) with leanprover/lean4:v4.35.0."
}
$leanPrefix = (& lean.exe --print-prefix).Trim()
if ($LASTEXITCODE -ne 0 -or -not $leanPrefix) { throw "lean.exe --print-prefix failed." }
$leanClang = Join-Path $leanPrefix "bin\clang.exe"

# Select C11 compiler (Lean 4's bundled MinGW-w64 clang.exe is preferred so zero external toolchain is required)
$ccKind = $Compiler
$ccExe = $null
if ($ZigExe -ne "") {
    if (-not (Test-Path $ZigExe)) { throw "Specified -ZigExe not found: $ZigExe" }
    $ccKind = "zig"; $ccExe = $ZigExe
} elseif ($ccKind -eq "auto") {
    if (Test-Path $leanClang) {
        $ccKind = "lean-clang"; $ccExe = $leanClang
    } elseif (Get-Command gcc -ErrorAction SilentlyContinue) {
        $ccKind = "mingw"; $ccExe = "gcc"
    } elseif (Get-Command clang -ErrorAction SilentlyContinue) {
        $ccKind = "clang"; $ccExe = "clang"
    } elseif (Get-Command zig -ErrorAction SilentlyContinue) {
        $ccKind = "zig"; $ccExe = "zig"
    } else {
        throw "No C11 compiler found (expected Lean's bundled clang.exe, MinGW-w64 gcc, clang, or zig)."
    }
} else {
    switch ($ccKind) {
        "lean-clang" {
            if (-not (Test-Path $leanClang)) { throw "Lean bundled clang.exe not found at $leanClang." }
            $ccExe = $leanClang
        }
        "mingw" { $ccExe = "gcc" }
        "clang" { $ccExe = "clang" }
        "zig"   { $ccExe = "zig" }
    }
}

Write-Host "[glean] Bootstrapping .build\tools\build.exe using $ccKind ($ccExe)..." -ForegroundColor Cyan
$buildExe = ".build\tools\build.exe"
$global:LASTEXITCODE = 0
if ($ccKind -eq "zig") {
    & $ccExe cc -target x86_64-windows-gnu -std=c11 -O2 -Wall -Wextra -Werror tools\build.c -o $buildExe
} else {
    & $ccExe -std=c11 -O2 -Wall -Wextra -Werror tools\build.c -o $buildExe
}
if ($LASTEXITCODE -ne 0) { throw "Failed to compile tools\build.c (exit code $LASTEXITCODE)" }
Write-Host "  [OK] $buildExe" -ForegroundColor Green

if ($Jobs -gt 0) { $env:GLEAN_BUILD_JOBS = "$Jobs" }
if ($ccKind -ne "zig") { $env:CC = $ccExe }

Write-Host "[glean] Running native Win64 Lean DAG + C parallel build (.build\tools\build.exe)..." -ForegroundColor Cyan
$global:LASTEXITCODE = 0
& $buildExe
if ($LASTEXITCODE -ne 0) { throw "glean native build failed (exit code $LASTEXITCODE)" }

$gleanExe = ".build\toolchain\bin\glean.exe"
if (-not (Test-Path $gleanExe)) { throw "Missing expected binary: $gleanExe" }
$global:LASTEXITCODE = 0
& $gleanExe --glean-version
if ($LASTEXITCODE -ne 0) { throw "glean.exe --glean-version failed (exit code $LASTEXITCODE)" }
Write-Host "[glean] Native Win64 toolchain ready: $gleanExe" -ForegroundColor Green

if ($WithTools) {
    Write-Host "[glean] Building auxiliary Win64 tools (editor.exe, alone.exe, install.exe, paper.exe)..." -ForegroundColor Cyan
    foreach ($toolName in @("editor", "alone", "install", "paper")) {
        $tOut = ".build\tools\$toolName.exe"
        $global:LASTEXITCODE = 0
        if ($ccKind -eq "zig") {
            & $ccExe cc -target x86_64-windows-gnu -std=c11 -O2 -Wall -Wextra -Werror "tools\$toolName.c" -o $tOut
        } else {
            & $ccExe -std=c11 -O2 -Wall -Wextra -Werror "tools\$toolName.c" -o $tOut
        }
        if ($LASTEXITCODE -ne 0) { throw "Failed to compile tools\$toolName.c (exit code $LASTEXITCODE)" }
        Write-Host "  [OK] $tOut" -ForegroundColor Green
    }
}

if ($RunLaws) {
    Write-Host "[glean] Running example law suite via $gleanExe --laws examples..." -ForegroundColor Cyan
    $global:LASTEXITCODE = 0
    & $gleanExe --laws examples
    if ($LASTEXITCODE -ne 0) { throw "glean.exe --laws examples failed (exit code $LASTEXITCODE)" }
    Write-Host "[glean] ALL example laws PASSED!" -ForegroundColor Green
}
