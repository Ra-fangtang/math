[CmdletBinding()]
param(
    [string]$ElanHome = $env:ELAN_HOME,
    [string]$Python,
    [switch]$Audit
)

$ErrorActionPreference = 'Stop'
$previousHome = $env:ELAN_HOME
$previousPath = $env:Path
Push-Location -LiteralPath $PSScriptRoot
try {
    if ($ElanHome) {
        $env:ELAN_HOME = $ElanHome
        $env:Path = (Join-Path $ElanHome 'bin') + [IO.Path]::PathSeparator + $env:Path
    }
    if (-not $Python) { $Python = 'python' }
    foreach ($command in @('elan','lean','lake')) {
        & $command --version
        if ($LASTEXITCODE -ne 0) { throw "Unable to run $command" }
    }
    $library = '.lake\build\lib\lean'
    if (-not (Test-Path -LiteralPath (Join-Path $library 'Mathlib\Combinatorics\SimpleGraph\Acyclic.olean')) -or
        -not (Test-Path -LiteralPath (Join-Path $library 'Aesop.olean'))) {
        & $Python -B -X utf8 restore_cache.py
        if ($LASTEXITCODE -ne 0) { throw 'Offline restore failed' }
    }
    if ($Audit) {
        & $Python -B -X utf8 audit.py
        if ($LASTEXITCODE -ne 0) { throw 'Data audit failed' }
    }
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed' }
}
finally {
    Pop-Location
    $env:Path = $previousPath
    $env:ELAN_HOME = $previousHome
}
