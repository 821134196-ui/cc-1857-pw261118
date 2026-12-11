# Verification on Windows (PowerShell 7 or Windows PowerShell 5.1).
# Run from the project root:
#   powershell -ExecutionPolicy Bypass -File scripts\verify.ps1
#   powershell -ExecutionPolicy Bypass -File scripts\verify.ps1 -Quick

param([switch]$Quick)
$ErrorActionPreference = "Stop"
Set-Location (Join-Path $PSScriptRoot "..")

function Invoke-Step([string]$Name, [scriptblock]$Body) {
    Write-Host "== $Name =="
    & $Body
    if ($LASTEXITCODE -ne 0) { throw "$Name failed (exit $LASTEXITCODE)" }
}

Invoke-Step "lake build" { lake build }

Invoke-Step "executable checks" { lake exe playlist check }

Invoke-Step "fixture replay" { lake exe playlist replay fixtures\switch-race.json }

if ($Quick) {
    Write-Host "== stress run skipped (-Quick) =="
} else {
    Invoke-Step "stress run: 20 000 items, 100 000 updates, RSS limit 128 MiB" {
        lake exe playlist bench 20000 100000
    }
}
