#!/usr/bin/env bash
# Verification on Linux/macOS. Run from the project root.
#   bash scripts/verify.sh          # build, checks, fixture replay, full stress run
#   bash scripts/verify.sh quick    # everything except the 100k-update stress run
set -euo pipefail

quick=${1:-}
cd "$(dirname "$0")/.."

echo "== lake build =="
lake build

echo "== executable checks =="
lake exe playlist check

echo "== fixture replay =="
lake exe playlist replay fixtures/switch-race.json

if [ "$quick" = "quick" ]; then
  echo "== stress run skipped (quick) =="
else
  echo "== stress run: 20 000 items, 100 000 updates, RSS limit 128 MiB =="
  lake exe playlist bench 20000 100000
fi
