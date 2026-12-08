#!/usr/bin/env bash
# Run from the pinned Bach–Sorenson project via lake env bash.
set -euo pipefail
cd "$(dirname -- "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
bash build_v9_complete.sh
lean -j2 -o PrimeAvoidanceMod840.olean PrimeAvoidanceMod840.lean
lean -j2 VerifyMod840.lean
