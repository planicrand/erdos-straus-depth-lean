#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
bash build_density_shifted.sh
lean -j2 -o ESCShiftedSieveBridge.olean ESCShiftedSieveBridge.lean
if [[ "${1:-}" == "--adapter" ]]; then
  if [[ ! -f LongGapsBetweenPrimes.lean ]]; then
    echo 'Missing LongGapsBetweenPrimes.lean (see SHIFTED_SIEVE_README.md for the pinned source).' >&2
    exit 1
  fi
  lean -j2 -o LongGapsBetweenPrimes.olean LongGapsBetweenPrimes.lean
  lean -j2 -o ESCShiftedMertensAdapter.olean ESCShiftedMertensAdapter.lean
fi
