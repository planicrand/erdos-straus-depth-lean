#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
bash build_density_shifted.sh
lean -j2 -o ESCShiftedRankin.olean ESCShiftedRankin.lean
