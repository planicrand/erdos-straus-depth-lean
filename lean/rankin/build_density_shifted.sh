#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
bash build_density_k7.sh --integration
lean -j2 -o ESCDensityShifted.olean ESCDensityShifted.lean
