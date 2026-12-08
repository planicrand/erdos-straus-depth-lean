#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
# Run from the pinned BachSorenson project with: lake env bash build_v10.sh
python3 v10_build.py
lean V10Audit.lean
