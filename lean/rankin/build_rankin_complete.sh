#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
# Run inside the pinned v7/v8 project, e.g. lake env bash build_rankin_complete.sh
bash build_shifted_rankin.sh
lean -j2 -o ESCShiftedSieveBridge.olean ESCShiftedSieveBridge.lean
for module in ESCShiftedRankinArithmetic ESCShiftedRankinCover ESCShiftedRankinEuler ESCShiftedRankinUniform ESCShiftedRankinComplete ESCRankinPrimeEstimates ESCShiftedRankinMain; do
  lean -j2 -o "$module.olean" "$module.lean"
done
