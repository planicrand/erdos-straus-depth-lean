#!/usr/bin/env bash
# Run in the pinned v8 vendor environment: lake env bash /path/to/build_v9_complete.sh
set -euo pipefail
cd "$(dirname -- "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
bash build_v9_integration.sh
for m in PrimeAvoidanceV9Balance PrimeAvoidanceV9CNF PrimeAvoidanceV9Descent PrimeAvoidanceV9EncoderArithmetic PrimeAvoidanceV9EncoderBounds PrimeAvoidanceV9EncoderMass PrimeAvoidanceV9EncoderBoxes PrimeAvoidanceV9Encoder PrimeAvoidanceV9Complete; do
  lean -j2 -o "$m.olean" "$m.lean"
done
lean -j2 VerifyV9Complete.lean
