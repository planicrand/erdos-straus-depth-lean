#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
# Run with lake env bash build_density_k7.sh in the pinned v7 project.
# v7 dependencies must have been built (see README.md).
if [[ ! -f ESCDepthStretched_v7.olean ]]; then
  bash build_new.sh
fi
lean -j2 -o PrimeCongruenceAvoidanceV8Spec.olean PrimeCongruenceAvoidanceV8Spec.lean
lean -j2 -o ESCDensityK7.olean ESCDensityK7.lean
if [[ "${1:-}" == "--integration" ]]; then
  bash build_general_crt.sh --integration
  lean -j2 -o GeneralCRTIntegration.olean GeneralCRTIntegration.lean
  lean -j2 -o ESCDensityK7Main.olean ESCDensityK7Main.lean
fi
