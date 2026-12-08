#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
# Run using lake env bash /path/to/build_general_crt.sh from the pinned v7 project.
# If v7 dependencies have not yet been compiled, run build_new.sh first.
if [[ ! -f ESCDepthStretched_v7.olean ]]; then
  lean -j2 -o ESCDepthStretched_v7.olean ESCDepthStretched_v7.lean
fi
for m in PrimeCongruenceAvoidanceV8Spec GeneralCRTConfig GeneralCRTFinite GeneralCRTEncoding GeneralCRTProducerProof; do
  lean -j2 -o "$m.olean" "$m.lean"
done
# Audit the target independently of the V8 analytic composition.
lean -j2 GeneralCRTAudit.lean
# Optional: build the previous V8 analytic composition and integration.
if [[ "${1:-}" == "--integration" ]]; then
  lean -j2 -o PrimeAvoidanceWidthSandwich.olean PrimeAvoidanceWidthSandwich.lean
  lean -j2 -o PrimeCongruenceAvoidanceV8.olean PrimeCongruenceAvoidanceV8.lean
  lean -j2 GeneralCRTIntegration.lean
fi
