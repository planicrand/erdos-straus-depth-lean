#!/usr/bin/env bash
# From the pinned Bach-Sorenson checkout, run lake env bash /path/to/build_v9_integration.sh.
set -euo pipefail
cd "$(dirname -- "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
if [[ ! -f ESCDepthStretched_v7.olean ]]; then
  bash build_new.sh
  lean -j2 -o ESCDepthStretched_v7.olean ESCDepthStretched_v7.lean
fi
bash build_rankin_complete.sh
for m in WeightedLocalSafetyDescent NestedCRTIntervalEncoding FiberInflation ProductIndependence InflatedEventWeightedLLL WeightedProductLLL; do
  lean -j2 -o "CRTNoncover/$m.olean" "CRTNoncover/$m.lean"
done
lean -j2 -o CRTNoncover.olean CRTNoncover.lean
for m in PrimeAvoidanceV9Spec PrimeAvoidanceV9CRT PrimeAvoidanceV9 PrimeAvoidanceV9ES PrimeAvoidanceV9Library PrimeAvoidanceV9StateBridge PrimeAvoidanceV9DyadicBridge PrimeAvoidanceV9Integrated; do
  lean -j2 -o "$m.olean" "$m.lean"
done
lean -j2 VerifyV9Integration.lean
