#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
command -v lean >/dev/null
command -v lake >/dev/null
lake build QuarterBarrier
lake build QuarterBarrier.V071MeanRectangle QuarterBarrier.V071MaximalProfile QuarterBarrier.V071ReciprocalAbel QuarterBarrier.V071ReciprocalMean QuarterBarrier.V071Consequences
lake env lean AuditV071Checkpoint.lean
if [[ $# -ge 1 ]]; then
  bash optional/build_bv.sh "$1"
  export LEAN_PATH="$PWD/.lake/bv-4.36:$(lake env printenv LEAN_PATH)"
  lean optional/V071MaximalBV.lean
  printf '%s\n' 'Reciprocal mean and unconditional explicit-box endpoints passed replay and axiom audit.'
else
  printf '%s\n' 'Core bridge replay only; pass the pinned external BV checkout for the unconditional endpoint audit.'
fi
printf '%s\n' 'Common-kappa endpoint strengthening is outside this checkpoint.' 
