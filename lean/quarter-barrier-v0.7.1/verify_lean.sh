#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)[[:space:]]' QuarterBarrier.lean QuarterBarrier/*.lean QuarterBarrier/Manuscript/*.lean ProbabilityApproximation/*.lean ProbabilityApproximation/*/*.lean |
    grep -vE '^[^:]+:[0-9]+:[[:blank:]]*(--|/-|\*)'; then
  echo 'Unexpected proof placeholder or axiom declaration' >&2
  exit 1
fi
python3 - "$log" <<'PY'
import re, sys
from pathlib import Path
measured = Path(sys.argv[1]).read_text()
allowed = {"propext", "Quot.sound", "Classical.choice"}
names = re.findall(r"^#print axioms (\S+)\s*$", Path("Audit.lean").read_text(), re.M)
for name in names:
    m = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$", measured, re.M)
    if not m and ("'" + name + "' does not depend on any axioms") in measured:
        continue
    if not m or set(filter(None, map(str.strip, m[1].split(",")))) - allowed:
        sys.exit(f"Failed kernel audit: {name}")
print(f"Kernel axiom audit passed ({len(names)} declarations).")
PY
