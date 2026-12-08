#!/usr/bin/env bash
# Run after building the dependencies; the GRH assumption stays explicit.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -j2 ESCDepthStretched_v7.lean 2>&1 | tee v7-axioms.log
python - <<'PY'
from pathlib import Path
import re
text = Path('v7-axioms.log').read_text()
standard = {'propext','Classical.choice','Quot.sound'}
for t in ['stretched_counting_bound','stretched_counting_100']:
    m = re.search(rf"'ESCDepthStretched\.{t}' depends on axioms: \[([^\]]*)\]",text)
    if not m:
        raise SystemExit(f'Missing axiom output for {t}')
    found = set(filter(None,(x.strip() for x in m[1].split(','))))
    if found - standard:
        raise SystemExit(f'Unexpected axioms for {t}: {sorted(found-standard)}')
    print(f'{t}: kernel audit passed')
PY
