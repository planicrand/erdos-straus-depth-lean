#!/usr/bin/env python3
"""Fail closed unless every requested axiom report is present and standard."""
from pathlib import Path
import re, sys
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {
    'PrimeAvoidanceV11.deterministicArithmeticBounds_proved',
    'PrimeAvoidanceV11.crtRealization_with840_es',
    'PrimeAvoidanceV11.crtRealization_W840',
    'PrimeAvoidanceV11.arithmeticBounds_W840',
    'PrimeAvoidanceV11.momentProducer_W840',
    'PrimeAvoidanceV11.exactProducer_W840',
    'PrimeAvoidanceV10.from_exact_producer',
    'PrimeAvoidanceV11.es_counting_one_quarter_mod840',
    'PrimeAvoidanceV11.es_counting_one_quarter_mod840_via_crt_branch',
}

def validate(log):
    reports = {}
    for m in re.finditer(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        name = m.group(1)
        axioms = {a.strip() for a in (m.group(2) or '').split(',') if a.strip()}
        if name in reports:
            raise ValueError(f'duplicate axiom report: {name}')
        reports[name] = axioms
    missing = expected - reports.keys()
    if missing:
        raise ValueError('missing axiom reports: '+', '.join(sorted(missing)))
    for name in sorted(expected):
        unexpected = reports[name] - allowed
        if unexpected:
            raise ValueError(f'{name}: unexpected axioms {sorted(unexpected)}')
    if 'sorryAx' in log:
        raise ValueError('sorryAx found')
    return reports

if __name__ == '__main__':
    try:
        reports = validate(Path(sys.argv[1]).read_text())
    except (ValueError, OSError, IndexError) as exc:
        sys.exit('AXIOM AUDIT FAILED: '+str(exc))
    for name in sorted(expected):
        print(f'{name}: {sorted(reports[name])}')
    print('Axiom whitelist audit passed for every requested declaration.')
