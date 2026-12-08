# Erdős–Straus Type II search depth: Lean verification (v10)

This source package proves the following count under Dirichlet GRH:

- **Main theorem:** `PrimeAvoidanceV10Mod840.es_counting_one_fifth_mod840`.
  For every \(0<\alpha<1/5\), for suitable \(\varepsilon,C>0\), and all
  sufficiently large \(X\), at least
  \(X\exp(-C(\log X)^{(5+\varepsilon)\alpha})\) primes
  \(p\in(X/2,X]\), \(p\equiv 1\pmod{840}\), avoid every Type II witness
  modulus at or below \(\lfloor\exp((\log X)^\alpha)\rfloor\).
- **Corollary:** `PrimeAvoidanceV10Mod840.es_counting_one_fifth_unrestricted`.
  Dropping the congruence restriction enlarges the counted set, so the same
  count bound holds over all primes. This declaration calls the main theorem
  and uses a finite-set cardinality inequality.
- The proof concerns the Type II congruence criterion, not the absence of
  an Erdős–Straus solution or the endpoint \(\alpha=1/5\).

The v10 CRT state already has `840 ∣ M` and `a % 840 = 1`. The restricted
proof retains these fields through the exact CRT/DNF construction and the
GRH prime count. No new GRH assumption or extra logarithmic loss is needed.
The prior unrestricted construction in `V10ES.lean` is retained as a
comparison, not used to deduce the restricted result.

## Reproduce the verification

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Bach–Sorenson `748ccada55268ab97125c80c1a21bc2d1b9f8521`.
From the pinned Bach–Sorenson Lake project, run:

```bash
lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
lake env bash /path/to/ESCDepthStretched-v10/build_v10.sh
```

The script compiles the local dependencies of `V10Mod840` and then runs
`V10Audit.lean` in a separate Lean invocation. The verification here used
the pinned Mathlib cache, built the required missing Bach–Sorenson imports
sequentially with Lean, then compiled the local import closure of the
v10 targets. It does not claim to rebuild all of Mathlib from scratch.

See `verification/axiom-audit.log` for the actual reimport audit, and
`verification/local-build.log` and `verification/upstream-build.log` for
build details. The audit reports only `propext`, `Classical.choice`, and
`Quot.sound` for the two public results; Dirichlet GRH is an explicit
hypothesis, not an extra Lean axiom. The independent finite regression
checks in `check_v10.py` do not substitute for kernel verification.
