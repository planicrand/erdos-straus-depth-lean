# Quarter-range Type II search depth in Lean

The result is [`PrimeAvoidanceV11.es_counting_one_quarter_mod840`](V16Quarter.lean).
Assume Dirichlet GRH. For each `0 < α < 1/4` there are `0 < ε ≤ 1` with
`α < 1/(4+ε)`, `C > 0`, and `X₀` such that every integer `X ≥ X₀`
has at least `X exp(-C (log X)^((4+ε)α))` primes `p ∈ (X/2,X]`,
`p ≡ 1 (mod 840)`, with no Type II witness modulus at or below
`⌊exp((log X)^α)⌋`. This is a statement about the specified search
criterion, not nonexistence of Type II solutions or a proof of the
Erdős–Straus conjecture. The exponent `α = 1/4` is not included.

The proof replaces a uniform bound on individual loads with a bound on
their higher moments over the small-prime CRT coordinates. A joint
congruence reduces to a single congruence modulo an lcm; the resulting
deterministic divisor sums are bounded by Euler products and by a
coefficient-uniform Rankin estimate for determinant-one affine forms.
This gives the moment and modulus bounds needed by the existing
weighted-CRT transfer to primes. The exact CRT realization is proved
separately. Neither the arithmetic bounds nor the CRT realization is an
additional hypothesis of the final theorem.

## Reproduce

The sources here use the existing [weighted CRT](../weighted-crt/) modules
and the `CRTNoncover` modules from [local safety](../local-safety/). The
toolchain and external package revisions are Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Bach–Sorenson
`748ccada55268ab97125c80c1a21bc2d1b9f8521`. From that pinned
Bach–Sorenson Lake project, run:

```bash
lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
lake env python3 /path/to/erdos-straus-depth-lean/lean/quarter-range/verify.py
```

The script builds the 121 local theorem dependencies and elaborates
[V16Audit.lean](V16Audit.lean) in a separate invocation. The audit allows
only `propext`, `Classical.choice`, and `Quot.sound` for the nine
declarations, rejects `sorryAx`, and prints the exact final statement.
Dirichlet GRH is an explicit premise. The output is saved under
`.build/axiom-audit.log`; pass `--build-dir` to use another directory.

The [checked statement and axiom report](verification/axiom-audit.log)
were reproduced by rebuilding the comment-cleaned endpoint against the
verified dependency cache. No proof code was changed during cleanup.
