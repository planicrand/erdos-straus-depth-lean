# Prime congruence avoidance under Dirichlet GRH

This directory contains the verified general-avoidance formalization (v8).
It is separate from the [Erdős–Straus depth formalization](../stretched/)
and bundles the v7 modules it imports, preserving their Lean module names.

## Main theorems

- [`GeneralCRTProof.prime_congruence_avoidance_full`](GeneralCRTIntegration.lean)
  proves the counting bound for families of forbidden residue classes that
  satisfy the stated Jacobi and weighted-density conditions. For
  `0 < α < 1 / (max K 2 + 3)`, it gives at least
  `X exp(-C (log X)^((K+2)α))` avoiding primes in `(X/2, X]`
  for all sufficiently large `X`, with the cutoff defined in
  [`CountingConclusion`](PrimeCongruenceAvoidanceV8Spec.lean).
- [`GeneralCRTProof.prime_congruence_avoidance_K7`](GeneralCRTIntegration.lean)
  specializes to `α < 1/10` and **assumes** the density estimate at `K = 7`.

Both take Dirichlet GRH explicitly. Neither takes the Tal sandwich theorem
nor the finite CRT producer as a hypothesis.

## Build and audit

Use Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and
[BachSorenson](https://github.com/senamakel/bach-sorenson-grh/tree/748ccada55268ab97125c80c1a21bc2d1b9f8521)
at the linked revision. From the pinned BachSorenson checkout, set
`SOURCE` to the absolute path to this directory:

```sh
lake exe cache get
lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
lake env bash "$SOURCE/build_new.sh"
lake env bash "$SOURCE/build_general_crt.sh" --integration
```

The [modular audit](v8-final-modular.log) and
[theorem-signature audit](v8-kernel-combined-2.log) report only `propext`,
`Classical.choice`, and `Quot.sound` for the main counting theorems.
See [proof structure](WIDTH_SANDWICH_README.md) and
[build provenance](REPAIR_PROVENANCE.md) for details.
