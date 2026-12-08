# Finite CRT noncoverage

This Lean 4 library isolates the finite ingredients of the v9 noncoverage
argument. The modules use Mathlib only: no hypotheses about primes in
progressions, no Dirichlet GRH, and no Erdős–Straus-specific definitions.

## Setup

The package pins Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake build
lake env lean Verify.lean
```

In another Lake project, import `CRTNoncover` or import just the module you need.

## Mathematical scope

- **Local safety descent:** for each fixed coordinate, a finite averaging
  argument restricts the possible choices to a safe set of relative size
  at least η. With cη > 1, the potential decreases by at least a fraction
  δ = 1 − 1/(cη) of that coordinate's load. The greedy bound uses a positive
  load threshold λ and a nonnegative potential.
- **Nested intervals:** low digits are given priority. An arithmetic
  cylinder (a fixed residue at a lower prime-power level) becomes one
  half-open interval. A dyadic outer cover adds at most one cell width at
  either end. Outer rather than inner covering is essential: an accepted
  bit string must not represent a forbidden residue.
- **Inflated events:** on the original side, the rectangles for distinct
  forbidden patterns are disjoint; on the expanded side, union bounds
  allow them to overlap. Nonadjacent events in the local-lemma step must
  satisfy joint independence from avoidance of any subset of non-neighbors.
  Pairwise independence is not sufficient.

This is not a formalization of the claimed v9 prime-counting theorem or the
ES exponent 1/6. It does not import a Fourier concentration theorem or prove
the GRH transfer. Those are separate from these finite components.

## Main declarations

| What to import | Main API |
| --- | --- |
| `CRTNoncover.WeightedLocalSafetyDescent` | `weighted_local_safety_descent_product`, `fixed_coordinate_load_bound` |
| `CRTNoncover.NestedCRTIntervalEncoding` | `NestedCRTIntervalEncoding.rankEquiv`, `residue_iff_mem_interval`, `outerCover_prefix_fraction_le` (in the same nested namespace) |
| `CRTNoncover.FiberInflation` | `rectangle_union_inflation` |
| `CRTNoncover.InflatedEventWeightedLLL` | `InflatedEventWeightedLLL.finite_asymmetric_local_lemma`, `inflated_event_weighted_lll` (in the same nested namespace) |
| `CRTNoncover.WeightedProductLLL` | `inflated_event_weighted_lll_on_product`; joint independence follows from finite coordinate supports |

The right-hand names are relative to namespace `CRTNoncover`. The
`ProductIndependence` module supplies the uniform finite-product identity used
by `WeightedProductLLL`.

When applying these results to CRT noncoverage, the intended safety condition
is per forbidden residue: for each modulus R and each r in W_R, **some**
prime divisor q of R excludes r mod q from its safe set. The prime divisor
may depend on r. That condition is what allows one to give zero weight to a
forbidden event after all its coordinates have been fixed safely. Neither
positive safe density alone nor the inequality c > 1 alone implies cη > 1.

To reproduce the explicit modular kernel checks using the pinned dependent
environment, including the separate import and the small worked example:

```sh
lake env bash modular-verify.sh
```

## Verification

On the pinned toolchain, the cached Lake build
(`lake --old --no-cache build CRTNoncover`) and the separate
`lake env lean Verify.lean` import audit exited successfully. The latter
imports the artifact made by Lake and checks 13 declarations and the
concrete rank example. All 13 depend only on `propext`, `Classical.choice`
and `Quot.sound`. The bundled Lake log includes advisory warnings about
Lean's optional `module` header for Mathlib imports.
