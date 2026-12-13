# Quarter Barrier v0.7.1: verified Lean companion

Companion to Teruaki Murakami, *The Sharp Factor Two in Rare Bernoulli Product
Approximation and Erdős–Straus Witness Avoidance*, draft v0.7.1
([PDF](../../preprint/quarter-barrier-v0.7.1.pdf),
[LaTeX](../../preprint/quarter-barrier-v0.7.1.tex)).

This release contains the verified checkpoint 2 source, with five tactic
repairs in two files and no change to theorem statements.
The [verification record](verification-v071/README.md) supersedes the formal
verification status described in the archived manuscript (p. 32).
It gives the original [proof diff](verification-v071/repair.diff), the
[pinned external replay log](verification-v071/verify_v071_checkpoint.log),
and the [465-declaration base audit](verification-v071/verify_lean.log).

## Reproduce

From this directory with Lean 4.36.0 and pinned mathlib:

```sh
lake exe cache get
git clone https://github.com/sushaan-k/erdos-straus-lean.git ../bv
git -C ../bv checkout --detach f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660
export LEAN_NUM_THREADS=2 BV_JOBS=2
bash verify_lean.sh
bash verify_v071_checkpoint.sh ../bv
```

The external script checks the 43-module dependency closure for maximal
Bombieri–Vinogradov. The checked adapter uses that theorem to close eight
unconditional endpoints, including the reciprocal-mean estimate, explicit
rates, conductor constants, and spectral large deviations. These endpoints use
only Lean’s standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
See the verification record for the statements and proof scope.

The common-cutoff GRH prime-transfer strengthening and the unnormalized
`o(1)` discrepancy are not covered. The actual-prime transfer still assumes
Dirichlet GRH. There is no claim about untwisted primes beyond the quarter
exponent or a resolution of the Erdős–Straus conjecture.
