> Historical CRT-only candidate notes. The newer width-sandwich integration supersedes the statements below about a remaining Tal input and adds a proved width field to the encoding interface. See WIDTH_SANDWICH_README.md.

# GeneralCRTProducer — V8 proof candidate

## Status

This file describes the finite CRT implementation originally added to V8.
The repaired `GeneralCRTProof.general_crt_producer` has built on Lean 4.36.0;
its axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
For current integration results see [WIDTH_SANDWICH_README.md](WIDTH_SANDWICH_README.md).

## Mathematical changes

* General arbitrary family `W : (R : Nat) -> Finset (ZMod R)`, with even moduli
  empty and odd forbidden classes having Jacobi symbol -1.
* Weight `c > 2`, reduction fraction `d = 1 - 2/c`. The original CRT
  rectangle counting, half-square refinement, and local lemma argument are
  ported from v7. Initial residue class 1 mod 840 costs at most 840 in density.
* `H = (840 D + 1)(1 + log B)^K`, `log M <= (64/d + 5)H(1 + log B)^2`.
* The balanced encoder uses its precision parameter fixed at 1, giving
  `t <= 200(1 + log B)`, `log(s+2) <= 600(1+log B)^2`, and model/uniform
  domination by 2. The survival height H is not set to 1.
* Exact indicator acceptance and the connection to `ESCMoment.BlockEncoding`.

## Audit

The previous V8 statement-only definitions are factored into
`PrimeCongruenceAvoidanceV8Spec.lean`, preserving the exact producer statement.
The CRT proof can be checked without building the V8 analytic composition.

In the same pinned Lean/mathlib/BachSorenson project used by v7:

```
lake env bash /path/to/this/directory/build_new.sh
lake env bash /path/to/this/directory/build_general_crt.sh
```

If all dependencies are already built, the second command alone suffices.
`GeneralCRTAudit.lean` contains the direct `#print axioms` target:

```
#print axioms GeneralCRTProof.general_crt_producer
```

To attempt the optional previous V8 analytic composition as well:

```
lake env bash /path/to/this/directory/build_general_crt.sh --integration
```

The optional `GeneralCRTIntegration.lean` eliminates the explicit CRT input
from the composition theorem. The later width-sandwich integration removes the earlier Tal hypothesis. The general CRT source uses the original logarithmic
threshold and proves the originally requested K+2 exponent, not the later
proposed improvement to K+1. No GitHub files were modified.
