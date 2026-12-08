> Historical CRT-only candidate notes. The newer width-sandwich integration supersedes the statements below about a remaining Tal input and adds a proved width field to the encoding interface. See WIDTH_SANDWICH_README.md.

# GeneralCRTProducer — V8 proof candidate

## Status

This is an uncompiled Lean 4 source candidate for the exact `GeneralCRTProducer`
proposition from the previous V8 file. The source transformation was executed
against the user's archived `ESCDepthStretched-v7-verified.zip` and the new files
were inspected. The current container has no Lean executable or mathlib build,
so the new files have not been elaborated or kernel-checked. No new `sorry`,
`admit`, or `axiom` declarations are intentionally used. This fact does not
imply a successful Lean proof or axiom audit. The original v7 logs, if retained,
are historical and do not establish that the new V8 source builds.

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
from the composition theorem. The independent Tal sandwich theorem remains an
explicit hypothesis. The general CRT source uses the original logarithmic
threshold and proves the originally requested K+2 exponent, not the later
proposed improvement to K+1. No GitHub files were modified.
