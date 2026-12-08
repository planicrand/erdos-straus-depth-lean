# V8 width-sandwich candidate: build repairs

Source: `ESCDepthStretched-v8-width-sandwich-candidate.zip` (SHA-256
`361001e7a42d14367d9f89e64281bd81de3d7d4baac38a1c44c345ed7ff36a1f`).

These edits are proof-script repairs. Existing theorem statements and
mathematical assumptions are preserved. The original archive is unchanged.

Toolchain: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
BachSorenson `748ccada55268ab97125c80c1a21bc2d1b9f8521`.

From the pinned BachSorenson project, with its dependencies already built:

```sh
lake env bash /path/to/this/directory/build_new.sh
lake env bash /path/to/this/directory/build_general_crt.sh --integration
```

For the final theorem signatures and an additional explicit axiom audit,
run from the same pinned project root:

```sh
lake env bash -c 'cd "$1"; export LEAN_PATH="$PWD:${LEAN_PATH:-}";   lean -j2 -o GeneralCRTIntegration.olean GeneralCRTIntegration.lean &&   lean -j2 V8FinalAudit.lean' -- /path/to/this/directory
```

The separate-module build produced `GeneralCRTIntegration.olean` with
[the final modular axiom output](v8-final-modular.log). A second
[whole-kernel audit](v8-kernel-combined-2.log) independently passed with the
exact theorem signatures, and the [analytic module log](v8-analytic-repaired.log)
records its separate build. All principal audits report only `propext`,
`Classical.choice`, and `Quot.sound`.

The full counting theorem takes Dirichlet GRH and the stated Jacobi/density
conditions; the finite CRT producer and the width-sensitive sandwich are not
parameters. The K=7 corollary still assumes the K=7 density estimate.
