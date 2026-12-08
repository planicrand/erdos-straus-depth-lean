# ESC depth v7

Verified with Lean 4.36.0 (Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The upstream BachSorenson dependency is pinned to 748ccada55268ab97125c80c1a21bc2d1b9f8521.
Copy the sources into that project's root and build with:

    lake exe cache get
    lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
    lake env bash build_new.sh
    lake env bash audit-target.sh

The bundled v7-full-build.log contains the actual Lean output from the
verified combined target. The final theorems take Dirichlet GRH explicitly
and the axiom report has only standard Lean axioms.

The logs and SHA256SUMS record the checked source in this directory. The
warning cleanup does not change the final theorem statements.
