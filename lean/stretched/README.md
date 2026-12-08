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

Published source differs from the audited archive only in historical
comments updated to reflect that the build is verified. The proof terms
and statements are identical; SHA256SUMS records the files in this directory.
