# Stretched-exponential Type II search depth

The Rankin refinement proves the counting bound for every `0 < α < 1/7`
under Dirichlet GRH, counting only primes `p ≡ 1 (mod 840)`. The final
Lean declaration is `ESCShiftedRankin.es_stretched_counting_one_seventh_rankin_mod840`.
The unrestricted declaration remains available.

- [Build instructions and theorem audit](RANKIN_COMPLETE_README.md)
- [Separate post-build import audit](RANKIN_IMPORT_AUDIT.log)
- [Technical notes on the width-sandwich argument](WIDTH_SANDWICH_README.md)

The technical notes for earlier stages are historical. For current kernel
verification, use the Rankin build and the separate import audit above.

## Historical v7 verification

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
