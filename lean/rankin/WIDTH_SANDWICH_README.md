# V8: remove the TalSandwich dependency by using CRT clause width

## Status and scope

This is a source-level proof candidate, **not a kernel-verified build**. The
current container has no Lean/lake executable and cannot download one. The
archived v7 build logs refer only to v7. No new explicit `sorry`, `admit`, or
`axiom` declarations are used in the V8 proof files; this does not certify the
correctness of the Lean scripts or their transitive dependencies.

The unrestricted TalSandwich proposition is NOT proved. Instead, the main
prime-avoidance result no longer requires it. The final theorem takes the same
mathematical assumptions as the proposed V8 theorem: Dirichlet GRH, c > 2,
K >= 0, 0 < alpha < 1/(max(K,2)+3), JacobiBarrier, and DensityBound.
No GeneralCRTProducer or TalSandwich argument remains in its signature.

The construction retains the base class 1 mod 840 and the original K+2 count
loss. It does not implement the proposed K+1 refinement, the endpoint alpha,
an arbitrary extra initial congruence, or an independent ES density K=7 proof.
The K7 corollary takes the K=7 density hypothesis explicitly.

## Mathematical route

1. For B >= 840 let L_B = 1+log B. The CRT construction already bounds the
   number of bits per block by t <= 200 L_B. A clause fixes only the active
   bits of one modulus R <= B. Its length is at most omega(R)*t, which is at
   most 400 L_B^2. `EncodingProof.clause_width_bound` proves this in the
   generic encoding module. The resulting `hwidth` field is carried through
   the concrete producer; it is not a new external assumption.
2. Negate a CNF of m clauses of width <= w and remove inconsistent terms.
   Normalize the surviving terms as cylinders. Their support sizes are <= w.
   Use the v7 `esc_prefix_approx` theorem with cutoff w, not a cutoff depending
   on log(1/eta). No terms are lost. For r = ceil(8(log(m+2)+log(1/eta))),
   prefix approximants of degree d=120 max(w,1)(r+1) have squared error <=2*2^-r.
3. The v7 `lower_of_prefix` construction gives a pointwise lower polynomial
   of degree k=3w+2d with mean gap <= m^3*2*2^-r <= eta. The v7 Walsh reindexing
   and coefficient estimate give each coefficient absolute value <=2.
   Thus k <= 3000(w+1)(log(s+2)+log(1/eta)), where s is the original CNF size.
4. For eta=exp(-10H), H=O(L_B^K), log(s+2)=O(L_B^2), and
   w=ceil(400 L_B^2), the degree is O(L_B^(max(K,2)+2)). This is precisely the
   exponent needed in the V8 GRH moment and Fourier L1 bounds.
5. The original logarithmic envelope is reused with a different coefficient
   constant, and the final counting exponent remains (K+2)alpha. No Tal
   theorem or LP duality is used in this route.

Reference for comparison only: Avishay Tal, Tight Bounds on the Fourier
Spectrum of AC0, CCC 2017, DOI 10.4230/LIPIcs.CCC.2017.15, Section 4.2.

## Files and build order

- PrimeAvoidanceWidthSandwich.lean: finite sandwich proof.
- GeneralCRTEncoding.lean: added clause-width proof and field.
- PrimeCongruenceAvoidanceV8Spec.lean, GeneralCRTProducerProof.lean: transport
  the width certificate.
- PrimeCongruenceAvoidanceV8.lean: analytic composition without Tal input.
- GeneralCRTIntegration.lean: final theorem and K7 corollary with audit commands.
- build_general_crt.sh: compiles the new module before the analytic composition.

Use the same pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
BachSorenson 748ccada55268ab97125c80c1a21bc2d1b9f8521 project as v7. From that
project root, after installing its dependencies, run:

    lake env bash /path/to/this/directory/build_new.sh
    lake env bash /path/to/this/directory/build_general_crt.sh --integration

The second command compiles the intermediate modules and runs the final audit.
The desired output for the final theorem is only propext, Classical.choice,
and Quot.sound (GRH is a theorem parameter). This is an audit criterion,
not an observed result. No GitHub files were modified.
