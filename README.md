# A lower bound on Type II search depth in the Erdős–Straus equation

## Rankin refinement for Type II search depth

Under Dirichlet GRH, for each fixed \(0<\alpha<1/7\) there exist
\(\varepsilon,C>0\) with \(\alpha<1/(7+\varepsilon)\) such that, for all
sufficiently large \(X\), at least
\(X\exp[-C(\log X)^{(6+\varepsilon)\alpha}]\) primes \(p\equiv1\pmod{840}\) in \((X/2,X]\)
have no Type II witness modulus up to
\(\lfloor\exp((\log X)^\alpha)\rfloor\).
The result improves the earlier range \(\alpha<1/83\) and counting loss
\(42\alpha\) in the same residue class. The shifted mean is proved in
Lean and is not an extra hypothesis.
The endpoint \(\alpha=1/7\) and the Erdős–Straus conjecture itself are not claimed.

- [Preprint (PDF)](preprint/erdos-straus-rankin-depth.pdf) and [LaTeX source](preprint/erdos-straus-rankin-depth.tex)
- [Lean formalization and build instructions](lean/rankin/RANKIN_COMPLETE_README.md)
- [Final build output](lean/rankin/RANKIN_BUILD.log) and [axiom audit](lean/rankin/RANKIN_FINAL_AXIOMS.txt)

## Prime congruence avoidance: Lean-verified (v8)

The general theorem counts primes that avoid a family of forbidden residue
classes up to a stretched-exponential cutoff. It assumes Dirichlet GRH and
explicit Jacobi-symbol and density conditions on that family. The finite
Chinese remainder construction and width-sensitive polynomial approximation
are proved in Lean rather than assumed.

- [Preprint (PDF)](preprint/prime-congruence-avoidance.pdf) and [LaTeX source](preprint/prime-congruence-avoidance.tex)
- [Lean source, reproduction commands, and build audit](lean/general-avoidance/README.md)

The preprint also specializes the general theorem to the Erdős–Straus
family with the earlier density exponent `K=40`, giving `α < 1/43` without
requiring `p ≡ 1 (mod 840)` in its conclusion. This specialization is
explained in the paper, not audited as a separate Lean declaration. The
`K=7` corollary still assumes its stronger density estimate.

## Stretched-exponential search depth: Lean-verified

Under Dirichlet GRH, for each fixed \(0<\alpha<1/83\) there is \(C>0\) such
that, for all sufficiently large \(X\), at least
\(X\exp[-C(\log X)^{42\alpha}]\) primes \(p\in(X/2,X]\), \(p\equiv1\pmod{840}\),
have every Type II witness modulus \(R\) strictly larger than
\(\exp((\log p)^\alpha)\). This concerns the same witness modulus as the
endpoint theorem below; it does not prove or disprove the Erdős–Straus conjecture.

- [Stretched-exponential preprint (PDF)](preprint/erdos-straus-stretched-depth.pdf) and [LaTeX source](preprint/erdos-straus-stretched-depth.tex)
- [Verified Lean sources and reproduction instructions](lean/stretched/README.md)
- [Final build log](lean/stretched/v7-full-build.log) and [axiom audit](lean/stretched/v7-final-axioms.txt)

The two final theorems, `stretched_counting_bound` and `stretched_counting_100`,
use only the standard Lean axioms. Dirichlet GRH is an explicit hypothesis.

## Endpoint: a Lean-verified counting bound

Under Dirichlet GRH, for each fixed \(0<\delta\leq 1\), there is a constant
\(C>0\) such that, for every sufficiently large integer \(X\), at least
\(X\exp[-C\log X/(\log\log X)^{\delta/2}]\) primes \(p\in(X/2,X]\) with
\(p\equiv1\pmod{840}\) have no Type II witness modulus \(R\) at or below
\((\log p)^2(\log\log p)^{1-\delta}\). In particular, \(\delta=1\)
gives the exact exponent \(2\).

The search parameter is the divisor modulus \(R\), not the denominator
shift. [Dahan's Theorem 9.7(a)](https://arxiv.org/html/2611.08717v1)
gives a logarithmic lower bound for the same parameter under GRH.
The endpoint result is a lower bound on this search, not a proof or a
disproof of the Erdős–Straus conjecture.

- [Verified Lean source](ESCDepthEndpoint.lean)
- [Lean 4.36.0 build and axiom audit](ESCDepthEndpoint_build_log.txt)

The linked log records a clean exit and the axiom audit for this exact source.
The main theorem, `ESCDepthEndpoint.Integration.endpoint_counting_bound`,
depends only on the standard Lean axioms `propext`, `Classical.choice`,
and `Quot.sound`. Dirichlet GRH is a theorem hypothesis, not a declared axiom.

## Endpoint preprint

[Read the revised preprint (PDF)](preprint/erdos-straus-depth.pdf) or
[download the LaTeX source](preprint/erdos-straus-depth.tex).
Teruaki Murakami, December 8, 2026. Prepared with ChatGPT. Not peer reviewed.
The revised manuscript proves the endpoint counting theorem above.

## Earlier result

Assume the generalized Riemann hypothesis for Dirichlet L-functions. For each
fixed real number 0 < A < 2 there are infinitely many primes p ≡ 1 (mod 840)
for which every Type II witness modulus R exceeds (log p)^A. Here a witness
means that R ≡ 3 (mod 4), and that there exist positive integers a and t with
at | (R+1)/4 and R | pt+a. This is the modulus s in Dahan's
[Theorem 3.9(ii)](https://arxiv.org/html/2608.24035), not the denominator shift.
[Dahan's Theorem 9.7(a)](https://arxiv.org/pdf/2611.08717#page=80) gives a
lower bound of logarithmic order under GRH for the same modulus.

## Reproduce the Lean check

Use Lean 4.36.0 (set by the dependency's lean-toolchain file), with Lake
and Git installed. Clone the pinned upstream project, then copy the
Lean files from this repository into its root, next to lakefile.toml.

```sh
git clone https://github.com/senamakel/bach-sorenson-grh.git
cd bach-sorenson-grh
git checkout 748ccada55268ab97125c80c1a21bc2d1b9f8521
# Copy ESCDepthEndpoint.lean here.
# Also copy the two earlier Lean files if you want to check them.
lake exe cache get
lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
lake env lean -j2 ESCDepthEndpoint.lean
# Optional checks for the earlier result:
lake env lean ESCDepthGRH_AnalyticBridge_fixed.lean
lake env lean ESCDepthGRH_Connected_fixed.lean
```

If Git cannot fetch one of the pinned Ankeny, Robin or Miller repository
URLs, run the following from the upstream project root before fetching
the cache. The alternate public repository contains the same three pinned
commits. These settings apply to this command only; they do not edit global
Git settings or change the pinned revisions.

```sh
mirror=https://github.com/senamakel/conjectures-lean.git
GIT_CONFIG_COUNT=3 \
GIT_CONFIG_KEY_0="url.${mirror}.insteadOf" GIT_CONFIG_VALUE_0=https://github.com/senamakel/ankeny-grh.git \
GIT_CONFIG_KEY_1="url.${mirror}.insteadOf" GIT_CONFIG_VALUE_1=https://github.com/senamakel/robin-rh.git \
GIT_CONFIG_KEY_2="url.${mirror}.insteadOf" GIT_CONFIG_VALUE_2=https://github.com/senamakel/miller-grh.git \
lake update
```

The verified Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Each Lean file can be checked independently in the pinned upstream project.

The final check in Connected prints:

```text
'ESCDepthMain.depth_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Dirichlet GRH is an explicit hypothesis of that theorem, not an added Lean
axiom. The narrower AP-conditional theorem in the file is not used to prove
the GRH-only result. The final route uses the smoothed estimates in the
upstream analytic modules.
