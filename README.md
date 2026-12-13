# A lower bound on Type II search depth in the Erdős–Straus equation

## Companion preprint: sharp factor two and the quarter barrier (v0.7.1)

**[Preprint (PDF)](preprint/quarter-barrier-v0.7.1.pdf) · [LaTeX](preprint/quarter-barrier-v0.7.1.tex) · [Verified Lean project](lean/quarter-barrier-v0.7.1/) · [Verification scope](lean/quarter-barrier-v0.7.1/verification-v071/README.md)**

This separate paper studies a sharp factor-two budget for rare Bernoulli
product approximation and applies it to Type II witness avoidance. The new
Lean replay uses a checked maximal Bombieri–Vinogradov theorem for the
unconditional reciprocal-mean and explicit rectangle results. The common
cutoff refinement for prime counts is outside this formalization; the
preprint below on untwisted prime avoidance is unchanged.

## High moments and the Type II (1/4) bound

**[Preprint (PDF)](preprint/quarter-range-prime-avoidance.pdf) · [LaTeX](preprint/quarter-range-prime-avoidance.tex) · [Lean source, build instructions and axiom audit](lean/quarter-range/README.md)**

Under Dirichlet GRH, for each fixed `0 < α < 1/4`, there are `ε, C > 0` with
`α < 1/(4+ε)` such that, for all sufficiently large integers `X`, at least
`X exp(−C (log X)^((4+ε)α))` primes `p ∈ (X/2, X]` with
`p ≡ 1 (mod 840)` avoid all Type II witness moduli up to
`⌊exp((log X)^α)⌋`.

The new argument uses higher moments to choose the fixed small-prime
coordinates. It bounds the mixed moments by deterministic divisor sums,
using one-class CRT counts rather than a joint independence assumption.
The arithmetic estimates and exact CRT realization are both proved in
Lean, then supplied to the weighted CRT transfer. This improves the
`α < 1/5` range in the same residue class. The final declaration assumes
Dirichlet GRH but no additional arithmetic or CRT hypothesis; its audit
reports only `propext`, `Classical.choice` and `Quot.sound`.

The result is about the depth of this congruence search. It neither includes
the endpoint `α = 1/4` nor proves nonexistence of Type II solutions or the
Erdős–Straus conjecture.

## Weighted CRT and the Type II (1/5) bound

**[Preprint (PDF)](preprint/weighted-crt-prime-avoidance.pdf) · [LaTeX](preprint/weighted-crt-prime-avoidance.tex) · [Lean source, build instructions and axiom audit](lean/weighted-crt/V10_README.md)**

Under Dirichlet GRH, for every fixed `0 < α < 1/5`, for suitable `ε, C > 0`
with `α < 1/(5+ε)` and all sufficiently large integers `X`, at least
`X exp(−C (log X)^((5+ε)α))` primes `p ∈ (X/2, X]` in the progression
`p ≡ 1 (mod 840)` avoid every Type II witness modulus at or below
`⌊exp((log X)^α)⌋`. The same lower bound for all primes follows as a
corollary. The assertion concerns the Type II congruence search modulus,
not the existence of an Egyptian-fraction decomposition.

The proof uses exact mixed-radix CRT digit tests and a weighted one-sided
Fourier approximation. It transfers that approximation to primes via the
conductors of the characters that actually occur, so the quantitative
GRH argument saves one power of `1 + log B` relative to the previous
binary-encoding transfer. These are the changes behind the exponent
increase from `1/6` to `1/5`; the shifted-density estimate is inherited.
The final Lean declarations were reimported and audited with explicit
Dirichlet GRH, no `sorryAx`, and only the three standard logical axioms.

## Local-safety prime avoidance and the Type II 1/6 bound

**[Preprint (PDF)](preprint/local-safety-prime-avoidance.pdf) · [LaTeX](preprint/local-safety-prime-avoidance.tex) · [Lean source, replay instructions and audit](lean/local-safety/)**

Under Dirichlet GRH, for every fixed `0 < α < 1/6`, there are `ε, C > 0` with
`α < 1/(6+ε)` such that, for all sufficiently large integers `X`, at least
`X exp(−C (log X)^((5+ε)α))` primes in `(X/2, X]` have no Type II witness
modulus at or below `⌊exp((log X)^α)⌋`. The same bound holds **within `p ≡ 1 (mod 840)`**, as proved in Appendix A
of the preprint and checked in Lean.

### What the paper contributes mathematically

1. **A prime avoidance theorem with a more general hypothesis.** Let
   `W_R` be forbidden reduced classes and let `H_c(B)` be the sum of
   `c^ω(R) |W_R| / φ(R)` over `2 ≤ R ≤ B`. Each prime `q` may have
   an arbitrary safe subset of at least an `η` fraction of its units.
   Each forbidden class must fall outside that subset at some
   `q | R`. If `c > 1/η` and `H_c(B) = O((1+log B)^K)`, the theorem
   counts at least `X exp(−C (log X)^((K+1)α))` avoiding primes for
   `0 < α < 1/(max(K,1)+2)`. This is not confined to a Jacobi sign:
   the paper gives an example that forbids `1 mod q` at odd primes.
2. **A quantitative construction that makes the prime count possible.**
   Weighted coordinate fixing leaves a single reduced class modulo
   `M` with `log M = O(H L)`, where `H = max(1,H_c(B))` and
   `L = 1+log B`. Ordering prime-power units by low digits first
   makes each coarser residue a contiguous interval. Its outer
   binary-prefix cover can reject extra residues but cannot accept
   a forbidden one. The expansion of each event is at most a fixed
   factor per unfixed coordinate, which the weighted local lemma
   absorbs. Both clause width and log clause count are `O(L)`
   rather than the quadratic bounds used in the previous general
   construction. The resulting Fourier degree is `O(L(L+H))`.
   A term of degree `k` uses modulus at most `MB^k`; this is how the
   finite construction changes the GRH counting range. This package
   of bounds, not a new theorem about CRT or the local lemma alone,
   is the main contribution.
3. **A direct same-family improvement for the Type II criterion.** Using
   the *same* shifted-density estimate, the earlier **all-prime**
   Rankin result goes from `α < 1/7` to `α < 1/6`, and its
   logarithmic loss changes from `(6+ε)α` to `(5+ε)α`. The restricted theorem makes the same improvements over the earlier
   Rankin result **within the same `1 mod 840` progression**. Its proof
   fixes the four base prime-power CRT coordinates at a constant cost
   to the initial potential, then preserves the class through the prime count.

### Prior work and what is actually verified

[Dahan's Theorem 3.9(ii)](https://arxiv.org/html/2608.24035v2) supplies
the Type II divisibility criterion; [his Theorem 9.7(a)](https://arxiv.org/html/2611.08717v1)
gives a logarithmic lower bound for the same divisor modulus along an
infinite prime sequence. [Hough's work on covering systems](https://annals.math.princeton.edu/2015/181-1/p06)
is a precedent for using the local lemma in congruence avoidance.
The Fourier approximation uses the earlier width-sensitive
[Bazzi–Razborov](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf)-style
development, and the shifted mean belongs to the
[Nair–Tenenbaum / Henriot](https://arxiv.org/abs/1102.1643) line of estimates.
The new result concerns the combination and the resulting prime-counting
bounds, not priority for these individual ingredients.

The [general and all-prime declarations](lean/local-safety/PrimeAvoidanceV9Complete.lean)
and the [restricted declaration `PrimeAvoidanceV9.es_counting_one_sixth_mod840`](lean/local-safety/PrimeAvoidanceMod840.lean)
are separately verified. The [restricted import audit](lean/local-safety/verification/mod840-reimport-audit.log)
reports only `propext`, `Classical.choice`, and `Quot.sound`.
GRH is an explicit hypothesis, not a declared axiom. Lean checks the
stated congruence-avoidance theorem; Dahan's link to the unit-fraction
equation is cited, not separately formalized in this release.
No claim is made about the `α = 1/6` endpoint, optimality, algorithmic
running time, or proving or disproving the Erdős–Straus conjecture.
The preprint has not been peer reviewed.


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
