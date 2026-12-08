# A lower bound on Type II search depth in the Erdős–Straus equation

Assume the generalized Riemann hypothesis for Dirichlet L-functions. For each
fixed real number 0 < A < 2 there are infinitely many primes p ≡ 1 (mod 840)
for which every Type II witness modulus R exceeds (log p)^A. Here a witness
means that R ≡ 3 (mod 4), and that there exist positive integers a and t with
at | (R+1)/4 and R | pt+a. This is the modulus s in Dahan's
[Theorem 3.9(ii)](https://arxiv.org/html/2608.24035), not the denominator shift.
[Dahan's Theorem 9.7(a)](https://arxiv.org/pdf/2611.08717#page=80) gives a
lower bound of logarithmic order under GRH for the same modulus.

The result is a lower bound for this search under GRH, not a proof or
disproof of the Erdős–Straus conjecture, and it does not establish A = 2.

## Preprint

[Read the preprint (PDF)](preprint/erdos-straus-depth.pdf), by Teruaki Murakami,
December 8, 2026. Prepared with ChatGPT. Not peer reviewed.

## Reproduce the Lean check

Use Lean 4.36.0 (set by the dependency's lean-toolchain file), with Lake
and Git installed. Clone the pinned upstream project, then copy the two
Lean files from this repository into its root, next to lakefile.toml.

```sh
git clone https://github.com/senamakel/bach-sorenson-grh.git
cd bach-sorenson-grh
git checkout 748ccada55268ab97125c80c1a21bc2d1b9f8521
# Copy ESCDepthGRH_AnalyticBridge_fixed.lean and ESCDepthGRH_Connected_fixed.lean here.
lake exe cache get
lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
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
Both files are standalone relative to the upstream dependency; checking
Connected does not require compiling the other supplied file first.

The final check in Connected prints:

```text
'ESCDepthMain.depth_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Dirichlet GRH is an explicit hypothesis of that theorem, not an added Lean
axiom. The narrower AP-conditional theorem in the file is not used to prove
the GRH-only result. The final route uses the smoothed estimates in the
upstream analytic modules.
