# Rankin refinement of the Type II search-depth bound

The Lean 4.36.0 release audit compiles the Rankin source assembly and
checks its main theorems again after importing the compiled module.
See `RANKIN_BUILD.log`, `RANKIN_IMPORT_AUDIT.log` and `RANKIN_FINAL_AXIOMS.txt`.
The endpoint α = 1/7 is not claimed.

## Audit targets

`ESCShiftedRankin.es_stretched_counting_one_seventh_rankin_mod840` counts
only primes `p ≡ 1 (mod 840)`, for each `0 < α < 1/7`, with the same
counting loss exponent `(6+ε)α`. The CRT construction already chooses
a progression with modulus divisible by 840 and residue 1 modulo 840.
The prime-counting step now retains that condition through to the conclusion.

The earlier unrestricted theorem `es_stretched_counting_one_seventh_rankin`
is also checked. Both theorems take Dirichlet GRH as their sole explicit
analytic hypothesis. The audits also check `rankin_cover` and `shifted_mean`.

## New modules

- Arithmetic: positive divisor increments, multiplicativity, submultiplicativity, and subpower estimates.
- Cover: tagged factor lists, cuts, explicit finite Rankin terms.
- Euler: finite harmonic mass to prime-power products and polynomial-geometric tail estimates.
- Uniform: bound the tilted products uniformly when 0 <= r <= 1/4, 1 <= z <= T, and r log z <= 100.
- Complete: choose the cut, construct a finite family with N=2T+1, and prove geometric mass decay. Large crossing primes use integer buckets j=floor(log T/log p), z=exp(log T/j), r=100j/log T, scale=exp(-j). Small crossing primes use r=1/4 and the existing subpower divisor estimate. The remaining easy and invalid buckets are treated separately.
- ESCRankinPrimeEstimates: adapted excerpt of the public elementary prime bounds (weak Mertens and weighted prime harmonic sum) from OpenAI's LongGapsBetweenPrimes, commit 03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b. See https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean and LICENSE-RANKIN-UPSTREAM (Apache-2.0). The excerpt was adapted to and checked on the target version.
- Main: connect both prime estimates, the concrete cover, and the final counting statement.

The finite tail bound uses P(k)=4k^2+56k+244, with P(k)-(3/4)P(k+1)=(k+4)^2. It avoids needing to formalize the general Henriot theorem. The new proof uses integer log-size buckets instead of the previous dyadic indexing. All asymptotic constants are allowed to depend on c. The endpoint alpha=1/7 is not claimed.

## Build

Copy this directory into the pinned project alongside its existing v7
dependencies. Run `lake env bash build_rankin_complete.sh` for the module
build and `lake env lean VerifyRankin.lean` for the separate audit.

To reproduce the release audit from the same sources, first build the
v7 baseline (through `ESCDepthStretched_v7.lean`) in the pinned project.
Then, in the project root, run:

```bash
scratch=$(mktemp -d)
python3 assemble_rankin.py . "$scratch"
sed '1s/import ESCShiftedRankinMain/import RankinExactIntegration/' \
  VerifyRankin.lean > "$scratch/VerifyRankin.lean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$PWD:${LEAN_PATH:-}"
  cd "$1"
  lean -j2 -o RankinExactIntegration.olean RankinExactIntegration.lean
  lean -j2 VerifyRankin.lean
' _ "$scratch"
```

The assembly concatenates the source modules in dependency order, lifting
external imports and delimiting each module's local sections. The second
command checks the theorem after import, including an independent statement
with the explicit finset filter.

`check_rankin_complete.py` is a finite arithmetic sanity check, not a kernel verification; its cut tests exercise the arithmetic properties of tagged splits, not the entire exact Lean cut algorithm. Large-prime bucket tests use synthetic log sizes rather than actual enormous primes.
