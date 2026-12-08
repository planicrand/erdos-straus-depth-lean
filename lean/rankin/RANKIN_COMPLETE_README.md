# Rankin refinement of the Type II search-depth bound

Status: the integrated Lean entry point `ESCShiftedRankinMain.lean` was checked in the pinned project. See `RANKIN_BUILD.log` for the final module output and `RANKIN_FINAL_AXIOMS.txt` for the audit. `RANKIN_IMPORT_AUDIT.log` records the separate `VerifyRankin.lean` post-build import, theorem signatures, and axioms. The endpoint α = 1/7 is not claimed.

## Audit targets

`ESCShiftedRankinMain.lean` defines `ESCShiftedRankin.rankin_cover : RankinCoverInput`, `shifted_mean : ShiftedMeanInput`, and `es_stretched_counting_one_seventh_rankin`. The latter has Dirichlet GRH as its sole explicit analytic hypothesis. All three declarations were compiled through the original module graph and audited after importing the final module.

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

Copy the patch files alongside the previous v8 Rankin candidate, or use the integrated archive. In the existing pinned Lean/mathlib project, run `lake env bash build_rankin_complete.sh` from the source directory (or run the script via its path). The build compiles the dependencies and the new modules. The final module contains three `#print axioms` commands. The checked build and its axiom outputs are included in this directory. In particular, a zero count of textual `sorry` declarations is not enough.

`check_rankin_complete.py` is a finite arithmetic sanity check, not a kernel verification; its cut tests exercise the arithmetic properties of tagged splits, not the entire exact Lean cut algorithm. Large-prime bucket tests use synthetic log sizes rather than actual enormous primes.
