# V9 CRT noncoverage and the Erdős–Straus application

The general theorem is `PrimeAvoidanceV9.local_safety_noncovering_complete`.
Its hypotheses are Dirichlet GRH, local safety, the barrier, the weighted
density bound, and the stated numerical range. The declaration takes no CRT
or encoding library proof as an argument.

The ES specialization is `PrimeAvoidanceV9.es_counting_one_sixth_complete`.
It assumes Dirichlet GRH and `0 < α < 1/6`, and supplies the shifted mean
from the verified Rankin module. It counts all eligible primes without
imposing `p ≡ 1 (mod 840)`. It is a search-depth lower bound for Type II
witness moduli, not a proof or disproof of the Erdős–Straus conjecture.
The endpoint α = 1/6 is not claimed.

## Proof layout

- `PrimeAvoidanceV9Descent`: exact initial CRT density, arithmetic
  conditioning under safe coordinate choices, decrease of the weighted
  potential, and the bound on the size of the fixed modulus.
- `PrimeAvoidanceV9Balance`: ordered bit addresses, balanced finite
  decoder fibers, and the pointwise comparison with uniform bits.
- `PrimeAvoidanceV9CNF`, `PrimeAvoidanceV9Encoder*`: build prefix boxes from
  the actual reduced CRT residues, prove their probability bounds and
  one-sided coverage, and compile them into a CNF of the claimed size
  and width.
- `PrimeAvoidanceV9Library`: uses the finite product-space local lemma.
- `PrimeAvoidanceV9Complete`: discharges all three finite library
  interfaces before applying the analytic theorem.

## Reproducible build

Use Lean 4.36.0. The pinned upstream analytic project is
Bach–Sorenson revision `748ccada55268ab97125c80c1a21bc2d1b9f8521`,
with Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Retrieve its cache and build its `BachSorenson.Orthogonality` and
`BachSorenson.PrimePowers` modules first. Then, from that project root:

```sh
lake env bash /path/to/ESCDepthStretched-V9-Complete/build_v9_complete.sh
```

The last command in the script is a separate import of the compiled final
module. The audit displays the actual types of the final declarations as
well as the axioms they depend on.

## Paper and statement boundaries

[Preprint (PDF)](../../preprint/local-safety-prime-avoidance.pdf) ·
[LaTeX source](../../preprint/local-safety-prime-avoidance.tex) ·
[Contribution and prior-work comparison](../../README.md#what-the-paper-contributes-mathematically)

The same-family comparison is to the earlier unrestricted
`ESCShiftedRankin.es_stretched_counting_one_seventh_rankin`, not the
separate version restricted to `1 mod 840`. The dependency file
`ESCDensityShifted.lean` retains historical comments from the original
interface; they do not describe the current result or verification status.
See the actual final, re-imported declarations in the audit.

## Setup from a clean source directory

Run these commands from the checkout containing this README
(`lean/local-safety`) with Git and elan installed.

```sh
proof_dir="$PWD"
sha256sum -c SHA256SUMS
cd "$(mktemp -d)"
git clone https://github.com/senamakel/bach-sorenson-grh.git
cd bach-sorenson-grh
git checkout 748ccada55268ab97125c80c1a21bc2d1b9f8521
lake exe cache get
lake build BachSorenson.Orthogonality BachSorenson.PrimePowers
lake env bash "$proof_dir/build_v9_complete.sh"
```

If the upstream Lake dependency URLs cannot be fetched, see the
[repository setup notes](../../README.md#reproduce-the-lean-check) for
the same pinned commits via an alternate upstream repository.

The [source replay log](verification/source-replay.log) records an
initially clean build of the project dependency graph with pinned
upstream artifacts available, followed by the separate final import
and axiom audit. All distributed Lean source bytes match that replay.
