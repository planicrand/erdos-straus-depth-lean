# Quarter Barrier v0.7.1 — checkpoint 2, build repair and audit

This verification note supersedes the "uncompiled" status in historical
checkpoint documentation. The paper itself, both original audit programs,
the pinned upstream compatibility patch and the replay scripts are unchanged.
See repair.diff for the complete proof-only source diff from checkpoint 2.
The initial unmodified replay exited with code 1. The five proof repairs
(original line numbers) are:

* V071MeanRectangle.lean:135 reassociates the positive product before omega;
  :191 specifies the intermediate absolute-value bound.
* V071ReciprocalMean.lean:171 removes an extra exponent argument to one_le_pow₀;
  :182 removes ring after field_simp has already closed the goal;
  :291 specifies the implicit progression residue r.

No theorem statements, definitions, imported modules or audit criteria changed.
The corrected commands below each returned code 0. The base verifier checks
465 declarations. Some nonfatal deprecation, linter and module-system warnings
remain; see the two logs. From the project root, run
`sha256sum -c verification-v071/SHA256SUMS` to check the extracted project.

## Reproduction

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9);
mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
From the root of this extracted directory, with the pinned dependencies available:

    git clone https://github.com/sushaan-k/erdos-straus-lean.git ../bv
    git -C ../bv checkout --detach f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660
    export LEAN_NUM_THREADS=2 BV_JOBS=2
    bash verify_lean.sh
    bash verify_v071_checkpoint.sh ../bv

A project-local build started with no project .olean files, using preinstalled
toolchain and matching mathlib dependencies. The original v0.6 base compiled;
the checkpoint 2 additions needed proof repairs. The successful replay reuses
the already checked base. The external script takes the pinned Git archive,
applies the shipped patch in a temporary directory, checks the 43-module
dependency closure of ErdosStraus.MaximalBV, and audits the exact theorem type
and axioms. The external source checkout and build artifacts are not included.
The accompanying logs replace local workspace and ephemeral paths with labels.

## Scope

The v0.7.1 core audit checks 13 named declarations. Its conditional theorems
alone would not rule out an unproved analytic hypothesis. The optional adapter
is therefore essential: it supplies MaximalThetaBV from the checked maximal
Bombieri–Vinogradov theorem, instantiates the reciprocal-AP estimate, and
audits the resulting eight endpoints in QuarterBarrier.PaperV06.V071Complete,
including the narrow mass and sharp CRT bound. The final weighted mass,
explicit rate, independent conductor constants, full lower constants and
spectral large-deviation conclusions do not take GRH or BV as additional
premises. Standard axioms allowed: propext, Classical.choice, Quot.sound.
This is a check of the formal statements, not a verification of every line
of the paper or a proof of Dirichlet GRH.

The proof uses the O((log B)^2) absolute aggregate rectangle error sufficient
after normalization by (log B)^3; it does not establish the stronger o(1)
unnormalized auxiliary discrepancy in the paper. The common positive cutoff
independent of the chosen subfamily and the full-family endpoint prime liminf
in the v0.7.1 prime-count corollary are not targets of checkpoint 2. Actual-prime
transfer is still conditional on Dirichlet GRH. The separate earlier GRH
extension was not rerun for this audit.

## Input identities (SHA-256)

    4add86db9bd407347f2870d1130fe1c87ab16c2c0776bd1cd752b9c71b7f4e75  QuarterBarrierLean_v0.7.1_checkpoint2.zip
    997d163e4c62300ee8643437cd652816b0a3d499fa9a2941728ba20b5b63c24e  manuscript-v0.7.1/quarter_barrier_v071.tex
