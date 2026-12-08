# ES Type II density K=7 — source candidate, not kernel-verified

`ESCDensityK7.lean` proves the elementary density estimate at c=21/10,
with the witness classes of ESCDepthMain.Witness. The proof constructs the
Dirichlet convolution powers tau, derives the prime-power formula, proves
tau_3(n)^2 <= tau_9(n), bounds the square of c^omega(n)*n/phi(n) by
5^17*tau_5(n), and proves the harmonic moment bound by convolution.
The shifted moment uses m=(R+1)/4, which is injective on R=3 mod 4.
A scaled AM-GM inequality gives the final exponent (5+9)/2=7.
The conservative constant used is 5^17+1.

`ESCDensityK7Main.lean` connects this to the previous V8 general counting
result, with only Dirichlet GRH and 0<alpha<1/10 as explicit hypotheses.
It counts primes without a Type II witness R<=floor(exp(log(X)^alpha)).
It does not assert a lower bound for Type I decompositions, nor the endpoint.

The new modules have not been compiled: Lean and the pinned dependencies
are not installed in the working environment. The upstream V8 modules are
also still unverified. The Python arithmetic checks are not proof checking.

## Build and audit

Use the historical pinned environment described in README.md (Lean 4.36.0,
mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and BachSorenson).
After copying the files into the project and building the dependencies:

    lake env bash build_density_k7.sh
    lake env bash build_density_k7.sh --integration

The first command checks only the density module and its v7/spec dependencies.
The second additionally checks the full V8 pipeline.
The source files print axiom dependencies for the key theorem statements.
The expected audit is not a substitute for actual build output.

    python check_density_k7.py

The test requires SymPy and checks finite numerical examples only.
