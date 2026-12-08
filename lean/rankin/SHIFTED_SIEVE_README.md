# v8: reduction of ShiftedMeanInput to a localized sieve estimate

## Status

This patch is **not** a complete proof of ShiftedMeanInput in Lean. It proves (as a source candidate) its finite Euler-product and interval assembly from a precisely identified sieve input and a weak Mertens estimate. The optional adapter uses an existing public Lean proof of the latter. The localized sieve theorem has not been formalized. No Lean executable was available and network installation failed. None of the new proofs have been kernel checked; the original v8 candidates are likewise unverified. No change was made to GitHub.

## Analytic core

Let c be fixed with 2 < c <= 3, f_c(n) = c^omega(n) n/phi(n), and a_c(m) = f_c(4m-1) tau_3(m). Define for odd primes

    V_c(p) = (1-2/p)(1+c/(p-1))(1+3/p),
    V_c(2) = 1,
    P_c(x) = product_{p<=x} V_c(p).

The remaining explicit input `ShiftedSieveInput` is:

    exists A_c>0 and x0, for every integer x>=max(1,x0),
      sum_{x<m<=2x} a_c(m) <= A_c x P_c(x).

This is a specialization of Corollary 2 of Kevin Henriot, *Nair–Tenenbaum bounds uniform with respect to the discriminant*, arXiv:1102.1643, p. 7 of the preprint (https://arxiv.org/abs/1102.1643). Take Q1=4X-1, Q2=X, F(n1,n2)=f_c(n1)tau_3(n2), y=x. The two forms are primitive, coprime and irreducible. Their product has discriminant 1, and the root counts at odd primes are 1 for each form and 2 for their product. At 2 the first form has no root, the second has one; the factor from this prime is fixed and absorbed in A_c. There is no fixed prime divisor. F is multiplicative in the required joint-coprimality sense. Its prime-power weights are f_c(p^e)=c p/(p-1) for e>=1, and tau_3(p^e)=(e+2 choose 2). They satisfy both the exponential-in-Omega bound and, for each eta>0, the small-power growth bound O_eta((n1*n2)^eta): at sufficiently large p use 6^e<=p^(eta e); for the finitely many smaller primes the bounded/polynomial local factors divided by p^(eta e) have a finite supremum. These facts justify the analytic specialization in ordinary mathematics, not in Lean.

## New finite proof route

For every odd prime p,

    (1-2/p)(1+c/(p-1)) = 1+(c-2)/p-c/[p(p-1)].

Since c>2 and p>=3, all original factors are nonnegative and

    V_c(p) <= (1+(c-2)/p)(1+3/p) <= exp((c+1)/p).

The same bound holds at p=2 with our definition. Therefore, writing

    M(x) = product_{p<=x} (1-1/p)^(-1),

and using 1/p <= -log(1-1/p),

    P_c(x) <= exp((c+1) sum_{p<=x} 1/p) <= M(x)^(c+1).

No asymptotic expansion or summation of O(p^-2) errors is needed. Weak Mertens, M(x) <= C(1+log x), yields the correct exponent c+1 with constant C^(c+1). The bridge handles x=1 separately and absorbs finitely many x<x0 in a finite sum of the nonnegative weights. To pass from dyadic interval bounds to all prefix sums it uses strong induction, x=ceil(T/2), the inequality 3x<=2T for T>=2, and the monotonicity of (1+log T)^r for r>=0. This avoids invoking asymptotics or integration in that step.

## Lean targets

- `ESCShiftedSieveBridge.lean`: `local_factor_le_exp`, `sieve_product_le_mertens`, `sieve_product_log_bound`, `prefix_of_dyadic`, `shifted_mean_from_sieve`.
- `ESCShiftedMertensAdapter.lean`: `weak_mertens_product`, `shifted_mean_of_local_sieve`, `es_counting_from_local_sieve`. The remaining explicit argument is `ShiftedSieveInput`, together with Dirichlet GRH for the final count.
- The public upstream weak Mertens proof is `LongGapsBetweenPrimes.eulerProduct_one_le`, which gives M(x)<=exp(6)(1+log x) for x>=2. Source: https://github.com/openai/LongGapsBetweenPrimes/blob/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b/LongGapsBetweenPrimes.lean (Apache-2.0). The source originally targets Lean 4.33.0; the v7/v8 project targets 4.36.0, so this dependency requires a port/build check. The upstream file is not redistributed here.

Run `lake env bash build_shifted_sieve.sh` in the v8 project. This first builds previous layers and then the independent bridge. For the optional Mertens adapter, place the pinned upstream `LongGapsBetweenPrimes.lean` in the project root, and run `lake env bash build_shifted_sieve.sh --adapter`. It stops on errors. A `#print axioms` report alone does not establish that all mathematical assumptions are discharged: `ShiftedSieveInput` remains a theorem parameter.

## Remaining work

Formalize the actual upper-bound sieve for the pair of linear forms, including the treatment of large prime factors/exceptional smooth parts. The Euler-product calculation above does not supply that estimate. Merely replacing it with an axiom or assuming its conclusion would not solve the user's requested problem. After this, compile the entire chain on the pinned Lean/Mathlib revision and audit the final theorem's assumptions.
