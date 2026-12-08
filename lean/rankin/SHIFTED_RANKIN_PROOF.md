# Elementary proof of ShiftedMeanInput by positive divisor expansions and Rankin's trick

## Status

This note gives a complete ordinary mathematical proof, independent of Nair–Tenenbaum and Henriot. It uses only elementary prime estimates. The accompanying `ESCShiftedRankin.lean` contains candidate formal proofs of the finite CRT/divisor-majorant, nonnegative Möbius coefficient, Rankin scalar and assembly lemmas. The concrete sorted prime-factor partition and tilted Euler-product bound, and construction of the `RankinTerm` family for the two weights are **not yet formalized**. No Lean executable was found; no kernel verification has been performed. The v8 final theorem is not yet unconditional with respect to `ShiftedMeanInput` in Lean. The earlier v8 source remains unchanged; no GitHub modification was made.

## 1. Claim and local properties

Fix 2 < c <= 3. For n >= 1 write

    F_1(n) = c^omega(n) n/phi(n),   F_2(n) = tau_3(n).

We prove that some D > 0 satisfies, for every integer T >= 1,

    sum_{1<=m<=T} F_1(4m-1) F_2(m) <= D T (1+log T)^(c+1).

Both functions are multiplicative and equal 1 at 1. For every prime p and e >= 1,

    F_1(p^e) = c p/(p-1),
    F_2(p^e) = (e+1)(e+2)/2.

The local weights are nondecreasing in e. Both functions are submultiplicative on arbitrary products: for F_1 this follows since the local positive-exponent factor is at least 1; for F_2, every ordered triple of nonnegative integers summing to e+f can be split into a triple summing to e and another summing to f (allocate e units greedily among the three coordinates). Thus the number of triples for e+f is at most the product of the two triple counts. Also F_i(p^e) <= 6^e: for F_1 the local factor is <= 6; for F_2, successive ratios (e+3)/(e+1) are <= 3. Consequently F_i(n) <= 6^Omega(n), where Omega counts prime factors with multiplicity.

For every eta > 0 there is a finite C_eta such that F_i(n) <= C_eta n^eta, uniformly for 2 < c <= 3. Indeed, for p >= 6^(1/eta) the bound follows from 6^e <= p^(eta e). For the finitely many smaller p, the sequence F_i(p^e)p^(-eta e) is bounded because F_i(p^e) is bounded or polynomial in e. Multiply those finite suprema (each at least 1). We will use eta = 1/100.

## 2. Positive divisor coefficients and CRT

For r >= 0 define the multiplicative function g_{i,r} by

    g_{i,r}(1) = 1,
    g_{i,r}(p^e) = p^(re) F_i(p^e) - p^(r(e-1)) F_i(p^(e-1))  (e >= 1).

Every coefficient is nonnegative. Telescoping at prime powers and multiplicativity imply

    a^r F_i(a) = sum_{d|a} g_{i,r}(d).

For z >= 2 and T >= 1 set

    S(T,z) = {(d,e): d,e >= 1, de <= T, every prime factor of de is <= z},
    U_r(T,z;m) = sum_{(d,e) in S(T,z), d|(4m-1), e|m} g_{1,r}(d)g_{2,r}(e).

If a|4m-1, b|m, ab <= T and all primes of ab are <= z, then positivity gives

    (ab)^r F_1(a)F_2(b) <= U_r(T,z;m).                         (A)

Whenever d|(4m-1) and e|m, we have gcd(d,4)=gcd(d,e)=1. Thus the simultaneous congruences determine one class modulo de; if incompatible the count is zero. In either case their count on [1,T] is at most T/(de)+1 <= 2T/(de) when de <= T. Interchanging finite nonnegative sums yields

    sum_{m<=T} U_r(T,z;m) <= 2T E_r(z),                       (B)

where

    E_r(z) = product_{p<=z} product_{i=1,2} [1+sum_{e>=1} g_{i,r}(p^e)/p^e].

For r <= 1/4 these series converge; dropping the restriction de<=T is an upper bound. Note that no sieve estimate for a shifted multiplicative function has been assumed.

## 3. Uniform tilted Euler-product estimate

For every fixed A >= 0, uniformly in z>=2, 0<=r<=1/4, r log z<=A, we claim

    E_r(z) <= C_A (1+log z)^(c+1),                           (C)

with C_A independent of c in (2,3].

For e>=2, 0<=g_{i,r}(p^e)<=p^(re)F_i(p^e). Since F_i(p^e)<=6(e+2)^2, and p^(-(1-r))<=2^(-3/4)<1, geometric-polynomial summation gives an absolute C_0 with

    sum_{e>=2} g_{i,r}(p^e)/p^e <= C_0 p^(-2(1-r)) <= C_0 p^(-3/2).

Explicitly one can take C_0 = 6 sum_{j>=0}(j+4)^2 2^(-3j/4).
Using log(1+x)<=x for x>=0 and adding the two first-order coefficients,

    log E_r(z)
      <= sum_{p<=z} [(c+1)/p + c/(p(p-1))
              + (F_1(p)+F_2(p))(p^r-1)/p + 2C_0 p^(-3/2)].

Here F_1(p)+F_2(p)<=9. The p^(-3/2) and p^(-2) sums are bounded absolutely. Moreover p^r-1 <= e^A r log p because 0<=r log p<=A. The elementary prime estimate sum_{p<=z} (log p)/p << 1+log z therefore bounds the tilt contribution by a constant depending on A, since r log z<=A and r<=1/4. Finally

    sum_{p<=z} 1/p <= log product_{p<=z}(1-1/p)^(-1)
                     <= log(C(1+log z)).

These two elementary prime estimates may be obtained directly as follows. For N=floor z, compare log(N!) with sum_{p<=N} floor(N/p) log p. Chebyshev's elementary theta(N)<<N implies sum_{p<=N} log p/p<=log N+O(1). For the weak Mertens product use s=1+1/log z. The difference of the logs of the products at exponent 1 and exponent s is bounded by 2(s-1)sum log p/p=O(1), using 1/p<=1/2 and 1-exp(-v)<=v. The product at s is bounded by zeta(s)<=1+1/(s-1)=1+log z via its absolutely convergent series and the integral test. Chebyshev's theta bound follows from the standard central binomial coefficient estimate (each prime n<p<=2n divides binom(2n,n)<=4^n, followed by dyadic summation). No asymptotic prime number theorem is needed. Exponentiating proves (C).

## 4. Sorted prime-prefix decomposition

Let T>=4 and n=(4m-1)m for m<=T. Then n<=4T^2<=T^3. Write its prime factors with multiplicities in nondecreasing order. Each factor belongs uniquely to one of 4m-1 or m, since these are coprime. Write the corresponding prefix products as a|4m-1 and b|m. Let Y=T^(1/4). Choose the shortest prefix whose product exceeds Y, if such a prefix exists, and let p denote its last prime. The following cases exhaust all m.

**Easy case:** No prefix crosses Y, or the crossing prime p>Y. In the latter case take the prefix just before crossing; otherwise take all factors. In both situations ab<=Y, and every remaining prime factor (if any) is >Y. There are at most 12 remaining factors because n<=T^3. By submultiplicativity,

    F_1(4m-1)F_2(m) <= 6^12 F_1(a)F_2(b)
                     <= 6^12 U_0(T,T;m).

By (B) and (C) this contributes <= const T(1+log T)^(c+1).

**Crossing case:** p<=Y. Use the crossing prefix itself. Its product satisfies Y<ab<=Yp<=Y^2<=T. Its prime factors are <=p, and the remaining factors are >=p (equal factors are permitted).

Choose A=100 and Z=exp(4A). For j>=0 put u_j=4*2^j and z_j=T^(1/u_j). If p>Z, there is a unique j with

    z_{j+1}<p<=z_j.

Then z_j>Z, r_j=A/log z_j<1/4, and r_j log z_j=A. The number of remaining prime factors is <=3 log T/log p < 6u_j. From submultiplicativity and (A),

    F_1(4m-1)F_2(m)
      <= 6^(6u_j) (ab)^(-r_j) U_{r_j}(T,z_j;m)
      <= exp((6 log 6-A/4)u_j) U_{r_j}(T,z_j;m).

Indeed Y^(-r_j)=exp(-A u_j/4). With A=100 the coefficient is at most exp(-u_j), and sum_{j>=0} exp(-4*2^j) converges (it is bounded by sum_{j>=0} exp(-4(j+1))). Therefore (B) and (C) bound the total contribution of these buckets by a constant times T(1+log T)^(c+1). Only finitely many j can occur for any fixed T.

**Small crossing prime:** p<=Z. Take r=1/4 and cutoff z=Z, so r log z=A. The remaining factors have combined product <=T^3; the subpower estimate from §1 bounds the product of their two weights by C_eta^2 T^(3eta). Equation (A) gives

    F_1(4m-1)F_2(m)
      <= C_eta^2 T^(3eta) (ab)^(-1/4) U_{1/4}(T,Z;m)
      <= C_eta^2 T^(3eta-1/16) U_{1/4}(T,Z;m)
      <= C_eta^2 U_{1/4}(T,Z;m).

Here eta=1/100 and 3eta<1/16. Equations (B) and (C) bound this contribution by a fixed constant times T; Z is an absolute fixed constant. This remains valid when Z>T, because the divisor product restriction de<=T remains in U.

Adding the three cases proves the desired mean for T>=4. Enlarge the positive constant D to absorb T=1,2,3. This proves ShiftedMeanInput in ordinary mathematics. No Nair–Tenenbaum or Henriot input is used. The proof does not claim literature novelty.

## 5. Implication for the earlier v8 result

The existing `ESCDensityShifted.lean` reduces this mean to the K=c+2 weighted-density bound by partial summation. Given 0<alpha<1/7 choose c=2+epsilon in (2,3] with (c+5)alpha<1. Together with the earlier general prime-avoidance argument this gives the claimed strict 1/7 exponent range, conditional on GRH. The prior v8 formalization candidates have not been built, and their correctness is not established by this note.

## 6. Lean implementation map

`ESCShiftedRankin.lean` implements candidate proofs of:

- `compatible_moduli`, `hits_same_residue`, `hits_card_real`: CRT count used in (B).
- `majorant_mean`, `majorant_of_divisors`: finite double-sum versions of (A) and (B), before bounding the harmonic mass by an Euler product.
- `divisorIncrement_sum`, `divisorIncrement_prime_pow`, `divisorIncrement_nonneg`: general Möbius inversion for nondecreasing multiplicative weights.
- `weightAt_product`, `weightAt_prime_pow`, `tau3_prime_pow_mono`: concrete local arithmetic formulas.
- `first_crossing`, `rough_product`, `rough_log_count`, `bucket_decay`: generic prefix decomposition and rough-factor estimates.
- `rankin_scalar`, `geometric_half`, `mean_of_rankin_terms`: scalar tilt and finite geometric assembly.
- `shifted_mean_from_rankin_cover`: explicit finite-majorant interface to `ShiftedMeanInput`; the remaining `RankinCoverInput` is not proved in Lean.

Still to implement: concrete arithmetic-function definitions and their multiplicativity/submultiplicativity and subpower bounds, application of the generic first-crossing lemma to sorted prime lists and tagged prefix/bucket selection, and the uniform tilted harmonic mass/Euler-product bound (C). The elementary weak Mertens adapter from the preceding patch is relevant here, as is `LongGapsBetweenPrimes.sum_prime_log_div_le`. The mathematical argument above replaces the previously unformalized deep shifted sieve estimate; the remaining Lean obligations are elementary but substantial. No `sorry`, `admit` or new `axiom` declarations are inserted in the new source. This is not an assertion that Lean has accepted any of the new proofs.

Run `lake env lean -o ESCShiftedRankin.olean ESCShiftedRankin.lean` after building ESCDensityShifted and its imports in the pinned project, or use the enclosed build script. The build has not been run here because Lean is unavailable.

Finite checks in `SHIFTED_RANKIN_CHECKS.txt`: 21,803 simultaneous CRT bounds, 6,160 sorted-prefix cases and 1,200 exact local coefficient identities. These tests do not verify Lean syntax or the analytic bounds.
