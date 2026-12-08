# V8 shifted-density improvement (candidate)

## Mathematical result

For fixed real `c>2`, define

    f_c(n) = c^omega(n) n/phi(n)   (n>=1),
    a_c(m) = f_c(4m-1) tau_3(m)   (m>=1).

The analytic input is the classical bound

    sum_{1<=m<=T} a_c(m) <= D_c T (1+log T)^(c+1).       (NT)

The following explains why (NT) is a consequence of an existing theorem,
not a new conjecture. It is **not yet a Lean proof of (NT)**.

### Classical derivation of (NT)

Reference: M. Nair and G. Tenenbaum, *Short sums of certain arithmetic
functions*, Acta Math. 180 (1998), 119–144. The fixed-polynomial form is
restated in K. Henriot, *Nair–Tenenbaum bounds uniform with respect to the
discriminant*, arXiv:1102.1643, Theorem 1, formula (1.1), pp. 1–2 of the
preprint. https://arxiv.org/abs/1102.1643

Take Q1(m)=4m-1 and Q2(m)=m. Both are primitive, irreducible linear
polynomials, with no common factor over Q; the product has discriminant
1. Modulo 2, only Q2 has a zero; at any odd prime there are exactly two
distinct zeros of the product. Hence the product has no fixed prime divisor.
The individual root counts modulo prime powers are at most 1.

The nonnegative function F(a,b)=f_c(a) tau_3(b) is multiplicative under
the coprimality hypothesis in Nair–Tenenbaum. Its local factors are

    f_c(p^e)=c p/(p-1) (e>=1),
    tau_3(p^e)=binom(e+2,2) (e>=0).

For 2<c<=3 these are bounded by 6^e for e>=1 (tau_3(p^e)<=3^e).
Also, for every eta>0, f_c(a) tau_3(b) <= C_(eta,c) (ab)^eta: for
sufficiently large p the local exponential bound is at most p^(eta e);
for each remaining p the ratio to p^(eta e) is bounded uniformly in e
because the local factors are bounded or polynomial in e. Thus the small
power-growth hypothesis can be met with any required eta. In particular
choose the short-interval parameters in Theorem 1 fixed and take y=x.

Writing rho(p) for the root count of Q1 Q2 modulo p, formula (1.1) gives

    sum_{x<m<=2x} a_c(m)
      <<_c x prod_{p<=x}(1-rho(p)/p)
          (sum_{n<=x} f_c(n)/n)(sum_{n<=x} tau_3(n)/n).

Here we enlarged the triangular n1*n2<=x domain to the square and used
nonnegativity and the individual root-count bounds. By Mertens' product
estimate, since rho(2)=1 and rho(p)=2 otherwise,

    prod_{p<=x}(1-rho(p)/p) <= 2 prod_{p<=x}(1-1/p)^2
                             << (log x)^(-2).

The harmonic sum of tau_3 is <=(1+log x)^3 by Dirichlet convolution.
For f_c, multiplicativity and nonnegativity give

    sum_{n<=x} f_c(n)/n <= prod_{p<=x}(1+c p/(p-1)^2)
                       <<_c (1+log x)^c,

because the logarithm of the Euler factor is c/p+O_c(1/p^2), and
sum_{p<=x} 1/p = log log x+O(1). Combining yields

    sum_{x<m<=2x} a_c(m) <<_c x (1+log x)^(c+1).

Dyadic summation, absorbing finitely many small terms in the constant,
proves (NT) for every integer T>=1. The estimate is unconditional.

### From (NT) to ES density

Let A(t)=sum_{m<=t} a_c(m), L=1+log B. Abel summation gives

    sum_{m<=B} a_c(m)/m = A(B)/B + integral_1^B A(t)/t^2 dt
                       <<_c L^(c+2).

The Lean candidate uses a finite Abel recurrence rather than calculus.
On ES witness moduli R=3 mod 4, m=(R+1)/4 is positive and injective,
4m-1=R, and m<=R<=B. The earlier witness-cardinality lemma bounds
|W_R| by tau_3(m). Hence

    sum_{2<=R<=B} c^omega(R)|W_R|/phi(R)
      <= sum_{m<=B} a_c(m)/m <<_c L^(c+2).

Take c=2+epsilon (0<epsilon<=1). This gives K=4+epsilon. The V8 general
avoidance theorem then gives, under Dirichlet GRH, whenever
0<alpha<1/(7+epsilon), at least

    X exp(-C_(alpha,epsilon) (log X)^((6+epsilon)alpha))

primes in (X/2,X] with no Type II witness up to B=floor(exp((log X)^alpha)).
For any 0<alpha<1/7 choose epsilon=(1-7alpha)/2. This is positive,
at most 1, and alpha(7+epsilon)<1. The endpoint 1/7 is not claimed.
Constants depend on c; one cannot simply set c=2.

## Lean interface and status

`ESCDensityShifted.lean` imports the previous V8 K7 candidate and adds:

- `ShiftedMeanBound`, `ShiftedMeanInput`: explicit classical analytic input;
- `harmonic_of_linear_prefix`: finite Abel transfer;
- `shifted_harmonic`: exponent c+1 to c+2;
- `density_le_shifted_harmonic`: ES reindexing and comparison;
- `es_density_shifted`: density bound K=c+2;
- `es_counting_K4_add`: K=4+epsilon specialization;
- `es_counting_below_one_seventh` and
  `es_stretched_counting_one_seventh`: open 1/7 range and original count.

The analytic input remains a theorem parameter, not an axiom declaration.
The full Nair–Tenenbaum theorem and the relevant Mertens estimates have
not been formalized here. Existing V8 code remains unverified in this
session. This patch is a proof candidate, not a claim of kernel acceptance.
No Lean compiler was found in the runtime, and network installation was
unavailable (DNS failure). No GitHub repository was modified.

Run `lake env bash build_density_shifted.sh` in the pinned v7/v8 Mathlib
project, from which its dependencies can be resolved. The script uses the
previous build scripts and stops at the first failed build. `#print axioms`
checks imported axioms but does not erase explicit theorem parameters.
