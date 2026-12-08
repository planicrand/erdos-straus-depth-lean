import ESCDepthEndpointCore
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient

/-!
# Concrete fixed CRT existence, isolated audit target

Extracted from ESCDepthStretched_v5.lean before the Fourier/BR section.
This file and its CRT/LLL dependencies contain no explicit proof holes.
All new proof terms remain UNCHECKED until Lean is run in the pinned project.
-/

namespace ESCDepthStretched
open ESCDepthMain
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 2000000

/-- No witness modulus in the integer interval [0,B]. -/
def Good (B p : ℕ) : Prop := ∀ R : ℕ, R ≤ B → ¬ Witness p R

def depth (α : ℝ) (p : ℕ) : ℝ := Real.exp ((Real.log (p:ℝ))^α)

def deepPrimes (α : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (X/2) X).filter (fun p => p.Prime ∧ p % 840 = 1 ∧
    ∀ R : ℕ, Witness p R → depth α p < (R:ℝ))

def StretchedCountingBound : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/83 → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ,
    ∀ X : ℕ, X₀ ≤ X →
      (X:ℝ) * Real.exp (-C * (Real.log (X:ℝ))^(42*α)) ≤ (deepPrimes α X).card

/-- The exact same witness obstruction as in the checked endpoint proof. -/
theorem good_of_square_factors (B p : ℕ)
    (h : ∀ q : ℕ, q.Prime → q ≤ B → jacobiSym (p:ℤ) q = 1) : Good B p := by
  intro R hR hw
  obtain ⟨q,hq,hd,hj⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one (witness_jacobi p R hw)
  have hpos : 0 < R := by
    have h := hw.1
    omega
  have hqB := (Nat.le_of_dvd hpos hd).trans hR
  rw [h q hq hqB] at hj
  norm_num at hj

/-- Periodicity of the witness predicate; no hypothesis on p being prime. -/
theorem witness_mod (p R : ℕ) : Witness (p % R) R ↔ Witness p R := by
  have heq (a t : ℕ) : ((p % R)*t+a)%R = (p*t+a)%R := by
    calc
      _ = ((((p%R)*t)%R)+(a%R))%R := Nat.add_mod _ _ _
      _ = (((p*t)%R)+(a%R))%R := by
        have hm : ((p%R)*t)%R = (p*t)%R := by
          rw [Nat.mul_mod (p%R) t R, Nat.mod_mod, ← Nat.mul_mod p t R]
        rw [hm]
      _ = _ := (Nat.add_mod _ _ _).symm
  constructor <;> rintro ⟨hR,a,t,ha,ht,hat,hd⟩ <;>
    refine ⟨hR,a,t,ha,ht,hat,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rw [← heq]; exact hd
  · rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rw [heq]; exact hd

/-- Forbidden reduced classes. The Jacobi obstruction also ensures they are units. -/
def witnessClasses (R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range R).filter (fun a => Witness a R)

def witnessModuli (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter (fun R => R % 4 = 3)

def weightedDensity (B : ℕ) : ℝ :=
  840 * ∑ R ∈ witnessModuli B,
    (4:ℝ)^R.primeFactors.card * (witnessClasses R).card / (R.totient:ℝ)

/-- Witnesses have invertible t even for composite R. -/
private theorem witness_denominator_unit (R a t : ℕ) (hR : R % 4 = 3)
    (ht : 0 < t) (hat : a*t ∣ (R+1)/4) : IsUnit (t : ZMod R) := by
  have hR0 : R ≠ 0 := by omega
  letI : NeZero R := ⟨hR0⟩
  obtain ⟨h,hh⟩ := hat
  have heq : R+1=4*(a*t*h) := by omega
  have hdt : 4*t ∣ R+1 := ⟨a*h,by rw [heq]; ring⟩
  have hj := jacobi_div_four_succ R t hR ht hdt
  apply (ZMod.isUnit_iff_coprime t R).mpr
  by_contra hn
  have hz : jacobiSym (t:ℤ) R = 0 := by
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    simpa [Nat.Coprime,Int.gcd_natCast_natCast] using hn
  rw [hj] at hz
  norm_num at hz

/-- A pair of positive divisors of (R+1)/4 determines at most one witness
class modulo R, including when R is composite.  This deliberately counts
extra pairs, giving tau_2^2 instead of tau_3.  With Cauchy--Schwarz, the
resulting fourth moment tau_2^4 <= tau_16 still gives exponent 40. -/
theorem witnessClasses_card_le_divisor_sq (R : ℕ) :
    (witnessClasses R).card ≤ ((R+1)/4).divisors.card^2 := by
  classical
  let S := witnessClasses R
  let n := (R+1)/4
  have hchoose (p : ℕ) (hp : p ∈ S) : ∃ atp : ℕ × ℕ,
      0 < atp.1 ∧ 0 < atp.2 ∧ atp.1*atp.2 ∣ n ∧ R ∣ p*atp.2+atp.1 := by
    obtain ⟨_,hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,a,t,ha,ht,hat,hd⟩ := hw
    exact ⟨(a,t),ha,ht,hat,hd⟩
  let f (p : ℕ) : ℕ × ℕ := if hp : p ∈ S then Classical.choose (hchoose p hp) else (0,0)
  have hspec (p : ℕ) (hp : p ∈ S) :
      0 < (f p).1 ∧ 0 < (f p).2 ∧ (f p).1*(f p).2 ∣ n ∧ R ∣ p*(f p).2+(f p).1 := by
    simpa only [f,dif_pos hp] using Classical.choose_spec (hchoose p hp)
  have hmap : ∀ p ∈ S, f p ∈ n.divisors.product n.divisors := by
    intro p hp
    have hr := (Finset.mem_filter.mp hp).2.1
    have hn : n ≠ 0 := by dsimp [n]; omega
    have hs := hspec p hp
    apply Finset.mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) hs.2.2.1,hn⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hs.2.2.1,hn⟩⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro p hp r hr hf
    have hpS : p ∈ S := hp
    have hrS : r ∈ S := hr
    have hp' := Finset.mem_filter.mp hpS
    have hr' := Finset.mem_filter.mp hrS
    have hR := hp'.2.1
    have hR0 : R ≠ 0 := by omega
    letI : NeZero R := ⟨hR0⟩
    obtain ⟨_,ht,hat,hpd⟩ := hspec p hpS
    have hrd := (hspec r hrS).2.2.2
    rw [← hf] at hrd
    have hunit := witness_denominator_unit R (f p).1 (f p).2 hR ht hat
    have hz1 := (ZMod.natCast_eq_zero_iff (p*(f p).2+(f p).1) R).mpr hpd
    have hz2 := (ZMod.natCast_eq_zero_iff (r*(f p).2+(f p).1) R).mpr hrd
    push_cast at hz1 hz2
    have hmul : (p:ZMod R)*((f p).2:ZMod R) = (r:ZMod R)*((f p).2:ZMod R) :=
      add_right_cancel (hz1.trans hz2.symm)
    have heq : (p:ZMod R)=(r:ZMod R) := hunit.mul_right_cancel hmul
    have hv := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hp'.1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hr'.1)] using hv
  have hcard : S.card ≤ (n.divisors.product n.divisors).card :=
    Finset.card_le_card_of_injOn f hmap hinj
  simpa [S,n,Finset.card_product,pow_two] using hcard

#print axioms witnessClasses_card_le_divisor_sq

/-! Weighted divisor moments. Inserted inside namespace ESCDepthStretched.
No analytic input, no complexity-theoretic input. -/

private theorem density_card_divisors_mul_le (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  classical
  let S := (a*b).primeFactors
  have hsuba : a.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp,dvd_trans hpd (dvd_mul_right a b),mul_ne_zero ha hb⟩
  have hsubb : b.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp,dvd_trans hpd (dvd_mul_left b a),mul_ne_zero ha hb⟩
  have hpad (n : ℕ) (hn : n ≠ 0) (hs : n.primeFactors ⊆ S) :
      (∏ p ∈ S, (n.factorization p+1)) = n.divisors.card := by
    rw [Nat.card_divisors hn]
    symm
    apply Finset.prod_subset hs
    intro p _ hp
    have hz : n.factorization p = 0 := by
      simpa only [← Nat.support_factorization,Finsupp.notMem_support_iff] using hp
    simp [hz]
  calc
    (a*b).divisors.card = ∏ p ∈ S, ((a*b).factorization p+1) := Nat.card_divisors (mul_ne_zero ha hb)
    _ ≤ ∏ p ∈ S, ((a.factorization p+1)*(b.factorization p+1)) := by
      apply Finset.prod_le_prod'
      intro p hp
      rw [Nat.factorization_mul ha hb,Finsupp.add_apply]
      nlinarith [Nat.zero_le (a.factorization p * b.factorization p)]
    _ = a.divisors.card * b.divisors.card := by
      rw [Finset.prod_mul_distrib,hpad a ha hsuba,hpad b hb hsubb]

private theorem density_two_pow_le_divisors (n : ℕ) (hn : n ≠ 0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  classical
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have hne : n.factorization p ≠ 0 := by
    simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
  omega

private theorem density_totient_bound (n : ℕ) (hn : n ≠ 0) :
    n ≤ 2^n.primeFactors.card * n.totient := by
  classical
  have hp : (∏ p ∈ n.primeFactors, p) ≤ ∏ p ∈ n.primeFactors, 2*(p-1) := by
    apply Finset.prod_le_prod'
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  rw [Finset.prod_mul_distrib] at hp
  simp only [Finset.prod_const] at hp
  have hh := Nat.totient_mul_prod_primeFactors n
  have hm := Nat.mul_le_mul_left n.totient hp
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    apply Finset.prod_pos
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hcancel : n*(∏ p ∈ n.primeFactors,(p-1)) ≤
      (2^n.primeFactors.card*n.totient)*(∏ p ∈ n.primeFactors,(p-1)) := by
    calc
      _ = n.totient*(∏ p ∈ n.primeFactors,p) := hh.symm
      _ ≤ n.totient*(2^n.primeFactors.card*(∏ p ∈ n.primeFactors,(p-1))) := hm
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hcancel hpos

/-- The kth harmonic divisor moment, represented as an arithmetic function.
Division at zero is zero; only positive arguments enter the sums. -/
private def densityMoment (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n.divisors.card:ℝ)^k / (n:ℝ), by simp⟩

private theorem densityMoment_nonneg (k n : ℕ) : 0 ≤ densityMoment k n := by
  change 0 ≤ (n.divisors.card:ℝ)^k / (n:ℝ)
  positivity

/-- τ(n)^(k+1) / n is bounded by the self-convolution of τ(n)^k/n.
This follows from τ(ab) ≤ τ(a)τ(b) for EVERY factorization ab=n. -/
private theorem densityMoment_step (k n : ℕ) (hn : n ≠ 0) :
    densityMoment (k+1) n ≤ (densityMoment k * densityMoment k) n := by
  classical
  rw [ArithmeticFunction.mul_apply]
  rw [← Nat.map_div_right_divisors,Finset.sum_map]
  change (n.divisors.card:ℝ)^(k+1)/(n:ℝ) ≤
    ∑ d ∈ n.divisors, densityMoment k d * densityMoment k (n/d)
  calc
    _ = ∑ _d ∈ n.divisors, (n.divisors.card:ℝ)^k/(n:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,pow_succ]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
      have he : d*(n/d) = n := by
        simpa only [Nat.mul_comm d (n/d)] using Nat.div_mul_cancel hdiv
      have hq : n/d ≠ 0 := by
        intro hz
        have hh := he
        rw [hz,Nat.mul_zero] at hh
        exact hn hh.symm
      have hτ := density_card_divisors_mul_le d (n/d) hd0 hq
      rw [he] at hτ
      have hτR : (n.divisors.card:ℝ) ≤ (d.divisors.card:ℝ)*((n/d).divisors.card:ℝ) := by
        exact_mod_cast hτ
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n.divisors.card:ℝ)) hτR k
      have heR : (d:ℝ)*((n/d:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast he
      change (n.divisors.card:ℝ)^k/(n:ℝ) ≤
        ((d.divisors.card:ℝ)^k/(d:ℝ))*(((n/d).divisors.card:ℝ)^k/((n/d:ℕ):ℝ))
      rw [← mul_div_mul_comm,← mul_pow,heR]
      exact div_le_div_of_nonneg_right hpow (by positivity)

private def densityLog (B : ℕ) : ℝ := 1+Real.log (B:ℝ)

/-- Exact exponent 2^k, with no dyadic loss. -/
private theorem densityMoment_sum (k B : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ Finset.Ioc 0 B, densityMoment k n) ≤ densityLog B ^ (2^k) := by
  classical
  have hL : 1 ≤ densityLog B := by
    unfold densityLog
    have := Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)
    linarith
  induction k with
  | zero =>
      have he : Finset.Ioc 0 B = Finset.Icc 1 B := by ext n; simp; omega
      have hh : (∑ n ∈ Finset.Icc 1 B,(n:ℝ)⁻¹) = (harmonic B:ℝ) := by
        simp [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      change (∑ n ∈ Finset.Ioc 0 B,(n.divisors.card:ℝ)^0/(n:ℝ)) ≤ densityLog B ^ (2^0)
      simpa only [pow_zero,one_div,he,hh,pow_one,densityLog] using harmonic_le_one_add_log B
  | succ k ih =>
      let A := Finset.Ioc 0 B
      let f := densityMoment k
      have hs0 : 0 ≤ ∑ n ∈ A, f n := Finset.sum_nonneg (fun n _ => densityMoment_nonneg k n)
      have hconv : (∑ n ∈ A,(f*f) n) ≤ (∑ n ∈ A,f n)^2 := by
        unfold A
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
        calc
          _ ≤ ∑ x ∈ (Finset.Ioc 0 B).product (Finset.Ioc 0 B), f x.1 * f x.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (densityMoment_nonneg k x.1) (densityMoment_nonneg k x.2))
          _ = _ := by
            rw [pow_two, Finset.sum_mul_sum]
            exact Finset.sum_product (Finset.Ioc 0 B) (Finset.Ioc 0 B) (fun x : ℕ × ℕ => f x.1 * f x.2)
      calc
        _ ≤ ∑ n ∈ A, (f*f) n := by
          apply Finset.sum_le_sum
          intro n hn
          exact densityMoment_step k n (ne_of_gt (Finset.mem_Ioc.mp hn).1)
        _ ≤ (∑ n ∈ A, f n)^2 := hconv
        _ ≤ (densityLog B ^ (2^k))^2 := pow_le_pow_left₀ hs0 ih 2
        _ = _ := by rw [← pow_mul,pow_succ]

theorem density_modulus_mem (B R : ℕ) (hR : R ∈ witnessModuli B) :
    0 < R ∧ R ≤ B ∧ R % 4 = 3 := by
  have h := Finset.mem_filter.mp hR
  have h' := Finset.mem_range.mp h.1
  omega

private theorem density_shift_mem (B R : ℕ) (hR : R ∈ witnessModuli B) :
    (R+1)/4 ∈ Finset.Ioc 0 B := by
  have h := density_modulus_mem B R hR
  apply Finset.mem_Ioc.mpr
  omega

/-- Totient bound and the sixth moment absorb the entire 4^ω weight. -/
private theorem density_term_le (R : ℕ) (hR : 0 < R) :
    (4:ℝ)^R.primeFactors.card * (witnessClasses R).card / (R.totient:ℝ) ≤
      (R.divisors.card:ℝ)^3 * (((R+1)/4).divisors.card:ℝ)^2 / (R:ℝ) := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hφ : 0 < (R.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hR
  have ht : (R:ℝ) ≤ (2:ℝ)^R.primeFactors.card*(R.totient:ℝ) := by
    exact_mod_cast density_totient_bound R (ne_of_gt hR)
  have hd : (2:ℝ)^R.primeFactors.card ≤ (R.divisors.card:ℝ) := by
    exact_mod_cast density_two_pow_le_divisors R (ne_of_gt hR)
  have hw : ((witnessClasses R).card:ℝ) ≤ (((R+1)/4).divisors.card:ℝ)^2 := by
    exact_mod_cast witnessClasses_card_le_divisor_sq R
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^R.primeFactors.card) hd 3
  have h4 : (4:ℝ)^R.primeFactors.card*(2:ℝ)^R.primeFactors.card = ((2:ℝ)^R.primeFactors.card)^3 := by
    calc
      _ = (8:ℝ)^R.primeFactors.card := by rw [← mul_pow]; norm_num
      _ = ((2:ℝ)^3)^R.primeFactors.card := by norm_num
      _ = _ := by simp only [← pow_mul]; rw [Nat.mul_comm 3 R.primeFactors.card]
  apply (div_le_div_iff₀ hφ hr).mpr
  calc
    _ ≤ (4:ℝ)^R.primeFactors.card * (witnessClasses R).card * ((2:ℝ)^R.primeFactors.card*(R.totient:ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ((2:ℝ)^R.primeFactors.card)^3 * (witnessClasses R).card * (R.totient:ℝ) := by
      rw [← h4]; ring
    _ ≤ (R.divisors.card:ℝ)^3 * (((R+1)/4).divisors.card:ℝ)^2 * (R.totient:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hcube hw (by positivity) (by positivity)) (by positivity)

/-- Weighted AM--GM substitutes for Cauchy--Schwarz and avoids real square roots. -/
theorem weighted_density_polylog : ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℕ, 2 ≤ B →
    weightedDensity B ≤ C * (1+Real.log (B:ℝ))^40 := by
  classical
  refine ⟨840,by norm_num,?_⟩
  intro B hB
  let L := densityLog B
  let S := witnessModuli B
  let u (R : ℕ) : ℝ := (R.divisors.card:ℝ)^3
  let v (R : ℕ) : ℝ := (((R+1)/4).divisors.card:ℝ)^2
  have hL : 0 < L := by
    dsimp [L,densityLog]
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega) : (1:ℝ) ≤ B)
    linarith
  have hs : S ⊆ Finset.Ioc 0 B := by
    intro R hR
    have h := density_modulus_mem B R hR
    exact Finset.mem_Ioc.mpr ⟨h.1,h.2.1⟩
  have h6 : (∑ R ∈ S, (u R)^2/(R:ℝ)) ≤ L^64 := by
    calc
      _ = ∑ R ∈ S,densityMoment 6 R := by
        apply Finset.sum_congr rfl
        intro R _
        change ((R.divisors.card:ℝ)^3)^2/(R:ℝ) = (R.divisors.card:ℝ)^6/(R:ℝ)
        ring
      _ ≤ ∑ R ∈ Finset.Ioc 0 B,densityMoment 6 R :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => densityMoment_nonneg 6 n)
      _ ≤ L^64 := by simpa [L] using densityMoment_sum 6 B (by omega)
  have h4 : (∑ R ∈ S, (v R)^2/(R:ℝ)) ≤ L^16 := by
    let g (R : ℕ) := (R+1)/4
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro a ha b hb hab
      have ha' := density_modulus_mem B a ha
      have hb' := density_modulus_mem B b hb
      dsimp [g] at hab
      omega
    have hsub : S.image g ⊆ Finset.Ioc 0 B := by
      intro n hn
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hn
      exact density_shift_mem B R hR
    calc
      _ ≤ ∑ R ∈ S,densityMoment 4 (g R) := by
        apply Finset.sum_le_sum
        intro R hR
        have h := density_modulus_mem B R hR
        have hg : g R ≤ R := by dsimp [g]; omega
        have hg0 : 0 < g R := (Finset.mem_Ioc.mp (density_shift_mem B R hR)).1
        change (((g R).divisors.card:ℝ)^2)^2/(R:ℝ) ≤ ((g R).divisors.card:ℝ)^4/(g R:ℝ)
        rw [← pow_mul,show 2*2=4 by decide]
        exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hg0) (by exact_mod_cast hg)
      _ = ∑ n ∈ S.image g,densityMoment 4 n := (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ Finset.Ioc 0 B,densityMoment 4 n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => densityMoment_nonneg 4 n)
      _ ≤ L^16 := by simpa [L] using densityMoment_sum 4 B (by omega)
  have hmix : 2*L^24*(∑ R ∈ S, u R*v R/(R:ℝ)) ≤ L^64+L^48*L^16 := by
    calc
      _ = ∑ R ∈ S, 2*L^24*(u R*v R/(R:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ R ∈ S, ((u R)^2/(R:ℝ)+L^48*((v R)^2/(R:ℝ))) := by
        apply Finset.sum_le_sum
        intro R hR
        have hr : 0 < (R:ℝ) := by exact_mod_cast (density_modulus_mem B R hR).1
        have hsq := sq_nonneg (u R-L^24*v R)
        have hscalar : 2*L^24*(u R*v R) ≤ (u R)^2+L^48*(v R)^2 := by
          apply sub_nonneg.mp
          calc
            0 ≤ (u R-L^24*v R)^2 := hsq
            _ = _ := by ring
        calc
          _ = (2*L^24*(u R*v R))/(R:ℝ) := by ring
          _ ≤ ((u R)^2+L^48*(v R)^2)/(R:ℝ) := div_le_div_of_nonneg_right hscalar hr.le
          _ = _ := by ring
      _ = (∑ R ∈ S,(u R)^2/(R:ℝ))+L^48*(∑ R ∈ S,(v R)^2/(R:ℝ)) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add h6 (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hfinal : (∑ R ∈ S,u R*v R/(R:ℝ)) ≤ L^40 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*L^24 by positivity)).mp
    calc
      _ = 2*L^24*(∑ R ∈ S,u R*v R/(R:ℝ)) := by ring
      _ ≤ _ := hmix
      _ = _ := by ring
  unfold weightedDensity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ R ∈ S,u R*v R/(R:ℝ) := by
      apply Finset.sum_le_sum
      intro R hR
      exact density_term_le R (density_modulus_mem B R hR).1
    _ ≤ L^40 := hfinal

#print axioms weighted_density_polylog


end
end ESCDepthStretched
