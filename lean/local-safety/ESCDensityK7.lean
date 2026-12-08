import PrimeCongruenceAvoidanceV8Spec
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Elementary K=7 density estimate for Type II witness moduli.
Proof candidate, to be kernel checked in the pinned v7/v8 project. -/
namespace ESCDensityK7
open scoped BigOperators
open ESCDepthMain
open PrimeCongruenceAvoidanceV8
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

/-- Ordered k-factor divisor function (Dirichlet convolution powers). -/
def tau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

theorem tau_succ (k n : ℕ) : tau (k+1) n = ∑ d ∈ n.divisors, tau k d := by
  unfold tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem tau_one (n : ℕ) (hn : n ≠ 0) : tau 1 n = 1 := by
  simp [tau, ArithmeticFunction.zeta_apply, hn]

theorem tau_two (n : ℕ) : tau 2 n = n.divisors.card := by
  rw [show (2:ℕ) = 1+1 by decide, tau_succ]
  calc
    _ = ∑ _d ∈ n.divisors, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact tau_one d (Nat.pos_of_mem_divisors hd).ne'
    _ = _ := by simp

private theorem choose_sum (e k : ℕ) :
    (∑ j ∈ Finset.range (e+1), (j+k).choose k) = (e+k+1).choose (k+1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show e.succ+k = e+k+1 by omega]
    have h := Nat.choose_succ_succ' (e+k+1) k
    omega

theorem tau_prime_pow (p : ℕ) (hp : p.Prime) (k e : ℕ) :
    tau (k+1) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simpa using tau_one (p^e) (pow_ne_zero _ hp.ne_zero)
  | succ k ih =>
    rw [tau_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
    change (∑ j ∈ Finset.range (e+1), tau (k+1) (p^j)) = (e+(k+1)).choose (k+1)
    simp_rw [ih]
    simpa only [Nat.add_assoc] using choose_sum e k

theorem tau_factorization (k n : ℕ) (hn : n ≠ 0) :
    tau k n = ∏ p ∈ n.primeFactors, tau k (p^(n.factorization p)) := by
  have hm : (tau k).IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
  simpa only [Finsupp.prod, Nat.support_factorization] using
    (ArithmeticFunction.IsMultiplicative.multiplicative_factorization (tau k) hm hn)

/-- Prime-power inequality underlying tau_3^2 <= tau_9. -/
theorem choose_three_square (e : ℕ) : ((e+2).choose 2)^2 ≤ (e+8).choose 8 := by
  induction e with
  | zero => decide
  | succ e ih =>
    let a := (e+2).choose 2
    let b := (e+8).choose 8
    let A := (e+1+2).choose 2
    let B := (e+1+8).choose 8
    have ha : a*(e+3) = A*(e+1) := by
      simpa [a,A,show e+1+2 = e+2+1 by omega, show e+2+1-2 = e+1 by omega] using
        Nat.choose_mul_succ_eq (e+2) 2
    have hb : b*(e+9) = B*(e+1) := by
      simpa [b,B,show e+1+8 = e+8+1 by omega, show e+8+1-8 = e+1 by omega] using
        Nat.choose_mul_succ_eq (e+8) 8
    have he : (e+3)^2 ≤ (e+9)*(e+1) := by nlinarith
    have h : A^2*(e+1)^2 ≤ B*(e+1)^2 := by
      calc
        _ = (A*(e+1))^2 := by ring
        _ = (a*(e+3))^2 := by rw [← ha]
        _ = a^2*(e+3)^2 := by ring
        _ ≤ b*((e+9)*(e+1)) := Nat.mul_le_mul ih he
        _ = B*(e+1)^2 := by rw [← mul_assoc,hb]; ring
    exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem tau_three_sq (n : ℕ) (hn : n ≠ 0) : (tau 3 n)^2 ≤ tau 9 n := by
  rw [tau_factorization 3 n hn, tau_factorization 9 n hn, pow_two, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [show (3:ℕ) = 2+1 by decide, show (9:ℕ) = 8+1 by decide]
  rw [tau_prime_pow p hpr 2, tau_prime_pow p hpr 8, ← pow_two]
  exact choose_three_square _

theorem five_le_tau_prime_pow (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    5 ≤ tau 5 (p^e) := by
  rw [show (5:ℕ) = 4+1 by decide, tau_prime_pow p hp]
  exact (show 5 ≤ (5:ℕ).choose 4 by decide).trans (Nat.choose_le_choose 4 (by omega))

/-- Harmonic Dirichlet convolution, with exact normalization by n. -/
def harm : ArithmeticFunction ℝ := ⟨fun n => (n:ℝ)⁻¹, by simp⟩
def harmonicTau (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (tau k n:ℝ)/(n:ℝ), by simp⟩

theorem harmonicTau_mul (k : ℕ) : harmonicTau (k+1) = harmonicTau k * harm := by
  ext n
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, Finset.sum_map]
  change (tau (k+1) n:ℝ)/(n:ℝ) = ∑ d ∈ n.divisors, (tau k d:ℝ)/(d:ℝ)*((n/d:ℕ):ℝ)⁻¹
  rw [tau_succ, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have he : d*(n/d) = n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hq0 : 0 < n/d := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)) hd0
  have heR : (d:ℝ)*((n/d:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast he
  rw [← heR]
  field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast hd0.ne', show ((n/d:ℕ):ℝ) ≠ 0 by exact_mod_cast hq0.ne'] <;> ring

theorem harmonicTau_nonneg (k n : ℕ) : 0 ≤ harmonicTau k n := by
  change 0 ≤ (tau k n:ℝ)/(n:ℝ)
  positivity

theorem harmonic_sum_le (B : ℕ) :
    (∑ n ∈ Finset.Ioc 0 B, harm n) ≤ 1+Real.log (B:ℝ) := by
  have he : Finset.Ioc 0 B = Finset.Icc 1 B := by ext n; simp; omega
  have hh : (∑ n ∈ Finset.Icc 1 B,(n:ℝ)⁻¹) = (harmonic B:ℝ) := by
    simp [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  change (∑ n ∈ Finset.Ioc 0 B,(n:ℝ)⁻¹) ≤ _
  rw [he,hh]
  exact harmonic_le_one_add_log B

theorem harmonicTau_sum (k B : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ Finset.Ioc 0 B, harmonicTau k n) ≤ (1+Real.log (B:ℝ))^k := by
  classical
  let S := Finset.Ioc 0 B
  let L := 1+Real.log (B:ℝ)
  have hL : 0 ≤ L := by
    dsimp [L]; have := Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B); linarith
  induction k with
  | zero =>
    have he : ∀ n ∈ S, harmonicTau 0 n = if n = 1 then 1 else 0 := by
      intro n hn
      by_cases h : n=1 <;> simp [harmonicTau,tau,ArithmeticFunction.one_apply,h]
    change (∑ n ∈ S, harmonicTau 0 n) ≤ L^0
    rw [Finset.sum_congr rfl he]
    simp [S,hB,Finset.mem_Ioc]
  | succ k ih =>
    change (∑ n ∈ S, harmonicTau (k+1) n) ≤ L^(k+1)
    rw [harmonicTau_mul]
    have hc : (∑ n ∈ S,(harmonicTau k * harm) n) ≤
        (∑ n ∈ S,harmonicTau k n)*(∑ n ∈ S,harm n) := by
      unfold S
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
      calc
        _ ≤ ∑ x ∈ (Finset.Ioc 0 B).product (Finset.Ioc 0 B), harmonicTau k x.1 * harm x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ =>
            mul_nonneg (harmonicTau_nonneg _ _) (by change 0 ≤ (x.2:ℝ)⁻¹; positivity))
        _ = _ := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_product _ _ _
    refine hc.trans ?_
    rw [pow_succ]
    apply mul_le_mul ih (harmonic_sum_le B)
    · exact Finset.sum_nonneg (fun n _ => by change 0 ≤ (n:ℝ)⁻¹; positivity)
    · positivity

/-- The ES family is the image of canonical natural witness residues. -/
def esFamily : Family := fun R => (ESCDepthStretched.witnessClasses R).image (fun r : ℕ => (r:ZMod R))

theorem mem_esFamily (R p : ℕ) (hR : 0 < R) :
    (p:ZMod R) ∈ esFamily R ↔ Witness p R := by
  classical
  letI : NeZero R := ⟨hR.ne'⟩
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
    have hw := (Finset.mem_filter.mp hr).2
    have hv := congrArg ZMod.val he
    have he' : r%R = p%R := by simpa only [ZMod.val_natCast] using hv
    have hwr := (ESCDepthStretched.witness_mod r R).mpr hw
    rw [he'] at hwr
    exact (ESCDepthStretched.witness_mod p R).mp hwr
  · intro h
    refine Finset.mem_image.mpr ⟨p%R,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hR),
      (ESCDepthStretched.witness_mod p R).mpr h⟩,?_⟩
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]

theorem es_barrier : JacobiBarrier esFamily := by
  constructor
  · intro R hR he
    have hzero : ESCDepthStretched.witnessClasses R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hw := (Finset.mem_filter.mp hr).2.1
      have hev := Nat.even_iff.mp he
      omega
    simp [esFamily,hzero]
  · intro R r hR ho hr hm
    letI : NeZero R := ⟨by omega⟩
    have hw := (mem_esFamily R r (by omega)).mp hm
    have hj := witness_jacobi r R hw
    refine ⟨?_,hj⟩
    by_contra hn
    have hz : jacobiSym (r:ℤ) R = 0 := by
      apply jacobiSym.eq_zero_iff_not_coprime.mpr
      simpa [Nat.Coprime,Int.gcd_natCast_natCast] using hn
    rw [hj] at hz
    norm_num at hz

/-- Count pairs (a,t) with a*t dividing n; the third factor is n/(a*t). -/
def factorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisors.biUnion (fun a => (n/a).divisors.map ⟨fun t => (a,t), fun _ _ h => congrArg Prod.snd h⟩)

theorem factorPairs_card_le (n : ℕ) : (factorPairs n).card ≤ tau 3 n := by
  classical
  unfold factorPairs
  refine Finset.card_biUnion_le.trans ?_
  rw [show (3:ℕ) = 2+1 by decide,tau_succ]
  simp only [Finset.card_map, tau_two]
  exact (Nat.sum_div_divisors n (fun a => a.divisors.card)).le

private theorem denominator_unit (R a t : ℕ) (hR : R % 4 = 3)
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

theorem witness_card_tau_three (R : ℕ) :
    (ESCDepthStretched.witnessClasses R).card ≤ tau 3 ((R+1)/4) := by
  classical
  let S := ESCDepthStretched.witnessClasses R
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
  have hmap : ∀ p ∈ S, f p ∈ factorPairs n := by
    intro p hp
    have hr := (Finset.mem_filter.mp hp).2.1
    have hn : n ≠ 0 := by dsimp [n]; omega
    obtain ⟨ha,ht,hat,_⟩ := hspec p hp
    have had : (f p).1 ∣ n := (dvd_mul_right _ _).trans hat
    have htd : (f p).2 ∣ n/(f p).1 := by
      obtain ⟨k,hk⟩ := hat
      refine ⟨k,?_⟩
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ ha]
    have hq0 : n/(f p).1 ≠ 0 := by
      have hq := Nat.div_mul_cancel had
      intro hz
      rw [hz,zero_mul] at hq
      exact hn hq.symm
    unfold factorPairs
    apply Finset.mem_biUnion.mpr
    refine ⟨(f p).1,Nat.mem_divisors.mpr ⟨had,hn⟩,?_⟩
    apply Finset.mem_map.mpr
    exact ⟨(f p).2,Nat.mem_divisors.mpr ⟨htd,hq0⟩,by cases f p <;> rfl⟩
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
    have hunit := denominator_unit R (f p).1 (f p).2 hR ht hat
    have hz1 := (ZMod.natCast_eq_zero_iff (p*(f p).2+(f p).1) R).mpr hpd
    have hz2 := (ZMod.natCast_eq_zero_iff (r*(f p).2+(f p).1) R).mpr hrd
    push_cast at hz1 hz2
    have hmul : (p:ZMod R)*((f p).2:ZMod R) = (r:ZMod R)*((f p).2:ZMod R) :=
      add_right_cancel (hz1.trans hz2.symm)
    have heq : (p:ZMod R)=(r:ZMod R) := hunit.mul_right_cancel hmul
    have hv := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hp'.1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hr'.1)] using hv
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans (factorPairs_card_le n)

/-- The weight c is chosen strictly above 2, but small enough for the
    large-prime local bound. Small primes cost one absolute constant. -/
def cES : ℝ := 21/10

def localWeight (p : ℕ) : ℝ := cES * (p:ℝ) / ((p:ℝ)-1)

def weight (n : ℕ) : ℝ := cES^n.primeFactors.card * (n:ℝ)/(n.totient:ℝ)

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight cES
  positivity

theorem weight_product (n : ℕ) (hn : n ≠ 0) :
    weight n = ∏ p ∈ n.primeFactors, localWeight p := by
  classical
  have hφ : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp : ∀ p ∈ n.primeFactors, 0 < (p:ℝ)-1 := by
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hprod : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := Finset.prod_pos hp
  have hh := Nat.totient_mul_prod_primeFactors n
  have hhR : (n.totient:ℝ)*(∏ p ∈ n.primeFactors,(p:ℝ)) =
      (n:ℝ)*(∏ p ∈ n.primeFactors,((p:ℝ)-1)) := by
    have he : (∏ p ∈ n.primeFactors,((p-1:ℕ):ℝ)) = ∏ p ∈ n.primeFactors,((p:ℝ)-1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]
    have hc := congrArg (fun x : ℕ => (x:ℝ)) hh
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    rw [he] at hc
    exact hc
  unfold weight localWeight
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  apply (div_eq_div_iff hφ.ne' hprod.ne').mpr
  calc
    _ = cES^n.primeFactors.card * ((n:ℝ)*(∏ p ∈ n.primeFactors, ((p:ℝ)-1))) := by ring
    _ = cES^n.primeFactors.card * ((n.totient:ℝ)*(∏ p ∈ n.primeFactors,(p:ℝ))) := by rw [← hhR]
    _ = _ := by ring

private theorem local_sq_large (p : ℕ) (hp : 17 ≤ p) : (localWeight p)^2 ≤ 5 := by
  have hpr : (17:ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p:ℝ)-1 := by linarith
  have h : localWeight p ≤ (357:ℝ)/160 := by
    unfold localWeight cES
    apply (div_le_iff₀ hden).mpr
    linarith
  have h0 : 0 ≤ localWeight p := by
    unfold localWeight cES
    exact div_nonneg (by positivity) hden.le
  exact (pow_le_pow_left₀ h0 h 2).trans (by norm_num)

private theorem local_sq_small (p : ℕ) (hp : p.Prime) : (localWeight p)^2 ≤ 25 := by
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < (p:ℝ)-1 := by linarith
  have h : localWeight p ≤ (21:ℝ)/5 := by
    unfold localWeight cES
    apply (div_le_iff₀ hden).mpr
    linarith
  have h0 : 0 ≤ localWeight p := by
    unfold localWeight cES
    exact div_nonneg (by positivity) hden.le
  exact (pow_le_pow_left₀ h0 h 2).trans (by norm_num)

theorem weight_sq_le (n : ℕ) (hn : n ≠ 0) : weight n ^ 2 ≤ (5:ℝ)^17 * (tau 5 n:ℝ) := by
  classical
  let S := n.primeFactors
  let f (p : ℕ) : ℝ := if p < 17 then 5 else 1
  have hlocal (p : ℕ) (hp : p ∈ S) :
      localWeight p ^ 2 ≤ f p * (tau 5 (p^(n.factorization p)):ℝ) := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have he : 0 < n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using (show p ∈ n.primeFactors from hp)
      omega
    have h5 : (5:ℝ) ≤ tau 5 (p^(n.factorization p)) := by exact_mod_cast five_le_tau_prime_pow p _ hp' he
    by_cases h : p < 17
    · simp only [f,if_pos h]
      exact (local_sq_small p hp').trans (by linarith)
    · simp only [f,if_neg h,one_mul]
      exact (local_sq_large p (by omega)).trans h5
  have hsmall : (S.filter (fun p => p < 17)).card ≤ 17 := by
    have hs : S.filter (fun p => p < 17) ⊆ Finset.range 17 := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hs
  have hprod : (∏ p ∈ S, f p) ≤ (5:ℝ)^17 := by
    have he : (∏ p ∈ S, f p) = ∏ _p ∈ S.filter (fun p => p < 17), (5:ℝ) := by
      simp only [Finset.prod_filter,f]
    rw [he,Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) hsmall
  rw [weight_product n hn, pow_two, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ S, f p * (tau 5 (p^(n.factorization p)):ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp; exact mul_self_nonneg _
      · intro p hp; simpa only [pow_two] using hlocal p hp
    _ = (∏ p ∈ S, f p) * (tau 5 n:ℝ) := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← tau_factorization 5 n hn]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)

/-- The two harmonic moment estimates combine without square roots.
The scale L² balances L⁵ and L⁹. -/
theorem es_density_K7 : DensityBound esFamily cES 7 := by
  classical
  let D : ℝ := 5^17+1
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro B hB
  let S := ESCDepthStretched.witnessModuli B
  let L : ℝ := 1+Real.log (B:ℝ)
  let g (R : ℕ) := (R+1)/4
  let u (R : ℕ) := weight R
  let v (R : ℕ) : ℝ := tau 3 (g R)
  have hL : 0 < L := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega) : (1:ℝ) ≤ B)
    dsimp [L]; linarith
  have hS : S ⊆ Finset.Ioc 0 B := by
    intro R hR
    have hr := ESCDepthStretched.density_modulus_mem B R hR
    exact Finset.mem_Ioc.mpr ⟨hr.1,hr.2.1⟩
  have hS' : S ⊆ Finset.Icc 2 B := by
    intro R hR
    have hr := ESCDepthStretched.density_modulus_mem B R hR
    exact Finset.mem_Icc.mpr ⟨by omega,hr.2.1⟩
  have h5 : (∑ R ∈ S,u R ^ 2/(R:ℝ)) ≤ (5:ℝ)^17 * L^5 := by
    calc
      _ ≤ ∑ R ∈ S,(5:ℝ)^17 * harmonicTau 5 R := by
        apply Finset.sum_le_sum
        intro R hR
        have hr := ESCDepthStretched.density_modulus_mem B R hR
        have hh := weight_sq_le R hr.1.ne'
        change weight R^2/(R:ℝ) ≤ _
        change _ ≤ (5:ℝ)^17*((tau 5 R:ℝ)/(R:ℝ))
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hh (by positivity)
      _ = (5:ℝ)^17 * ∑ R ∈ S,harmonicTau 5 R := by rw [Finset.mul_sum]
      _ ≤ (5:ℝ)^17 * L^5 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => harmonicTau_nonneg 5 n)).trans
          (harmonicTau_sum 5 B (by omega))
  have hgmem (R : ℕ) (hR : R ∈ S) : g R ∈ Finset.Ioc 0 B := by
    have hr := ESCDepthStretched.density_modulus_mem B R hR
    apply Finset.mem_Ioc.mpr
    dsimp [g]; omega
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro a ha b hb he
    have ha' := ESCDepthStretched.density_modulus_mem B a ha
    have hb' := ESCDepthStretched.density_modulus_mem B b hb
    dsimp [g] at he
    omega
  have hsub : S.image g ⊆ Finset.Ioc 0 B := by
    intro n hn
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hn
    exact hgmem R hR
  have h9 : (∑ R ∈ S,v R^2/(R:ℝ)) ≤ L^9 := by
    calc
      _ ≤ ∑ R ∈ S,harmonicTau 9 (g R) := by
        apply Finset.sum_le_sum
        intro R hR
        have hr := ESCDepthStretched.density_modulus_mem B R hR
        have hg := (Finset.mem_Ioc.mp (hgmem R hR)).1
        have hle : g R ≤ R := by dsimp [g]; omega
        have hτ : (tau 3 (g R):ℝ)^2 ≤ tau 9 (g R) := by exact_mod_cast tau_three_sq (g R) hg.ne'
        change (tau 3 (g R):ℝ)^2/(R:ℝ) ≤ (tau 9 (g R):ℝ)/(g R:ℝ)
        exact (div_le_div_of_nonneg_right hτ (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hg) (by exact_mod_cast hle))
      _ = ∑ n ∈ S.image g,harmonicTau 9 n := (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ Finset.Ioc 0 B,harmonicTau 9 n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => harmonicTau_nonneg 9 n)
      _ ≤ L^9 := harmonicTau_sum 9 B (by omega)
  have hmix : 2*L^2*(∑ R ∈ S,u R*v R/(R:ℝ)) ≤ (5:ℝ)^17*L^9+L^9 := by
    calc
      _ = ∑ R ∈ S,2*L^2*(u R*v R/(R:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ R ∈ S,(L^4*(u R^2/(R:ℝ)) + v R^2/(R:ℝ)) := by
        apply Finset.sum_le_sum
        intro R hR
        have hscalar : 2*L^2*u R*v R ≤ L^4*u R^2+v R^2 := by
          nlinarith only [sq_nonneg (L^2*u R-v R)]
        calc
          _ = (2*L^2*u R*v R)/(R:ℝ) := by ring
          _ ≤ (L^4*u R^2+v R^2)/(R:ℝ) := div_le_div_of_nonneg_right hscalar (by positivity)
          _ = _ := by ring
      _ = L^4*(∑ R ∈ S,u R^2/(R:ℝ)) + ∑ R ∈ S,v R^2/(R:ℝ) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ L^4*((5:ℝ)^17*L^5)+L^9 := add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity)) h9
      _ = _ := by ring
  have hfinal : (∑ R ∈ S,u R*v R/(R:ℝ)) ≤ D*L^7 := by
    have hh : (∑ R ∈ S,u R*v R/(R:ℝ))*(2*L^2) ≤ (D*L^7)*(2*L^2) := by
      calc
        _ = 2*L^2*(∑ R ∈ S,u R*v R/(R:ℝ)) := by ring
        _ ≤ (5:ℝ)^17*L^9+L^9 := hmix
        _ = D*L^9 := by dsimp [D]; ring
        _ ≤ D*L^9*2 := by nlinarith only [show 0 ≤ D*L^9 by dsimp [D]; positivity]
        _ = D*L^7*(2*L^2) := by ring
    exact (mul_le_mul_iff_left₀ (show 0 < 2*L^2 by positivity)).mp hh
  have hzero (R : ℕ) (hR : R ∉ S) (hRB : R ∈ Finset.Icc 2 B) : esFamily R = ∅ := by
    have h4 : R % 4 ≠ 3 := by
      intro hh
      apply hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hRB).2; omega),hh⟩
    have he : ESCDepthStretched.witnessClasses R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact h4 (Finset.mem_filter.mp hr).2.1
    simp [esFamily,he]
  have hsum : density esFamily cES B = ∑ R ∈ S,
      cES^R.primeFactors.card * ((esFamily R).card:ℝ)/(R.totient:ℝ) := by
    unfold density
    symm
    apply Finset.sum_subset hS'
    intro R hRB hR
    rw [hzero R hR hRB]
    simp
  rw [hsum, show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ ∑ R ∈ S,u R*v R/(R:ℝ) := by
      apply Finset.sum_le_sum
      intro R hR
      have hr := ESCDepthStretched.density_modulus_mem B R hR
      have hr0 : (R:ℝ) ≠ 0 := by exact_mod_cast hr.1.ne'
      have hcard0 : (esFamily R).card ≤ (ESCDepthStretched.witnessClasses R).card := by
        unfold esFamily
        exact Finset.card_image_le
      have hcard : (esFamily R).card ≤ tau 3 (g R) :=
        hcard0.trans (witness_card_tau_three R)
      have hcard' : ((esFamily R).card:ℝ) ≤ v R := by
        dsimp [v]
        exact_mod_cast hcard
      calc
        _ ≤ cES^R.primeFactors.card * v R/(R.totient:ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hcard' (by unfold cES; positivity)
        _ = u R*v R/(R:ℝ) := by
          dsimp [u,weight]
          have hφ : (R.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr.1).ne'
          field_simp [hr0,hφ] <;> ring
    _ ≤ D*L^7 := hfinal

/-- Interpretation: every counted prime has no Type II witness below the
stretched cutoff, expressed with the original v7 Witness predicate. -/
theorem avoids_es_iff (B p : ℕ) : Avoids esFamily B p ↔ ESCDepthStretched.Good B p := by
  constructor
  · intro h R hRB hw
    have hR : 2 ≤ R := by have := hw.1; omega
    exact h R hR hRB ((mem_esFamily R p (by omega)).mpr hw)
  · intro h R hR hRB hm
    exact h R hRB ((mem_esFamily R p (by omega)).mp hm)

def esGoodPrimes (α : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X/2) X).filter (fun p => p.Prime ∧
    ESCDepthStretched.Good (ESCBudgetGrowth.bound α X) p)

theorem es_goodPrimes_eq (α : ℝ) (X : ℕ) :
    goodPrimes esFamily (ESCBudgetGrowth.bound α X) X = esGoodPrimes α X := by
  classical
  ext p
  simp only [goodPrimes, esGoodPrimes, Finset.mem_filter, avoids_es_iff]

#print axioms tau_prime_pow
#print axioms tau_three_sq
#print axioms harmonicTau_sum
#print axioms witness_card_tau_three
#print axioms weight_sq_le
#print axioms es_density_K7
end
end ESCDensityK7
