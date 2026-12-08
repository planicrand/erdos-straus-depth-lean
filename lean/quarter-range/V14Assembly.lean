import V14Harmonic

/-! Combine the four regions of the moment bound and establish the
divisor majorants for the crude estimates. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

theorem coveredEnvelope_mono (W : Family) (y : ℕ) (c : ℝ) {I J : Finset ℕ}
    (h : I ⊆ J) (hc : 0 ≤ c) (d : ℕ) :
    coveredEnvelope W y c I d ≤ coveredEnvelope W y c J d := by
  unfold coveredEnvelope
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun R _ _ => by
    split_ifs <;> first | exact rawEnvelope_nonneg W y c hc R | positivity)

theorem deterministicMoment_mono (W : Family) (B y k : ℕ) (c : ℝ)
    {I J : Finset ℕ} (h : I ⊆ J) (hc : 0 ≤ c) :
    deterministicMoment W B y c I k ≤ deterministicMoment W B y c J k := by
  unfold deterministicMoment
  apply Finset.sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (coveredEnvelope_nonneg W y c I d hc) (coveredEnvelope_mono W y c h hc d) k)
    (fiberKernel_nonneg d)

theorem coveredEnvelope_union_le (W : Family) (y : ℕ) (c : ℝ) (I J : Finset ℕ)
    (d : ℕ) (hc : 0 ≤ c) : coveredEnvelope W y c (I ∪ J) d ≤
      coveredEnvelope W y c I d + coveredEnvelope W y c J d := by
  classical
  let f (R : ℕ) : ℝ := if smallPart y R ∣ d then rawEnvelope W y c R else 0
  have hf (R : ℕ) : 0 ≤ f R := by
    dsimp [f]; split_ifs <;> first | exact rawEnvelope_nonneg W y c hc R | positivity
  change (∑ R ∈ I ∪ J,f R) ≤ (∑ R ∈ I,f R)+(∑ R ∈ J,f R)
  have h := Finset.sum_union_inter (s₁ := I) (s₂ := J) (f := f)
  linarith [Finset.sum_nonneg (s := I ∩ J) (fun R _ => hf R)]

/-- Four-region split for the actual deterministic moment. Overlap is
allowed, so no exact partition of the boundary shells is necessary. -/
theorem deterministicMoment_split_four (W : Family) (B y k : ℕ) (c : ℝ)
    (I I₁ I₂ I₃ I₄ : Finset ℕ) (hc : 0 ≤ c)
    (hcover : I ⊆ ((I₁ ∪ I₂) ∪ I₃) ∪ I₄) :
    deterministicMoment W B y c I k ≤ (4:ℝ)^k *
      (deterministicMoment W B y c I₁ k+deterministicMoment W B y c I₂ k+
       deterministicMoment W B y c I₃ k+deterministicMoment W B y c I₄ k) := by
  classical
  have h := deterministicMoment_mono W B y k c hcover hc
  apply h.trans
  unfold deterministicMoment
  calc
    _ ≤ ∑ d ∈ (fixedMod B y).divisors, fiberKernel d * (4:ℝ)^k *
        ((coveredEnvelope W y c I₁ d)^k+(coveredEnvelope W y c I₂ d)^k+
         (coveredEnvelope W y c I₃ d)^k+(coveredEnvelope W y c I₄ d)^k) := by
      apply Finset.sum_le_sum
      intro d _
      have h1 := coveredEnvelope_union_le W y c I₁ I₂ d hc
      have h2 := coveredEnvelope_union_le W y c (I₁ ∪ I₂) I₃ d hc
      have h3 := coveredEnvelope_union_le W y c ((I₁ ∪ I₂) ∪ I₃) I₄ d hc
      have hp := pow_le_pow_left₀ (coveredEnvelope_nonneg W y c _ d hc)
        (show coveredEnvelope W y c (((I₁ ∪ I₂) ∪ I₃) ∪ I₄) d ≤
          coveredEnvelope W y c I₁ d+coveredEnvelope W y c I₂ d+
          coveredEnvelope W y c I₃ d+coveredEnvelope W y c I₄ d by linarith) k
      have h4 := split_four_power (coveredEnvelope W y c I₁ d) (coveredEnvelope W y c I₂ d)
        (coveredEnvelope W y c I₃ d) (coveredEnvelope W y c I₄ d) k
        (coveredEnvelope_nonneg W y c I₁ d hc) (coveredEnvelope_nonneg W y c I₂ d hc)
        (coveredEnvelope_nonneg W y c I₃ d hc) (coveredEnvelope_nonneg W y c I₄ d hc)
      exact (mul_le_mul_of_nonneg_left (hp.trans h4) (fiberKernel_nonneg d)).trans_eq (by ring)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _; ring

theorem divisor_card_mono_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    a.divisors.card ≤ b.divisors.card := by
  apply Finset.card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans h,hb⟩

theorem two_pow_omega_le_tau (n : ℕ) (hn : n ≠ 0) :
    (2:ℝ)^n.primeFactors.card ≤ (n.divisors.card:ℝ) := by
  rw [Nat.card_divisors hn,Nat.cast_prod,← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro p _; norm_num
  · intro p hp
    have h : n.factorization p ≠ 0 := by
      simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
    push_cast
    exact_mod_cast (show 2 ≤ n.factorization p+1 by omega)

theorem marginalWeight_le (m s : ℕ) (hs : s ≠ 0) :
    marginalWeight m s ≤ (s.divisors.card:ℝ)^(m+2)/(s:ℝ) := by
  unfold marginalWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^s.primeFactors.card)
    (two_pow_omega_le_tau s hs) 2
  rw [pow_add]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (s.divisors.card:ℝ)^m by positivity)
  calc
    _ = ((2:ℝ)^s.primeFactors.card)^2*(s.divisors.card:ℝ)^m := by
      rw [← pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul]; congr 1 <;> ring
    _ ≤ _ := hh.trans_eq (by ring)

theorem rawBase_le_divisor (y R : ℕ) (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    rawBase y c R ≤ ((roughPart y R).divisors.card:ℝ)^4/(roughPart y R:ℝ) := by
  rw [rawBase,← ESCAffineRankin.firstWeight_div c (roughPart y R) (roughPart_pos y R)]
  exact div_le_div_of_nonneg_right
    (ESCAffineRankin.firstWeight_le_divisor_four c hc hc3 _ (roughPart_pos y R).ne') (by positivity)

/-- The one-dimensional crude weight, now without an Euler kernel or
small-part denominators. This works for any forbidden family W. -/
theorem crude_integrand_le (W : Family) (y k R : ℕ) (c : ℝ)
    (hc : 1 < c) (hc3 : c ≤ 3) (hR : R ≠ 0) :
    marginalWeight (k-1) (smallPart y R)*rawBase y c R*((W R).card:ℝ)^k ≤
      (R.divisors.card:ℝ)^(k-1+2+4)*((W R).card:ℝ)^k/(R:ℝ) := by
  let s := smallPart y R
  let r := roughPart y R
  have hs := smallPart_pos y R
  have hr := roughPart_pos y R
  have hprod : s*r = R := smallPart_mul_roughPart y R hR
  have hsτ : (s.divisors.card:ℝ) ≤ R.divisors.card := by
    exact_mod_cast divisor_card_mono_dvd (smallPart_dvd y R hR) hR
  have hrτ : (r.divisors.card:ℝ) ≤ R.divisors.card := by
    exact_mod_cast divisor_card_mono_dvd (roughPart_dvd y R hR) hR
  have hs' := (marginalWeight_le (k-1) s hs.ne').trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsτ _) (by positivity))
  have hr' := (rawBase_le_divisor y R c hc hc3).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrτ _) (by positivity))
  have hr0 := rawBase_nonneg y c (by linarith) R
  calc
    _ ≤ ((R.divisors.card:ℝ)^(k-1+2)/(s:ℝ)*((R.divisors.card:ℝ)^4/(r:ℝ)))*((W R).card:ℝ)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul hs' hr' hr0 (by positivity)) (by positivity)
    _ = _ := by
      rw [div_mul_div_comm,← pow_add,← Nat.cast_mul,hprod]
      ring

/-- A purely finite Cauchy-Schwarz inequality in the harmonic measure.
Combined with large_smallPart_harmonic it controls the exceptional region. -/
theorem harmonic_cauchy (I : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ I, 0 ≤ f n) :
    (∑ n ∈ I,f n/(n:ℝ))^2 ≤
      (∑ n ∈ I,(n:ℝ)⁻¹)*(∑ n ∈ I,(f n)^2/(n:ℝ)) := by
  have h := weighted_power_bound_finset I 2 (by norm_num) (fun n => (n:ℝ)⁻¹) f
    (fun _ _ => by positivity) hf
  simpa only [show (2:ℕ)-1=1 by decide,pow_one,div_eq_mul_inv,mul_comm] using h

end
end PrimeAvoidanceV11
