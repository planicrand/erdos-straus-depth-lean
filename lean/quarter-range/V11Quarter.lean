import V11ArithmeticSpec
import ESCDensityShifted

/-! Counting reduction from arithmetic moments and exact CRT realization.
    The transfer to primes uses the weighted-CRT analytic endpoint. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open Filter ESCDepthStretched ESCDepthMain PrimeCongruenceAvoidanceV8
open V10ExactModel V10CharacterMoment ESCDensityK7 ESCDensityShifted
noncomputable section

/-- Add exactly the requirement p=1 mod 840 as a forbidden family. This is
    needed because V10.CountingConclusion itself is unrestricted. The use
    of range/image avoids requiring a Fintype instance for ZMod 0. -/
def with840 (W : Family) (R : ℕ) : Finset (ZMod R) :=
  if R = 840 then W R ∪
    ((Finset.range 840).filter (fun a => a ≠ 1)).image (fun a : ℕ => (a : ZMod R))
  else W R

theorem avoids_of_with840 {W : Family} {B p : ℕ}
    (h : Avoids (with840 W) B p) : Avoids W B p := by
  classical
  intro R hR hRB hw
  apply h R hR hRB
  by_cases he : R = 840
  · simp only [with840, if_pos he, Finset.mem_union]
    exact Or.inl hw
  · simpa only [with840, if_neg he] using hw

theorem mod840_of_avoids {W : Family} {B p : ℕ} (hB : 840 ≤ B)
    (h : Avoids (with840 W) B p) : p % 840 = 1 := by
  classical
  by_contra hn
  apply h 840 (by norm_num) hB
  simp only [with840, ite_true, Finset.mem_union]
  right
  apply Finset.mem_image.mpr
  refine ⟨p % 840, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.mod_lt p (by norm_num)), hn⟩, ?_⟩
  exact ZMod.natCast_mod p 840

theorem goodPrimes_with840_subset (W : Family) {B X : ℕ} (hB : 840 ≤ B) :
    goodPrimes (with840 W) B X ⊆
      (goodPrimes W B X).filter (fun p => p % 840 = 1) := by
  classical
  intro p hp
  obtain ⟨hmem,hprime,havoid⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨hmem,hprime,avoids_of_with840 havoid⟩, mod840_of_avoids hB havoid⟩

/-- Numeric choice of epsilon; no endpoint claim. -/
theorem quarter_margin (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) := by
  let ε := (1-4*α)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 := by dsimp [ε]; linarith
  refine ⟨ε,he,he1,?_⟩
  apply (lt_div_iff₀ (show 0 < 4+ε by linarith)).mpr
  have hp : α*ε ≤ ε := by
    simpa using mul_le_mul_of_nonneg_right (show α ≤ 1 by linarith) he.le
  have hh : 4*α+ε < 1 := by dsimp [ε]; linarith
  nlinarith only [hp,hh]

/-- Main general result after the finite arithmetic moment input. -/
theorem counting_of_moments (W : Family) (K α : ℝ)
    (hGRH : DirichletGRH) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 1+1)) (h : MomentProducer W K) :
    PrimeAvoidanceV10.CountingConclusion W K α :=
  PrimeAvoidanceV10.from_exact_producer W K α hGRH hK hα hα'
    (exact_producer_of_moments h)

/-- The restricted prime count is deduced from the actual V10 endpoint
    applied to the augmented family, not silently inferred from its model. -/
theorem counting_mod840_of_moments (W : Family) (K α : ℝ)
    (hGRH : DirichletGRH) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 1+1)) (h : MomentProducer (with840 W) K) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+1)*α)) ≤
      (((goodPrimes W (ESCBudgetGrowth.bound α X) X).filter
        (fun p => p % 840 = 1)).card : ℝ) := by
  classical
  have hα1 : α < 1 := by
    have hd : 1 ≤ max K 1 + 1 := by linarith [le_max_right K (1:ℝ)]
    have hp := (lt_div_iff₀ (show 0 < max K 1+1 by linarith)).mp hα'
    nlinarith [mul_le_mul_of_nonneg_left hd hα.le]
  obtain ⟨C,hC,X₀,hX₀⟩ := counting_of_moments (with840 W) K α hGRH hK hα hα' h
  have hb : ∀ᶠ X : ℕ in atTop, 840 ≤ ESCBudgetGrowth.bound α X := by
    filter_upwards [ESCBudgetGrowth.params_eventually α hα hα1] with X hp
    obtain ⟨_,hB,_,_,_,_⟩ := hp
    exact hB
  obtain ⟨X₁,hX₁⟩ := eventually_atTop.mp hb
  refine ⟨C,hC,max X₀ X₁,?_⟩
  intro X hX
  have h0 := hX₀ X ((le_max_left X₀ X₁).trans hX)
  have h1 := hX₁ X ((le_max_right X₀ X₁).trans hX)
  exact h0.trans (by exact_mod_cast Finset.card_le_card (goodPrimes_with840_subset W h1))

/-- Quarter-range theorem with explicit raw arithmetic and CRT-realization
    obligations. This is NOT the GRH-only theorem until both are discharged. -/
theorem es_counting_one_quarter_mod840_of_inputs
    (hGRH : DirichletGRH)
    (hArithmetic : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ArithmeticBounds (with840 esFamily) (3+ε))
    (hCRT : CRTRealization (with840 esFamily))
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
        (((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card : ℝ) := by
  classical
  obtain ⟨ε,he,he1,ha⟩ := quarter_margin α hα hα'
  have hm := moment_producer_of_arithmetic (hArithmetic ε he he1) hCRT
  have hαmax : α < 1/(max (3+ε) 1+1) := by
    rw [max_eq_left (by linarith : (1:ℝ) ≤ 3+ε), show 3+ε+1=4+ε by ring]
    exact ha
  have h := counting_mod840_of_moments esFamily (3+ε) α hGRH
    (by linarith) hα hαmax hm
  refine ⟨ε,he,he1,ha,?_⟩
  simpa only [show (3+ε)+1=4+ε by ring,es_goodPrimes_eq] using h

end
end PrimeAvoidanceV11
