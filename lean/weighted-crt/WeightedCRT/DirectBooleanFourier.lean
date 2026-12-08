import WeightedCRT.HeterogeneousRestrictionFourier

/-! Weighted Boolean Fourier concentration directly from heterogeneous switching. -/
namespace WeightedCRT.DirectFourier
open scoped BigOperators
open BooleanAnalysis SwitchingLemma RestrictionFourier
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ}

/-- Sum the coordinatewise second-moment identity over large restricted supports. -/
theorem heterogeneous_tail_identity (p : Fin n → ℝ) (f : BooleanFunc n) (t : ℕ) :
    (∑ r : Restriction n, restrictionMass p r * ∑ S : Finset (Fin n),
      if t ≤ S.card then fourierCoeff (restrictBF f r) S ^ 2 else 0) =
    ∑ U : Finset (Fin n), (fourierCoeff f U)^2 * thinHigh p U t := by
  classical
  let I := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => t ≤ S.card)
  calc
    _ = ∑ S ∈ I, ∑ r : Restriction n, restrictionMass p r * fourierCoeff (restrictBF f r) S ^ 2 := by
      have he (r : Restriction n) : (∑ S : Finset (Fin n),
          if t ≤ S.card then fourierCoeff (restrictBF f r) S ^ 2 else 0) =
          ∑ S ∈ I, fourierCoeff (restrictBF f r) S ^ 2 := by
        simp [I, Finset.sum_filter]
      simp_rw [he, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ S ∈ I, ∑ U : Finset (Fin n),
          if S ⊆ U then thinMass p U S * fourierCoeff f U ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      exact heterogeneous_coeff_sq p f S
    _ = ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * thinHigh p U t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      rw [← Finset.sum_filter]
      have he : I.filter (fun S => S ⊆ U) = U.powerset.filter (fun S => t ≤ S.card) := by
        ext S; simp [I, and_comm]
      rw [he, thinHigh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _; ring

/-- A sign-valued Boolean function's restricted Fourier tail is bounded by the
indicator that its minimum decision tree has depth at least t. -/
theorem restricted_tail_le (g : (Fin n → Bool) → Bool) (r : Restriction n) (t : ℕ) :
    (∑ S : Finset (Fin n), if t ≤ S.card then
        fourierCoeff (restrictBF (fun x => boolToSign (g x)) r) S ^ 2 else 0) ≤
        if t ≤ dtDepth (restrictFn g r) then (1:ℝ) else 0 := by
  split_ifs with hdt
  · calc
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff (restrictBF (fun x => boolToSign (g x)) r) S ^ 2 := by
        apply Finset.sum_le_sum
        intro S _; split_ifs
        · exact le_rfl
        · positivity
      _ = 1 := by
        rw [restrictBF_boolToSign]
        apply parseval_pm_one
        intro x
        cases h : restrictFn g r x <;> simp [boolToSign, h]
  · apply le_of_eq
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : t ≤ S.card
    · rw [if_pos hS]
      have hz : fourierCoeff (restrictBF (fun x => boolToSign (g x)) r) S = 0 := by
        by_contra hn
        rw [restrictBF_boolToSign] at hn
        have h := DecisionTree.degree_le_dtDepth (restrictFn g r) S hn
        omega
      rw [hz]; norm_num
    · rw [if_neg hS]

/-- Weighted Boolean tail without any parity/ordinary LMN hypothesis.
The coordinate cap only concerns the actual restriction probabilities. -/
theorem weighted_boolean_direct (F : _root_.DNF n) (w : Fin n → ℝ) (W : ℝ) (t : ℕ)
    (hW : 0 < W) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W)
    (hwidth : ∀ C ∈ F.terms, (∑ i ∈ DirectSwitching.termVars C, w i) ≤ W)
    (hnd : ∀ C ∈ F.terms, ∀ a ∈ C, ∀ b ∈ C, a.var=b.var → a=b) :
    (∑ U : Finset (Fin n), if 200*W*((t:ℝ)+1) < ∑ i ∈ U, w i
      then (fourierCoeff (fun x => boolToSign (F.eval x)) U)^2 else 0) ≤ 2*(1/2:ℝ)^t := by
  classical
  let p : Fin n → ℝ := fun i => w i/(100*W)
  let f : BooleanFunc n := fun x => boolToSign (F.eval x)
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100 := by
    intro i
    constructor
    · exact div_nonneg (hw i).1 (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 100*W)).2
      linarith [(hw i).2]
  have hp1 (i : Fin n) : p i ≤ 1 := by linarith [(hp i).2]
  have hwidth' : ∀ C ∈ F.terms, (∑ i ∈ DirectSwitching.termVars C, p i) ≤ 1/100 := by
    intro C hC
    change (∑ i ∈ DirectSwitching.termVars C, w i/(100*W)) ≤ _
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (by positivity : 0 < 100*W)).2
    linarith [hwidth C hC]
  have hthin : (∑ U : Finset (Fin n), (fourierCoeff f U)^2 * thinHigh p U t) ≤ (1/2:ℝ)^t := by
    rw [← heterogeneous_tail_identity p f t]
    calc
      _ ≤ ∑ r : Restriction n, restrictionMass p r *
          (if t ≤ dtDepth (restrictFn F.eval r) then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left (restricted_tail_le F.eval r t)
          (restrictionMass_nonneg p (fun i => (hp i).1) hp1 r)
      _ = ∑ r ∈ (Finset.univ : Finset (Restriction n)).filter
          (fun r => t ≤ dtDepth (restrictFn F.eval r)), restrictionMass p r := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _; split_ifs <;> ring
      _ ≤ _ := DirectSwitching.weighted_switching F p t hp hwidth' hnd
  have h := weightedTail_of_thinning (Finset.univ : Finset (Finset (Fin n))) id
    (fun U => (fourierCoeff f U)^2) p w (200*W*((t:ℝ)+1)) ((1/2:ℝ)^t) t
    (fun i => (hp i).1) hp1 (fun U _ => sq_nonneg _) (by
      intro U _ hU
      change 200*W*((t:ℝ)+1) < ∑ i ∈ U, w i at hU
      change 2*((t:ℝ)+1) ≤ ∑ i ∈ U, w i/(100*W)
      rw [← Finset.sum_div]
      apply (le_div_iff₀ (by positivity : 0 < 100*W)).2
      nlinarith) (by simpa using hthin)
  simpa [Finset.sum_filter, f] using h

end
end WeightedCRT.DirectFourier
