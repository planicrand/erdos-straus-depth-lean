import QuarterBarrier.Duality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace QuarterBarrier

/-- The explicit one-sided correction in Appendix A of v0.4. -/
noncomputable def correction (z a m : ℝ) : ℝ :=
  (1+z)*a^2 + (1+z⁻¹)*m*(1-a)^2

theorem correction_majorizes {z a m g : ℝ} (hz : 0 < z) (hm : 0 ≤ m)
    (hg : g = 0 ∨ g = 1) (hgm : g ≤ m) :
    g ≤ correction z a m := by
  have hz' : 0 < z⁻¹ := inv_pos.mpr hz
  rcases hg with rfl | rfl
  · unfold correction
    positivity
  · calc
      1 ≤ (1+z)*a^2 + (1+z⁻¹)*(1-a)^2 := by
        have h : (1+z)*a^2 + (1+z⁻¹)*(1-a)^2 - 1 =
            ((1+z)*a-1)^2 / z := by field_simp; ring
        linarith [show 0 ≤ ((1+z)*a-1)^2 / z by positivity]
      _ ≤ correction z a m := by
        unfold correction
        gcongr
        simpa using mul_le_mul_of_nonneg_left hgm (show 0 ≤ 1+z⁻¹ by positivity)

theorem correction_deficit {z a m g s : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hg : g = 0 ∨ g = 1) (hms : m ≤ s*g) :
    correction z a m - g ≤ 3*z + (1+z⁻¹)*(s+2)*(a-g)^2 := by
  have hzi : 0 < z⁻¹ := inv_pos.mpr hz
  have hcoef : 1+z ≤ (1+z⁻¹)*2 := by linarith
  rcases hg with rfl | rfl
  · have hm0 : m = 0 := by simp at hms; linarith
    simp only [correction, hm0, mul_zero, zero_mul, add_zero, sub_zero]
    have hh : (1+z)*a^2 ≤ (1+z⁻¹)*(s+2)*a^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine hcoef.trans ?_
      gcongr
      linarith
    linarith
  · have hsq : a^2 ≤ 1+z + (1+z⁻¹)*(a-1)^2 := by
      have he : 1+z + (1+z⁻¹)*(a-1)^2 - a^2 =
          (z-(a-1))^2 / z := by field_simp; ring
      linarith [show 0 ≤ (z-(a-1))^2 / z by positivity]
    have hh1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+z by positivity)
    have hh2 : (1+z⁻¹)*m*(1-a)^2 ≤ (1+z⁻¹)*s*(a-1)^2 := by
      rw [show (1-a)^2 = (a-1)^2 by ring]
      gcongr
      simpa using hms
    have hh3 : (1+z)*(1+z⁻¹)*(a-1)^2 ≤ 2*(1+z⁻¹)*(a-1)^2 := by
      gcongr; linarith
    have hzz : z^2 ≤ z := by
      nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
    unfold correction
    nlinarith

/-- If a low-cost approximant has the stipulated mean-square error then the
quadratic correction has the claimed pointwise order and mean-deficit bound. -/
theorem corrected_minorant {Ω : Type*} [Fintype Ω]
    (U A M G : Ω → ℝ) (hU : ∀ x, 0 ≤ U x) (hmass : ∑ x, U x = 1)
    (s ξ : ℝ) (hs : 0 ≤ s) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hg : ∀ x, G x = 0 ∨ G x = 1)
    (hm : ∀ x, 0 ≤ M x) (hgm : ∀ x, G x ≤ M x) (hsM : ∀ x, M x ≤ s*G x)
    (herr : integral U (fun x => (A x-G x)^2) ≤ ξ^2/(100*(s+2))) :
    let P := fun x => 1 - correction (ξ/4) (A x) (M x)
    (∀ x, P x ≤ 1-G x) ∧ integral U (fun x => (1-G x)-P x) ≤ ξ := by
  let z := ξ/4
  have hz : 0 < z := by positivity
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have hz1' : z ≤ 1/4 := by dsimp [z]; linarith
  refine ⟨fun x => sub_le_sub_left (correction_majorizes hz (hm x) (hg x) (hgm x)) 1, ?_⟩
  have hc : 0 ≤ (1+z⁻¹)*(s+2) := by positivity
  have hE : integral U (fun x => (1-G x)-(1-correction z (A x) (M x))) ≤
      3*z + ((1+z⁻¹)*(s+2)) * integral U (fun x => (A x-G x)^2) := by
    unfold integral
    calc
      _ ≤ ∑ x, U x * (3*z + (1+z⁻¹)*(s+2)*(A x-G x)^2) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hU x)
        have := correction_deficit (a := A x) hz hz1 hs (hm x) (hg x) (hsM x)
        linarith
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  refine hE.trans ?_
  have ht := mul_le_mul_of_nonneg_left herr hc
  have ht' : (1+z⁻¹)*(s+2)*(ξ^2/(100*(s+2))) = (ξ+4)*ξ/100 := by
    dsimp [z]
    field_simp
  rw [ht'] at ht
  have hxisq : ξ^2 ≤ ξ := by nlinarith [mul_nonneg hξ.le (sub_nonneg.mpr hξ1)]
  dsimp only [z] at ht ⊢
  nlinarith

#print axioms correction_majorizes
#print axioms corrected_minorant
end QuarterBarrier
