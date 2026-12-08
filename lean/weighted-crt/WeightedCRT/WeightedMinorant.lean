import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A one-sided approximation theorem for a union of finite events.
The proof uses only finite sums and squares; no uniform approximation or
hypercontractivity hypothesis is required. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

namespace Minorant
variable {Ω J : Type*}

def upper (s : Finset J) (C : J → Ω → ℝ) (P : Ω → ℝ) (z : ℝ) (x : Ω) : ℝ :=
  (1+z)*(P x)^2 + (1+z⁻¹)*(∑ j ∈ s, C j x)*(1-P x)^2

def lower (s : Finset J) (C : J → Ω → ℝ) (P : Ω → ℝ) (z : ℝ) : Ω → ℝ :=
  fun x => 1-upper s C P z x

/-- The union indicator, with actual Boolean-valued event indicators. -/
def IsUnion (s : Finset J) (C : J → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  (∀ x, g x = 0 ∨ g x = 1) ∧
  (∀ j ∈ s, ∀ x, C j x = 0 ∨ C j x = 1) ∧
  (∀ x, g x = 1 ↔ ∃ j ∈ s, C j x = 1)

private theorem indicators_nonneg (s : Finset J) (C : J → Ω → ℝ) (g : Ω → ℝ)
    (h : IsUnion s C g) (x : Ω) (j : J) (hj : j ∈ s) : 0 ≤ C j x := by
  rcases h.2.1 j hj x with h0 | h1
  · rw [h0] <;> norm_num
  · rw [h1] <;> norm_num

private theorem indicators_sum_le (s : Finset J) (C : J → Ω → ℝ) (g : Ω → ℝ)
    (h : IsUnion s C g) (x : Ω) : (∑ j ∈ s, C j x) ≤ (s.card:ℝ) := by
  calc
    _ ≤ ∑ _j ∈ s, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rcases h.2.1 j hj x with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]
    _ = _ := by simp

private theorem indicators_sum_zero (s : Finset J) (C : J → Ω → ℝ) (g : Ω → ℝ)
    (h : IsUnion s C g) (x : Ω) (hg : g x = 0) : (∑ j ∈ s, C j x) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rcases h.2.1 j hj x with h0 | h1
  · exact h0
  · have he := (h.2.2 x).2 ⟨j,hj,h1⟩
    rw [hg] at he
    norm_num at he

theorem upper_ge_union (s : Finset J) (C : J → Ω → ℝ) (g P : Ω → ℝ)
    (h : IsUnion s C g) (z : ℝ) (hz : 0 < z) (x : Ω) : g x ≤ upper s C P z x := by
  have hn : 0 ≤ ∑ j ∈ s, C j x := Finset.sum_nonneg (fun j hj => indicators_nonneg s C g h x j hj)
  have hz' : 0 ≤ 1+z⁻¹ := by positivity
  rcases h.1 x with hg | hg
  · rw [hg]
    unfold upper
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hz' hn) (sq_nonneg _))
  · obtain ⟨j,hj,hj1⟩ := (h.2.2 x).1 hg
    have hs : 1 ≤ ∑ i ∈ s, C i x := by
      rw [← hj1]
      exact Finset.single_le_sum (fun i hi => indicators_nonneg s C g h x i hi) hj
    have hq : 1 ≤ (1+z)*(P x)^2+(1+z⁻¹)*(1-P x)^2 := by
      have he : z*((1+z)*(P x)^2+(1+z⁻¹)*(1-P x)^2-1) = ((1+z)*P x-1)^2 := by
        field_simp [hz.ne'] <;> ring
      have hnon : 0 ≤ z*((1+z)*(P x)^2+(1+z⁻¹)*(1-P x)^2-1) := he.symm ▸ sq_nonneg _
      have hh : 0 ≤ (1+z)*(P x)^2+(1+z⁻¹)*(1-P x)^2-1 := by
        by_contra! hneg
        exact (not_lt_of_ge hnon) (mul_neg_of_pos_of_neg hz hneg)
      linarith
    rw [hg]
    refine hq.trans ?_
    unfold upper
    apply add_le_add_right
    calc
      _ = (1+z⁻¹)*1*(1-P x)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hz') (sq_nonneg _)

/-- Young's inequality, expressed without square roots. -/
private theorem young_square (p g z : ℝ) (hz : 0 < z) :
    p^2 ≤ (1+z)*g^2+(1+z⁻¹)*(p-g)^2 := by
  have he : z*((1+z)*g^2+(1+z⁻¹)*(p-g)^2-p^2) = (z*g-(p-g))^2 := by
    field_simp [hz.ne'] <;> ring
  have hn : 0 ≤ z*((1+z)*g^2+(1+z⁻¹)*(p-g)^2-p^2) := he.symm ▸ sq_nonneg _
  have hh : 0 ≤ (1+z)*g^2+(1+z⁻¹)*(p-g)^2-p^2 := by
    by_contra! hneg
    exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hz hneg)
  linarith

/-- Pointwise error estimate; summing gives a quantitative minorant. -/
theorem upper_gap_le (s : Finset J) (C : J → Ω → ℝ) (g P : Ω → ℝ)
    (h : IsUnion s C g) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (x : Ω) :
    upper s C P z x-g x ≤ 3*z+(1+z⁻¹)*((s.card:ℝ)+2)*(P x-g x)^2 := by
  have hz' : 0 ≤ 1+z⁻¹ := by positivity
  have hg2 : (g x)^2 = g x := by rcases h.1 x with hh | hh <;> rw [hh] <;> norm_num
  have hg1 : g x ≤ 1 := by rcases h.1 x with hh | hh <;> rw [hh] <;> norm_num
  have hA : (1+z)*(P x)^2-g x ≤ 3*z+2*(1+z⁻¹)*(P x-g x)^2 := by
    have hy := mul_le_mul_of_nonneg_left (young_square (P x) (g x) z hz) (show 0 ≤ 1+z by positivity)
    rw [hg2] at hy
    have hz2 : z^2 ≤ z := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
    have hb : (1+z)^2-1 ≤ 3*z := by nlinarith
    have hnon : 0 ≤ (1+z)^2-1 := by nlinarith [sq_nonneg z]
    have hg' := mul_le_mul_of_nonneg_left hg1 hnon
    have hc := mul_le_mul_of_nonneg_right (show 1+z ≤ 2 by linarith)
      (mul_nonneg hz' (sq_nonneg (P x-g x)))
    calc
      _ ≤ ((1+z)^2-1)*g x+(1+z)*((1+z⁻¹)*(P x-g x)^2) := by
        linarith only [hy, show (1+z)*((1+z)*g x+(1+z⁻¹)*(P x-g x)^2)-g x =
          ((1+z)^2-1)*g x+(1+z)*((1+z⁻¹)*(P x-g x)^2) by ring]
      _ ≤ 3*z+2*(1+z⁻¹)*(P x-g x)^2 := by
        calc
          _ ≤ ((1+z)^2-1)+2*((1+z⁻¹)*(P x-g x)^2) := add_le_add (by simpa using hg') hc
          _ ≤ _ := by linarith only [hb, show 2*((1+z⁻¹)*(P x-g x)^2)=2*(1+z⁻¹)*(P x-g x)^2 by ring]
  have hB : (1+z⁻¹)*(∑ j ∈ s, C j x)*(1-P x)^2 ≤
      (1+z⁻¹)*(s.card:ℝ)*(P x-g x)^2 := by
    rcases h.1 x with hg | hg
    · rw [indicators_sum_zero s C g h x hg, mul_zero, zero_mul]
      positivity
    · rw [hg]
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (indicators_sum_le s C g h x) hz') (sq_nonneg (1-P x))
      convert hh using 1 <;> ring
  unfold upper
  calc
    _ = ((1+z)*(P x)^2-g x)+(1+z⁻¹)*(∑ j ∈ s, C j x)*(1-P x)^2 := by ring
    _ ≤ (3*z+2*(1+z⁻¹)*(P x-g x)^2)+(1+z⁻¹)*(s.card:ℝ)*(P x-g x)^2 := add_le_add hA hB
    _ = _ := by ring

/-- Independent L2-to-pointwise-minorant theorem, with explicit error budget. -/
theorem lower_sandwich {Ω : Type*} [Fintype Ω] (s : Finset J) (C : J → Ω → ℝ)
    (g P μ : Ω → ℝ) (h : IsUnion s C g)
    (hμ : ∀ x, 0 ≤ μ x) (hn : (∑ x, μ x)=1)
    (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1)
    (herr : (∑ x, μ x*(P x-g x)^2) ≤ ε^2/(100*((s.card:ℝ)+2))) :
    (∀ x, lower s C P (ε/4) x ≤ 1-g x) ∧
      (∑ x, μ x*((1-g x)-lower s C P (ε/4) x)) ≤ ε := by
  classical
  let z : ℝ := ε/4
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  refine ⟨fun x => ?_,?_⟩
  · unfold lower
    linarith [upper_ge_union s C g P h (ε/4) (by positivity) x]
  · change (∑ x, μ x*((1-g x)-lower s C P z x)) ≤ ε
    have hs : 0 < (s.card:ℝ)+2 := by positivity
    have hcoef : 0 ≤ (1+z⁻¹)*((s.card:ℝ)+2) := by positivity
    calc
      _ ≤ ∑ x, μ x*(3*z+(1+z⁻¹)*((s.card:ℝ)+2)*(P x-g x)^2) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hμ x)
        unfold lower
        linarith [upper_gap_le s C g P h z hz hz1 x]
      _ = 3*z+(1+z⁻¹)*((s.card:ℝ)+2)*(∑ x, μ x*(P x-g x)^2) := by
        calc
          _ = (∑ x, μ x)*(3*z)+(1+z⁻¹)*((s.card:ℝ)+2)*(∑ x, μ x*(P x-g x)^2) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _; ring
          _ = _ := by rw [hn,one_mul]
      _ ≤ 3*z+(1+z⁻¹)*((s.card:ℝ)+2)*(ε^2/(100*((s.card:ℝ)+2))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left herr hcoef) _
      _ = 3*ε/4+(ε^2+4*ε)/100 := by
        dsimp [z]
        field_simp [he.ne',hs.ne'] <;> ring
      _ ≤ ε := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]

end Minorant
end
end WeightedCRT
