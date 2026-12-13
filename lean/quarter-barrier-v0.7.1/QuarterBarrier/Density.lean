import QuarterBarrier.Construction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace QuarterBarrier
open Construction

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

/-- Conditional CRT avoidance of the independent subfamily factorizes exactly. -/
theorem independent_density (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool)
    (hmass : ∀ i, ∑ x, u i x = 1) :
    integral (fun x => ∏ i, u i (x i)) (allGood bad) =
      ∏ i, (1 - ∑ x, if bad i x then u i x else 0) := by
  unfold integral
  have hfac (x : ∀ i, X i) : (∏ i, u i (x i)) * allGood bad x =
      ∏ i, (if bad i (x i) then 0 else u i (x i)) := by
    by_cases h : badPattern bad x = ∅
    · have hb (i : I) : bad i (x i) ≠ true := by
        intro hi
        have hm : i ∈ badPattern bad x := by simp [badPattern, hi]
        rw [h] at hm
        simp at hm
      simp [allGood, h, hb]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have hh : bad i (x i) = true := (Finset.mem_filter.mp hi).2
      have hz : (if bad i (x i) then (0:ℝ) else u i (x i)) = 0 := by simp [hh]
      rw [Finset.prod_eq_zero (f := fun j => if bad j (x j) then (0:ℝ) else u j (x j)) (Finset.mem_univ i) hz]
      simp [allGood, h]
  simp only [hfac]
  rw [← Fintype.prod_sum (fun i x => if bad i x then (0:ℝ) else u i x)]
  apply Finset.prod_congr rfl
  intro i _
  have hp (x : X i) : (if bad i x then 0 else u i x) =
      u i x - if bad i x then u i x else 0 := by
    cases bad i x <;> simp
  simp only [hp, Finset.sum_sub_distrib, hmass]

/-- The exponential density upper bound from the independent family,
without any independence assertion about the actual primes. -/
theorem density_upper_from_independence (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (F : (∀ i, X i) → ℝ) (hF : ∀ x, F x ≤ allGood bad x) (m : ℝ)
    (hM : m ≤ ∑ i, ∑ x, if bad i x then u i x else 0) :
    integral (fun x => ∏ i, u i (x i)) F ≤ Real.exp (-m) := by
  let p : I → ℝ := fun i => ∑ x, if bad i x then u i x else 0
  have hp (i : I) : p i ≤ 1 := by
    rw [← hmass i]
    exact Finset.sum_le_sum (fun x _ => by split <;> simp [hu])
  calc
    _ ≤ integral (fun x => ∏ i, u i (x i)) (allGood bad) := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hF x)
        (Finset.prod_nonneg fun i _ => hu i (x i))
    _ = ∏ i, (1 - p i) := independent_density u bad hmass
    _ ≤ ∏ i, Real.exp (-p i) := by
      apply Finset.prod_le_prod₀
      · exact fun i _ => sub_nonneg.mpr (hp i)
      · intro i _
        linarith [Real.add_one_le_exp (-p i)]
    _ = Real.exp (-∑ i, p i) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hM)

#print axioms density_upper_from_independence
end QuarterBarrier
