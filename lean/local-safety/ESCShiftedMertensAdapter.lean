import ESCShiftedSieveBridge
import LongGapsBetweenPrimes

/-! Adapter to the Apache-2.0 public source at
https://github.com/openai/LongGapsBetweenPrimes/tree/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b
Its original toolchain is Lean 4.33.0; this adapter and its upstream source
must be checked on the v8 toolchain before being used as verified. -/
namespace ESCShiftedSieveBridge
open ESCDensityShifted ESCDepthMain ESCDensityK7
noncomputable section

theorem weak_mertens_product : WeakMertensProductInput := by
  refine ⟨Real.exp 6, Real.exp_pos _, ?_⟩
  intro x hx
  simpa only [mertensProduct, LongGapsBetweenPrimes.eulerProduct, Real.rpow_neg_one] using
    (LongGapsBetweenPrimes.eulerProduct_one_le (N := x) hx)

/-- Only the localized sieve bound remains as an explicit argument. -/
theorem shifted_mean_of_local_sieve (hS : ShiftedSieveInput) : ShiftedMeanInput :=
  shifted_mean_from_sieve hS weak_mertens_product

/-- The 1/7 conclusion with the remaining analytic input exposed. -/
theorem es_counting_from_local_sieve (hGRH : DirichletGRH) (hS : ShiftedSieveInput)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ α < 1/(7+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((6+ε)*α)) ≤ (esGoodPrimes α X).card :=
  es_stretched_counting_one_seventh hGRH (shifted_mean_of_local_sieve hS) α hα hα'

#print axioms es_counting_from_local_sieve
#print axioms weak_mertens_product
#print axioms shifted_mean_of_local_sieve
end
end ESCShiftedSieveBridge
