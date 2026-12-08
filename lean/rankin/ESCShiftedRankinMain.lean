import ESCShiftedRankinComplete
import ESCRankinPrimeEstimates

/-! Final connection to the two explicit prime estimates. Neither
RankinCoverInput nor ShiftedMeanInput is assumed by the final theorem. -/
namespace ESCShiftedRankin
open ESCDensityShifted ESCDepthMain ESCDensityK7 ESCShiftedSieveBridge
noncomputable section

theorem prime_log_bound : PrimeLogBound := by
  intro N hN
  exact ESCRankinPrimeEstimates.sum_prime_log_div_le hN

theorem weak_mertens_bound : WeakMertensProductInput := by
  refine ⟨Real.exp 6,Real.exp_pos _,?_⟩
  intro N hN
  simpa only [mertensProduct,ESCRankinPrimeEstimates.eulerProduct,Real.rpow_neg_one] using
    (ESCRankinPrimeEstimates.eulerProduct_one_le (N:=N) hN)

theorem rankin_cover : RankinCoverInput :=
  rankin_cover_from_prime_bounds weak_mertens_bound prime_log_bound

theorem shifted_mean : ShiftedMeanInput := shifted_mean_from_rankin_cover rankin_cover

/-- Dirichlet GRH is the only explicit analytical hypothesis. -/
theorem es_stretched_counting_one_seventh_rankin (hGRH : DirichletGRH)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ α < 1/(7+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((6+ε)*α)) ≤ (esGoodPrimes α X).card :=
  es_stretched_counting_one_seventh hGRH shifted_mean α hα hα'

/-- Within 1 mod 840, Dirichlet GRH is the only analytic hypothesis. -/
theorem es_stretched_counting_one_seventh_rankin_mod840 (hGRH : DirichletGRH)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ α < 1/(7+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((6+ε)*α)) ≤ (esGoodPrimesMod840 α X).card :=
  es_stretched_counting_one_seventh_mod840 hGRH shifted_mean α hα hα'

#print axioms rankin_cover
#print axioms shifted_mean
#print axioms es_stretched_counting_one_seventh_rankin
#print axioms es_stretched_counting_one_seventh_rankin_mod840
end
end ESCShiftedRankin
