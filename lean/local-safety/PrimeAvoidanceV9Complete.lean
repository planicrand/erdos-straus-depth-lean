import PrimeAvoidanceV9Integrated
import PrimeAvoidanceV9Descent
import PrimeAvoidanceV9Encoder

/-! Complete v9: prove each finite library obligation before composing it
with the rankin density input and the analytic GRH argument. -/
namespace PrimeAvoidanceV9
open ESCDepthMain ESCDensityK7
noncomputable section

theorem complete_libraries : Libraries :=
  { descent := local_safety_descent_complete
    encoding := nested_crt_interval_encoding_complete
    lll := inflated_event_weighted_lll_from_library }

theorem local_safety_noncovering_complete
    (W : Family) (S : SafetyFamily) (η c K α : ℝ)
    (hGRH : DirichletGRH) (hη : 0 < η) (hc : 1/η < c)
    (hK : 0 ≤ K) (hα : 0 < α) (hα' : α < 1/(max K 1+2))
    (hSafe : LocalSafety S η) (hBarrier : SafetyBarrier W S)
    (hDensity : DensityBound W c K) : CountingConclusion W K α :=
  local_safety_noncovering complete_libraries W S η c K α
    hGRH hη hc hK hα hα' hSafe hBarrier hDensity

theorem es_counting_one_sixth_complete
    (hGRH : DirichletGRH) (α : ℝ) (hα : 0 < α) (hα' : α < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(6+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α)) ≤ (esGoodPrimes α X).card :=
  es_counting_one_sixth complete_libraries hGRH ESCShiftedRankin.shifted_mean α hα hα'

end
end PrimeAvoidanceV9
