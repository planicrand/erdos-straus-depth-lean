import PrimeAvoidanceV9ES
import PrimeAvoidanceV9Library
import PrimeAvoidanceV9StateBridge
import PrimeAvoidanceV9DyadicBridge
import ESCShiftedRankinMain

/-! Integrated conditional entry points. The library discharges LLL and the
Rankin proof discharges the shifted mean. Exact CRT descent and complete
compressed CNF construction are still arguments, not hidden axioms. -/
namespace PrimeAvoidanceV9
open ESCDepthMain ESCDensityK7
noncomputable section

theorem local_safety_noncovering_with_adapters
    (desc : WeightedLocalSafetyDescent) (enc : NestedCRTIntervalEncoding)
    (W : Family) (S : SafetyFamily) (η c K α : ℝ)
    (hGRH : DirichletGRH) (hη : 0 < η) (hc : 1/η < c)
    (hK : 0 ≤ K) (hα : 0 < α) (hα' : α < 1/(max K 1+2))
    (hSafe : LocalSafety S η) (hBarrier : SafetyBarrier W S)
    (hDensity : DensityBound W c K) : CountingConclusion W K α :=
  local_safety_noncovering (libraries_with_verified_lll desc enc)
    W S η c K α hGRH hη hc hK hα hα' hSafe hBarrier hDensity

theorem es_counting_one_sixth_with_adapters
    (desc : WeightedLocalSafetyDescent) (enc : NestedCRTIntervalEncoding)
    (hGRH : DirichletGRH) (α : ℝ) (hα : 0 < α) (hα' : α < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(6+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α)) ≤ (esGoodPrimes α X).card :=
  es_counting_one_sixth (libraries_with_verified_lll desc enc)
    hGRH ESCShiftedRankin.shifted_mean α hα hα'

end
end PrimeAvoidanceV9
