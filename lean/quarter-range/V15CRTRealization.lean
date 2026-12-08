import V11ArithmeticReduction
import V15CRTLocal

namespace PrimeAvoidanceV11
open ESCDepthMain ESCDensityK7 PrimeCongruenceAvoidanceV8
noncomputable section

/-- Merge endpoint for the separate deterministic arithmetic branch. -/
theorem es_counting_one_quarter_mod840_of_deterministic_only
    (hGRH : DirichletGRH)
    (hDet : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → DeterministicArithmeticBounds (with840 esFamily) (3+ε))
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
          (((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card:ℝ) :=
  es_counting_one_quarter_mod840_of_arithmetic_only hGRH
    (fun ε he he1 => arithmeticBounds_of_deterministic (hDet ε he he1)) α hα hα'

end
end PrimeAvoidanceV11
