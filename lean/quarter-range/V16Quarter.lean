import V15DeterministicComplete
import V15CRTRealization

/-! Quarter-range counting theorem. The moment bounds and exact CRT
    realization are both proved before the Dirichlet GRH transfer. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open ESCDepthMain ESCDepthStretched ESCDensityK7
open PrimeCongruenceAvoidanceV8
noncomputable section
set_option maxHeartbeats 4000000

/-- Compile-time check that the two independent branches use the same family. -/
theorem crtRealization_W840 : CRTRealization W840 :=
  crtRealization_with840_es

/-- The arithmetic and finite CRT producers do not use GRH. -/
theorem arithmeticBounds_W840 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ArithmeticBounds W840 (3+ε) :=
  arithmeticBounds_of_deterministic (deterministicArithmeticBounds_proved ε hε hε1)

theorem momentProducer_W840 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    MomentProducer W840 (3+ε) :=
  moment_producer_of_arithmetic (arithmeticBounds_W840 ε hε hε1) crtRealization_W840

theorem exactProducer_W840 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    PrimeAvoidanceV10.ExactProducer W840 (3+ε) :=
  exact_producer_of_moments (momentProducer_W840 ε hε hε1)

/-- Final integrated quarter-range counting theorem. Dirichlet GRH is the
    only explicit substantive hypothesis; the other premises specify α. -/
theorem es_counting_one_quarter_mod840
    (hGRH : DirichletGRH) (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
          (((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card : ℝ) :=
  es_counting_one_quarter_mod840_of_crt hGRH crtRealization_W840 α hα hα'

/-- Cross-check the same composition from the CRT branch's merge endpoint.
    This is not an independent proof of the underlying estimates. -/
theorem es_counting_one_quarter_mod840_via_crt_branch
    (hGRH : DirichletGRH) (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
          (((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card : ℝ) :=
  es_counting_one_quarter_mod840_of_deterministic_only hGRH
    deterministicArithmeticBounds_proved α hα hα'

end
end PrimeAvoidanceV11
