import PrimeCongruenceAvoidanceV8
import GeneralCRTProducerProof

noncomputable section
namespace GeneralCRTProof
open PrimeCongruenceAvoidanceV8

/-- Full general avoidance theorem with neither CRT nor Tal sandwich assumed.
    Dirichlet GRH is the explicit number-theoretic hypothesis. -/
theorem prime_congruence_avoidance_full (W : Family) (c K α : ℝ)
    (hGRH : ESCDepthMain.DirichletGRH) (hc : 2 < c) (hK : 0 ≤ K)
    (hα : 0 < α) (hα' : α < 1/(max K 2+3))
    (hJacobi : JacobiBarrier W) (hDensity : DensityBound W c K) :
    CountingConclusion W K α := by
  exact prime_congruence_avoidance W c K α hGRH hc hK hα hα' hJacobi hDensity
    general_crt_producer

/-- The same bound holds within the progression 1 mod 840. -/
theorem prime_congruence_avoidance_full_mod840 (W : Family) (c K α : ℝ)
    (hGRH : ESCDepthMain.DirichletGRH) (hc : 2 < c) (hK : 0 ≤ K)
    (hα : 0 < α) (hα' : α < 1/(max K 2+3))
    (hJacobi : JacobiBarrier W) (hDensity : DensityBound W c K) :
    CountingConclusionOn (fun p => p % 840 = 1) W K α :=
  prime_congruence_avoidance_on (fun p => p % 840 = 1) W c K α hGRH hc hK hα hα'
    hJacobi hDensity general_crt_producer_mod840

/-- Specialization to the improved density exponent K=7. This does not
    assert the ES-specific density estimate; it takes that estimate explicitly. -/
theorem prime_congruence_avoidance_K7 (W : Family) (c α : ℝ)
    (hGRH : ESCDepthMain.DirichletGRH) (hc : 2 < c)
    (hα : 0 < α) (hα' : α < 1/10)
    (hJacobi : JacobiBarrier W) (hDensity : DensityBound W c 7) :
    CountingConclusion W 7 α := by
  have ha : α < 1/(max (7:ℝ) 2+3) := by
    rw [max_eq_left (by norm_num : (2:ℝ) ≤ 7), show (7:ℝ)+3 = 10 by norm_num]
    exact hα'
  exact prime_congruence_avoidance_full W c 7 α hGRH hc (by norm_num) hα ha
    hJacobi hDensity

#print axioms PrimeAvoidanceWidth.bounded_cnf_sandwich_exp
#print axioms general_crt_producer
#print axioms prime_congruence_avoidance_full
#print axioms prime_congruence_avoidance_K7
end GeneralCRTProof
