import ESCDensityK7
import GeneralCRTIntegration

namespace ESCDensityK7
open ESCDepthMain PrimeCongruenceAvoidanceV8
noncomputable section

/-- ES Type II counting theorem, now with the K=7 density derived internally. -/
theorem es_counting_K7 (hGRH : DirichletGRH) (α : ℝ)
    (hα : 0 < α) (hα' : α < 1/10) : CountingConclusion esFamily 7 α := by
  exact GeneralCRTProof.prime_congruence_avoidance_K7 esFamily cES α hGRH
    (by norm_num [cES]) hα hα' es_barrier es_density_K7

theorem es_stretched_counting (hGRH : DirichletGRH) (α : ℝ)
    (hα : 0 < α) (hα' : α < 1/10) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^(9*α)) ≤ (esGoodPrimes α X).card := by
  have h := es_counting_K7 hGRH α hα hα'
  unfold CountingConclusion at h
  simpa only [show (7:ℝ)+2 = 9 by norm_num,es_goodPrimes_eq] using h

#print axioms es_counting_K7
#print axioms es_stretched_counting
end
end ESCDensityK7
