import ESCShiftedRankinMain

#check @ESCShiftedRankin.rankin_cover
#check @ESCShiftedRankin.shifted_mean
#check @ESCShiftedRankin.es_stretched_counting_one_seventh_rankin
#print axioms ESCShiftedRankin.rankin_cover
#print axioms ESCShiftedRankin.shifted_mean
#print axioms ESCShiftedRankin.es_stretched_counting_one_seventh_rankin

#check @ESCShiftedRankin.es_stretched_counting_one_seventh_rankin_mod840
#print axioms ESCShiftedRankin.es_stretched_counting_one_seventh_rankin_mod840

open ESCDepthMain ESCDensityK7 ESCDensityShifted in
example (hGRH : DirichletGRH) (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ α < 1/(7+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((6+ε)*α)) ≤
          ((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card := by
  have hf (X : ℕ) :
      esGoodPrimesMod840 α X = (esGoodPrimes α X).filter (fun p => p % 840 = 1) := by
    ext p
    simp only [esGoodPrimesMod840, Finset.mem_filter]
  simpa only [hf] using
    (ESCShiftedRankin.es_stretched_counting_one_seventh_rankin_mod840 hGRH α hα hα')
