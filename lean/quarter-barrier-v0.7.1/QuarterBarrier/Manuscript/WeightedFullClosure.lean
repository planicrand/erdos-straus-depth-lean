import QuarterBarrier.Manuscript.AlphabetLiftClosure
import QuarterBarrier.Manuscript.BooleanTestsClosure
import QuarterBarrier.Manuscript.RetentionClosure
import QuarterBarrier.Manuscript.SwitchingClosure
import QuarterBarrier.Manuscript.SandwichClosure

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

theorem switchRetentionLower_proved : SwitchRetentionLower := by
  intro I _ _ p U t hp₀ hp₁ hm
  exact retained_finset_at_least_half p U t (fun i => ⟨hp₀ i,hp₁ i⟩) hm

theorem weightedBooleanSignTail_proved : WeightedBooleanSignTail := by
  classical
  refine ⟨200,by norm_num,?_⟩
  intro I _ _ m W s C A hm hW hterms t
  obtain ⟨k,term,hcost,hiff⟩ := boolean_tests_as_literals m W C A hm hterms
  have he : switchDNFSign term (fun _ => none) =
      fun x : I → Bool => 1-2*unionOfTests (fun _ => Bool) C A x := by
    funext x
    unfold switchDNFSign unionOfTests
    have hcond : (∃ j, ∀ i b, term j i = some b → switchFill (fun _ => none) x i = b) ↔
        (∃ j, ∀ i ∈ C j, x i ∈ A j i) := by
      simpa only [switchFill,Option.getD_none] using hiff x
    by_cases hx : ∃ j, ∀ i ∈ C j, x i ∈ A j i
    · rw [if_pos (hcond.mpr hx),if_pos hx]
      norm_num
    · rw [if_neg (fun h => hx (hcond.mp h)),if_neg hx]
      norm_num
  have h := switchLiteralSignTail_of_retention switchRetentionLower_proved term m W hm hW hcost t
  rw [he] at h
  exact h

theorem weightedAlphabetMinorant_proved : WeightedAlphabetMinorant :=
  weighted_minorant_from_boolean_tail (boolean_fourier_tail_from_sign_tail weightedBooleanSignTail_proved)

theorem twoSidedApproximation_proved : TwoSidedApproximation :=
  twoSided_from_weighted weightedAlphabetMinorant_proved

#print axioms switchRetentionLower_proved
#print axioms weightedBooleanSignTail_proved
#print axioms weightedAlphabetMinorant_proved
#print axioms twoSidedApproximation_proved
end
end QuarterBarrier.Manuscript
