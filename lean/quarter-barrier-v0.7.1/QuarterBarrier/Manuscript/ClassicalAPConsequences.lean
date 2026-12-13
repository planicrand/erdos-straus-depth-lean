import QuarterBarrier.Manuscript.ExceptionalAPClosure
import QuarterBarrier.Manuscript.CantorClosure
import QuarterBarrier.Manuscript.TZModulusClosure

namespace QuarterBarrier.Manuscript

/-- Exact paper targets whose only external analytic dependencies are the
two named classical inputs. No GRH or separate Brun–Titchmarsh premise. -/
theorem narrow_classical_AP_consequences (hP : LandauPageInput)
    (hTZ : ThornerZamanGlobalInput) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets := by
  have hm := narrow_independent_mass_from_global_TZ hP hTZ
  exact ⟨hm,fourier_obstruction_from_narrow_mass hm,
    additive_obstruction_from_narrow_mass hm,relative_obstruction_from_narrow_mass hm,
    fullDimensionalExceptionalSets_of_mass hm⟩

theorem narrow_classical_AP_consequences_of_modulus (hP : PagePairZeroEstimate)
    (hTZ : ThornerZamanModulusInput) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets :=
  narrow_classical_AP_consequences (landau_page_from_pair_estimate hP)
    (global_TZ_from_modulus_TZ hTZ)

#print axioms narrow_classical_AP_consequences_of_modulus
#print axioms narrow_classical_AP_consequences
end QuarterBarrier.Manuscript
