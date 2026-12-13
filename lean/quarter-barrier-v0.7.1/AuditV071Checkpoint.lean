import QuarterBarrier.V071MeanRectangle
import QuarterBarrier.V071MaximalProfile
import QuarterBarrier.V071ReciprocalAbel
import QuarterBarrier.V071ReciprocalMean
import QuarterBarrier.V071Consequences
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  for n in [``QuarterBarrier.PaperV06.WaveMass.V071.box_lcm_le,
    ``QuarterBarrier.PaperV06.WaveMass.V071.box_second_moment,
    ``QuarterBarrier.PaperV06.WaveMass.V071.box_lattice_error,
    ``QuarterBarrier.PaperV06.WaveMass.V071.rectangle_error,
    ``QuarterBarrier.PaperV06.WaveMass.V071.box_interval_mass_of_mean,
    ``QuarterBarrier.Manuscript.Averaged.V071.normalized_theta,
    ``QuarterBarrier.PaperV06.WaveMass.V071Abel.reciprocal_error_of_theta,
    ``QuarterBarrier.PaperV06.WaveMass.V071.reciprocalMean_of_maximalTheta,
    ``QuarterBarrier.PaperV06.V071Consequences.weighted_mass_of_mean,
    ``QuarterBarrier.PaperV06.V071Consequences.rate_of_mean,
    ``QuarterBarrier.PaperV06.V071Consequences.independent_constants_of_mean,
    ``QuarterBarrier.PaperV06.V071Consequences.full_constants_of_mean,
    ``QuarterBarrier.PaperV06.V071Consequences.spectral_ldp_of_mean] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {n}"
