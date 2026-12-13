import QuarterBarrier.V071ReciprocalMean
import QuarterBarrier.V071Consequences
import ErdosStraus.MaximalBV
import Lean.Util.CollectAxioms

/-! The same pinned external theorem as v0.6, now with arbitrary θ<1/2. -/
open Filter Finset ErdosStraus.Estimates QuarterBarrier.Manuscript
namespace QuarterBarrier.Manuscript.Averaged.V071
noncomputable section
private theorem external_theta_eq_global (X m r : ℕ) :
    ErdosStraus.Estimates.thetaAP X m r = globalAPTheta X m r := by
  classical
  unfold ErdosStraus.Estimates.thetaAP globalAPTheta
  have hw : ErdosStraus.Estimates.natWindow 0 X = Finset.Icc 1 X := by
    unfold ErdosStraus.Estimates.natWindow
    rw [Nat.floor_natCast]
    apply Finset.filter_true_of_mem
    intro n hn
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
  rw [hw]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

/-- Only the original, maximum-over-endpoints theta estimate is used below. -/
theorem maximalThetaBV_of_external (h : BombieriVinogradovMaximalForm) : MaximalThetaBV := by
  intro θ hθ hθ'
  obtain ⟨C,T₀,hC,hT⟩ := h 20 (1/2-θ) (by norm_num) (by linarith)
  have hlog : Tendsto (fun T : ℕ => logB T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T₀,
      hlog.eventually_ge_atTop (max 1 C)] with T hT₀ hlarge
  refine ⟨bvError T, bvError_nonneg T, ?_, ?_⟩
  · have hL1 : 1 ≤ logB T := (le_max_left _ _).trans hlarge
    have hL0 : 0 < logB T := by linarith
    have hCL2 : C ≤ (logB T)^2 := ((le_max_right (1:ℝ) C).trans hlarge).trans <|
      by nlinarith only [hL1, mul_nonneg (sub_nonneg.mpr hL1) hL0.le]
    have hs := hT (T:ℝ) hT₀
    have hs' : (∑ m ∈ Icc 1 ⌊(T:ℝ)^θ⌋₊, bvError T m) ≤
        C * ((T:ℝ) / (logB T)^20) := by
      rw [bvSum, show (1:ℝ)/2-(1/2-θ) = θ by ring, show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hs
      exact hs
    apply (mul_le_mul_of_nonneg_left hs' (by positivity)).trans
    calc
      (logB T)^18 * (C * ((T:ℝ)/(logB T)^20)) =
          ((T:ℝ)/(logB T)^2) * C := by field_simp [hL0.ne']
      _ ≤ ((T:ℝ)/(logB T)^2) * (logB T)^2 := by gcongr
      _ = T := div_mul_cancel₀ _ (pow_ne_zero _ hL0.ne')
  · intro m r _ _ hr X hX hXT
    unfold thetaError
    rw [← external_theta_eq_global X m r]
    exact thetaAP_error_le_bvError hr (by exact_mod_cast hX) (by exact_mod_cast hXT)


theorem maximal_theta_unconditional : MaximalThetaBV :=
  maximalThetaBV_of_external standard_bombieri_vinogradov_maximal_form

open Lean in
run_cmd do
  for n in [``maximalThetaBV_of_external, ``maximal_theta_unconditional] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {n}"

#print axioms maximal_theta_unconditional
end
end QuarterBarrier.Manuscript.Averaged.V071


/-! Closed theorem endpoints, deliberately with no extra hypotheses. -/
namespace QuarterBarrier.PaperV06.V071Complete
open QuarterBarrier.Manuscript
open QuarterBarrier.PaperV06.V071Consequences

noncomputable section

theorem reciprocal_mean_unconditional : WaveMass.V071.ReciprocalMeanInput :=
  WaveMass.V071.reciprocalMean_of_maximalTheta
    QuarterBarrier.Manuscript.Averaged.V071.maximal_theta_unconditional

theorem narrow_mass_unconditional : UnconditionalIndependentMass :=
  (QuarterBarrier.Manuscript.Averaged.five_from_maximalTheta
    (QuarterBarrier.Manuscript.Averaged.V071.maximal_theta_unconditional
      (1/4) (by norm_num) (by norm_num))).1

theorem sharp_crt_unconditional : SharpCRTExponent :=
  ⟨LowerCRT.sharp_lower, sharp_density_upper_from_narrow_mass narrow_mass_unconditional⟩

theorem weighted_mass_unconditional : WeightedIndependentMass :=
  weighted_mass_of_mean reciprocal_mean_unconditional

theorem explicit_rate_unconditional : UnconditionalExplicitIndependentRate :=
  rate_of_mean reciprocal_mean_unconditional sharp_crt_unconditional

theorem independent_constants_unconditional : IndependentConductorConstant :=
  independent_constants_of_mean reciprocal_mean_unconditional narrow_mass_unconditional

theorem full_constants_unconditional : FullLowerConstants :=
  full_constants_of_mean reciprocal_mean_unconditional

theorem spectral_ldp_unconditional : SpectralLargeDeviations :=
  spectral_ldp_of_mean reciprocal_mean_unconditional

-- Exact types with no assumption binders, and kernel dependency audit.
example : WaveMass.V071.ReciprocalMeanInput := reciprocal_mean_unconditional
example : UnconditionalExplicitIndependentRate := explicit_rate_unconditional
example : IndependentConductorConstant := independent_constants_unconditional
example : FullLowerConstants := full_constants_unconditional
example : SpectralLargeDeviations := spectral_ldp_unconditional

open Lean in
run_cmd do
  for n in [``reciprocal_mean_unconditional, ``narrow_mass_unconditional,
    ``sharp_crt_unconditional, ``weighted_mass_unconditional,
    ``explicit_rate_unconditional, ``independent_constants_unconditional,
    ``full_constants_unconditional, ``spectral_ldp_unconditional] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {n}"

#print axioms reciprocal_mean_unconditional
#print axioms weighted_mass_unconditional
#print axioms explicit_rate_unconditional
#print axioms independent_constants_unconditional
#print axioms full_constants_unconditional
#print axioms spectral_ldp_unconditional
end
end QuarterBarrier.PaperV06.V071Complete
