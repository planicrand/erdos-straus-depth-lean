import QuarterBarrier.V071MeanRectangle
import QuarterBarrier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! v0.7.1: unconditional statements and their reductions to the new averaged
reciprocal AP input. The proof terms are adapted from the v0.6 external
assembly, not from its GRH-dependent endpoints. This new file is not yet
kernel-replayed. It never imports optional.BachBridge. -/
open scoped BigOperators Topology ENNReal
open Filter MeasureTheory Set
namespace QuarterBarrier.PaperV06.V071Consequences
open QuarterBarrier.Manuscript FiberBudget
noncomputable section
attribute [local instance] Classical.propDecidable
theorem zeta_three_nonneg : 0 ≤ zetaThree := by
  have h : riemannZeta 3 = ((∑' n : ℕ, 1 / (n:ℝ)^3 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_tsum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_natCast, Nat.cast_ofNat] using zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)
  rw [zetaThree,h,Complex.ofReal_re]
  exact tsum_nonneg fun n => by positivity

private def coeff (b : Box) : ℝ :=
  3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree)

private lemma coeff_nonneg {b : Box} (h : b.valid) : 0 ≤ coeff b := by
  obtain ⟨_,_,_,_,hx,_,hw,_,hv,_,_,_⟩ := h
  have hz := zeta_three_nonneg
  have hdx := sub_pos.mpr hx
  have hdw := sub_pos.mpr hw
  have hdv := sub_pos.mpr hv
  unfold coeff
  positivity
/-- One-dimensional marginal of the stated half-open rectangular measure. -/
def boxMeasure (K : Finset Box) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ico (1/2 : ℝ) 1)).withDensity (fun u =>
    ENNReal.ofReal ((∑ b ∈ K, if u ∈ Set.Ico b.u₀ b.u₁ then
      3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree) else 0) / u))

def boxMoment (K : Finset Box) : ℝ := ∫ u, u ∂boxMeasure K

theorem boxMeasure_mass {K : Finset Box} (hv : validUnion K) :
    (boxMeasure K).real (Ico (1/2) 1) = unionRate K := by
  let S := Ico (1/2:ℝ) 1
  let f := fun (b : Box) => (Ico b.u₀ b.u₁).indicator (fun x => coeff b * x⁻¹)
  have hi (b) (hb : b ∈ K) : Integrable (f b) (volume.restrict S) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    have hp := (hv.1 b hb).1
    have hc : ContinuousOn (fun x : ℝ => coeff b * x⁻¹) (Icc b.u₀ b.u₁) := by
      apply continuousOn_const.mul
      apply continuousOn_id.inv₀
      intro x hx
      change x ≠ 0
      linarith [hx.1]
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hf : (fun u => ENNReal.ofReal ((∑ b ∈ K, if u ∈ Ico b.u₀ b.u₁ then
      3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree) else 0) / u)) =
      (fun u => ENNReal.ofReal (∑ b ∈ K, f b u)) := by
    funext u
    rw [Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    simp only [f, indicator, coeff, div_eq_mul_inv]
    split <;> simp
  have hn : 0 ≤ᵐ[volume.restrict S] (fun u => ∑ b ∈ K, f b u) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (show MeasurableSet S from measurableSet_Ico)] with u hu
    have hu' : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hu.1
    apply Finset.sum_nonneg
    intro b hb
    simp only [f, indicator]
    split
    · exact mul_nonneg (coeff_nonneg (hv.1 _ hb)) (inv_nonneg.mpr hu'.le)
    · exact le_rfl
  rw [boxMeasure, hf, Measure.real, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, inter_self]
  rw [← integral_eq_lintegral_of_nonneg_ae hn (integrable_finsetSum K hi).aestronglyMeasurable,
    integral_finsetSum K hi, unionRate]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨h0,h1,h2,_⟩ := hv.1 b hb
  have hs : Ico b.u₀ b.u₁ ⊆ S := Ico_subset_Ico h0.le h2.le
  have hp : 0 < b.u₀ := by linarith
  unfold f
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hs,
    integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1.le,
    integral_inv_of_pos hp (hp.trans h1), Box.rate, coeff]
  ring


def weightedBoxMass (K : Finset Box) (B z : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ q ∈ boxSelected K B, boxLocalProb K B q z * f (logB q/logB B))/(logB B)^3

def WeightedIndependentMass : Prop :=
  ∀ K, validUnion K → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (1/2) 1) →
    WeightedMass.UniformFiberLimit K (fun B z => weightedBoxMass K B z f)
      (∫ u, f u ∂boxMeasure K)

def nearFullMean (K : Finset Box) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
    let S := explicitStage K B z
    ∃ D : ℝ, ∃ P : FiberPoint (boxSelected K B) → ℝ,
      0 ≤ D ∧ D ≤ (2*boxMoment K + ε)*(logB B)^4 ∧
      fiberFourierBudget (boxSelected K B) D P ∧
      (∀ x, P x ≤ S.allGood x) ∧ 0 < S.expected P ∧
      (1-ε)*S.mean ≤ S.expected P

def IndependentConductorConstant : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧
    ∀ ε > (0 : ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
      |fiberMinorantCost (selected B) B (narrowBad δ B z) /
        (narrowStage δ B z).costIntensity-2| ≤ ε) ∧
  (∀ K, validUnion K → K.Nonempty →
    WeightedMass.UniformFiberLimit K
      (fun B z => fiberMinorantCost (boxSelected K B) B (explicitBad K B z)/(logB B)^4)
      (2*boxMoment K) ∧
    (∀ η : ℝ, 0 < η → η < 1 →
      WeightedMass.UniformFiberLimit K
        (fun B z => fiberErrorCost (boxSelected K B) B (explicitBad K B z) 1 η/(logB B)^4)
        (2*boxMoment K) ∧
      WeightedMass.UniformFiberLimit K
        (fun B z => fiberErrorCost (boxSelected K B) B (explicitBad K B z) 2 η/(logB B)^4)
        (boxMoment K)) ∧ nearFullMean K)

def fullL1Budget (B : ℕ) (prog : Bool) (η : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ P : G B → ℝ, supportsCost B P D ∧
    avg (fun x => |P x-F B prog x|) ≤ η*avg (F B prog)}

/-- The manuscript's full-family lower limits allow a divergent budget.
Keep this statement in EReal, especially for the exact (η = 0) case. -/
def FullLowerConstants : Prop := ∀ p : Bool,
    ((119/(258048*zetaThree):ℝ):EReal) ≤
      liminf (fun B : ℕ => ((conductorBudget B p/(logB B)^4:ℝ):EReal)) atTop ∧
    ((119/(516096*zetaThree):ℝ):EReal) ≤
      liminf (fun B : ℕ => ((Real.log (normBudget B p)/(logB B)^4:ℝ):EReal)) atTop ∧
    ∀ η : ℝ, 0 ≤ η → η < 1 →
      ((119/(258048*zetaThree):ℝ):EReal) ≤
        liminf (fun B : ℕ => ((PaperV06.fullL1Budget B p η/(logB B)^4:ℝ):EReal)) atTop

def spectralBestError (K : Finset Box) (B z : ℕ) (D : ℝ) : ℝ :=
  let S := explicitStage K B z
  sInf {e : ℝ | ∃ P : FiberPoint (boxSelected K B) → ℝ,
    fiberFourierBudget (boxSelected K B) D P ∧
    S.expected (fun x => |P x-S.allGood x|^2)/S.mean = e}

def boxCGF (K : Finset Box) (t : ℝ) : ℝ :=
  ∫ u, (Real.exp (t*u)-1) ∂boxMeasure K

def SpectralLargeDeviations : Prop :=
  ∀ K, validUnion K → K.Nonempty →
    (∀ r : ℝ, boxMoment K < r →
      WeightedMass.UniformFiberLimit K
        (fun B z => Real.log (spectralBestError K B z (r*(logB B)^4))/(logB B)^3)
        (-SpectralLDP.rate (boxCGF K) r)) ∧
    (∀ r : ℝ, 0 < r → r < boxMoment K →
      WeightedMass.UniformFiberLimit K
        (fun B z => Real.log (1-spectralBestError K B z (r*(logB B)^4))/(logB B)^3)
        (-SpectralLDP.rate (boxCGF K) r))

private theorem boxMeasure_finite (K : Finset Box) : IsFiniteMeasure (boxMeasure K) := by
  let A := ∑ b ∈ K, |3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold boxMeasure
  apply isFiniteMeasure_withDensity
  have hBound : (∫⁻ _ : ℝ, ENNReal.ofReal (2*A)
      ∂((volume : Measure ℝ).restrict (Set.Ico (1/2 : ℝ) 1))) ≠ ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [Real.volume_Ico])
  refine ne_top_of_le_ne_top hBound (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with u hu
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (2*A)
  apply ENNReal.ofReal_le_ofReal
  have hu' : 0 < u := (by norm_num : (0:ℝ) < 1/2).trans_le hu.1
  rw [div_le_iff₀ hu']
  apply le_trans _ (show A ≤ 2*A*u by
    linarith [mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ 2*A by positivity)])
  apply Finset.sum_le_sum
  intro b hb
  split_ifs
  · exact le_abs_self _
  · exact abs_nonneg _

private theorem boxMeasure_restrict (K : Finset Box) :
    (boxMeasure K).restrict (Set.Ico (1/2 : ℝ) 1) = boxMeasure K := by
  unfold boxMeasure
  rw [restrict_withDensity measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_self]

theorem weighted_mass (h :
    ∀ K, validUnion K → WeightedMass.RectangleMass K (boxMeasure K)) :
    WeightedIndependentMass := by
  intro K hv f hf
  letI : IsFiniteMeasure (boxMeasure K) := boxMeasure_finite K
  simpa only [weightedBoxMass, boxMeasure_restrict] using
    (WeightedMass.weighted_mass_of_rectangles hv (h K hv) hf)

def IndependentBoxRates : Prop := ∀ K, validUnion K → ∀ ε : ℝ, 0 < ε →
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ, z.Coprime (boxOutside K B) →
      |(-Real.log (boxFiberMass K B z))/(logB B)^3-unionRate K| ≤ ε

theorem independent_box_rates (hw : WeightedIndependentMass) :
    IndependentBoxRates := by
  intro K hv
  apply Rate.box_rate_of_linear hv
  have hm := hw K hv (fun _ => 1) continuousOn_const
  have he : (∫ _u, (1 : ℝ) ∂boxMeasure K) = unionRate K := by
    have h : (∫ _u in Set.Ico (1/2 : ℝ) 1, (1 : ℝ) ∂boxMeasure K) = unionRate K := by
      rw [setIntegral_const,boxMeasure_mass hv,smul_eq_mul,mul_one]
    rwa [boxMeasure_restrict] at h
  unfold Rate.linearMass
  simpa only [he,weightedBoxMass,mul_one] using hm

def FullRateLower : Prop :=
  explicitRateLower ≤ Filter.liminf (fun B : ℕ => -Real.log (mass B)/(logB B)^3) atTop ∧
  explicitRateLower ≤ Filter.liminf
    (fun B : ℕ => if h : 840 ≤ B then -Real.log (condMass B h)/(logB B)^3 else 0) atTop

/-- Exactly the three v0.7.1 explicit CRT conclusions, without GRH. -/
def UnconditionalExplicitIndependentRate : Prop := IndependentBoxRates ∧
  originalBox.rate = 3*Real.log (7/6)/(14*64*48^2*zetaThree) ∧ FullRateLower

theorem independent_rate_of_full (hw : WeightedIndependentMass)
    (hl : IndependentBoxRates → FullRateLower) : UnconditionalExplicitIndependentRate := by
  have hb := independent_box_rates hw
  exact ⟨hb,original_rate_formula,hl hb⟩

/-- A geometric exhaustion together with the finite CRT comparison, with
no logarithm, asymptotic prime count, progression, or GRH in the premise. -/
def BoxExhaustionComparison : Prop :=
  ∀ r : ℝ, r < explicitRateLower → ∃ K : Finset Box, validUnion K ∧ r < unionRate K ∧
    ∀ᶠ B in atTop, ∃ z : ℕ, z.Coprime (boxOutside K B) ∧ mass B ≤ boxFiberMass K B z

theorem condMass_le_840_mass {B : ℕ} (h : 840 ≤ B) (hm : 0 ≤ mass B) :
    condMass B h ≤ 840 * mass B := by
  have hi : 0 < ((H B h).index : ℝ) := by
    have hh := (H B h).index_mul_card
    have ha : Nat.card (G B) ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩
    exact_mod_cast (Nat.pos_of_ne_zero (fun hz => ha (by simpa [hz] using hh.symm)))
  have he : ((H B h).index : ℝ) ≤ 840 := by exact_mod_cast progression_index_bound h
  have hu : avg (F B true) ≤ mass B := by
    unfold mass avg QuarterBarrier.integral
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ weight x by unfold weight; positivity)
    unfold F avoidance
    split_ifs <;> norm_num <;> tauto
  rw [progression_mean_scaled h] at hu
  rw [mul_comm]
  exact ((div_le_iff₀ hi).mp hu).trans (mul_le_mul_of_nonneg_left he hm)

private theorem lower_rate_for_mean (hbox : IndependentBoxRates) (hE : BoxExhaustionComparison)
    (g : ℕ → ℝ) {C : ℝ} (hg : ∀ᶠ B in atTop,
      Real.exp (-C*(logB B)^3) ≤ g B ∧ g B ≤ 840 * mass B) :
    explicitRateLower ≤ liminf (fun B => -Real.log (g B)/(logB B)^3) atTop := by
  have hL : Tendsto logB atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos := hL.eventually (eventually_gt_atTop 0)
  have hb : ∀ᶠ B in atTop, -Real.log (g B)/(logB B)^3 ≤ C := by
    filter_upwards [hg,hpos] with B h hB
    have h' := Real.log_le_log (Real.exp_pos _) h.1
    rw [Real.log_exp] at h'
    rw [div_le_iff₀ (pow_pos hB 3)]
    linarith
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := exists_between hn
  apply hr.not_ge
  refine le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_flip (show IsBoundedUnder (· ≤ ·) atTop (fun B => -Real.log (g B)/(logB B)^3) from ⟨C,hb⟩)) ?_
  obtain ⟨K,hv,ht,hK⟩ := hE r hr'
  let ε := (unionRate K - r)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n,hn⟩ := hbox K hv ε hε
  have hlt : ∀ᶠ B in atTop, Real.log 840 ≤ ε * (logB B)^3 :=
    (tendsto_atTop.1 ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hL |>.const_mul_atTop hε)) _
  filter_upwards [hg,hpos,hK,eventually_ge_atTop n,hlt] with B h hB hz hBn hlt'
  obtain ⟨z,hz,hm⟩ := hz
  have hp : 0 < g B := (Real.exp_pos _).trans_le h.1
  have hgm := h.2.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hmp : 0 < boxFiberMass K B z := by linarith
  have hu := Real.log_le_log hp hgm
  rw [Real.log_mul (by norm_num) hmp.ne'] at hu
  have hl := (abs_le.mp (hn B hBn z hz)).1
  have hd := pow_pos hB 3
  have hh : (unionRate K - ε)*(logB B)^3 ≤ -Real.log (boxFiberMass K B z) :=
    (le_div_iff₀ hd).mp (by linarith)
  rw [le_div_iff₀ hd]
  unfold ε at hh hlt'
  linarith

theorem full_rate_of_comparison (hc : SharpCRTExponent) (hbox : IndependentBoxRates)
    (hE : BoxExhaustionComparison) : FullRateLower := by
  obtain ⟨C,_,n,hn,h⟩ := hc.1
  constructor
  · apply lower_rate_for_mean hbox hE mass (C := C)
    filter_upwards [eventually_ge_atTop n] with B hB
    have hm := (h B hB).1
    have hp := (Real.exp_pos _).trans_le hm
    exact ⟨hm, by linarith⟩
  · let g := fun B : ℕ => if h : 840 ≤ B then condMass B h else 1
    have hg : ∀ᶠ B in atTop, Real.exp (-C*(logB B)^3) ≤ g B ∧ g B ≤ 840 * mass B := by
      filter_upwards [eventually_ge_atTop n] with B hB
      have h' := hn.trans hB
      simp only [g,dite_eq_left h']
      exact ⟨(h B hB).2 h', condMass_le_840_mass h' ((Real.exp_pos _).le.trans (h B hB).1)⟩
    have he : (fun B : ℕ => -Real.log (g B)/(logB B)^3) =
        (fun B : ℕ => if h : 840 ≤ B then -Real.log (condMass B h)/(logB B)^3 else 0) := by
      funext B
      by_cases h : 840 ≤ B <;> simp [g,h]
    rw [← he]
    exact lower_rate_for_mean hbox hE g hg

theorem independent_rate_of_comparison (hw : WeightedIndependentMass) (hc : SharpCRTExponent)
    (hE : BoxExhaustionComparison) : UnconditionalExplicitIndependentRate := by
  have hb := independent_box_rates hw
  exact ⟨hb,original_rate_formula,full_rate_of_comparison hc hb hE⟩

def RateExhaustion : Prop :=
  ∀ r : ℝ, r < explicitRateLower → ∃ K : Finset Box, validUnion K ∧ r < unionRate K

theorem independent_rate_of_exhaustion (hw : WeightedIndependentMass) (hc : SharpCRTExponent)
    (hE : RateExhaustion) : UnconditionalExplicitIndependentRate := by
  apply independent_rate_of_comparison hw hc
  intro r hr
  obtain ⟨K,hv,hr'⟩ := hE r hr
  refine ⟨K,hv,hr',?_⟩
  filter_upwards [eventually_ge_atTop 2] with B hB
  exact BoxCRT.full_mass_le_box_fiber hv hB

theorem rate_exhaustion : RateExhaustion := WaveRate.rate_exhaustion

theorem independent_rate (hw : WeightedIndependentMass) (hc : SharpCRTExponent) :
    UnconditionalExplicitIndependentRate :=
  independent_rate_of_exhaustion hw hc rate_exhaustion

private theorem boxMeasure_pos {K : Finset Box} (hv : validUnion K) (hn : K.Nonempty)
    [IsFiniteMeasure (boxMeasure K)] :
    0 < (boxMeasure K).real (Set.Ico (1/2) 1) := by
  apply ENNReal.toReal_pos_iff.mpr
  refine ⟨?_, measure_lt_top _ _⟩
  obtain ⟨b,hb⟩ := hn
  have hz : 0 < zetaThree := by
    simpa [zetaThree] using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  let c (a : Box) := 3*(a.x₁-a.x₀)*(a.w₁-a.w₀)*(a.v₁-a.v₀)/(14*zetaThree)
  have hc (a : Box) (ha : a ∈ K) : 0 < c a := by
    obtain ⟨_,_,_,_,hx,_,hw,_,hv',_⟩ := hv.1 a ha
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx))
      (sub_pos.mpr hw)) (sub_pos.mpr hv')) (by positivity)
  obtain ⟨hl,hlt,hu,_⟩ := hv.1 b hb
  have hsub : Set.Ico b.u₀ b.u₁ ⊆ Set.Ico (1/2) 1 :=
    fun _ hx => ⟨hl.le.trans hx.1,hx.2.trans hu⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  unfold boxMeasure
  rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_self_of_subset_left hsub]
  refine lt_of_lt_of_le (b := ∫⁻ _ in Set.Ico b.u₀ b.u₁, ENNReal.ofReal (c b)) ?_
    (lintegral_mono_ae ?_)
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hc b hb)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu'
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 < u := (by norm_num : (0:ℝ) < 1/2).trans_le (hsub hu').1
    rw [le_div_iff₀ hp]
    refine (mul_le_of_le_one_right (hc b hb).le (hsub hu').2.le).trans ?_
    let g (a : Box) := if u ∈ Set.Ico a.u₀ a.u₁ then c a else 0
    have hg : ∀ a ∈ K, 0 ≤ g a := by
      intro a ha
      unfold g
      split
      · exact (hc a ha).le
      · exact le_rfl
    change c b ≤ ∑ a ∈ K, g a
    simpa only [g, ite_eq_left hu'] using Finset.single_le_sum hg hb

private theorem box_moment_pos {K : Finset Box} (hv : validUnion K) (hn : K.Nonempty) :
    0 < boxMoment K := by
  letI : IsFiniteMeasure (boxMeasure K) := boxMeasure_finite K
  let S := Set.Ico (1/2 : ℝ) 1
  have hi : IntegrableOn (fun u : ℝ => u) S (boxMeasure K) :=
    (continuousOn_id.integrableOn_Icc (μ := boxMeasure K)
      (a := (1/2:ℝ)) (b := 1)).mono_set Ico_subset_Icc_self
  have h := integral_mono_ae (integrable_const (μ := (boxMeasure K).restrict S) (1/2 : ℝ)) hi
    (ae_restrict_mem (μ := boxMeasure K) (show MeasurableSet S from measurableSet_Ico) |>.mono
      (fun _ hx => hx.1))
  have he : (∫ u in S, u ∂boxMeasure K) = boxMoment K := by
    unfold boxMoment
    exact congrArg (fun μ => ∫ u, u ∂μ) (boxMeasure_restrict K)
  have hc : (∫ _u in S, (1/2 : ℝ) ∂boxMeasure K) =
      (boxMeasure K).real S * (1/2) := by rw [setIntegral_const,smul_eq_mul]
  change (∫ _u in S, (1/2:ℝ) ∂boxMeasure K) ≤ ∫ u in S, u ∂boxMeasure K at h
  rw [he,hc] at h
  exact (mul_pos (boxMeasure_pos hv hn) (by norm_num)).trans_le h

private theorem box_cost_weighted (K : Finset Box) (B z : ℕ) :
    (explicitStage K B z).costIntensity/(logB B)^4 = weightedBoxMass K B z id := by
  unfold Stage.costIntensity weightedBoxMass
  change (∑ q ∈ (boxSelected K B).attach, logB q.val * (explicitStage K B z).p q)/(logB B)^4 = _
  simp_rw [FiberBudget.stageProb]
  rw [Finset.sum_attach (boxSelected K B) (fun q => logB q * boxLocalProb K B q z)]
  simp_rw [id_eq, ← mul_div_assoc, mul_comm (boxLocalProb K B _ z) (logB _)]
  rw [← Finset.sum_div, div_div, show logB B * (logB B)^3 = (logB B)^4 by ring]

/-- The paper's full-family constants as eventual lower bounds at every
strictly smaller threshold. This is also their extended-real liminf
interpretation, including zero relative error without a boundedness premise. -/
theorem full_constants_eventual (hw : WeightedIndependentMass)
    {d A : ℝ} (hd : d < 119/(258048*zetaThree)) (hA : A < 119/(516096*zetaThree)) :
    ∀ᶠ B in atTop, ∀ p : Bool,
      d ≤ conductorBudget B p/(logB B)^4 ∧
      A ≤ Real.log (normBudget B p)/(logB B)^4 ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 →
        d ≤ PaperV06.fullL1Budget B p η/(logB B)^4 := by
  let c := 119/(516096*zetaThree)
  have hζ : 0 < zetaThree := by
    simpa [zetaThree] using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  have hc : 0 < c := by unfold c; positivity
  have hdc : d/2 < c := by
    have he : 119/(258048*zetaThree) = 2*c := by unfold c; ring
    rw [he] at hd
    linarith
  have hh : max 0 (max (d/2) A) < c := max_lt hc (max_lt hdc hA)
  obtain ⟨K,hv,hK⟩ := WaveMoment.moment_exhaustion_integral _ hh
  change max 0 (max (d/2) A) < boxMoment K at hK
  have hcost : WeightedMass.UniformFiberLimit K
      (fun B z => (BoxCRT.unitStage K B z).costIntensity/(logB B)^4) (boxMoment K) := by
    simp_rw [BoxCRT.unit_cost_eq, box_cost_weighted]
    exact hw K hv id continuousOn_id
  exact BoxCRT.box_eventual_full_bounds hv ((le_max_left _ _).trans_lt hK)
    (by linarith [((le_max_left (d/2) A).trans (le_max_right 0 _)).trans_lt hK])
    (((le_max_right (d/2) A).trans (le_max_right 0 _)).trans_lt hK) hcost

#print axioms full_constants_eventual

private theorem ereal_liminf_of_eventual (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ t : ℝ, t < c → ∀ᶠ n in atTop, t ≤ f n) :
    (c:EReal) ≤ liminf (fun n => (f n:EReal)) atTop := by
  by_contra! h
  obtain ⟨q,hq₁,hq₂⟩ := EReal.exists_rat_btwn_of_lt h
  have hq : (q:ℝ) < c := EReal.coe_lt_coe_iff.mp hq₂
  have hle : ((q:ℝ):EReal) ≤ liminf (fun n => (f n:EReal)) atTop := by
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
    exact (hf _ hq).mono fun _ hn => EReal.coe_le_coe_iff.mpr hn
  exact (not_le_of_gt hq₁) hle

/-- The full lower constants with extended-real limits, allowing budget
sequences that diverge, as the mathematical liminf does. -/
theorem full_constants_ereal (hw : WeightedIndependentMass) (p : Bool) :
    ((119/(258048*zetaThree):ℝ):EReal) ≤
      liminf (fun B : ℕ => ((conductorBudget B p/(logB B)^4:ℝ):EReal)) atTop ∧
    ((119/(516096*zetaThree):ℝ):EReal) ≤
      liminf (fun B : ℕ => ((Real.log (normBudget B p)/(logB B)^4:ℝ):EReal)) atTop ∧
    ∀ η : ℝ, 0 ≤ η → η < 1 →
      ((119/(258048*zetaThree):ℝ):EReal) ≤
        liminf (fun B : ℕ => ((PaperV06.fullL1Budget B p η/(logB B)^4:ℝ):EReal)) atTop := by
  have hζ : 0 < zetaThree := by
    simpa [zetaThree] using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  have hD : (0:ℝ) < 119/(258048*zetaThree) := by positivity
  have hA : (0:ℝ) < 119/(516096*zetaThree) := by positivity
  refine ⟨ereal_liminf_of_eventual _ _ ?_,ereal_liminf_of_eventual _ _ ?_,
    fun η hη hη' => ereal_liminf_of_eventual _ _ ?_⟩
  · intro t ht
    exact (full_constants_eventual hw ht hA).mono fun _ hh => (hh p).1
  · intro t ht
    exact (full_constants_eventual hw hD ht).mono fun _ hh => (hh p).2.1
  · intro t ht
    exact (full_constants_eventual hw ht hA).mono fun _ hh => (hh p).2.2 η hη hη'

#print axioms full_constants_ereal

theorem full_constants (hw : WeightedIndependentMass) : FullLowerConstants :=
  full_constants_ereal hw

#print axioms full_constants



/-- Both original conclusions, with genuine Fourier support and no new
analytic input beyond the stated uniform weighted box mass. -/
theorem independent_constants (hn : UnconditionalIndependentMass) (hw : WeightedIndependentMass)
    (hf : SharpFactorTwo) : IndependentConductorConstant := by
  refine ⟨NarrowBudget.narrow_stage_constant hn hf,?_⟩
  intro K hv hkn
  have hc : WeightedMass.UniformFiberLimit K
      (fun B z => (explicitStage K B z).costIntensity/(logB B)^4) (boxMoment K) := by
    simp_rw [box_cost_weighted]
    exact hw K hv id continuousOn_id
  exact FiberBudget.box_conductor_of_cost hf hv (box_moment_pos hv hkn) hc

#print axioms independent_constants

/-- The remaining finite Fourier input is an exact equality, not an
asymptotic hypothesis or an LDP. -/
def EventualProjection : Prop :=
  ∀ K : Finset Box, validUnion K → K.Nonempty → ∀ r : ℝ, 0 < r →
    ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
      spectralBestError K B z (r*(logB B)^4) = (SpectralLDP.boxFiber K B z).err r

theorem spectral_ldp_of_weighted_and_projection
    (hm : WeightedIndependentMass)
    (he : EventualProjection) : SpectralLargeDeviations := by
  intro K hv hn
  letI : IsFiniteMeasure (boxMeasure K) := boxMeasure_finite K
  have hw : SpectralLDP.BoxWeightedLimit K (boxMeasure K) := by
    intro f hf
    simpa only [boxMeasure_restrict, weightedBoxMass] using hm K hv f hf
  have hh := SpectralLDP.box_ldp_of_projection hw (boxMeasure_pos hv hn)
    (fun {_} hd => Rate.box_local_small hv hd) (spectralBestError K) (he K hv hn)
  simpa only [boxMoment, boxCGF, SpectralLDP.test, SpectralLDP.kernel, boxMeasure_restrict] using! hh

#print axioms spectral_ldp_of_weighted_and_projection


private def subsetEquiv (I : Type) [Fintype I] [DecidableEq I] :
    (I → Bool) ≃ Finset I where
  toFun y := Finset.univ.filter fun i => y i = true
  invFun J := fun i => decide (i ∈ J)
  left_inv y := by funext i; simp
  right_inv J := by ext i; simp

private theorem stageBernoulli (S : Stage) (D : ℝ) :
    S.highMass D = bernoulliTail S.p S.cost D := by
  unfold Stage.highMass bernoulliTail
  rw [← Equiv.sum_comp (subsetEquiv S.I)]
  congr 1
  · ext y; simp
  funext y
  simp [Stage.price, Stage.atoms, bernoulliWeight, subsetEquiv, Finset.sum_filter]

theorem eventualProjection_of_support (hs : FourierSupportEquivalence) : EventualProjection := by
  intro K hv _ r hr
  filter_upwards [Rate.box_local_small hv (by norm_num : (0:ℝ) < 1/2),
    eventually_ge_atTop (2:ℕ)] with B hp hb
  intro z _
  have hB : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  let S := explicitStage K B z
  let D := r * (logB B)^4
  have hd : 0 ≤ D := by unfold D; positivity
  have hvalid : S.Valid (1/2) := stageValid hv hB z
  have hm : 0 < S.mean := by
    rw [S.mean_prod hvalid]
    apply Finset.prod_pos
    intro q _
    change 0 < 1 - (explicitStage K B z).p q
    rw [stageProb K B z q]
    exact sub_pos.mpr ((hp _ q.property z).trans_lt (by norm_num))
  have hsp (f : FiberPoint (boxSelected K B) → ℝ) :
      fiberFourierBudget (boxSelected K B) D f ↔ S.SupportBudget D f :=
    hs _ (fun q hq => (Finset.mem_filter.mp hq).2.1) B
      (fun q r => decide (∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a)) D hd f
  have he : (SpectralLDP.boxFiber K B z).err r = S.highMass D := by
    rw [stageBernoulli]
    have hpe : S.p = (SpectralLDP.boxFiber K B z).p := funext (stageProb K B z)
    rw [hpe]
    rfl
  rw [he]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨S.project D, (hsp _).mpr (S.project_support hd), ?_⟩
    exact (div_eq_iff hm.ne').mpr ((S.projection_error hvalid D).trans (mul_comm _ _))
  · rintro _ ⟨f,hf,rfl⟩
    exact (le_div_iff₀ hm).mpr ((mul_comm _ _).trans_le
      (SharpFactorTwoProof.projection_optimal S hvalid (by norm_num) ((hsp f).mp hf)))

theorem spectral_ldp_of_support (hm : WeightedIndependentMass) (hs : FourierSupportEquivalence) :
    SpectralLargeDeviations :=
  spectral_ldp_of_weighted_and_projection hm (eventualProjection_of_support hs)

#print axioms spectral_ldp_of_support

theorem box_fourier_support : FourierSupportEquivalence := FiberBudget.box_fourier_support

theorem spectral_ldp (hw : WeightedIndependentMass) : SpectralLargeDeviations :=
  spectral_ldp_of_support hw box_fourier_support


/-- All downstream arithmetic statements use the same new mean input. -/
theorem weighted_mass_of_mean (hap : WaveMass.V071.ReciprocalMeanInput) : WeightedIndependentMass :=
  weighted_mass (fun K hv => WaveMass.V071.box_interval_mass_of_mean hap hv)

theorem rate_of_mean (hap : WaveMass.V071.ReciprocalMeanInput) (hc : SharpCRTExponent) :
    UnconditionalExplicitIndependentRate := independent_rate (weighted_mass_of_mean hap) hc

theorem independent_constants_of_mean (hap : WaveMass.V071.ReciprocalMeanInput)
    (hn : UnconditionalIndependentMass) : IndependentConductorConstant :=
  independent_constants hn (weighted_mass_of_mean hap) sharpFactorTwo_proved

theorem full_constants_of_mean (hap : WaveMass.V071.ReciprocalMeanInput) : FullLowerConstants :=
  full_constants (weighted_mass_of_mean hap)

theorem spectral_ldp_of_mean (hap : WaveMass.V071.ReciprocalMeanInput) : SpectralLargeDeviations :=
  spectral_ldp (weighted_mass_of_mean hap)

#print axioms weighted_mass_of_mean
#print axioms rate_of_mean
#print axioms independent_constants_of_mean
#print axioms full_constants_of_mean
#print axioms spectral_ldp_of_mean
end
end QuarterBarrier.PaperV06.V071Consequences
