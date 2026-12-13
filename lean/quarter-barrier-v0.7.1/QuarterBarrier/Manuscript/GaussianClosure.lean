import QuarterBarrier.Manuscript.SpectralClosure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import ProbabilityApproximation.ChenShao.UniformBerryEsseen
import Mathlib.Probability.CDF

open scoped BigOperators
open Filter MeasureTheory ProbabilityTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev stdGaussian := gaussianReal 0 1
private abbrev stdDensity := gaussianPDFReal 0 1
private theorem normalCDF_eq_cdf (t : ℝ) : normalCDF t = cdf stdGaussian t :=
  (cdf_eq_real stdGaussian t).symm

private theorem normalCDF_diff {a b : ℝ} (hab : a ≤ b) :
    normalCDF b - normalCDF a = ∫ x in a..b, stdDensity x := by
  rw [normalCDF_eq_cdf, normalCDF_eq_cdf, intervalIntegral.integral_of_le hab]
  have h := (cdf stdGaussian).measure_Ioc a b
  rw [measure_cdf stdGaussian, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0)] at h
  have h₁ : 0 ≤ cdf stdGaussian b - cdf stdGaussian a :=
    sub_nonneg.mpr (monotone_cdf stdGaussian hab)
  have h₂ : 0 ≤ ∫ x in Set.Ioc a b, stdDensity x :=
    integral_nonneg (gaussianPDFReal_nonneg 0 1)
  exact (ENNReal.ofReal_eq_ofReal_iff h₁ h₂).mp h.symm

private theorem normalCDF_mono : Monotone normalCDF := by
  intro a b hab
  simp_rw [normalCDF_eq_cdf]
  exact monotone_cdf stdGaussian hab

private theorem std_density_continuous : Continuous stdDensity := by
  unfold stdDensity gaussianPDFReal
  fun_prop

private theorem std_density_cap (x : ℝ) :
    stdDensity x ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
  unfold stdDensity gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  calc
    _ ≤ (Real.sqrt (2*Real.pi))⁻¹ * 1 := by
      gcongr
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    _ = _ := by ring

/-- Lower slope on any compact interval, with a positive constant chosen as
the minimum of the actual standard-normal density on that interval. -/
theorem normalCDF_compact_slope {a b : ℝ} (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      c*(y-x) ≤ normalCDF y - normalCDF x := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab) std_density_continuous.continuousOn
  refine ⟨stdDensity t, gaussianPDFReal_pos 0 1 t (by norm_num), ?_⟩
  intro x y hx hy hxy
  have hdom (z : ℝ) (hz : z ∈ Set.Icc x y) : stdDensity t ≤ stdDensity z :=
    hmin (Set.Icc_subset_Icc hx.1 hy.2 hz)
  have hu := intervalIntegral.integral_mono_on (μ := volume) hxy intervalIntegrable_const
    (integrable_gaussianPDFReal 0 1).intervalIntegrable hdom
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y-x), ← normalCDF_diff hxy] at hu
  exact hu

private theorem normalCDF_upper_slope {a b : ℝ} (hab : a ≤ b) :
    normalCDF b - normalCDF a ≤ (Real.sqrt (2*Real.pi))⁻¹*(b-a) := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab
    (integrable_gaussianPDFReal 0 1).intervalIntegrable intervalIntegrable_const
    (fun x _ => std_density_cap x)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a), ← normalCDF_diff hab] at hh
  exact hh

theorem normalCDF_continuous : Continuous normalCDF := by
  let K : NNReal := ⟨(Real.sqrt (2*Real.pi))⁻¹, by positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro a b
  simp only [Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (normalCDF_mono hab)), abs_of_nonpos (sub_nonpos.mpr hab),
      neg_sub, neg_sub]
    exact normalCDF_upper_slope hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (normalCDF_mono hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact normalCDF_upper_slope hba

theorem normalCDF_strictMono : StrictMono normalCDF := by
  intro a b hab
  obtain ⟨c,hc,hs⟩ := normalCDF_compact_slope hab.le
  have h := hs a b ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab.le
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hab)).trans_le h)

theorem normalQuantile_exact {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    normalCDF (normalQuantile η) = η := by
  have hlow : ∃ a, normalCDF a < η := by
    have h := (tendsto_cdf_atBot stdGaussian).eventually (eventually_lt_nhds hη)
    obtain ⟨a,ha⟩ := h.exists
    exact ⟨a,by simpa only [normalCDF_eq_cdf] using ha⟩
  have hhigh : ∃ b, η < normalCDF b := by
    have h := (tendsto_cdf_atTop stdGaussian).eventually (eventually_gt_nhds hη')
    obtain ⟨b,hb⟩ := h.exists
    exact ⟨b,by simpa only [normalCDF_eq_cdf] using hb⟩
  obtain ⟨a,ha⟩ := hlow
  obtain ⟨b,hb⟩ := hhigh
  have hab : a ≤ b := normalCDF_strictMono.le_iff_le.mp (ha.trans hb).le
  obtain ⟨q,_,hq⟩ := intermediate_value_Icc hab normalCDF_continuous.continuousOn
    (show η ∈ Set.Icc (normalCDF a) (normalCDF b) from ⟨ha.le,hb.le⟩)
  have hq' : IsLeast {t | η ≤ normalCDF t} q := by
    refine ⟨hq.ge,?_⟩
    intro t ht
    change η ≤ normalCDF t at ht
    apply normalCDF_strictMono.le_iff_le.mp
    simpa only [hq] using ht
  rwa [normalQuantile,hq'.csInf_eq]

private theorem narrow_fiber_half (δ : ℝ) (hN : NarrowParameters δ) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ, z.Coprime (outsideLevel B) →
      ∀ q : Pick B, fiberP δ B z q ≤ 1/2 := by
  obtain ⟨_,hδ,_,C,_,_,B₁,hB₁⟩ := hN
  have hγ : 0 < 3/4-2*δ := by linarith
  have hlim : Tendsto (fun x : ℕ => C*(x:ℝ)^(2*δ-3/4)) atTop (nhds 0) := by
    rw [show 2*δ-3/4 = -(3/4-2*δ) by ring]
    simpa using ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)))
  refine ⟨max B₁ K,?_⟩
  intro B hB z hz q
  exact (((hB₁ B ((le_max_left _ _).trans hB) z hz).2.2 q.val q.property).trans
    (hK B ((le_max_right _ _).trans hB)).le)

private theorem logB_pos {B : ℕ} (hB : 2 ≤ B) : 0 < logB B :=
  Real.log_pos (by exact_mod_cast (show 1 < B by omega))

private theorem sqrt_fifth {L : ℝ} (hL : 0 ≤ L) : Real.sqrt (L^5) = L^(5/2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 5, ← Real.rpow_mul hL]
  norm_num

private theorem normal_quantile_slope (q : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → t ≤ 1 →
      a*t ≤ normalCDF (q+t)-normalCDF q ∧ a*t ≤ normalCDF q-normalCDF (q-t) := by
  obtain ⟨a,ha,hs⟩ := normalCDF_compact_slope (a := q-1) (b := q+1) (by linarith)
  refine ⟨a,ha,?_⟩
  intro t ht ht'
  have hq : q ∈ Set.Icc (q-1) (q+1) := ⟨by linarith,by linarith⟩
  have h₁ := hs q (q+t) hq ⟨by linarith,by linarith⟩ (by linarith)
  have h₂ := hs (q-t) q ⟨by linarith,by linarith⟩ hq (by linarith)
  exact ⟨by simpa using h₁,by simpa using h₂⟩

/-- The fixed-error quantile conclusion from the exact hypothesis stated in
the preceding manuscript theorem. No continuity of the finite-fiber error
and no assumptions about the attainment of its budget infimum are used. -/
theorem fixed_quantiles_from_exact_gaussian (hG : ExactSpectralGaussian) :
    FixedErrorQuantiles := by
  intro δ hN ε hε hε'
  let q := normalQuantile (1-ε)
  have hq : normalCDF q = 1-ε := normalQuantile_exact (by linarith) (by linarith)
  obtain ⟨a,ha,hslope⟩ := normal_quantile_slope q
  obtain ⟨c,C,hc,hC,B₁,hB₁⟩ := hG δ hN
  obtain ⟨K,hK⟩ := narrow_fiber_half δ hN
  have hlog : Tendsto (fun n : ℕ => logB n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (logB n)^(-(3/2:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/2 by norm_num)).comp hlog
  obtain ⟨N,hN'⟩ := eventually_atTop.mp
    (hsmall.eventually (eventually_lt_nhds (show (0:ℝ) < a/(2*C) by positivity)))
  refine ⟨Real.sqrt C*(2*C/a),by positivity,max K (max B₁ (max 2 N)),?_⟩
  intro B hB z hz
  have h₂ : 2 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
  have hL : 0 < logB B := logB_pos h₂
  have hB₁' := (le_max_left B₁ (max 2 N)).trans ((le_max_right _ _).trans hB)
  have hp (i : Pick B) : fiberP δ B z i < 1 :=
    (hK B ((le_max_left _ _).trans hB) z hz i).trans_lt (by norm_num)
  obtain ⟨_,_,_,_,hvL,hvU,hErr⟩ := hB₁ B hB₁' z hz
  let L := logB B
  let m := bernoulliMean (fiberP δ B z) (fiberLog B)
  let v := bernoulliVar (fiberP δ B z) (fiberLog B)
  let η := C*L^(-(3/2:ℝ))
  have hvpos : 0 < v := (show 0 < c*(logB B)^5 by positivity).trans_le hvL
  have hη : 0 < η := by dsimp [η,L]; positivity
  have hnear : 2*η/a ≤ 1 := by
    have hsmall' := hN' B ((le_max_right 2 N).trans
      ((le_max_right B₁ _).trans ((le_max_right _ _).trans hB)))
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall'
    apply (div_le_iff₀ ha).mpr
    dsimp [η,L]
    linarith
  have hbr := error_quantile_bracket (bestFiberError δ B z) normalCDF m (Real.sqrt v)
    q ε η a (best_fiber_error_antitone δ B z hp) (Real.sqrt_pos.mpr hvpos)
    hη ha hq hslope hnear (by
      intro t
      simpa only [mul_comm (Real.sqrt v) t] using hErr t)
  change |fiberQuantile δ B z ε - (m+Real.sqrt v*q)| ≤ Real.sqrt C*(2*C/a)*L
  apply hbr.trans
  have hv := Real.sqrt_le_sqrt hvU
  change Real.sqrt v ≤ Real.sqrt (C*L^5) at hv
  rw [Real.sqrt_mul hC.le, sqrt_fifth hL.le] at hv
  calc
    _ ≤ (Real.sqrt C*L^(5/2:ℝ)) * (2*η/a) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = (Real.sqrt C*(2*C/a)) * (L^(5/2:ℝ)*L^(-(3/2:ℝ))) := by dsimp [η,L]; ring
    _ = _ := by rw [← Real.rpow_add hL]; norm_num [L]

/-- Sum of third absolute central moments of independently weighted
Bernoulli factors. This finite expression avoids a probabilistic assumption
about the tails themselves. -/
def bernoulliThird {I : Type*} [Fintype I] (p ℓ : I → ℝ) : ℝ :=
  ∑ i, (ℓ i)^3*((1-p i)*|p i|^3+p i*|1-p i|^3)

/-- Precise finite weighted-Bernoulli specialization of the classical
Berry–Esseen theorem. This proposition specifies the analytic input. -/
def WeightedBernoulliBerryEsseen : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (I : Type) [Fintype I] (p ℓ : I → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ ℓ i) →
    0 < bernoulliVar p ℓ → ∀ t : ℝ,
    |bernoulliTail p ℓ (bernoulliMean p ℓ + t*Real.sqrt (bernoulliVar p ℓ))
      - (1-normalCDF t)| ≤ K * bernoulliThird p ℓ / (Real.sqrt (bernoulliVar p ℓ))^3

private theorem bernoulli_cubic_factor {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (1-p)*|p|^3 + p*|1-p|^3 ≤ 2*p := by
  have hh : 0 ≤ 1-p := sub_nonneg.mpr h₁
  rw [abs_of_nonneg h₀, abs_of_nonneg hh]
  have hp2 : p^2 ≤ 1 := pow_le_one₀ h₀ h₁
  have hp3 : p^3 ≤ p := by
    calc
      _ = p^2*p := by ring
      _ ≤ 1*p := mul_le_mul_of_nonneg_right hp2 h₀
      _ = _ := by ring
  have ht1 : (1-p)*p^3 ≤ p := by
    calc
      _ ≤ 1*p^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p^3 := one_mul _
      _ ≤ p := hp3
  have ht2 : p*(1-p)^3 ≤ p := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hh (by linarith)) h₀
  linarith

private theorem bernoulli_third_bound {I : Type*} [Fintype I] (p ℓ : I → ℝ)
    (L A : ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hℓ : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ L)
    (hM : (∑ i, p i) ≤ A*L^3) (hL : 0 ≤ L) :
    bernoulliThird p ℓ ≤ 2*A*L^6 := by
  unfold bernoulliThird
  calc
    _ ≤ ∑ i, (2*L^3)*p i := by
      apply Finset.sum_le_sum
      intro i _
      have hpow := pow_le_pow_left₀ (hℓ i).1 (hℓ i).2 3
      calc
        _ ≤ (ℓ i)^3*(2*p i) := mul_le_mul_of_nonneg_left
          (bernoulli_cubic_factor (hp i).1 (hp i).2) (by positivity [(hℓ i).1])
        _ ≤ L^3*(2*p i) := mul_le_mul_of_nonneg_right hpow (by positivity [(hp i).1])
        _ = _ := by ring
    _ = (2*L^3)*(∑ i,p i) := by rw [Finset.mul_sum]
    _ ≤ (2*L^3)*(A*L^3) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

private theorem cubic_ratio_bound {L A c K T v : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hc : 0 < c) (hK : 0 < K)
    (hT : T ≤ 2*A*L^6) (hv : c*L^5 ≤ v) :
    K*T/(Real.sqrt v)^3 ≤ (K*(2*A)/(Real.sqrt c)^3)*L^(-(3/2:ℝ)) := by
  have hvpos : 0 < v := (show 0 < c*L^5 by positivity).trans_le hv
  have hsc : (Real.sqrt c)^3 > 0 := by positivity
  have hden₀ : (Real.sqrt c)^3 * L^(15/2:ℝ) ≤ (Real.sqrt v)^3 := by
    have h₁ := Real.sqrt_le_sqrt hv
    rw [Real.sqrt_mul hc.le, sqrt_fifth hL.le] at h₁
    have h₂ := pow_le_pow_left₀ (show 0 ≤ Real.sqrt c * L^(5/2:ℝ) by positivity) h₁ 3
    rw [mul_pow,← Real.rpow_natCast (L^(5/2:ℝ)) 3,← Real.rpow_mul hL.le] at h₂
    norm_num at h₂ ⊢
    exact h₂
  calc
    _ ≤ K*(2*A*L^6)/(Real.sqrt v)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hK.le) (by positivity)
    _ ≤ K*(2*A*L^6)/((Real.sqrt c)^3*L^(15/2:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden₀
    _ = (K*(2*A)/(Real.sqrt c)^3)*(L^(6:ℝ)/L^(15/2:ℝ)) := by
      rw [show L^(6:ℝ) = L^(6:ℕ) by simpa using Real.rpow_natCast L 6]
      ring
    _ = _ := by rw [← Real.rpow_sub hL]; norm_num

/-- Every arithmetic, Fourier, and scaling step of the Gaussian result,
reduced to the finite weighted-Bernoulli Berry–Esseen inequality. -/
theorem spectral_from_weighted_berry_esseen (hBE : WeightedBernoulliBerryEsseen) :
    ExactSpectralGaussian := by
  intro δ hN
  obtain ⟨K,hK,hBE⟩ := hBE
  obtain ⟨c,C,hc,hC,B₁,hB₁⟩ := narrow_exact_spectral δ hN
  obtain ⟨B₂,hB₂⟩ := narrow_fiber_half δ hN
  obtain ⟨_,_,a,A,ha,hA,B₀,hB₀⟩ := hN
  let C₁ := K*(2*A)/(Real.sqrt c)^3
  refine ⟨c,max C C₁,hc,hC.trans_le (le_max_left _ _),max (max B₀ B₁) (max 2 B₂),?_⟩
  intro B hB z hz
  have h₂ := (le_max_left 2 B₂).trans ((le_max_right _ _).trans hB)
  have hL : 0 < logB B := logB_pos h₂
  have hB₁' := (le_max_right B₀ B₁).trans ((le_max_left _ _).trans hB)
  have hB₀' := (le_max_left B₀ B₁).trans ((le_max_left _ _).trans hB)
  obtain ⟨hex,hneg,hmL,hmU,hvL,hvU⟩ := hB₁ B hB₁' z hz
  let p := fiberP δ B z
  let ℓ := fiberLog B
  let m := bernoulliMean p ℓ
  let v := bernoulliVar p ℓ
  let L := logB B
  have hp (i : Pick B) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨by unfold p fiberP narrowProb; positivity, ?_⟩
    exact (hB₂ B ((le_max_right _ _).trans ((le_max_right _ _).trans hB)) z hz i).trans
      (by norm_num)
  have hp' (i : Pick B) : p i < 1 :=
    (hB₂ B ((le_max_right _ _).trans ((le_max_right _ _).trans hB)) z hz i).trans_lt
      (by norm_num)
  have hℓ (i : Pick B) : 0 ≤ ℓ i ∧ ℓ i ≤ L := by
    have hi : (0 : ℝ) < i.val := by exact_mod_cast (selected_prime i.property).pos
    exact ⟨Real.log_nonneg (by exact_mod_cast (selected_prime i.property).one_lt.le),
      Real.log_le_log hi (by exact_mod_cast selected_le i.property)⟩
  have hM : (∑ i : Pick B, p i) ≤ A*L^3 := by
    unfold p fiberP
    rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z)]
    exact (hB₀ B hB₀' z hz).2.1
  have hv : 0 < v := (show 0 < c*(logB B)^5 by positivity).trans_le hvL
  refine ⟨hex,hneg,hmL,hmU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hvL,hvU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  intro t
  change |bestFiberError δ B z (m+t*Real.sqrt v) - (1-normalCDF t)| ≤ max C C₁*L^(-(3/2:ℝ))
  rw [exact_fiber_spectral_law δ B z (m+t*Real.sqrt v) hp']
  refine (hBE (Pick B) p ℓ hp (fun i => (hℓ i).1) hv t).trans ?_
  exact (cubic_ratio_bound hL hA hc hK (bernoulli_third_bound p ℓ L A hp hℓ hM hL.le) hvL).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem fixed_quantiles_from_weighted_berry_esseen (hBE : WeightedBernoulliBerryEsseen) :
    FixedErrorQuantiles :=
  fixed_quantiles_from_exact_gaussian (spectral_from_weighted_berry_esseen hBE)

/-- The standard measure-theoretic uniform Berry--Esseen statement for
independent centered finite families at unit total variance. -/
def IndependentRealBerryEsseen : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ),
        (∀ i, Measurable (X i)) →
        iIndepFun X μ →
        (∀ i, ∫ ω, X i ω ∂μ = 0) →
        (∀ i, MemLp (X i) 3 μ) →
        (∑ i, variance (X i) μ) = 1 →
        ∀ x : ℝ,
          |cdf (μ.map (fun ω ↦ ∑ i, X i ω)) x - cdf stdGaussian x| ≤
            C * (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ)

private def boolCoin (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨p,hp⟩

private instance (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : IsProbabilityMeasure (boolCoin p hp) := by
  unfold boolCoin
  infer_instance

private theorem boolCoin_point (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (y : Bool) :
    (boolCoin p hp).real {y} = if y then p else 1-p := by
  cases y
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p,hp⟩ (by simp) (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p,hp⟩ (by simp) (by simp) (by simp)

private def coinProduct {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    Measure (I → Bool) :=
  Measure.pi (fun i => boolCoin (p i) (hp i))

private instance {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    IsProbabilityMeasure (coinProduct p hp) := by
  unfold coinProduct
  infer_instance

private theorem coinProduct_point {I : Type} [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (y : I → Bool) :
    (coinProduct p hp).real {y} = bernoulliWeight p y := by
  unfold coinProduct Measure.real bernoulliWeight
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => boolCoin_point (p i) (hp i) (y i))

private theorem coinProduct_event {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Set (I → Bool)) :
    (coinProduct p hp).real s = ∑ y : I → Bool, if y ∈ s then bernoulliWeight p y else 0 := by
  classical
  let F := (Finset.univ : Finset (I → Bool)).filter (· ∈ s)
  have hF : (⋃ y ∈ F, ({y} : Set (I → Bool))) = s := by
    ext y
    simp [F]
  rw [← Finset.sum_filter]
  change (coinProduct p hp).real s = ∑ y ∈ F, bernoulliWeight p y
  conv_lhs => rw [← hF]
  rw [measureReal_biUnion_finset (f := fun y : I → Bool => {y}) ?_ (fun _ _ => measurableSet_singleton _)]
  · exact Finset.sum_congr rfl (fun y _ => coinProduct_point p hp y)
  · intro a ha b hb hab
    simpa [Set.disjoint_singleton] using hab

private theorem coinProduct_tail {I : Type} [Fintype I] (p ℓ : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (D : ℝ) :
    (coinProduct p hp).real {y | D < ∑ i, if y i then ℓ i else 0} = bernoulliTail p ℓ D := by
  rw [coinProduct_event]
  rfl

private theorem coin_eval_integral {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : I) (f : Bool → ℝ) :
    ∫ y : I → Bool, f (y i) ∂coinProduct p hp = p i * f true + (1-p i) * f false := by
  have h := measurePreserving_eval (fun i => boolCoin (p i) (hp i)) i
  have he := integral_map (μ := coinProduct p hp) h.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable
  have heq : (coinProduct p hp).map (Function.eval i) = boolCoin (p i) (hp i) := h.map_eq
  rw [heq] at he
  change (∫ y : I → Bool, f (y i) ∂coinProduct p hp) = _
  rw [← he]
  exact integral_bernoulliMeasure true false ⟨p i,hp i⟩ f

/-- Apply the independent-summand formulation to the finite Boolean
product probability, verifying its atom law, independence, normalization,
third absolute moment, and CDF complement within Lean. -/
theorem weighted_berry_esseen_from_independent_real (hBE : IndependentRealBerryEsseen) :
    WeightedBernoulliBerryEsseen := by
  obtain ⟨K,hK,hBE⟩ := hBE
  refine ⟨K,hK,?_⟩
  intro I _ p ℓ hp hℓ hv t
  let μ := coinProduct p hp
  let v := bernoulliVar p ℓ
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hs2 : s^2 = v := Real.sq_sqrt hv.le
  let Y (i : I) (b : Bool) := ((if b then ℓ i else 0)-ℓ i*p i)/s
  let X (i : I) (y : I → Bool) := Y i (y i)
  have hX (i : I) : Measurable (X i) :=
    (measurable_of_finite (Y i)).comp (measurable_pi_apply i)
  have hi : iIndepFun X μ := iIndepFun_pi (μ := fun i => boolCoin (p i) (hp i))
    (X := Y) (fun i => (measurable_of_finite (Y i)).aemeasurable)
  have hm (i : I) : ∫ y, X i y ∂μ = 0 := by
    change (∫ y : I → Bool, Y i (y i) ∂coinProduct p hp) = 0
    rw [coin_eval_integral]
    dsimp [Y]
    ring
  have hlp (i : I) : MemLp (X i) 3 μ :=
    MemLp.of_bound (hX i).aestronglyMeasurable (max ‖Y i true‖ ‖Y i false‖)
      (Filter.Eventually.of_forall (fun y => by
        unfold X
        cases h : y i
        · exact le_max_right _ _
        · exact le_max_left _ _))
  have hvi (i : I) : variance (X i) μ = (ℓ i)^2*p i*(1-p i)/s^2 := by
    rw [variance_eq_integral (hX i).aemeasurable, hm i]
    simp only [sub_zero]
    change (∫ y : I → Bool, (Y i (y i))^2 ∂coinProduct p hp) = _
    rw [coin_eval_integral (f := fun b => (Y i b)^2)]
    dsimp [Y]
    field_simp [hs.ne']
    <;> ring
  have hV : (∑ i, variance (X i) μ) = 1 := by
    simp_rw [hvi]
    rw [← Finset.sum_div, hs2]
    exact div_self hv.ne'
  have hcubic (i : I) :
      (∫ y, |X i y|^3 ∂μ) = (ℓ i)^3*((1-p i)*|p i|^3+p i*|1-p i|^3)/s^3 := by
    change (∫ y : I → Bool, |Y i (y i)|^3 ∂coinProduct p hp) = _
    rw [coin_eval_integral (f := fun b => |Y i b|^3)]
    simp only [Y,ite_true,Bool.false_eq_true,ite_false,abs_div,abs_of_pos hs, zero_sub]
    rw [show ℓ i-ℓ i*p i = ℓ i*(1-p i) by ring]
    simp only [abs_mul, abs_neg, abs_of_nonneg (hℓ i)]
    ring
  have hsum (y : I → Bool) :
      (∑ i, X i y) = ((∑ i, if y i then ℓ i else 0)-bernoulliMean p ℓ)/s := by
    simp only [X,Y,← Finset.sum_div,Finset.sum_sub_distrib,bernoulliMean]
  let S : Set (I → Bool) := {y | (∑ i, X i y) ≤ t}
  have hS : MeasurableSet S := Set.Finite.measurableSet (Set.toFinite S)
  have hmap :
      cdf (μ.map (fun y => ∑ i, X i y)) t = μ.real S := by
    rw [cdf_eq_real, Measure.real, Measure.map_apply (measurable_of_finite _) measurableSet_Iic]
    rfl
  have htail_set :
      Sᶜ = {y | bernoulliMean p ℓ+t*Real.sqrt (bernoulliVar p ℓ) < ∑ i, if y i then ℓ i else 0} := by
    ext y
    change ¬ (∑ i, X i y) ≤ t ↔ _
    rw [not_le, hsum, lt_div_iff₀ hs]
    change t*s < (∑ i, if y i then ℓ i else 0)-bernoulliMean p ℓ ↔
      bernoulliMean p ℓ+t*s < (∑ i, if y i then ℓ i else 0)
    constructor <;> intro h <;> linarith
  have htail :
      μ.real Sᶜ = bernoulliTail p ℓ
        (bernoulliMean p ℓ+t*Real.sqrt (bernoulliVar p ℓ)) := by
    rw [htail_set]
    exact coinProduct_tail p ℓ hp _
  have hcomp := probReal_add_probReal_compl (μ := μ) hS
  rw [htail] at hcomp
  have h := hBE μ X hX hi hm hlp hV t
  rw [hmap, ← normalCDF_eq_cdf] at h
  simp_rw [hcubic, ← Finset.sum_div] at h
  change |μ.real S-normalCDF t| ≤ K*(bernoulliThird p ℓ/s^3) at h
  have hh :
      |bernoulliTail p ℓ (bernoulliMean p ℓ+t*Real.sqrt (bernoulliVar p ℓ)) -
        (1-normalCDF t)| = |μ.real S-normalCDF t| := by
    have hx : bernoulliTail p ℓ (bernoulliMean p ℓ+t*Real.sqrt (bernoulliVar p ℓ)) -
        (1-normalCDF t) = -(μ.real S-normalCDF t) := by linarith
    rw [hx,abs_neg]
  rw [hh]
  change _ ≤ K*bernoulliThird p ℓ/s^3
  simpa only [mul_div_assoc] using h

#print axioms weighted_berry_esseen_from_independent_real

/-- The upstream uniform Berry--Esseen theorem is kernel-checked under the
project's Lean version; specialize its constant and unfold its moment sum. -/
theorem independent_real_berry_esseen : IndependentRealBerryEsseen := by
  refine ⟨thirdMomentBerryEsseenConstant, thirdMomentBerryEsseenConstant_pos, ?_⟩
  intro I Ω _ _ μ _ X hmeas hind hmean hlp hvar t
  have hlp₂ (i : I) : MemLp (X i) 2 μ := (hlp i).mono_exponent (by norm_num)
  have h₃ (i : I) : Integrable (fun ω => |X i ω|^3) μ := by
    simpa only [Real.norm_eq_abs] using
      (hlp i).integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
  exact uniformBerryEsseen_thirdMoment hlp₂ hmeas hind hmean hvar h₃ t

theorem weighted_bernoulli_berry_esseen : WeightedBernoulliBerryEsseen :=
  weighted_berry_esseen_from_independent_real independent_real_berry_esseen

theorem exact_spectral_gaussian_proved : ExactSpectralGaussian :=
  spectral_from_weighted_berry_esseen weighted_bernoulli_berry_esseen

theorem fixed_error_quantiles_proved : FixedErrorQuantiles :=
  fixed_quantiles_from_exact_gaussian exact_spectral_gaussian_proved

#print axioms independent_real_berry_esseen
#print axioms weighted_bernoulli_berry_esseen
#print axioms exact_spectral_gaussian_proved
#print axioms fixed_error_quantiles_proved

#print axioms spectral_from_weighted_berry_esseen
#print axioms fixed_quantiles_from_weighted_berry_esseen
#print axioms fixed_quantiles_from_exact_gaussian
#print axioms normalCDF_compact_slope
#print axioms normalCDF_continuous
#print axioms normalCDF_strictMono
#print axioms normalQuantile_exact
end
end QuarterBarrier.Manuscript
