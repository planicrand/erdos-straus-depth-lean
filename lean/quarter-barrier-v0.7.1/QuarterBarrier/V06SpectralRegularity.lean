import QuarterBarrier.V06SpectralLDP
import QuarterBarrier.V06WeightedMass

open Filter Topology Real MeasureTheory Set
namespace QuarterBarrier.PaperV06.SpectralLDP
noncomputable section

variable {τ : Measure ℝ} [IsFiniteMeasure τ]

private lemma kernel_integrable {f : ℝ → ℝ} (hc : Continuous f) :
    IntegrableOn f (Ico (1/2) 1) τ :=
  (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := 1/2) (b := 1))).mono_set
    Ico_subset_Icc_self

lemma first_integrable (t : ℝ) : IntegrableOn (first t) (Ico (1/2) 1) τ :=
  kernel_integrable (by unfold first; fun_prop)

lemma second_pos (hτ : 0 < τ.real (Ico (1/2) 1)) (t : ℝ) :
    0 < test τ (second t) := by
  have h : ∀ x ∈ Ico ((1:ℝ)/2) 1, 0 < second t x := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    unfold second
    positivity
  have hi : IntegrableOn (second t) (Ico (1/2) 1) τ :=
    kernel_integrable (by unfold second; fun_prop)
  have hn : 0 ≤ᵐ[τ.restrict (Ico (1/2) 1)] second t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact (h x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  rw [inter_eq_self_of_subset_right (show Ico (1/2) 1 ⊆ Function.support (second t) from
    fun x hx => (h x hx).ne')]
  exact ENNReal.toReal_pos_iff.mp hτ |>.1

lemma first_low : Tendsto (fun t => test τ (first t)) atBot (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_id.atBot_mul_const (by norm_num : 0 < (1:ℝ)/2))).const_mul
    (τ.real (Ico (1/2) 1))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact .of_forall fun t => setIntegral_nonneg measurableSet_Ico fun x hx =>
      mul_nonneg (exp_pos _).le (le_trans (by norm_num) hx.1)
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  change (∫ x in Ico (1/2) 1, first t x ∂τ) ≤ τ.real (Ico (1/2) 1) * exp (t * (1/2))
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (first_integrable t) (integrable_const _) measurableSet_Ico ?_
  intro x hx
  exact (mul_le_of_le_one_right (exp_pos _).le hx.2.le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 ht))

lemma first_high (hτ : 0 < τ.real (Ico (1/2) 1)) :
    Tendsto (fun t => test τ (first t)) atTop atTop := by
  have h := ((Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (by norm_num : 0 < (1:ℝ)/2))).atTop_mul_const
    (by norm_num : 0 < (1:ℝ)/2)).atTop_mul_const hτ
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine setIntegral_ge_of_const_le_real measurableSet_Ico (measure_ne_top _ _) ?_
    (first_integrable t)
  intro x hx
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 ht)) hx.1
    (by norm_num) (exp_pos _).le

/-- No smoothness or endpoint assumptions on τ, beyond finite positive mass
on the actual half-open integration interval, are required. -/
theorem regular_test (hτ : 0 < τ.real (Ico (1/2) 1)) :
    Regular (fun t => test τ (kernel t)) := by
  have hd : deriv (fun t => test τ (kernel t)) = fun t => test τ (first t) :=
    funext fun t => (test_first τ t).deriv
  constructor
  · exact fun t => (test_first τ t).differentiableAt
  · rw [hd]; exact continuous_iff_continuousAt.mpr fun t => (test_second τ t).continuousAt
  · rw [hd]
    apply strictMono_of_deriv_pos
    intro t
    rw [(test_second τ t).deriv]
    exact second_pos hτ t
  · rw [hd]; exact first_low
  · rw [hd]; exact first_high hτ

theorem bernoulli_ldp_test {α : Type*} {l : Filter α} {F : α → Fiber} {δ : α → ℝ}
    (hL : Tendsto (fun i => (F i).L) l atTop)
    (hδ : Tendsto δ l (𝓝 0)) (hp : ∀ᶠ i in l, ∀ j, (F i).p j ≤ δ i)
    (hT : WeightedLimit F l (test τ)) (hτ : 0 < τ.real (Ico (1/2) 1)) :
    let K := fun t => test τ (kernel t)
    let m := ∫ x in Ico (1/2) 1, x ∂τ
    (∀ r : ℝ, 0 < r → m < r →
      Tendsto (fun i => log ((F i).err r) / (F i).L ^ 3) l (𝓝 (-rate K r))) ∧
    (∀ r : ℝ, 0 < r → r < m →
      Tendsto (fun i => log (1 - (F i).err r) / (F i).L ^ 3) l (𝓝 (-rate K r))) := by
  have h := bernoulli_ldp hL hδ hp hT (regular_test hτ)
  have h0 : deriv (fun t => test τ (kernel t)) 0 = ∫ x in Ico (1/2) 1, x ∂τ := by
    rw [(test_first τ 0).deriv]
    simp [test, first]
  dsimp only at h
  rw [h0] at h
  exact h

#print axioms regular_test
#print axioms bernoulli_ldp_test
end
end QuarterBarrier.PaperV06.SpectralLDP
