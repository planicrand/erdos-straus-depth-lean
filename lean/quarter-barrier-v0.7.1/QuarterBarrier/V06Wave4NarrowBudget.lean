import QuarterBarrier.V06Wave4Fiber
import QuarterBarrier.V06WaveNarrow

/-! # Uniform sharp cost on the narrow fibres
The finite-product statement applies to sequences. A failure of uniformity
would provide a single sequence of bad exterior coordinates, contradicting
the sequence limit. The Fourier cost is the actual infimum in the manuscript.
-/

open scoped BigOperators Topology
open Filter
namespace QuarterBarrier.PaperV06.NarrowBudget
open QuarterBarrier.Manuscript QuarterBarrier.PaperV06.FiberBudget
noncomputable section
attribute [local instance] Classical.propDecidable

theorem narrow_probability (δ : ℝ) (B z : ℕ) (q : ↥(selected B)) :
    (narrowStage δ B z).p q = narrowProb δ B q.val z := by
  let T := Finset.Icc 1 (q.val-1)
  let E := narrowForbidden δ B q.val z
  have heq : T.filter (fun r => r ∈ E) = E := by
    ext r
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun hr => (Finset.mem_filter.mp hr).1
  change (∑ x : ↥T, if decide (x.val ∈ E) = true then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0) =
    (E.card : ℝ) / ((q.val-1 : ℕ) : ℝ)
  simp only [decide_eq_true_eq]
  have he := Finset.sum_attach T (fun x => if x ∈ E then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0)
  rw [show (∑ x : ↥T, if x.val ∈ E then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0) =
      ∑ x ∈ T, if x ∈ E then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0 from he,
      ← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem narrow_intensity (δ : ℝ) (B z : ℕ) :
    (narrowStage δ B z).intensity = ∑ q ∈ selected B, narrowProb δ B q z := by
  rw [← Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z)]
  exact Finset.sum_congr rfl fun q _ => narrow_probability δ B z q

theorem narrow_cost (δ : ℝ) (B z : ℕ) :
    (narrowStage δ B z).costIntensity =
      ∑ q ∈ selected B, logB q * narrowProb δ B q z := by
  rw [← Finset.sum_coe_sort (selected B) (fun q => logB q * narrowProb δ B q z)]
  exact Finset.sum_congr rfl fun q _ => congrArg (logB q.val * ·) (narrow_probability δ B z q)

theorem narrow_valid (δ : ℝ) {B : ℕ} (hB : 2 ≤ B) (z : ℕ) :
    (narrowStage δ B z).Valid (3/4) := by
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hd (q : ↥(selected B)) : 0 < ((q.val-1 : ℕ) : ℝ) := by
    have hq := (selected_prime q.property).two_le
    exact_mod_cast (by omega : 0 < q.val-1)
  refine ⟨Real.log_pos (by exact_mod_cast (show 1 < B by omega)), ?_, ?_, ?_⟩
  · intro q
    change (3/4)*logB B ≤ logB q.val ∧ logB q.val ≤ logB B
    have hq := (Finset.mem_filter.mp q.property).2.2.1
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hB₀ _) hq
    rw [Real.log_rpow hB₀] at hl
    exact ⟨hl,Real.log_le_log (by exact_mod_cast (selected_prime q.property).pos)
      (by exact_mod_cast selected_le q.property)⟩
  · intro q
    change (∑ _ : ↥(Finset.Icc 1 (q.val-1)), (((q.val-1 : ℕ) : ℝ)⁻¹)) = 1
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] using mul_inv_cancel₀ (hd q).ne'
  · exact fun i _ => inv_pos.mpr (hd i)

/-- Sequential limits over all allowed choices of exterior coordinate
are uniform. No monotone-selection assumption on the coordinate is used. -/
theorem uniform_ratio {g : ℕ → ℕ → ℝ} {L : ℝ}
    (h : ∀ b z : ℕ → ℕ, (∀ n, 2 ≤ b n) → Tendsto b atTop atTop →
      (∀ n, (z n).Coprime (outsideLevel (b n))) →
      Tendsto (fun n => g (b n) (z n)) atTop (𝓝 L)) :
    ∀ ε > (0:ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
      |g B z - L| ≤ ε := by
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  have hb : ∀ n : ℕ, ∃ B ≥ max n 2, ∃ z : ℕ, z.Coprime (outsideLevel B) ∧
      ε < |g B z - L| := fun n => hbad (max n 2)
  choose b hb z hz hg using hb
  have ht : Tendsto b atTop atTop := tendsto_atTop.2 fun m =>
    (eventually_ge_atTop m).mono fun n hn => hn.trans ((le_max_left _ _).trans (hb n))
  have hc := h b z (fun n => (le_max_right _ _).trans (hb n)) ht hz
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hc ε hε).exists
  rw [Real.dist_eq] at hn
  exact (not_lt.mpr (hg n).le) hn

def RareLimit (G : Stage → ℝ) (L : ℝ) : Prop :=
  ∀ S : ℕ → Stage, (∀ n, (S n).Valid (3/4)) →
    Tendsto (fun n => (S n).intensity) atTop atTop →
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i, (S n).p i < ε) →
    Tendsto (fun n => G (S n) / (S n).costIntensity) atTop (𝓝 L)

/-- The same width works for every sequential rare-event budget limit. -/
theorem narrow_transfer (hn : UnconditionalIndependentMass) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ ∀ (G : Stage → ℝ) (L : ℝ), RareLimit G L →
      ∀ ε > (0:ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
        |G (narrowStage δ B z) / (narrowStage δ B z).costIntensity - L| ≤ ε := by
  obtain ⟨δ,c,C,hδ,hδ',hc,_,B₀,hB₀⟩ := hn
  refine ⟨δ,hδ,hδ',?_⟩
  intro G L hG
  apply uniform_ratio
  intro b z hb ht hz
  apply hG (fun n => narrowStage δ (b n) (z n)) (fun n => narrow_valid _ (hb n) _)
  · have hlog : Tendsto (fun B : ℕ => logB B) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlarge : Tendsto (fun n => c*(logB (b n))^3) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (hlog.comp ht)).const_mul_atTop hc
    apply tendsto_atTop_mono' _ _ hlarge
    filter_upwards [ht.eventually_ge_atTop B₀] with n h
    exact (hB₀ _ h _ (hz n)).1.trans_eq (narrow_intensity δ (b n) (z n)).symm
  · intro ε hε
    have hγ : 0 < 3/4-2*δ := by linarith
    have hlim : Tendsto (fun B : ℕ => C*(B:ℝ)^(2*δ-3/4)) atTop (𝓝 0) := by
      rw [show 2*δ-3/4 = -(3/4-2*δ) by ring]
      simpa using ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul C
    filter_upwards [ht.eventually_ge_atTop B₀,
      (hlim.comp ht).eventually (eventually_lt_nhds hε)] with n h hlim'
    intro q
    exact (narrow_probability δ (b n) (z n) q).trans_le
      ((hB₀ _ h _ (hz n)).2.2 _ q.property) |>.trans_lt hlim'

theorem narrow_stage_constant (hn : UnconditionalIndependentMass) (hf : SharpFactorTwo) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧
      ∀ ε > (0 : ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
        |fiberMinorantCost (selected B) B (narrowBad δ B z) /
          (narrowStage δ B z).costIntensity-2| ≤ ε := by
  obtain ⟨δ,hd,hd',h⟩ := narrow_transfer hn
  have ht := h Stage.minorantBudget 2 (fun S hv hi hp =>
    (hf S (3/4) (by norm_num) hv hi hp).1)
  refine ⟨δ,hd,hd',?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with B hB
  intro z hz
  rw [minorant_eq (Q:=selected B) (fun _ hq => selected_prime hq)]
  exact hB z hz

/-- Diagonalize the variable-width lower bound. The selected width depends
only on B, not on the accuracy requested or the exterior coordinate. -/
theorem variable_width_profile :
    ∃ δ : ℕ → ℝ, (∀ B, 0 < δ B ∧ δ B < 1/100) ∧
      ∀ T : ℝ, ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
        T ≤ (narrowStage (δ B) B z).intensity := by
  let P (B n : ℕ) := ∃ α : ℝ, 0 < α ∧ α < 1/100 ∧
    ∀ z : ℕ, z.Coprime (outsideLevel B) → (n:ℝ) ≤ (narrowStage α B z).intensity
  have hP (n : ℕ) : ∀ᶠ B : ℕ in atTop, P B n := by
    filter_upwards [QuarterBarrier.Manuscript.Bias.narrow_mass_diverges_variable_width n] with B h
    obtain ⟨α,ha,ha',hm⟩ := h
    exact ⟨α,ha,ha',fun z hz => (hm z hz).trans_eq (narrow_intensity α B z).symm⟩
  let N (B : ℕ) := Nat.findGreatest (P B) B
  have hN (B : ℕ) : P B (N B) := by
    apply Nat.findGreatest_spec (Nat.zero_le B)
    refine ⟨1/200,by norm_num,by norm_num,?_⟩
    intro z _
    rw [Nat.cast_zero,narrow_intensity]
    exact Finset.sum_nonneg fun _ _ => by unfold narrowProb; positivity
  unfold P at hN
  choose δ hd hd' hm using hN
  refine ⟨δ,fun B => ⟨hd B,hd' B⟩,?_⟩
  intro T
  filter_upwards [eventually_ge_atTop ⌈T⌉₊,hP ⌈T⌉₊] with B hb h
  have hh : ⌈T⌉₊ ≤ N B := Nat.le_findGreatest hb h
  exact fun z hz => (Nat.le_ceil T).trans ((Nat.cast_le.mpr hh).trans (hm B z hz))

/-- An unconditional factor-two theorem for a single variable-width
profile with diverging intensity. This is not a fixed-width conclusion. -/
theorem variable_width_factor_two :
    ∃ δ : ℕ → ℝ, (∀ B, 0 < δ B ∧ δ B < 1/100) ∧
      (∀ T : ℝ, ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
        T ≤ (narrowStage (δ B) B z).intensity) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
        |fiberMinorantCost (selected B) B (narrowBad (δ B) B z) /
          (narrowStage (δ B) B z).costIntensity-2| ≤ ε := by
  obtain ⟨δ,hd,hm⟩ := variable_width_profile
  refine ⟨δ,hd,hm,?_⟩
  apply uniform_ratio
  intro b z hb ht hz
  let S := fun n => narrowStage (δ (b n)) (b n) (z n)
  have hv : ∀ n, (S n).Valid (3/4) := fun n => narrow_valid _ (hb n) _
  have hi : Tendsto (fun n => (S n).intensity) atTop atTop := by
    apply tendsto_atTop.2
    intro T
    exact (ht.eventually (hm T)).mono fun n h => h (z n) (hz n)
  have hp : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i, (S n).p i < ε := by
    intro ε hε
    have hlim : Tendsto (fun B : ℕ => 2*(B:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
        tendsto_natCast_atTop_atTop).const_mul (2:ℝ)
    filter_upwards [(hlim.comp ht).eventually (eventually_lt_nhds hε)] with n hn
    intro i
    have hδ := hd (b n)
    have h1 : (1:ℝ) ≤ b n := by exact_mod_cast (show 1 ≤ b n from le_trans (by decide) (hb n))
    calc
      (S n).p i = narrowProb (δ (b n)) (b n) i.val (z n) := narrow_probability _ _ _ _
      _ ≤ 2*(b n:ℝ)^(2*δ (b n)-3/4) := narrow_local_upper (hb n) hδ.1 (by linarith [hδ.2]) i.property
      _ ≤ 2*(b n:ℝ)^(-(1/2:ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hδ.2])) (by norm_num)
      _ < ε := hn
  apply (sharpFactorTwo_proved S (3/4) (by norm_num) hv hi hp).1.congr
  intro n
  rw [minorant_eq (Q:=selected (b n)) (fun _ hq => selected_prime hq)]
  rfl

#print axioms variable_width_factor_two
#print axioms narrow_valid
#print axioms narrow_intensity
#print axioms narrow_cost
#print axioms narrow_transfer
#print axioms narrow_stage_constant
end
end QuarterBarrier.PaperV06.NarrowBudget
