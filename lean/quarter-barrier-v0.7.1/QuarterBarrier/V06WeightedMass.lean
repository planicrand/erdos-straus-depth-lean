import QuarterBarrier.Manuscript.Rates
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # v0.6, Lemma `lem:weightedmass`: the continuous-test step

The arithmetic input is stated separately as `RectangleMass`: uniform convergence
for the mass of every half-open u-slice, on the *same* exterior fibers. The
measure τ is the target measure on the u-axis. No counting theorem or GRH
implication is postulated. All sums below use the manuscript's actual primes,
weights and exterior modulus.
-/

open Set Filter MeasureTheory
open QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WeightedMass
noncomputable section
attribute [local instance] Classical.propDecidable

def sliced (K : Finset Box) (B z : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ q ∈ (boxSelected K B).filter (fun q => logB q / logB B ∈ Ico a b),
    boxLocalProb K B q z / (logB B)^3 * f (logB q / logB B)

def UniformFiberLimit (K : Finset Box) (g : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
    |g B z - r| ≤ ε

/-- This is a hypothesis on unweighted counts only, not on test functions. -/
def RectangleMass (K : Finset Box) (τ : Measure ℝ) : Prop :=
  ∀ a b : ℝ, 1/2 ≤ a → a ≤ b → b ≤ 1 →
    UniformFiberLimit K (fun B z => sliced K B z a b (fun _ => 1)) (τ.real (Ico a b))

variable {K : Finset Box} {τ : Measure ℝ} [IsFiniteMeasure τ] {f : ℝ → ℝ}

lemma sliced_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (K : Finset Box)
    (B z : ℕ) (f : ℝ → ℝ) :
    sliced K B z a c f = sliced K B z a b f + sliced K B z b c f := by
  unfold sliced
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mem_Ico]
  split_ifs <;> simp_all only [add_zero, zero_add]
  all_goals grind

lemma sample_error (K : Finset Box) (B z : ℕ) {a b θ : ℝ}
    (hosc : ∀ x ∈ Ico a b, |f x - f a| ≤ θ) :
    |sliced K B z a b f - sliced K B z a b (fun _ => 1) * f a| ≤
      θ * sliced K B z a b (fun _ => 1) := by
  unfold sliced
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hn : 0 ≤ boxLocalProb K B q z / (logB B)^3 := by
    have hl : 0 ≤ logB B := Real.log_natCast_nonneg B
    unfold boxLocalProb
    positivity
  rw [mul_one, ← mul_sub, abs_mul, abs_of_nonneg hn, mul_comm θ]
  exact mul_le_mul_of_nonneg_left (hosc _ (Finset.mem_filter.mp hq).2) hn

lemma target_error {a b θ : ℝ} (hfi : IntegrableOn f (Ico a b) τ)
    (hosc : ∀ x ∈ Ico a b, |f x - f a| ≤ θ) :
    |(∫ x in Ico a b, f x ∂τ) - τ.real (Ico a b) * f a| ≤ θ * τ.real (Ico a b) := by
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => f x - f a)
    (measure_lt_top τ (Ico a b)) (C := θ) (fun x hx => by simpa using hosc x hx)
  rw [MeasureTheory.integral_sub (μ := τ.restrict (Ico a b)) (f := f) (g := fun _ => f a) hfi (integrable_const _), setIntegral_const,
    smul_eq_mul, Real.norm_eq_abs] at h
  exact h

private def Approx (K : Finset Box) (τ : Measure ℝ) (f : ℝ → ℝ) (θ a b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
    |sliced K B z a b f - ∫ x in Ico a b, f x ∂τ| ≤
      θ * (sliced K B z a b (fun _ => 1) + τ.real (Ico a b)) + η

private lemma approx_small (h : RectangleMass K τ) {a b θ : ℝ}
    (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hfi : IntegrableOn f (Ico a b) τ)
    (hosc : ∀ x ∈ Ico a b, |f x - f a| ≤ θ) :
    Approx K τ f θ a b := by
  intro η hη
  have hd : 0 < |f a| + 1 := by positivity
  filter_upwards [h a b ha hab hb (η / (|f a| + 1)) (div_pos hη hd)] with B hB
  intro z hz
  let m := sliced K B z a b (fun _ => 1)
  let r := τ.real (Ico a b)
  have hh : |m - r| * (|f a| + 1) ≤ η := (le_div_iff₀ hd).mp (hB z hz)
  have hc : |m * f a - r * f a| ≤ η := by
    rw [← sub_mul, abs_mul]
    linarith [abs_nonneg (m - r)]
  refine (abs_sub_le _ (m * f a) _).trans ?_
  refine (add_le_add (sample_error K B z hosc) (abs_sub_le _ (r * f a) _)).trans ?_
  rw [abs_sub_comm (r * f a)]
  refine (add_le_add le_rfl (add_le_add hc (target_error hfi hosc))).trans ?_
  exact le_of_eq (by ring)


private lemma approx_join {a b c θ : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi : IntegrableOn f (Ico a b) τ) (hj : IntegrableOn f (Ico b c) τ)
    (h₁ : Approx K τ f θ a b) (h₂ : Approx K τ f θ b c) :
    Approx K τ f θ a c := by
  intro η hη
  filter_upwards [h₁ (η/2) (by positivity), h₂ (η/2) (by positivity)] with B hB hB'
  intro z hz
  have hd : Disjoint (Ico a b) (Ico b c) :=
    disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1
  rw [sliced_add hab hbc, sliced_add hab hbc, ← Ico_union_Ico_eq_Ico hab hbc,
      setIntegral_union hd measurableSet_Ico hi hj, measureReal_union hd measurableSet_Ico,
      add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hB z hz) (hB' z hz)).trans (le_of_eq (by ring)))

/-- Build a finite step approximation by cutting off one half-open interval
at a time. The mass error η can be chosen separately on each piece. -/
private lemma approx_all (h : RectangleMass K τ) (hf : ContinuousOn f (Icc (1/2) 1))
    {θ : ℝ} (hθ : 0 < θ) : Approx K τ f θ (1/2) 1 := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) θ hθ
  have hi : ∀ a b : ℝ, 1/2 ≤ a → b ≤ 1 → IntegrableOn f (Ico a b) τ :=
    fun a b ha hb => (hf.integrableOn_compact isCompact_Icc).mono_set
      fun _ hx => ⟨ha.trans hx.1, hx.2.le.trans hb⟩
  have hs : ∀ a b : ℝ, 1/2 ≤ a → a ≤ b → b ≤ 1 → b-a ≤ δ/2 →
      Approx K τ f θ a b := by
    intro a b ha hab hb hlen
    apply approx_small h ha hab hb (hi a b ha hb)
    intro x hx
    have hx' : dist x a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    simpa only [Real.dist_eq] using
      (hu x ⟨ha.trans hx.1, hx.2.le.trans hb⟩ a ⟨ha, hab.trans hb⟩ hx').le
  have hind : ∀ n : ℕ, ∀ a : ℝ, 1/2 ≤ a → a ≤ 1 → 1-a ≤ n*(δ/2) →
      Approx K τ f θ a 1 := by
    intro n
    induction n with
    | zero =>
      intro a ha ha' hlen
      simp only [Nat.cast_zero, zero_mul] at hlen
      exact hs a 1 ha ha' le_rfl (by linarith)
    | succ n ih =>
      intro a ha ha' hlen
      rw [Nat.cast_succ, add_mul, one_mul] at hlen
      by_cases he : 1-a ≤ δ/2
      · exact hs a 1 ha ha' le_rfl he
      have hcut : a ≤ a + δ/2 := by linarith
      have htop : a + δ/2 ≤ 1 := by linarith
      exact approx_join hcut htop (hi _ _ ha htop) (hi _ _ (ha.trans hcut) le_rfl)
        (hs _ _ ha hcut htop (by linarith)) (ih _ (ha.trans hcut) htop (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt ((1-1/2) / (δ/2))
  exact hind n _ le_rfl (by norm_num) ((div_lt_iff₀ (by positivity)).mp hn).le

lemma sliced_full (hv : validUnion K) (B z : ℕ) (f : ℝ → ℝ) :
    sliced K B z (1/2) 1 f =
      (∑ q ∈ boxSelected K B, boxLocalProb K B q z * f (logB q / logB B)) / (logB B)^3 := by
  unfold sliced
  have hs : ∀ q ∈ boxSelected K B, logB q / logB B ∈ Ico (1/2) 1 := by
    intro q hq
    obtain ⟨k, hk, hu⟩ := (Finset.mem_filter.mp hq).2.2
    have hv' := hv.1 k hk
    exact ⟨hv'.1.le.trans hu.1, hu.2.trans hv'.2.2.1⟩
  rw [Finset.filter_true_of_mem hs, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Uniform weighted mass, conditional only on the corresponding unweighted
interval masses. The upper endpoint is excluded, as it is in every valid box. -/
theorem weighted_mass_of_rectangles (hv : validUnion K) (h : RectangleMass K τ)
    (hf : ContinuousOn f (Icc (1/2) 1)) :
    UniformFiberLimit K (fun B z =>
      (∑ q ∈ boxSelected K B, boxLocalProb K B q z * f (logB q / logB B)) / (logB B)^3)
      (∫ x in Ico (1/2) 1, f x ∂τ) := by
  intro ε hε
  let r := τ.real (Ico (1/2) 1)
  have hr : 0 ≤ r := measureReal_nonneg
  let θ := (ε/2) / (2*r+1)
  have hθ : 0 < θ := by unfold θ; positivity
  filter_upwards [h (1/2) 1 le_rfl (by norm_num) le_rfl 1 one_pos,
    approx_all h hf hθ (ε/2) (by positivity)] with B hm he
  intro z hz
  rw [← sliced_full hv B z f]
  refine (he z hz).trans ?_
  have hm' : sliced K B z (1/2) 1 (fun _ => 1) + r ≤ 2*r+1 := by
    have hn : sliced K B z (1/2) 1 (fun _ => 1) - r ≤ 1 := (abs_le.mp (hm z hz)).2
    linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left hm' hθ.le) le_rfl).trans ?_
  rw [show θ * (2*r+1) = ε/2 from div_mul_cancel₀ _ (by positivity)]
  linarith

/-- The first moment specialization, with the original log q and L⁴ normalization. -/
theorem log_moment_of_rectangles (hv : validUnion K) (h : RectangleMass K τ) :
    UniformFiberLimit K (fun B z =>
      (∑ q ∈ boxSelected K B, boxLocalProb K B q z * logB q) / (logB B)^4)
      (∫ x in Ico (1/2) 1, x ∂τ) := by
  intro ε hε
  filter_upwards [weighted_mass_of_rectangles hv h (f := fun x => x)
    continuousOn_id ε hε] with B hB
  intro z hz
  have he : (∑ q ∈ boxSelected K B, boxLocalProb K B q z * (logB q / logB B)) /
      (logB B)^3 = (∑ q ∈ boxSelected K B, boxLocalProb K B q z * logB q) /
      (logB B)^4 := by
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [← he]
  exact hB z hz

#print axioms weighted_mass_of_rectangles
#print axioms log_moment_of_rectangles

end
end QuarterBarrier.PaperV06.WeightedMass
