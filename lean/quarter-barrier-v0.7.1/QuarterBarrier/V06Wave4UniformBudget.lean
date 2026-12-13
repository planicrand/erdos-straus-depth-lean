import QuarterBarrier.V06Wave4Fiber

open Filter
open scoped BigOperators Topology
namespace QuarterBarrier.PaperV06
noncomputable section

theorem eventually_fiber_of_sequences (ok P : ℕ → ℕ → Prop)
    (h : ∀ b z : ℕ → ℕ, Tendsto b atTop atTop → (∀ n, ok (b n) (z n)) →
      ∀ᶠ n in atTop, P (b n) (z n)) :
    ∀ᶠ B in atTop, ∀ z, ok B z → P B z := by
  classical
  by_contra hh
  have ht (n : ℕ) : ∃ B ≥ n, ∃ z, ok B z ∧ ¬P B z := by
    by_contra! hf
    exact hh (eventually_atTop.mpr ⟨n,hf⟩)
  choose b hb z hz using ht
  have hba : Tendsto b atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun m hm => hm.trans (hb m)
  have hp := h b z hba (fun n => (hz n).1)
  obtain ⟨n,hn⟩ := hp.exists
  exact (hz n).2 hn

theorem uniform_fiber_of_seq_limit (ok : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℝ) (r : ℝ)
    (h : ∀ b z : ℕ → ℕ, Tendsto b atTop atTop → (∀ n, ok (b n) (z n)) →
      Tendsto (fun n => f (b n) (z n)) atTop (𝓝 r)) :
    ∀ ε > (0:ℝ), ∀ᶠ B in atTop, ∀ z, ok B z → |f B z-r| ≤ ε := by
  intro ε he
  apply eventually_fiber_of_sequences
  intro b z hb hz
  exact (Metric.tendsto_nhds.mp (h b z hb hz) ε he).mono fun n hn =>
    (by simpa only [Real.dist_eq] using hn : |f (b n) (z n)-r| < ε).le

theorem seq_limit_of_uniform_fiber (ok : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℝ) (r : ℝ)
    (h : ∀ ε > (0:ℝ), ∀ᶠ B in atTop, ∀ z, ok B z → |f B z-r| ≤ ε)
    {b z : ℕ → ℕ} (hb : Tendsto b atTop atTop) (hz : ∀ n, ok (b n) (z n)) :
    Tendsto (fun n => f (b n) (z n)) atTop (𝓝 r) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  exact (hb.eventually (h (ε/2) (by linarith))).mono fun n hn => by
    rw [Real.dist_eq]
    exact (hn _ (hz n)).trans_lt (by linarith)

private theorem p_nonneg_of_valid {S : Stage} {a : ℝ} (h : S.Valid a) (i : S.I) :
    0 ≤ S.p i := by
  unfold Stage.p
  exact Finset.sum_nonneg fun x _ => by split <;> simp [((h.2.2.2 i x).le)]

theorem seq_intensity_of_cost_intensity {S : ℕ → Stage} {a m : ℝ}
    (hv : ∀ n, (S n).Valid a) (hm : 0 < m)
    (hscale : Tendsto (fun n => (S n).scale) atTop atTop)
    (hcost : Tendsto (fun n => (S n).costIntensity/(S n).scale^4) atTop (𝓝 m)) :
    Tendsto (fun n => (S n).intensity) atTop atTop := by
  have hlarge := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hscale).const_mul_atTop
    (show (0:ℝ)<m/2 by positivity)
  refine tendsto_atTop_mono' _ ?_ hlarge
  filter_upwards [(tendsto_order.1 hcost).1 (m/2) (by linarith)] with n hn
  have hs := (hv n).1
  have hc : (S n).costIntensity ≤ (S n).scale * (S n).intensity := by
    unfold Stage.costIntensity Stage.intensity
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((hv n).2.1 i).2 (p_nonneg_of_valid (hv n) i)
  apply (mul_le_mul_iff_right₀ hs).mp
  have hx : (m/2)*(S n).scale^4 ≤ (S n).costIntensity :=
    (le_div_iff₀ (pow_pos hs 4)).mp hn.le
  calc
    _ = (m/2)*(S n).scale^4 := by
      change (S n).scale * (m/2 * (S n).scale^3) = _
      ring
    _ ≤ _ := hx.trans (by simpa [mul_comm] using hc)

private theorem norm_by_scale (S : ℕ → Stage) {m c : ℝ}
    (hm : 0 < m)
    (hcost : Tendsto (fun n => (S n).costIntensity/(S n).scale^4) atTop (𝓝 m))
    (v : ℕ → ℝ) (hv : Tendsto (fun n => v n/(S n).costIntensity) atTop (𝓝 c)) :
    Tendsto (fun n => v n/(S n).scale^4) atTop (𝓝 (c*m)) := by
  refine (hv.mul hcost).congr' ?_
  filter_upwards [(tendsto_order.1 hcost).1 0 hm] with n hn
  have hn' : (S n).costIntensity ≠ 0 := by
    intro h
    simp [h] at hn
  change (v n/(S n).costIntensity)*((S n).costIntensity/(S n).scale^4) = _
  by_cases hzero : (S n).scale = 0
  · simp [hzero]
  · field_simp

/-- Apply the exact sharp factor-two theorem on any cofinal sequence with
positive normalized cost. The normalizer is the fourth power, not the
number of primes. This packages all three optima and the near-full witness. -/
theorem seq_sharp_budgets (hf : SharpFactorTwo) (S : ℕ → Stage) {a m : ℝ}
    (ha : 0 < a) (hv : ∀ n, (S n).Valid a) (hm : 0 < m)
    (hscale : Tendsto (fun n => (S n).scale) atTop atTop)
    (hcost : Tendsto (fun n => (S n).costIntensity/(S n).scale^4) atTop (𝓝 m))
    (hp : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i, (S n).p i < ε) :
    Tendsto (fun n => (S n).minorantBudget/(S n).scale^4) atTop (𝓝 (2*m)) ∧
    (∀ η : ℝ, 0 < η → η < 1 →
      Tendsto (fun n => (S n).errorBudget 1 η/(S n).scale^4) atTop (𝓝 (2*m)) ∧
      Tendsto (fun n => (S n).errorBudget 2 η/(S n).scale^4) atTop (𝓝 m)) ∧
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ D : ℝ, ∃ f : (S n).Assignment → ℝ,
      0 ≤ D ∧ D ≤ (2*m+ε)*(S n).scale^4 ∧ (S n).SupportBudget D f ∧
      (∀ x, f x ≤ (S n).allGood x) ∧ 0 < (S n).expected f ∧
      (1-ε)*(S n).mean ≤ (S n).expected f) := by
  obtain ⟨hmin,⟨D,f,hDf,hD,hmf⟩,hL1,hL2⟩ :=
    hf S a ha hv (seq_intensity_of_cost_intensity hv hm hscale hcost) hp
  refine ⟨norm_by_scale S hm hcost _ hmin,fun η hη hη' => ⟨
    norm_by_scale S hm hcost _ (hL1 η hη hη'), ?_⟩,?_⟩
  · simpa only [one_mul] using norm_by_scale S hm hcost _ (hL2 η hη hη')
  · intro ε hε
    have hD' := norm_by_scale S hm hcost D hD
    filter_upwards [hDf, (tendsto_order.1 hD').2 (2*m+ε) (by linarith),
      (tendsto_order.1 hmf).1 (1-ε) (by linarith), hp 1 zero_lt_one] with n hn hdn hmn hpn
    obtain ⟨hd,hs,hlo,hpos⟩ := hn
    have hs₀ := (hv n).1
    have hmean : 0 < (S n).mean := by
      rw [Stage.mean_prod (S n) (hv n)]
      exact Finset.prod_pos fun i _ => sub_pos.mpr (hpn i)
    exact ⟨D n,f n,hd,(div_le_iff₀ (pow_pos hs₀ 4)).mp hdn.le,hs,hlo,hpos,
      (le_div_iff₀ hmean).mp hmn.le⟩

#print axioms eventually_fiber_of_sequences
#print axioms seq_sharp_budgets

end
end QuarterBarrier.PaperV06
