import QuarterBarrier.V06Wave4BoxDual
import QuarterBarrier.V06Wave4BoxBudget

open Filter
open scoped BigOperators Topology
namespace QuarterBarrier.PaperV06.BoxCRT
open QuarterBarrier.Manuscript SharpFactorTwoProof
noncomputable section

theorem unit_cost_eq (K : Finset Box) (B z : ℕ) :
    (unitStage K B z).costIntensity = (FiberBudget.explicitStage K B z).costIntensity := by
  unfold Stage.costIntensity
  change (∑ i : Pick K B, logB i.val * (unitStage K B z).p i) =
    ∑ i : Pick K B, logB i.val * (FiberBudget.explicitStage K B z).p i
  simp only [unitStage_p,FiberBudget.stageProb]

/-- Any factors r<2 and k<1/2 are simultaneously admissible for the full
group, provided c is strictly smaller than the box cost limit. -/
theorem box_full_certificates {K : Finset Box} (hv : validUnion K)
    {m c r k : ℝ} (hc : 0 < c) (hm : c < m) (hr : 0 < r) (hr' : r < 2)
    (hk : 0 ≤ k) (hk' : k < 1/2)
    (hcost : WeightedMass.UniformFiberLimit K
      (fun B z => (unitStage K B z).costIntensity/(logB B)^4) m) :
    ∀ᶠ B in atTop, FullDualBudget B (r*c*(logB B)^4) (k*r*c*(logB B)^4) := by
  classical
  let allowed := fun B z => 2 ≤ B ∧ Nat.Coprime z (boxOutside K B)
  let W (B z : ℕ) : Prop :=
    ∃ D : StageDual (unitStage K B z),
      (unitStage K B z).KillsBelow (r*c*(logB B)^4) D.sigma ∧
      ∀ ψ : ∀ q : Pick K B, FiberUnit q →* ℂˣ,
        ‖moment D.sigma (fun x => ∏ q, (ψ q (x q) : ℂ))‖ ≤
          Real.exp (-(k*r*c*(logB B)^4))
  have hw : ∀ᶠ B in atTop, ∀ z, allowed B z → W B z := by
    apply eventually_fiber_of_sequences
    intro b z hb hz
    let S := fun n => unitStage K (b n) (z n)
    have hav (n : ℕ) : (S n).Valid (1/2) := unitStage_valid hv (hz n).1 _
    have hm₀ : 0 < m := hc.trans hm
    have hscale : Tendsto (fun n => (S n).scale) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hb
    have hs : Tendsto (fun n => (S n).costIntensity/(S n).scale^4) atTop (𝓝 m) :=
      seq_limit_of_uniform_fiber allowed _ m
        (fun ε he => (hcost ε he).mono fun _ h _ hz => h _ hz.2) hb hz
    have hp (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∀ i, (S n).p i < ε := by
      filter_upwards [hb.eventually (Rate.box_local_small hv (show 0 < ε/2 by linarith))] with n hn i
      have H := unitStage_p K (b n) (z n) i
      change (unitStage K (b n) (z n)).p i < ε
      rw [H]
      exact (hn i.val i.property _).trans_lt (by linarith)
    have ho : ∀ᶠ n in atTop, ∀ i, odds (S n) i ≤
        (4*K.card)/Real.exp ((S n).cost i/2) := by
      filter_upwards [hp (1/2) (by norm_num)] with n hn i
      have hpv : 0 ≤ (S n).p i := ((S n).p_range (hav n) i).1
      have h₁ : odds (S n) i ≤ 2*(S n).p i := by
        rw [odds,div_le_iff₀ (by linarith [hn i])]
        nlinarith [mul_nonneg hpv (show 0 ≤ 1-2*(S n).p i by linarith [hn i])]
      have h₂ := mul_le_mul_of_nonneg_left
        (Rate.box_local_exp hv (hav n).1 i.property (z n)) (by norm_num : (0:ℝ) ≤ 2)
      have hpi := unitStage_p K (b n) (z n) i
      change (S n).p i = _ at hpi
      rw [← hpi] at h₂
      refine h₁.trans (h₂.trans_eq ?_)
      change 2*(2*(K.card:ℝ)/Real.exp (logB i.val/2)) =
        4*(K.card:ℝ)/Real.exp (logB i.val/2)
      ring
    filter_upwards [eventually_sharp_dual_with_bias S
      (by norm_num : (0:ℝ)<1/2) hav hscale
      (seq_intensity_of_cost_intensity hav hm₀ hscale hs) hp ho (by positivity) hr hr' hk hk',
      (tendsto_order.1 hs).1 c hm] with n hd hn
    obtain ⟨D,hD,hM⟩ := hd
    refine ⟨D,?_,?_⟩
    · intro J f hj hf
      have hp : c*(logB (b n))^4 ≤ (S n).costIntensity :=
        (le_div_iff₀ (pow_pos (hav n).1 4)).mp hn.le
      exact hD J f (hj.trans_le (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hp hr.le)) hf
    · intro ψ
      let J := Finset.univ.filter fun i : Pick K (b n) => ψ i ≠ 1
      have h₀ (i : Pick K (b n)) (x : FiberUnit i) :
          ‖(ψ i x : ℂ)‖ ≤ 1 := (finite_unit_hom_norm (ψ i) x).le
      have h₁ (i : Pick K (b n)) (hi : i ∉ J) (x : FiberUnit i) :
          (ψ i x : ℂ) = 1 := by
        have hit : ψ i = 1 := by simpa [J] using hi
        simp [hit]
      have h₂ : ∀ i ∈ J, @moment _ ((S n).finiteΩ i) ((S n).localWeight i) (fun x => (ψ i x : ℂ)) = 0 := by
        intro i hi
        change moment (weight : FiberUnit i → ℝ) (fun x => (ψ i x : ℂ)) = 0
        exact char_weight_zero (ψ i) (Finset.mem_filter.mp hi).2
      refine (hM _ J h₀ h₁ h₂).trans (Real.exp_le_exp.mpr ?_)
      have hp : c*(logB (b n))^4 ≤ (S n).costIntensity :=
        (le_div_iff₀ (pow_pos (hav n).1 4)).mp hn.le
      have H := mul_le_mul_of_nonneg_left hp (mul_nonneg hk hr.le)
      linarith
  filter_upwards [hw,eventually_ge_atTop (2:ℕ)] with B hB hb
  exact full_dual_of_unit_fibers hv hb fun z hz => hB z ⟨hb,hz⟩

/-- Strict lower bounds at any level below the two limiting box constants,
simultaneously for both full models and every relative L¹ error < 1. -/
theorem box_eventual_full_bounds {K : Finset Box} (hv : validUnion K)
    {m t A : ℝ} (hm : 0 < m) (ht : t < 2*m) (hA : A < m)
    (hcost : WeightedMass.UniformFiberLimit K
      (fun B z => (unitStage K B z).costIntensity/(logB B)^4) m) :
    ∀ᶠ B in atTop, ∀ p : Bool,
      t ≤ conductorBudget B p/(logB B)^4 ∧
      A ≤ Real.log (normBudget B p)/(logB B)^4 ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 → t ≤ fullL1Budget B p η/(logB B)^4 := by
  have hbm : max 0 (max (t/2) A) < m := max_lt hm (max_lt (by linarith) hA)
  obtain ⟨c,hc,hm'⟩ := exists_between hbm
  have hc₀ : 0 < c := (le_max_left _ _).trans_lt hc
  have htc : t < 2*c := by linarith [(le_max_left (t/2) A).trans (le_max_right 0 _)|>.trans_lt hc]
  have hAc : A < c := ((le_max_right (t/2) A).trans (le_max_right 0 _)).trans_lt hc
  have hbr : max 0 (max (t/c) (2*A/c)) < 2 :=
    max_lt (by norm_num) (max_lt ((div_lt_iff₀ hc₀).mpr (by linarith))
      ((div_lt_iff₀ hc₀).mpr (by linarith)))
  obtain ⟨r,hr,hr'⟩ := exists_between hbr
  have hr₀ : 0 < r := (le_max_left _ _).trans_lt hr
  have htr : t < r*c := (div_lt_iff₀ hc₀).mp
    (((le_max_left (t/c) (2*A/c)).trans (le_max_right 0 _)).trans_lt hr)
  have hAr : 2*A < r*c := (div_lt_iff₀ hc₀).mp
    (((le_max_right (t/c) (2*A/c)).trans (le_max_right 0 _)).trans_lt hr)
  have hrc : 0 < r*c := mul_pos hr₀ hc₀
  have hbk : max 0 (A/(r*c)) < 1/2 := max_lt (by norm_num)
    ((div_lt_iff₀ hrc).mpr (by linarith))
  obtain ⟨k,hk,hk'⟩ := exists_between hbk
  have hk₀ : 0 ≤ k := (le_max_left _ _).trans hk.le
  have hAk : A < k*r*c := by
    have h := (div_lt_iff₀ hrc).mp ((le_max_right 0 _).trans_lt hk)
    linarith only [h,show k*(r*c)=k*r*c by ring]
  filter_upwards [box_full_certificates hv hc₀ hm' hr₀ hr' hk₀ hk' hcost,
    eventually_ge_atTop (840:ℕ)] with B hB h840
  intro p
  have hs : 0 < (logB B)^4 := pow_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < B))) _
  obtain ⟨hc',hA',hL'⟩ := full_budget_of_dual h840 hB p
  exact ⟨htr.le.trans ((le_div_iff₀ hs).mpr hc'),
    hAk.le.trans ((le_div_iff₀ hs).mpr hA'),
    fun η hη hη' => htr.le.trans ((le_div_iff₀ hs).mpr (hL' η hη hη'))⟩

#print axioms box_eventual_full_bounds

#print axioms unit_cost_eq
#print axioms box_full_certificates
end
end QuarterBarrier.PaperV06.BoxCRT
