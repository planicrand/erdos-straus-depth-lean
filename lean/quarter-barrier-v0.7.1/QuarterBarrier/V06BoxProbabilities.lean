import QuarterBarrier.V06WeightedMass
import QuarterBarrier.Manuscript.NarrowProof

open Set Filter MeasureTheory
open QuarterBarrier.Manuscript
open QuarterBarrier.PaperV06.WeightedMass
namespace QuarterBarrier.PaperV06.Rate
noncomputable section
attribute [local instance] Classical.propDecidable

variable {K : Finset Box} {B q : ℕ}

private def res (k : Box) (B q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, 0 < a ∧ 0 < t ∧ inBox k B q a t s ∧ q ∣ r*t+a

private lemma coord_bound {a : ℕ} {x : ℝ} (ha : 0 < a)
    (hB : 0 < logB B) (hx : logB a / logB B < x) :
    (a : ℝ) < Real.exp (x * logB B) := by
  have h := Real.exp_lt_exp.mpr ((div_lt_iff₀ hB).mp hx)
  rwa [logB, Real.exp_log (by positivity : 0 < (a : ℝ))] at h

private lemma card_res_bound {k : Box} (hk : k.valid) (hB : 0 < logB B) (hp : q.Prime) :
    ((res k B q).card : ℝ) ≤ Real.exp (logB q / 2) := by
  obtain ⟨_,_,_,hx,hx',hw,hw',_,_,hs,_,_⟩ := hk
  by_cases hu : k.u₀ ≤ logB q / logB B
  · have hu' := (le_div_iff₀ hB).mp hu
    let A := ⌊Real.exp (k.x₁ * logB B)⌋₊
    let T := ⌊Real.exp (k.w₁ * logB B)⌋₊
    have hA : (A : ℝ) ≤ Real.exp (k.x₁ * logB B) := Nat.floor_le (Real.exp_pos _).le
    have hT : (T : ℝ) ≤ Real.exp (k.w₁ * logB B) := Nat.floor_le (Real.exp_pos _).le
    have htq : T < q := by
      have h := hT.trans_lt (Real.exp_lt_exp.mpr
        ((mul_lt_mul_of_pos_right (show k.w₁ < k.u₀ by linarith) hB).trans_le hu'))
      rw [logB, Real.exp_log (by exact_mod_cast hp.pos : 0 < (q : ℝ))] at h
      exact_mod_cast h
    have sel (r : ↥(res k B q)) : ∃ a t : ℕ,
        (1 ≤ a ∧ a ≤ A) ∧ (1 ≤ t ∧ t ≤ T) ∧ q ∣ r.val*t+a := by
      obtain ⟨_,a,t,s,ha,ht,hi,hd⟩ := Finset.mem_filter.mp r.property
      exact ⟨a,t,⟨ha,Nat.le_floor (coord_bound ha hB hi.2.1.2).le⟩,
        ⟨ht,Nat.le_floor (coord_bound ht hB hi.2.2.1.2).le⟩,hd⟩
    choose a t ha ht hd using sel
    let e : ↥(res k B q) → ↥(Finset.Icc 1 A ×ˢ Finset.Icc 1 T) :=
      fun r => ⟨(a r,t r), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (ha r), Finset.mem_Icc.mpr (ht r)⟩⟩
    have he : Function.Injective e := by
      intro r r' hh
      have hpair : (a r,t r) = (a r',t r') := congrArg Subtype.val hh
      obtain ⟨ha',ht'⟩ := Prod.mk.inj hpair
      apply Subtype.ext
      have hr := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.property).1).2
      have hr' := (Finset.mem_Icc.mp (Finset.mem_filter.mp r'.property).1).2
      refine narrow_residue_unique hp (by omega) (by omega) ((ht r).1)
        ((ht r).2.trans_lt htq) (hd r) ?_
      simpa [ha',ht'] using hd r'
    have hc := Finset.card_le_card_of_injective he
    simp only [Finset.card_product, Nat.card_Icc,Nat.add_sub_cancel] at hc
    calc
      _ ≤ (A : ℝ)*(T : ℝ) := by exact_mod_cast hc
      _ ≤ Real.exp (k.x₁ * logB B) * Real.exp (k.w₁ * logB B) :=
        mul_le_mul hA hT (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_lt_mul_of_pos_right hs hB]
  · have he : res k B q = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨_,a,t,s,_,_,hi,_⟩ := Finset.mem_filter.mp hr
      exact hu hi.1.1
    rw [he, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- Uniform over *all* fibers. The finite-box bound here saves the manuscript's log factor. -/
theorem box_local_exp (hv : validUnion K) (hB : 0 < logB B)
    (hq : q ∈ boxSelected K B) (z : ℕ) :
    boxLocalProb K B q z ≤ 2 * K.card / Real.exp (logB q / 2) := by
  obtain ⟨_,hp,_⟩ := Finset.mem_filter.mp hq
  let F := (Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a
  have hf : F ⊆ K.biUnion (fun k => res k B q) := by
    intro r hr
    obtain ⟨hr',a,t,s,⟨_,_,_,ha,ht,_,_,⟨k,hk,hi⟩,_⟩,_,hd⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hr',a,t,s,ha,ht,hi,hd⟩⟩
  have hc : (F.card : ℝ) ≤ K.card * Real.exp (logB q / 2) := by
    have h := (Finset.card_le_card hf).trans Finset.card_biUnion_le
    calc
      _ ≤ ∑ k ∈ K, ((res k B q).card : ℝ) := by exact_mod_cast h
      _ ≤ ∑ _ ∈ K, Real.exp (logB q / 2) :=
        Finset.sum_le_sum fun k hk => card_res_bound (hv.1 _ hk) hB hp
      _ = _ := by simp
  have hq2 := hp.two_le
  have hden : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  change (F.card : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ _
  rw [div_le_div_iff₀ hden (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, add_halves, logB, Real.exp_log (by exact_mod_cast hp.pos : 0 < (q:ℝ))]
  have hq' : (q : ℝ) ≤ 2 * ((q-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * (q-1))
  linarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ (K.card : ℝ) by positivity)]

theorem box_local_small (hv : validUnion K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B in atTop, ∀ q ∈ boxSelected K B, ∀ z : ℕ, boxLocalProb K B q z ≤ δ := by
  have hl : Tendsto logB atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun B => Real.exp ((1/4:ℝ) * logB B)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (by norm_num))
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (2 * K.card / δ))] with B hB h
  intro q hq z
  obtain ⟨k,hk,hu⟩ := (Finset.mem_filter.mp hq).2.2
  have hq' := (le_div_iff₀ hB).mp ((hv.1 k hk).1.le.trans hu.1)
  refine (box_local_exp hv hB hq z).trans ?_
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm δ, ← div_le_iff₀ hδ]
  exact h.trans (Real.exp_le_exp.mpr (by linarith))

#print axioms box_local_exp
#print axioms box_local_small

private lemma log_sandwich {p θ : ℝ} (hp : 0 ≤ p) (hθ : 0 < θ)
    (hs : p ≤ min (1/2) (θ/2)) :
    p ≤ -Real.log (1-p) ∧ -Real.log (1-p) ≤ (1+θ)*p := by
  obtain ⟨hs',hs''⟩ := le_min_iff.mp hs
  have h : 0 < 1-p := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos h]
  · have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at h'
    refine h'.trans ?_
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ h]
    have ht : p ≤ θ * (1-p) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht hp]

def linearMass (K : Finset Box) (B z : ℕ) : ℝ :=
  (∑ q ∈ boxSelected K B, boxLocalProb K B q z) / (logB B)^3

/-- Uniform logarithmic linearization for the actual exterior fibers of v0.6.
This step needs neither GRH nor an Euler-product estimate. -/
theorem box_log_sandwich (hv : validUnion K) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ B in atTop, ∀ z : ℕ, 0 < boxFiberMass K B z ∧
      linearMass K B z ≤ -Real.log (boxFiberMass K B z)/(logB B)^3 ∧
      -Real.log (boxFiberMass K B z)/(logB B)^3 ≤ (1+θ) * linearMass K B z := by
  filter_upwards [box_local_small hv (show 0 < min (1/2:ℝ) (θ/2) by positivity)] with B h
  intro z
  have hp (q) : 0 ≤ boxLocalProb K B q z := by unfold boxLocalProb; positivity
  have hpos (q) (hq : q ∈ boxSelected K B) : 0 < 1 - boxLocalProb K B q z := by
    linarith [(le_min_iff.mp (h q hq z)).1]
  have hd : 0 ≤ (logB B)^3 := pow_nonneg (Real.log_natCast_nonneg B) _
  unfold boxFiberMass linearMass
  refine ⟨Finset.prod_pos hpos, ?_⟩
  rw [Real.log_prod (fun q hq => (hpos q hq).ne'), ← Finset.sum_neg_distrib,
    ← mul_div_assoc, Finset.mul_sum]
  constructor
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun q hq => (log_sandwich (hp q) hθ (h q hq z)).1) hd
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun q hq => (log_sandwich (hp q) hθ (h q hq z)).2) hd

/-- The first conclusion of thm:rate with only the linear total mass left as input. -/
theorem box_rate_of_linear (hv : validUnion K)
    (hm : UniformFiberLimit K (linearMass K) (unionRate K)) :
    ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ,
      z.Coprime (boxOutside K B) →
      |(-Real.log (boxFiberMass K B z))/(logB B)^3-unionRate K| ≤ ε := by
  intro ε hε
  let θ := (ε/2) / (|unionRate K|+ε/2)
  have hθ : 0 < θ := by unfold θ; positivity
  apply eventually_atTop.mp
  filter_upwards [hm (ε/2) (by positivity), box_log_sandwich hv hθ] with B hB hs
  intro z hz
  obtain ⟨hl,hu⟩ := abs_le.mp (hB z hz)
  obtain ⟨_,hl',hu'⟩ := hs z
  have ht : θ * linearMass K B z ≤ ε/2 := by
    calc
      _ ≤ θ * (|unionRate K|+ε/2) := by
        apply mul_le_mul_of_nonneg_left _ hθ.le
        linarith [le_abs_self (unionRate K)]
      _ = _ := div_mul_cancel₀ _ (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms box_log_sandwich
#print axioms box_rate_of_linear
end
end QuarterBarrier.PaperV06.Rate
