import QuarterBarrier.Manuscript.Rates
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Inner rectangular exhaustion by successive one-dimensional sweeps.
We work in volume units scaled by 192 and only introduce ζ(3) at the end. -/
open Set Filter Topology
open QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveRate
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Pt := ℝ × ℝ × ℝ × ℝ

private def vol (b : Box) :=
  192 * (b.x₁-b.x₀) * (b.w₁-b.w₀) * (b.v₁-b.v₀) * Real.log (b.u₁/b.u₀)

private def Pack (P : Set Pt) (v : ℝ) : Prop :=
  ∀ r : ℝ, r < v → ∃ K : Finset Box, validUnion K ∧
    (∀ k ∈ K, k.region ⊆ P) ∧ r < ∑ k ∈ K, vol k

private def slab (P : Set Pt) (c : Pt → ℝ) (a b : ℝ) :=
  {p ∈ P | c p ∈ Ico a b}

private lemma Pack.mono {P Q : Set Pt} {v w : ℝ} (h : Pack P v)
    (hp : P ⊆ Q) (hv : w ≤ v) : Pack Q w := by
  intro r hr
  obtain ⟨K,hk,hs,ht⟩ := h r (hr.trans_le hv)
  exact ⟨K,hk,fun k h => (hs k h).trans hp,ht⟩

private lemma Pack.zero (P : Set Pt) : Pack P 0 := by
  intro r hr
  exact ⟨∅, by simp [validUnion], by simp, by simpa using hr⟩

private lemma Pack.one {P : Set Pt} (b : Box) (hv : b.valid) (hp : b.region ⊆ P) :
    Pack P (vol b) := by
  intro r hr
  exact ⟨{b}, by simp [validUnion,hv], by simpa using hp, by simpa using hr⟩

private lemma Pack.add {P Q : Set Pt} {v w : ℝ} (h : Pack P v)
    (h' : Pack Q w) (hd : Disjoint P Q) : Pack (P ∪ Q) (v+w) := by
  intro r hr
  obtain ⟨K,hk,hs,ht⟩ := h ((r+v-w)/2) (by linarith)
  obtain ⟨L,hl,hu,hv⟩ := h' ((r+w-v)/2) (by linarith)
  have hd' (k) (h₁ : k ∈ K) (l) (h₂ : l ∈ L) : Disjoint k.region l.region :=
    hd.mono (hs _ h₁) (hu _ h₂)
  have hd₀ : Disjoint K L := by
    apply Finset.disjoint_left.mpr
    intro k h₁ h₂
    obtain ⟨_,h0,_,_,hx,_,hw,_,hv',_⟩ := hk.1 _ h₁
    have hp : (k.u₀,k.x₀,k.w₀,k.v₀) ∈ k.region :=
      ⟨⟨le_rfl,h0⟩,⟨le_rfl,hx⟩,⟨le_rfl,hw⟩,⟨le_rfl,hv'⟩⟩
    exact Set.disjoint_left.mp (hd' k h₁ k h₂) hp hp
  refine ⟨K ∪ L,⟨?_,?_⟩,?_,?_⟩
  · intro k h
    exact (Finset.mem_union.mp h).elim (hk.1 k) (hl.1 k)
  · intro k h₁ l h₂ hne
    rcases Finset.mem_union.mp h₁ with h₁|h₁ <;> rcases Finset.mem_union.mp h₂ with h₂|h₂
    · exact hk.2 _ h₁ _ h₂ hne
    · exact hd' _ h₁ _ h₂
    · exact (hd' _ h₂ _ h₁).symm
    · exact hl.2 _ h₁ _ h₂ hne
  · intro k h
    rcases Finset.mem_union.mp h with h|h
    · exact (hs _ h).trans subset_union_left
    · exact (hu _ h).trans subset_union_right
  · rw [Finset.sum_union hd₀]
    linarith

private lemma Pack.limit {P : Set Pt} {x v : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] x) (𝓝 v)) (h : ∀ᶠ y in 𝓝[>] x, Pack P (f y)) :
    Pack P v := by
  intro r hr
  obtain ⟨y,hy,hy'⟩ := (h.and (hf.eventually (lt_mem_nhds hr))).exists
  exact hy r hy'

private lemma sweep {P : Set Pt} {c : Pt → ℝ} {a b : ℝ}
    (hab : a < b) (F : ℝ → ℝ) (hc : ContinuousOn F (Icc a b))
    (step : ∀ x ∈ Ioo a b, ∃ (g : ℝ → ℝ) (d : ℝ), HasDerivAt F d x ∧
      Tendsto g (𝓝[>] x) (𝓝 d) ∧
      ∀ᶠ y in 𝓝[>] x, Pack (slab P c x y) (g y * (y-x))) :
    Pack P (F b-F a) := by
  intro r hr
  let δ := (F b-F a-r)/(2*(b-a+1))
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  let V := fun y => F y-F a-δ*(y-a+1)
  have hc' : ContinuousOn V (Icc a b) := by
    unfold V
    exact (hc.sub continuousOn_const).sub (by fun_prop)
  let A : Set ℝ := {y ∈ Icc a b | Pack (slab P c a y) (V y)}
  have ha : a ∈ A := by
    exact ⟨⟨le_rfl,hab.le⟩,(Pack.zero _).mono (Subset.refl _) (by simp [V,hδ.le])⟩
  have hbd : BddAbove A := ⟨b,fun _ h => h.1.2⟩
  let t := sSup A
  have ht : t ∈ Icc a b := ⟨le_csSup hbd ha, csSup_le ⟨a,ha⟩ fun _ h => h.1.2⟩
  have ht' : t ∈ A := by
    refine ⟨ht,?_⟩
    intro s hs
    have hcl : t ∈ closure A := csSup_mem_closure ⟨a,ha⟩ hbd
    have htend : Tendsto V (𝓝[A] t) (𝓝 (V t)) := (hc' t ht).mono (fun _ h => h.1)
    have : NeBot (𝓝[A] t) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    obtain ⟨y,hy,hs'⟩ := (eventually_mem_nhdsWithin.and (htend.eventually (lt_mem_nhds hs))).exists
    have hyt : y ≤ t := le_csSup hbd hy
    exact ((show y ∈ A from hy).2.mono (Q := slab P c a t)
      (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans_le hyt⟩) le_rfl) s hs'
  have hat : a < t := by
    have hVa : V a < 0 := by simp [V,hδ]
    have hfa : Tendsto V (𝓝[>] a) (𝓝 (V a)) :=
      (hc' a ⟨le_rfl,hab.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
    obtain ⟨y,hy,hy',hy''⟩ := (eventually_mem_nhdsWithin.and
      ((show ∀ᶠ y in 𝓝[>] a, y < b from eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hab)).and (hfa.eventually (gt_mem_nhds hVa)))).exists
    have hyA : y ∈ A := ⟨⟨le_of_lt hy,hy'.le⟩,(Pack.zero _).mono (Subset.refl _) hy''.le⟩
    exact lt_of_lt_of_le hy (le_csSup hbd hyA)
  have htB : t = b := by
    refine ht.2.eq_or_lt.resolve_right fun htb => ?_
    obtain ⟨g,d,hd,hg,hpack⟩ := step t ⟨hat,htb⟩
    have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    have hcomp : ∀ᶠ y in 𝓝[>] t, slope F t y - g y < δ :=
      (hsl.sub hg).eventually (gt_mem_nhds (by simpa using hδ : d-d < δ))
    obtain ⟨y,hy,hy',hp,hcomp'⟩ := (eventually_mem_nhdsWithin.and
      ((show ∀ᶠ y in 𝓝[>] t, y < b from eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds htb)).and (hpack.and hcomp))).exists
    have hty : t < y := hy
    have hdis : Disjoint (slab P c a t) (slab P c t y) :=
      Set.disjoint_left.mpr fun _ h h' => h.2.2.not_ge h'.2.1
    have hm := ht'.2.add hp hdis
    have hsub : slab P c a t ∪ slab P c t y ⊆ slab P c a y := by
      rintro p (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.trans hty⟩
      · exact ⟨h.1,hat.le.trans h.2.1,h.2.2⟩
    rw [slope_def_field,sub_lt_iff_lt_add,div_lt_iff₀ (sub_pos.mpr hty)] at hcomp'
    have hyA : y ∈ A := ⟨⟨(hat.trans hty).le,hy'.le⟩,hm.mono hsub (by unfold V; linarith)⟩
    exact hty.not_ge (le_csSup hbd hyA)
  rw [htB] at ht'
  have hd : δ*(b-a+1) = (F b-F a-r)/2 := by
    unfold δ
    field_simp [show b-a+1 ≠ 0 by linarith]
  exact (ht'.2.mono (fun _ h => h.1) le_rfl) r (by unfold V; linarith)

private def us (u U : ℝ) : Set Pt := slab univ Prod.fst u U
private def vs (u U v V : ℝ) : Set Pt := slab (us u U) (fun p => p.2.2.2) v V

/-- The x,w triangular section. We give up a positive margin on both edges
of the w interval and recover the full area in the infinitesimal limit. -/
private lemma triangle {u U v V : ℝ} (hu : 1/2 < u) (hU : u < U) (hU1 : U < 1)
    (hv : 0 ≤ v) (hV : v < V) (hV1 : U+V < 1) (hV2 : V < u/8) :
    Pack (vs u U v V) (96*(u/2-4*V)^2*(V-v)*Real.log (U/u)) := by
  let C := (V-v)*Real.log (U/u)
  let F := fun x : ℝ => -96 * (u/2-2*V-x)^2 * C
  have he : 96*(u/2-4*V)^2*(V-v)*Real.log (U/u) = F (u/2-2*V)-F (2*V) := by
    unfold F C
    ring
  rw [he]
  refine sweep (c := fun p => p.2.1) (by linarith) F (by unfold F; fun_prop) ?_
  intro x hx
  obtain ⟨hxl,hxu⟩ := hx
  let g := fun y : ℝ => 192 * ((u/2-y-(y-x))-(2*V+(y-x))) * C
  refine ⟨g,g x,?_,?_,?_⟩
  · unfold F g
    convert (((((hasDerivAt_const x (u/2-2*V)).sub (hasDerivAt_id' x)).pow 2).const_mul
      (-96:ℝ)).mul_const C) using 1
    simp only [Pi.sub_apply]
    ring
  · exact (show ContinuousAt g x by unfold g; fun_prop).continuousWithinAt
  · have he : ∀ᶠ y in 𝓝[>] x, y < x+(u/2-2*V-x)/3 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))
    filter_upwards [eventually_mem_nhdsWithin,he] with y hy hy'
    have hxy : x < y := hy
    let b : Box := ⟨u,U,x,y,2*V+(y-x),u/2-y-(y-x),v,V⟩
    have hb : b.valid := by
      refine ⟨hu,hU,hU1,?_,hxy,?_,?_,hv,hV,?_,lt_min ?_ ?_,hV1⟩ <;> simp only [b] <;> linarith
    have hs : b.region ⊆ slab (vs u U v V) (fun p => p.2.1) x y := by
      intro p hp
      exact ⟨⟨⟨mem_univ _,hp.1⟩,hp.2.2.2⟩,hp.2.1⟩
    have he' : g y * (y-x) = vol b := by
      simp only [g,C,vol,b]
      ring
    rw [he']
    exact Pack.one b hb hs

/-- Integrate the triangular sections in v, uniformly for fixed u endpoints. -/
private lemma wedge {u U : ℝ} (hu : 1/2 < u) (hU : u < U) (hU1 : U < 1) :
    Pack (us u U)
      ((u^3 - (max (u+8*U-8) 0)^3)*Real.log (U/u)) := by
  let b := min (u/8) (1-U)
  have hb : 0 < b := lt_min (by linarith) (by linarith)
  let F := fun v : ℝ => -8*(u/2-4*v)^3 * Real.log (U/u)
  have he : (u^3 - (max (u+8*U-8) 0)^3)*Real.log (U/u) = F b-F 0 := by
    unfold F b
    rcases le_total (u/8) (1-U) with hh|hh
    · rw [min_eq_left hh,max_eq_right (by linarith)]
      ring
    · rw [min_eq_right hh,max_eq_left (by linarith)]
      ring
  rw [he]
  refine sweep (c := fun p => p.2.2.2) hb F (by unfold F; fun_prop) ?_
  intro x hx
  let g := fun y : ℝ => 96*(u/2-4*y)^2*Real.log (U/u)
  refine ⟨g,g x,?_,?_,?_⟩
  · unfold F g
    convert (((((hasDerivAt_const x (u/2)).sub ((hasDerivAt_id' x).const_mul (4:ℝ))).pow 3).const_mul
      (-8:ℝ)).mul_const (Real.log (U/u))) using 1
    simp only [Pi.sub_apply]
    ring
  · exact (show ContinuousAt g x by unfold g; fun_prop).continuousWithinAt
  · have he : ∀ᶠ y in 𝓝[>] x, y < b :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx.2)
    filter_upwards [eventually_mem_nhdsWithin,he] with y hy hy'
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy'
    have h := triangle hu hU hU1 hx.1.le (show x < y from hy) (by linarith) h₁
    convert h using 1
    · rfl
    unfold g
    ring

private lemma band {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F ((x^3-(max (9*x-8) 0)^3)*x⁻¹) x) :
    Pack (us a b) (F b-F a) := by
  refine sweep (c := Prod.fst) hab F hc ?_
  intro x hx
  have hx₀ := ha.trans_lt hx.1
  have hxp : 0 < x := by linarith
  let g := fun y : ℝ => (x^3 - (max (x+8*y-8) 0)^3) * slope Real.log x y
  refine ⟨g,_,hd x hx,?_,?_⟩
  · have hlog := (hasDerivAt_iff_tendsto_slope_left_right.mp (Real.hasDerivAt_log hxp.ne')).2
    have hc' : ContinuousAt (fun y : ℝ => x^3 - (max (x+8*y-8) 0)^3) x := by fun_prop
    have ht := (hc'.continuousWithinAt (s := Ioi x)).tendsto.mul hlog
    change Tendsto g _ (𝓝 ((x^3-(max (x+8*x-8) 0)^3)*x⁻¹)) at ht
    rw [show x + 8*x - 8 = 9*x - 8 by ring] at ht
    exact ht
  · have he : ∀ᶠ y in 𝓝[>] x, y < b :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx.2)
    filter_upwards [eventually_mem_nhdsWithin,he] with y hy hy'
    have hxy : x < y := hy
    have hw := wedge hx₀ hxy (hy'.trans_le hb)
    have hs : us x y ⊆ slab (us a b) Prod.fst x y := by
      intro p hp
      exact ⟨⟨hp.1,hx.1.le.trans hp.2.1,hp.2.2.trans hy'⟩,hp.2⟩
    refine hw.mono hs ?_
    unfold g
    rw [slope_def_field,Real.log_div (hxp.trans hxy).ne' hxp.ne',mul_assoc,
      div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']

private theorem all_volume :
    Pack univ (512*Real.log (9/8)-1441/24) := by
  let F := fun x : ℝ => x^3/3
  let G := fun x : ℝ => -(728/3)*x^3+972*x^2-1728*x+512*Real.log x
  have h₁ : Pack (us (1/2) (8/9)) (F (8/9)-F (1/2)) := by
    refine band le_rfl (by norm_num) (by norm_num) F (by unfold F; fun_prop) ?_
    intro x hx
    have hxp : 0 < x := by linarith [hx.1]
    rw [max_eq_right (show 9*x-8 ≤ 0 by linarith [hx.2])]
    unfold F
    convert ((hasDerivAt_id' x).pow 3).div_const (3:ℝ) using 1
    field_simp
    ring
  have h₂ : Pack (us (8/9) 1) (G 1-G (8/9)) := by
    have hl : ContinuousOn Real.log (Icc (8/9:ℝ) 1) :=
      Real.continuousOn_log.mono (fun x hx => (show x ≠ 0 by linarith [hx.1]))
    refine band (by norm_num) le_rfl (by norm_num) G (by unfold G; fun_prop) ?_
    intro x hx
    have hxp : 0 < x := by linarith [hx.1]
    rw [max_eq_left (show 0 ≤ 9*x-8 by linarith [hx.1])]
    unfold G
    convert (((((hasDerivAt_id' x).pow 3).const_mul (-(728/3):ℝ)).add
      (((hasDerivAt_id' x).pow 2).const_mul (972:ℝ))).sub
        ((hasDerivAt_id' x).const_mul (1728:ℝ))).add
          ((Real.hasDerivAt_log hxp.ne').const_mul (512:ℝ)) using 1
    field_simp
    ring
  have hd : Disjoint (us (1/2) (8/9)) (us (8/9) 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.2.not_ge h'.2.1
  apply (h₁.add h₂ hd).mono (subset_univ _)
  unfold F G
  rw [Real.log_one,show (8/9:ℝ) = (9/8:ℝ)⁻¹ by norm_num,Real.log_inv]
  exact le_of_eq (by ring)

private theorem zeta_three_nonneg : 0 ≤ zetaThree := by
  have h : riemannZeta 3 = ((∑' n : ℕ, 1 / (n:ℝ)^3 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_tsum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_natCast, Nat.cast_ofNat] using zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)
  rw [zetaThree,h,Complex.ofReal_re]
  exact tsum_nonneg fun n => by positivity

/-- The exact inner exhaustion needed in the lower bound for the two full means. -/
theorem rate_exhaustion :
    ∀ r : ℝ, r < explicitRateLower → ∃ K : Finset Box, validUnion K ∧ r < unionRate K := by
  intro r hr
  unfold explicitRateLower at hr
  by_cases hz : zetaThree = 0
  · rw [hz,mul_zero,div_zero] at hr
    exact ⟨∅,by simp [validUnion],by simpa [unionRate] using hr⟩
  have hζ := lt_of_le_of_ne zeta_three_nonneg (Ne.symm hz)
  have hpos : 0 < 896*zetaThree := by positivity
  obtain ⟨K,hv,_,h⟩ := all_volume _ ((lt_div_iff₀ hpos).mp hr)
  refine ⟨K,hv,?_⟩
  have he : unionRate K = (∑ k ∈ K, vol k) / (896*zetaThree) := by
    rw [unionRate,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold vol Box.rate
    ring
  rw [he]
  exact (lt_div_iff₀ hpos).mpr h

#print axioms rate_exhaustion

end
end QuarterBarrier.PaperV06.WaveRate
