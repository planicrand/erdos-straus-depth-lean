import QuarterBarrier.Manuscript.Rates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! First-moment inner rectangular exhaustion.
Adapt the private packing argument in V06WaveRate, replacing the
logarithmic u-length by the ordinary u-length throughout.
We work in volume units scaled by 192 and only introduce ζ(3) at the end. -/
open Set Filter Topology
open QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveMoment
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Pt := ℝ × ℝ × ℝ × ℝ

private def vol (b : Box) :=
  192 * (b.x₁-b.x₀) * (b.w₁-b.w₀) * (b.v₁-b.v₀) * (b.u₁-b.u₀)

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
    Pack (vs u U v V) (96*(u/2-4*V)^2*(V-v)*(U-u)) := by
  let C := (V-v)*(U-u)
  let F := fun x : ℝ => -96 * (u/2-2*V-x)^2 * C
  have he : 96*(u/2-4*V)^2*(V-v)*(U-u) = F (u/2-2*V)-F (2*V) := by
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
      ((u^3 - (max (u+8*U-8) 0)^3)*(U-u)) := by
  let b := min (u/8) (1-U)
  have hb : 0 < b := lt_min (by linarith) (by linarith)
  let F := fun v : ℝ => -8*(u/2-4*v)^3 * (U-u)
  have he : (u^3 - (max (u+8*U-8) 0)^3)*(U-u) = F b-F 0 := by
    unfold F b
    rcases le_total (u/8) (1-U) with hh|hh
    · rw [min_eq_left hh,max_eq_right (by linarith)]
      ring
    · rw [min_eq_right hh,max_eq_left (by linarith)]
      ring
  rw [he]
  refine sweep (c := fun p => p.2.2.2) hb F (by unfold F; fun_prop) ?_
  intro x hx
  let g := fun y : ℝ => 96*(u/2-4*y)^2*(U-u)
  refine ⟨g,g x,?_,?_,?_⟩
  · unfold F g
    convert (((((hasDerivAt_const x (u/2)).sub ((hasDerivAt_id' x).const_mul (4:ℝ))).pow 3).const_mul
      (-8:ℝ)).mul_const ((U-u))) using 1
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

/-- The u-section carries Lebesgue weight: multiplication by the moment
coordinate has exactly cancelled the inverse-u in the original density. -/
private lemma band {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (x^3-(max (9*x-8) 0)^3) x) :
    Pack (us a b) (F b-F a) := by
  refine sweep (c := Prod.fst) hab F hc ?_
  intro x hx
  have hx₀ := ha.trans_lt hx.1
  let g := fun y : ℝ => x^3 - (max (x+8*y-8) 0)^3
  refine ⟨g,_,hd x hx,?_,?_⟩
  · have hc' : ContinuousAt g x := by unfold g; fun_prop
    have ht := (hc'.continuousWithinAt (s := Ioi x)).tendsto
    simpa only [g, show x + 8*x - 8 = 9*x - 8 by ring] using ht
  · have he : ∀ᶠ y in 𝓝[>] x, y < b :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx.2)
    filter_upwards [eventually_mem_nhdsWithin,he] with y hy hy'
    have hxy : x < y := hy
    have hw := wedge hx₀ hxy (hy'.trans_le hb)
    have hs : us x y ⊆ slab (us a b) Prod.fst x y := by
      intro p hp
      exact ⟨⟨hp.1,hx.1.le.trans hp.2.1,hp.2.2.trans hy'⟩,hp.2⟩
    exact hw.mono hs le_rfl

private theorem all_volume : Pack univ (119/576) := by
  let F := fun x : ℝ => x^4/4
  let G := fun x : ℝ => x^4/4-(9*x-8)^4/36
  have h₁ : Pack (us (1/2) (8/9)) (F (8/9)-F (1/2)) := by
    refine band le_rfl (by norm_num) (by norm_num) F (by unfold F; fun_prop) ?_
    intro x hx
    rw [max_eq_right (show 9*x-8 ≤ 0 by linarith [hx.2])]
    unfold F
    convert ((hasDerivAt_id' x).pow 4).div_const (4:ℝ) using 1
    ring
  have h₂ : Pack (us (8/9) 1) (G 1-G (8/9)) := by
    refine band (by norm_num) le_rfl (by norm_num) G (by unfold G; fun_prop) ?_
    intro x hx
    rw [max_eq_left (show 0 ≤ 9*x-8 by linarith [hx.1])]
    unfold G
    convert (((hasDerivAt_id' x).pow 4).div_const (4:ℝ)).sub
      (((((hasDerivAt_id' x).const_mul (9:ℝ)).sub_const (8:ℝ)).pow 4).div_const (36:ℝ)) using 1
    ring
  have hd : Disjoint (us (1/2) (8/9)) (us (8/9) 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.2.not_ge h'.2.1
  apply (h₁.add h₂ hd).mono (subset_univ _)
  norm_num [F,G]

private theorem zeta_three_nonneg : 0 ≤ zetaThree := by
  have h : riemannZeta 3 = ((∑' n : ℕ, 1 / (n:ℝ)^3 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_tsum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_natCast, Nat.cast_ofNat] using zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)
  rw [zetaThree,h,Complex.ofReal_re]
  exact tsum_nonneg fun n => by positivity

/-- Every strict lower approximation to the target first moment is
attained from below the geometric boundary by a finite valid union. -/
theorem moment_exhaustion :
    ∀ r : ℝ, r < 119/(516096*zetaThree) → ∃ K : Finset Box, validUnion K ∧
      r < ∑ b ∈ K, (3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree))*(b.u₁-b.u₀) := by
  intro r hr
  by_cases hz : zetaThree = 0
  · rw [hz,mul_zero,div_zero] at hr
    exact ⟨∅,by simp [validUnion],by simpa using hr⟩
  have hζ := lt_of_le_of_ne zeta_three_nonneg (Ne.symm hz)
  have hpos : 0 < 896*zetaThree := by positivity
  rw [show 119/(516096*zetaThree) = (119/576)/(896*zetaThree) by ring] at hr
  obtain ⟨K,hv,_,h⟩ := all_volume _ ((lt_div_iff₀ hpos).mp hr)
  refine ⟨K,hv,?_⟩
  apply lt_of_lt_of_eq ((lt_div_iff₀ hpos).mpr h)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  unfold vol
  ring

open MeasureTheory
open scoped ENNReal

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


/-- Exact evaluation of the first moment. On the supporting interval
the coordinate is strictly positive, so the reciprocal density cancels. -/
theorem moment_eq_sum {K : Finset Box} (hv : validUnion K) :
    boxMoment K = ∑ b ∈ K, (3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree))*(b.u₁-b.u₀) := by
  let S := Ico (1/2:ℝ) 1
  let f := fun b : Box => (Ico b.u₀ b.u₁).indicator (fun _ => coeff b)
  let g := fun u => ∑ b ∈ K, f b u
  have hi (b) (_hb : b ∈ K) : Integrable (f b) (volume.restrict S) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (measure_Ico_lt_top.ne)
  have hg : Measurable g := by
    apply Finset.measurable_sum
    intro b _
    exact measurable_const.indicator measurableSet_Ico
  let d := fun u => ENNReal.ofReal (g u / u)
  have hd : Measurable d := (hg.div measurable_id).ennreal_ofReal
  have hdef : boxMeasure K = ((volume : Measure ℝ).restrict S).withDensity d := by
    have hgf (u : ℝ) : g u = ∑ b ∈ K, if u ∈ Ico b.u₀ b.u₁ then
        3*(b.x₁-b.x₀)*(b.w₁-b.w₀)*(b.v₁-b.v₀)/(14*zetaThree) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hu : u ∈ Ico b.u₀ b.u₁ <;> simp [f,coeff,hu]
    simp only [boxMeasure,S,d,hgf]
  rw [boxMoment,hdef,integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ u in S, ∑ b ∈ K, f b u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (show MeasurableSet S from measurableSet_Ico)] with u hu
      have hu' : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hu.1
      have hnn : 0 ≤ g u := by
        apply Finset.sum_nonneg
        intro b hb
        simp only [f,indicator]
        split
        · exact coeff_nonneg (hv.1 _ hb)
        · exact le_rfl
      change (ENNReal.ofReal (g u/u)).toReal • u = g u
      rw [ENNReal.toReal_ofReal (div_nonneg hnn hu'.le), smul_eq_mul,
        div_mul_cancel₀ _ hu'.ne']
    _ = _ := by
      rw [integral_finsetSum K hi]
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨h0,h1,h2,_⟩ := hv.1 b hb
      have hs : Ico b.u₀ b.u₁ ⊆ S := Ico_subset_Ico h0.le h2.le
      unfold f
      rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hs,
        setIntegral_const,Real.volume_real_Ico_of_le h1.le,smul_eq_mul,coeff,mul_comm]

theorem moment_exhaustion_integral :
    ∀ r : ℝ, r < 119/(516096*zetaThree) → ∃ K : Finset Box, validUnion K ∧ r < boxMoment K := by
  intro r hr
  obtain ⟨K,hk,h⟩ := moment_exhaustion r hr
  exact ⟨K,hk,h.trans_eq (moment_eq_sum hk).symm⟩

#print axioms moment_exhaustion
#print axioms moment_eq_sum
#print axioms moment_exhaustion_integral
end
end QuarterBarrier.PaperV06.WaveMoment
