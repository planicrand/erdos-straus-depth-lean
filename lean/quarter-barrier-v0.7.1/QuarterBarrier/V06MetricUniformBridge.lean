import QuarterBarrier.V06MetricConcentration
import QuarterBarrier.Manuscript.Sieve

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MetricUniform
variable {U : Type*} [MeasurableSpace U]

/-- The relaxed second-moment version admits an X^.825 character-sum bound. -/
theorem one_cutoff_relaxed {U A : Type*} [MeasurableSpace U] (μ : Measure U)
    (proj : U → A) (S : Finset A) (Y : A → ℝ)
    (hS : ∀ u, proj u ∈ S)
    (hf : ∀ a ∈ S, μ {u | proj u = a} = (S.card : ℝ≥0∞)⁻¹)
    {n m t : ℝ} (hn : Real.exp (19/20*t) ≤ n) (hm : Real.exp (-(1/20)*t) ≤ m)
    (hV : ∑ a ∈ S, (Y a - n*m)^2 ≤ (S.card:ℝ) * (Real.exp (33/20*t)*m)) :
    μ {u | Real.exp (-(1/40)*t)*(n*m) < |Y (proj u) - n*m|} ≤
      ENNReal.ofReal (Real.exp (-(3/20)*t)) := by
  have hn' := (Real.exp_pos _).trans_le hn
  have hm' := (Real.exp_pos _).trans_le hm
  let e := Real.exp (-(1/40)*t)*(n*m)
  have he : 0 < e := by unfold e; positivity
  let bad := S.filter fun a => e < |Y a - n*m|
  have hbase : Real.exp (33/20*t)*m ≤ Real.exp (-(3/20)*t) * e^2 := by
    calc
      _ = Real.exp (-(3/20)*t) * (Real.exp (-(1/40)*t))^2 *
          (Real.exp (19/20*t))^2 * Real.exp (-(1/20)*t) * m := by
            simp only [sq, ← Real.exp_add]
            ring_nf
      _ ≤ Real.exp (-(3/20)*t) * (Real.exp (-(1/40)*t))^2 *
          n^2 * m * m := by gcongr
      _ = _ := by unfold e; ring
  have hbad : (bad.card:ℝ) ≤ Real.exp (-(3/20)*t) * S.card := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
    calc
      _ = ∑ _a ∈ bad, e^2 := by simp
      _ ≤ ∑ a ∈ bad, (Y a - n*m)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have h := (Finset.mem_filter.mp ha).2
        exact (pow_le_pow_left₀ he.le h.le 2).trans_eq (sq_abs _)
      _ ≤ ∑ a ∈ S, (Y a - n*m)^2 := Finset.sum_le_sum_of_subset_of_nonneg
         (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hV.trans ((mul_le_mul_of_nonneg_left hbase
        (Nat.cast_nonneg S.card)).trans_eq (by ring))
  calc
    _ ≤ μ (⋃ a ∈ bad, {u | proj u = a}) := by
      apply measure_mono
      intro u hu
      exact Set.mem_iUnion₂.mpr ⟨proj u,Finset.mem_filter.mpr ⟨hS u,hu⟩,rfl⟩
    _ ≤ ∑ a ∈ bad, μ {u | proj u = a} := measure_biUnion_finset_le _ _
    _ = (bad.card:ℝ≥0∞) * (S.card:ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_congr rfl (fun a ha => hf a (Finset.mem_filter.mp ha).1)]
      simp [bad]
    _ ≤ _ := by
      have h := ENNReal.ofReal_le_ofReal hbad
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast] at h
      exact (mul_le_mul_left h _).trans (by
        rw [mul_assoc]
        exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _))

theorem density_bound_relaxed (μ : Measure U) [IsProbabilityMeasure μ]
    (f : U → ProfiniteUnits) {C κ : ℝ} (hC : 0 < C) (hκ : (10*C)*κ^3 ≤ 1/2)
    {D : ℕ} (_hD : 840 ≤ D)
    (hlow : ∀ B ≥ D, Real.exp (-C*(logB B)^3) ≤ density μ f B) :
    ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j, Real.exp (-(1/20)*t j) ≤ density μ f B := by
  filter_upwards [t_atTop.eventually_ge_atTop (20*C*(logB D)^3)] with j hj B hB
  rcases le_total D B with h | h
  · have h₀ := Real.exp_le_exp.mp (density_on_window (C:=10*C) (by positivity) hκ hB)
    exact (Real.exp_le_exp.mpr (by linarith : -(1/20)*t j ≤ -C*(logB B)^3)).trans (hlow B h)
  · exact (Real.exp_le_exp.mpr (by linarith : -(1/20)*t j ≤ -C*(logB D)^3)).trans
      ((hlow D le_rfl).trans (density_antitone μ f h))


def levels (f : U → ProfiniteUnits) (B : ℕ) : Finset (G B) :=
  (Set.range (fun u => (f u).val (depthLevel B))).toFinset

def primes (prog : Bool) (j : ℕ) := intervalPrimes ((2:ℝ)^j) prog

def n (prog : Bool) (j : ℕ) : ℝ := (primes prog j).card

def quotientCount (prog : Bool) (j B : ℕ) (x : G B) : ℝ :=
  ∑ p ∈ primes prog j, avoidance B (x.val * (p : RingResidue B))

def twistCount (prog : Bool) (j B : ℕ) (u : ProfiniteUnits) : ℝ :=
  ∑ p ∈ primes prog j, if ∃ R ≤ B, twistedWitness u p R then (0 : ℝ) else 1

/-- The same finite CRT identity, without requiring p coprime to the full modulus. -/
theorem cutoff_all_primes (u : ProfiniteUnits) {p B : ℕ} :
    (∃ R ≤ B, twistedWitness u p R) ↔
      TypeIIWitness B (((show G B from u.val (depthLevel B)).val * (p : RingResidue B)).val : ℤ) := by
  let v : RingResidue B := (show G B from u.val (depthLevel B)).val * (p : RingResidue B)
  have he (R : ℕ) (hR : 0 < R) (hRB : R ≤ B) (a t : ℕ) :
      (u.val ⟨R,hR⟩).val * (p : ZMod R) * t + a = 0 ↔
        (R : ℤ) ∣ (v.val : ℤ) * t + a := by
    let : NeZero R := ⟨hR.ne'⟩
    let hd := witness_dvd_level hR hRB
    have hu := congrArg Units.val (u.property ⟨R,hR⟩ (depthLevel B) hd)
    change ZMod.castHom hd (ZMod R) (u.val (depthLevel B)).val = _ at hu
    have hv : (v.val : ZMod R) = (u.val ⟨R,hR⟩).val * (p : ZMod R) := by
      have hm := map_natCast (ZMod.castHom hd (ZMod R)) v.val
      rw [ZMod.natCast_zmod_val] at hm
      rw [← hm]
      unfold v
      rw [map_mul, hu, map_natCast]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hv]
  constructor
  · rintro ⟨R,hRB,a,b,t,ha,hb,ht,hab,hR,hw⟩
    have h2 : 2 ≤ R := by
      have hmul : 1 ≤ a*b*t := Nat.succ_le_of_lt (by positivity)
      nlinarith
    exact ⟨a,b,t,R,ha,hb,ht,h2,hRB,hab,(he R hR hRB a t).mp hw⟩
  · rintro ⟨a,b,t,R,ha,hb,ht,hR,hRB,hab,hw⟩
    exact ⟨R,hRB,a,b,t,ha,hb,ht,hab,by omega,(he R (by omega) hRB a t).mpr hw⟩

theorem twistCount_eq (prog : Bool) (j B : ℕ) (u : ProfiniteUnits) :
    twistCount prog j B u = quotientCount prog j B (u.val (depthLevel B)) := by
  unfold twistCount quotientCount
  apply Finset.sum_congr rfl
  intro p _
  unfold avoidance
  exact if_congr (cutoff_all_primes u) rfl rfl

/-- These are finite, deterministic hypotheses, not tail estimates on twists.
The two exponents have fixed slack from the PNT and GRH second moment. -/
def PrimeLower (prog : Bool) : Prop :=
  ∀ᶠ j in atTop, Real.exp (19/20*t j) ≤ n prog j

def FiniteVariance (μ : Measure U) (f : U → ProfiniteUnits) (prog : Bool) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j,
    ∑ x ∈ levels f B, (quotientCount prog j B x - n prog j * density μ f B)^2 ≤
      ((levels f B).card:ℝ) * (Real.exp (33/20*t j)*density μ f B)

def RelativeAccuracy (μ : Measure U) (f : U → ProfiniteUnits) (prog : Bool) (κ : ℝ) : Prop :=
  ∀ᵐ u ∂μ, ∀ᶠ j in atTop, ∀ B : ℕ, 2 ≤ B → (B:ℝ) ≤ window κ j →
    0 < n prog j * density μ f B ∧
    |twistCount prog j B (f u) - n prog j * density μ f B| ≤
      Real.exp (-(1/40)*t j) * (n prog j * density μ f B)

theorem relative_of_inputs (μ : Measure U) (f : U → ProfiniteUnits) (prog : Bool)
    (hμ : UniformCylinderLaw (fun n u => (f u).val n) μ)
    {C κ : ℝ} (hC : 0 < C) (hk : 0 < κ) (hκ : (10*C)*κ^3 ≤ 1/2)
    {D : ℕ} (hD : 840 ≤ D)
    (hlow : ∀ B ≥ D, Real.exp (-C*(logB B)^3) ≤ density μ f B)
    (hn : PrimeLower prog) (hV : FiniteVariance μ f prog) :
    RelativeAccuracy μ f prog κ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hm := density_bound_relaxed μ f hC hκ hD hlow
  let E := fun j B => {u | Real.exp (-(1/40)*t j) * (n prog j * density μ f B) <
    |twistCount prog j B (f u) - n prog j * density μ f B|}
  have hE : ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j, μ (E j B) ≤
      ENNReal.ofReal (Real.exp (-(3/20)*t j)) := by
    filter_upwards [hn,hm,hV κ hk] with j hj hj' hv B hB
    simp only [E,twistCount_eq]
    refine one_cutoff_relaxed μ (fun u => (f u).val (depthLevel B)) (levels f B)
      (quotientCount prog j B) ?_ ?_ hj (hj' B hB) (hv B hB)
    · intro u
      exact Set.mem_toFinset.mpr ⟨u,rfl⟩
    · intro a ha
      exact (hμ.2 (depthLevel B) a).trans (ite_eq_left (Set.mem_toFinset.mp ha))
  filter_upwards [uniform_ae μ κ E hE] with u hu
  filter_upwards [hu,hn,hm] with j hj hj' hm' B hB hbw
  have hb : B ∈ cutoffs κ j := Finset.mem_Icc.mpr ⟨hB,Nat.le_floor hbw⟩
  exact ⟨mul_pos ((Real.exp_pos _).trans_le hj') ((Real.exp_pos _).trans_le (hm' B hb)),
    le_of_not_gt (hj B hb)⟩


/-- Both models use the same absolute κ. -/
def Statement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    (∀ μ : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) μ →
      RelativeAccuracy μ id false κ) ∧
    (∀ μ : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) μ →
      RelativeAccuracy μ Subtype.val true κ)

def AnalyticInput : Prop :=
  PrimeLower false ∧ PrimeLower true ∧
    (∀ μ : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) μ →
      FiniteVariance μ id false) ∧
    (∀ μ : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) μ →
      FiniteVariance μ Subtype.val true)

/-- The lower half of SharpCRTExponent suffices. -/
theorem metric_uniform_from_moments (hsharp : SharpCRTExponent)
    (h : AnalyticInput) : Statement := by
  obtain ⟨C,hC,D,hD,hd⟩ := hsharp.1
  obtain ⟨κ,hk,hκ⟩ := small_constant (C:=10*C) (by positivity)
  refine ⟨κ,hk,?_,?_⟩
  · intro μ hμ
    refine relative_of_inputs μ id false hμ hC hk hκ hD ?_ h.1 (h.2.2.1 μ hμ)
    intro B hB
    obtain ⟨p,hp,hbp,_,he⟩ := aux_prime (hD.trans hB)
    have hm := (hd B hB).1
    unfold density
    rw [he,Set.preimage_id,measure_escape_full μ hμ hp hbp,
      ENNReal.toReal_ofReal ((Real.exp_pos _).le.trans hm)]
    exact hm
  · intro μ hμ
    refine relative_of_inputs μ Subtype.val true hμ hC hk hκ hD ?_ h.2.1 (h.2.2.2 μ hμ)
    intro B hB
    obtain ⟨p,hp,hbp,hprog,he⟩ := aux_prime (hD.trans hB)
    have hm := (hd B hB).2 (hD.trans hB)
    unfold density
    rw [he,measure_escape_progression μ hμ hp hbp (hD.trans hB) hprog,
      ENNReal.toReal_ofReal ((Real.exp_pos _).le.trans hm)]
    exact hm

theorem metric_uniform_conditional (hsharp : SharpCRTExponent)
    (h : DirichletGRH → AnalyticInput) : DirichletGRH → Statement :=
  fun hg => metric_uniform_from_moments hsharp (h hg)

#print axioms metric_uniform_from_moments
#print axioms metric_uniform_conditional

end MetricUniform
end
end QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.RemainingDraft
open QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-! The five additions that do not already have a v0.5 proposition. -/

def metricCutoff (κ : ℝ) (j : ℕ) : ℕ :=
  ⌊Real.exp (κ * (Real.log ((2 : ℝ)^j))^(1/3 : ℝ))⌋₊

def dyadicTwistedCount (prog : Bool) (u : ProfiniteUnits) (j B : ℕ) : ℝ :=
  ((intervalPrimes ((2 : ℝ)^j) prog).filter
    (fun p => ¬ ∃ R ≤ B, twistedWitness u p R)).card

private theorem witnessLevel_dvd_of_le {B C : ℕ} (h : B ≤ C) :
    witnessLevel B ∣ witnessLevel C := by
  unfold witnessLevel
  apply Finset.lcm_dvd
  intro n hn
  exact witness_dvd_level (Finset.mem_Icc.mp hn).1 ((Finset.mem_Icc.mp hn).2.trans h)

/-- Projection of the progression subgroup at max(B,840), including the
cutoffs below 840. The uniform pushforward is the uniform image law. -/
def metricMass (prog : Bool) (B : ℕ) : ℝ :=
  if prog then
    let l := max B 840
    let hl : 840 ≤ l := le_max_right _ _
    avg (fun x : H l hl => F B false (ZMod.unitsMap
      (witnessLevel_dvd_of_le (le_max_left _ _)) x.val))
  else mass B

def metricUniformAt (κ : ℝ) (prog : Bool) (u : ProfiniteUnits) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ B : ℕ, 2 ≤ B → B ≤ metricCutoff κ j →
    let mean := ((intervalPrimes ((2 : ℝ)^j) prog).card : ℝ) * metricMass prog B
    |dyadicTwistedCount prog u j B - mean| ≤ ε * mean

def UniformMetricRelative : Prop := DirichletGRH →
  ∃ κ > (0 : ℝ),
    (∀ μ : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) μ →
      ∀ᵐ u ∂μ, metricUniformAt κ false u) ∧
    (∀ μ : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) μ →
      ∀ᵐ u ∂μ, metricUniformAt κ true u.val)

open QuarterBarrier.Manuscript.MetricUniform

variable {U V : Type*} [MeasurableSpace U] [Fintype V] [Nonempty V]

theorem density_via_projection (μ : Measure U) (f : U → ProfiniteUnits)
    (B : ℕ) (q : U → V) (g : V → G B)
    (he : ∀ u, g (q u) = (f u).val (depthLevel B))
    (hm : ∀ v, MeasurableSet {u | q u = v})
    (hv : ∀ v, μ {u | q u = v} = (Fintype.card V : ℝ≥0∞)⁻¹) :
    density μ f B = avg (fun x => F B false (g x)) := by
  let P := fun x => ¬ TypeIIWitness B ((g x).val.val : ℤ)
  have hset : f ⁻¹' escaped 1 B = {u | P (q u)} := by
    ext u
    change (¬ ∃ R ≤ B, twistedWitness (f u) 1 R) ↔ ¬ TypeIIWitness B ((g (q u)).val.val : ℤ)
    rw [he]
    simpa only [Nat.cast_one,mul_one] using
      (not_congr (cutoff_all_primes (f u) (p:=1) (B:=B)))
  unfold density
  rw [hset,uniform_event μ q hm hv P,ENNReal.toReal_ofReal]
  swap
  · unfold avg integral weight
    apply Finset.sum_nonneg
    intro i _
    dsimp only
    split_ifs <;> positivity
  congr 1
  funext x
  by_cases hx : TypeIIWitness B ((g x).val.val : ℤ)
  · simp [P,hx,F,avoidance]
  · simp [P,hx,F,avoidance]

theorem density_full (μ : Measure ProfiniteUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val n) μ) (B : ℕ) :
    density μ id B = metricMass false B := by
  let q := fun u : ProfiniteUnits => u.val (depthLevel B)
  have hr : Set.range q = Set.univ :=
    Set.range_eq_univ.mpr (fun x => evaluation_surjective (depthLevel B) x)
  refine density_via_projection μ id B q id (fun _ => rfl) ?_ ?_
  · intro v
    exact ((continuous_apply (depthLevel B)).comp continuous_subtype_val).measurable
      (measurableSet_singleton _)
  · intro v
    have hh := hμ.2 (depthLevel B) v
    change μ {u | q u = v} = (if v ∈ Set.range q then
      ((Set.range q).toFinset.card : ℝ≥0∞)⁻¹ else 0) at hh
    simpa [hr] using hh

set_option maxHeartbeats 1000000 in
theorem density_prog (μ : Measure ProgressionUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val.val n) μ) (B : ℕ) :
    density μ Subtype.val B = metricMass true B := by
  let D := max B 840
  have h : 840 ≤ D := le_max_right _ _
  have hd : witnessLevel B ∣ witnessLevel D := witnessLevel_dvd_of_le (le_max_left _ _)
  let q : ProgressionUnits → G D := fun u => u.val.val (depthLevel D)
  let S : Finset (G D) := (Set.range q).toFinset
  have hr : Set.range q = (H D h : Set (G D)) := progression_range h
  have hs (x : G D) : x ∈ S ↔ x ∈ H D h := by
    change x ∈ (Set.range q).toFinset ↔ x ∈ (H D h : Set (G D))
    rw [Set.mem_toFinset,hr]
  let e : S ≃ H D h :=
    ⟨fun x => ⟨x.val,(hs x.val).mp x.property⟩,
      fun x => ⟨x.val,(hs x.val).mpr x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hcard : S.card = Fintype.card (H D h) :=
    (Fintype.card_coe S).symm.trans (Fintype.card_congr e)
  have he (x : H D h) : {u | progEval h u = x} = {u | q u = x.val} := by
    ext u
    change progEval h u = x ↔ (progEval h u).val = x.val
    rw [Subtype.val_inj]
  refine density_via_projection μ Subtype.val B (progEval h)
    (fun x => ZMod.unitsMap hd x.val) (fun u => u.val.property (depthLevel B) (depthLevel D) hd) ?_ ?_
  · intro x
    rw [he]
    exact (((continuous_apply (depthLevel D)).comp continuous_subtype_val).comp
      continuous_subtype_val).measurable (measurableSet_singleton _)
  · intro x
    rw [he]
    have hh := hμ.2 (depthLevel D) x.val
    change μ {u | q u = x.val} = (if x.val ∈ Set.range q then
      (S.card : ℝ≥0∞)⁻¹ else 0) at hh
    have hx : x.val ∈ Set.range q := by rw [hr]; exact x.property
    simpa only [ite_eq_left hx,hcard] using hh

theorem twistCount_as_card (prog : Bool) (u : ProfiniteUnits) (j B : ℕ) :
    dyadicTwistedCount prog u j B = twistCount prog j B u := by
  unfold dyadicTwistedCount twistCount primes
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_not]

theorem uniformAt_of_accuracy (μ : Measure U) (f : U → ProfiniteUnits)
    {prog : Bool} {κ : ℝ} (hd : ∀ B, density μ f B = metricMass prog B)
    (ha : RelativeAccuracy μ f prog κ) :
    ∀ᵐ u ∂μ, metricUniformAt κ prog (f u) := by
  filter_upwards [ha] with u hu ε hε
  filter_upwards [hu,t_atTop.eventually_ge_atTop (-40*Real.log ε)] with j hj ht B hb hb'
  have hcut : (B:ℝ) ≤ window κ j := by
    unfold metricCutoff at hb'
    rw [Real.log_pow] at hb'
    exact (Nat.cast_le.mpr hb').trans (Nat.floor_le (Real.exp_pos _).le)
  obtain ⟨hpos,hbnd⟩ := hj B hb hcut
  have hε' : Real.exp (-(1/40)*t j) ≤ ε := by
    exact (Real.exp_le_exp.mpr (by linarith : -(1/40)*t j ≤ Real.log ε)).trans_eq
      (Real.exp_log hε)
  dsimp only
  rw [← hd B,twistCount_as_card]
  exact hbnd.trans (mul_le_mul_of_nonneg_right hε' hpos.le)

theorem metric_uniform_from_inputs (hc : SharpCRTExponent)
    (ha : DirichletGRH → AnalyticInput) : UniformMetricRelative := by
  intro hg
  obtain ⟨κ,hκ,hf,hp⟩ := metric_uniform_conditional hc ha hg
  exact ⟨κ,hκ,fun μ hμ => uniformAt_of_accuracy μ id (density_full μ hμ) (hf μ hμ),
    fun μ hμ => uniformAt_of_accuracy μ Subtype.val (density_prog μ hμ) (hp μ hμ)⟩

#print axioms metric_uniform_from_inputs

end
end QuarterBarrier.PaperV06.RemainingDraft


open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript.MetricUniform
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem star_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem cast_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
private theorem finite_parseval {X J : Type*} [Fintype X] [Nonempty X] [Fintype J]
    (phase : J → X → ℂ) (hk : ∀ x y, (∑ χ, phase χ x * star (phase χ y)) =
      if x = y then (Fintype.card X : ℂ) else 0) (f : X → ℂ) :
    ∑ χ, ‖∑ x, (weight x : ℂ) * f x * star (phase χ x)‖^2 =
      avg (fun x => ‖f x‖^2) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, cast_norm_sq]
  unfold avg integral
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, cast_norm_sq, star_sum, star_mul', star_star,
    star_real]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  have he (χ : J) (y : X) :
      ((weight x : ℂ) * f x * star (phase χ x)) *
          ((weight y : ℂ) * star (f y) * phase χ y) =
        ((weight x : ℂ) * f x * ((weight y : ℂ) * star (f y))) *
          (phase χ y * star (phase χ x)) := by ring
  simp_rw [he, ← Finset.mul_sum, hk]
  rw [Finset.sum_eq_single x]
  · have hW : (weight x : ℂ) * (Fintype.card (X) : ℂ) = 1 := by
      rw [weight, Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simp only [ite_true]
    calc
      _ = (weight x : ℂ) * (f x * star (f x)) *
        ((weight x : ℂ) * (Fintype.card (X) : ℂ)) := by ring
      _ = _ := by rw [hW,mul_one]
  · intro y _ hy
    simp [hy]
  · simp


/-- Joint eigenvectors for the finite prime translations. The alternative
handles the principal character, which contributes zero after centering. -/
theorem finite_translation_variance {X J : Type*} [Fintype X] [Nonempty X] [Fintype J]
    (phase : J → X → ℂ) (hk : ∀ x y, (∑ χ, phase χ x * star (phase χ y)) =
      if x = y then (Fintype.card X : ℂ) else 0)
    (A : X → ℝ) (P : Finset ℕ) (σ : ℕ → Equiv.Perm X) (ψ : J → ℕ → ℂ)
    (m K : ℝ) (hm : avg A = m) (hA : ∀ x, A x ^ 2 = A x)
    (he : ∀ χ, ∀ p ∈ P, ∀ x, star (phase χ x) = ψ χ p * star (phase χ (σ p x)))
    (hc : ∀ χ, (∀ x, phase χ x = 1) ∨ ‖∑ p ∈ P, ψ χ p‖ ≤ K) :
    ∑ x, ((∑ p ∈ P, A (σ p x)) - (P.card : ℝ)*m)^2 ≤
      (Fintype.card X:ℝ)*(K^2*m) := by
  let D : X → ℝ := fun x => A x - m
  let Y : X → ℝ := fun x => (∑ p ∈ P, A (σ p x)) - (P.card : ℝ)*m
  have hY (x : X) : Y x = ∑ p ∈ P, D (σ p x) := by
    simp [Y,D,Finset.sum_sub_distrib]
  have hcard : (Fintype.card X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm' : ∑ x, A x = (Fintype.card X:ℝ)*m := by
    unfold avg integral weight at hm
    rw [← Finset.mul_sum] at hm
    field_simp at hm
    exact hm
  have hD : ∑ x, D x = 0 := by simp [D,Finset.sum_sub_distrib,hm']
  have hD2 : avg (fun x => ‖(D x:ℂ)‖^2) ≤ m := by
    have heq (x : X) : ‖(D x:ℂ)‖^2 = A x - 2*m*A x + m^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      unfold D
      nlinarith [hA x]
    simp only [heq,avg,integral,weight,← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hm']
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card X)) (sq_nonneg m)]
  let T := fun (g : X → ℝ) (χ : J) => ∑ x, (weight x : ℂ) * (g x : ℂ) * star (phase χ x)
  have hT (χ : J) : T Y χ = (∑ p ∈ P, ψ χ p) * T D χ := by
    unfold T
    conv_lhs => simp only [hY, Complex.ofReal_sum, Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Equiv.sum_comp (σ p) (fun x => (weight x : ℂ) * (D x : ℂ) * star (phase χ x)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [he χ p hp x]
    unfold weight
    ring
  have hT2 (χ : J) : ‖T Y χ‖^2 ≤ K^2 * ‖T D χ‖^2 := by
    rw [hT,norm_mul,mul_pow]
    rcases hc χ with h | h
    · have hz : T D χ = 0 := by
        simp only [T,h,star_one,mul_one,weight,← Finset.mul_sum,← Complex.ofReal_sum,hD,
          Complex.ofReal_zero,mul_zero]
      simp [hz]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
  have hall : avg (fun x => ‖(Y x : ℂ)‖^2) ≤ K^2 * m := by
    rw [← finite_parseval phase hk]
    refine (Finset.sum_le_sum (fun χ _ => hT2 χ)).trans ?_
    rw [← Finset.mul_sum]
    have hP : ∑ χ, ‖T D χ‖^2 = avg (fun x => ‖(D x : ℂ)‖^2) :=
      finite_parseval phase hk (fun x => (D x : ℂ))
    rw [hP]
    exact mul_le_mul_of_nonneg_left hD2 (sq_nonneg _)
  simp only [avg,integral,weight,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Finset.mul_sum] at hall
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hall

#print axioms finite_translation_variance
/-- The characters diagonalize the translations; only the nonconstant
characters require estimates on prime sums. -/
structure PrimePacket {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : U → ProfiniteUnits) (prog : Bool) (j B : ℕ) where
  ne : Nonempty ↥(levels f B)
  d : ℕ
  phase : Fin d → ↥(levels f B) → ℂ
  σ : ℕ → Equiv.Perm ↥(levels f B)
  ψ : Fin d → ℕ → ℂ
  orth : ∀ x y, (∑ χ, phase χ x * star (phase χ y)) =
    if x = y then (Fintype.card ↥(levels f B) : ℂ) else 0
  shift : ∀ p ∈ primes prog j, ∀ x, (σ p x).val.val = x.val.val * (p : RingResidue B)
  mass_eq : avg (fun x : ↥(levels f B) => avoidance B x.val.val) = density μ f B
  eigen : ∀ χ, ∀ p ∈ primes prog j, ∀ x,
    star (phase χ x) = ψ χ p * star (phase χ (σ p x))
  cancel : ∀ χ, (∀ x, phase χ x = 1) ∨
    ‖∑ p ∈ primes prog j, ψ χ p‖ ≤ Real.exp (33/40*t j)

theorem variance_of_packets {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : U → ProfiniteUnits) (prog : Bool)
    (h : ∀ κ : ℝ, 0 < κ → ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j,
      Nonempty (PrimePacket μ f prog j B)) : FiniteVariance μ f prog := by
  intro κ hk
  filter_upwards [h κ hk] with j hj B hb
  obtain ⟨q⟩ := hj B hb
  let : Nonempty ↥(levels f B) := q.ne
  let A := fun x : ↥(levels f B) => avoidance B x.val.val
  have hA (x) : A x ^ 2 = A x := by unfold A avoidance; split_ifs <;> norm_num
  have hV := finite_translation_variance q.phase (by intro x y; by_cases hxy : x = y <;> simpa [hxy] using q.orth x y) A (primes prog j) q.σ q.ψ
    (density μ f B) (Real.exp (33/40*t j)) q.mass_eq hA q.eigen q.cancel
  have he (x : ↥(levels f B)) :
      (∑ p ∈ primes prog j, A (q.σ p x)) = quotientCount prog j B x.val := by
    unfold quotientCount
    apply Finset.sum_congr rfl
    intro p hp
    unfold A
    rw [q.shift p hp x]
  have hx : Real.exp (33/40*t j)^2 = Real.exp (33/20*t j) := by
    rw [sq,← Real.exp_add]; ring_nf
  simp only [he,hx,Fintype.card_coe] at hV
  rw [← Finset.sum_coe_sort (levels f B)
    (fun x => (quotientCount prog j B x - n prog j * density μ f B)^2)]
  exact hV

#print axioms variance_of_packets

def HasPrimePackets {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : U → ProfiniteUnits) (prog : Bool) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j, Nonempty (PrimePacket μ f prog j B)

def CharacterInput : Prop :=
  PrimeLower false ∧ PrimeLower true ∧
    (∀ μ : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) μ →
      HasPrimePackets μ id false) ∧
    (∀ μ : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) μ →
      HasPrimePackets μ Subtype.val true)

theorem analytic_of_character (h : CharacterInput) : AnalyticInput :=
  ⟨h.1,h.2.1,fun μ hμ => variance_of_packets μ id false (h.2.2.1 μ hμ),
    fun μ hμ => variance_of_packets μ Subtype.val true (h.2.2.2 μ hμ)⟩

open QuarterBarrier.PaperV06.RemainingDraft in
theorem metric_uniform_of_character (hs : SharpCRTExponent)
    (h : DirichletGRH → CharacterInput) : UniformMetricRelative :=
  metric_uniform_from_inputs hs (fun hg => analytic_of_character (h hg))

#print axioms metric_uniform_of_character
end
end QuarterBarrier.Manuscript.MetricUniform
