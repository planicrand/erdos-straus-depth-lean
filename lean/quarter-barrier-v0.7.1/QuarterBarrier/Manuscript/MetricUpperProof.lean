import QuarterBarrier.Manuscript.HaarProof
import QuarterBarrier.Manuscript.Hausdorff
import QuarterBarrier.Manuscript.CRTProof
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem cutoff_witness_equiv (u : ProfiniteUnits) {p B : ℕ} (hp : p.Coprime (witnessLevel B)) :
    (∃ R ≤ B, twistedWitness u p R) ↔
      TypeIIWitness B (((show G B from u.val (depthLevel B)) * ZMod.unitOfCoprime p hp).val.val : ℤ) := by
  let v : G B := (show G B from u.val (depthLevel B)) * ZMod.unitOfCoprime p hp
  have he (R : ℕ) (hR : 0 < R) (hRB : R ≤ B) (a t : ℕ) :
      (u.val ⟨R,hR⟩).val * (p : ZMod R) * t + a = 0 ↔
        (R : ℤ) ∣ (v.val.val : ℤ) * t + a := by
    letI : NeZero R := ⟨hR.ne'⟩
    let hd := witness_dvd_level hR hRB
    have hu := congrArg Units.val (u.property ⟨R,hR⟩ (depthLevel B) hd)
    change ZMod.castHom hd (ZMod R) (u.val (depthLevel B)).val = _ at hu
    have hv : (v.val.val : ZMod R) = (u.val ⟨R,hR⟩).val * (p : ZMod R) := by
      have hm := map_natCast (ZMod.castHom hd (ZMod R)) v.val.val
      rw [ZMod.natCast_zmod_val] at hm
      rw [← hm]
      change _ = _
      rw [Units.val_mul, ZMod.coe_unitOfCoprime, map_mul, hu, map_natCast]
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

theorem prime_coprime_level {p B : ℕ} (hp : p.Prime) (hB : B < p) :
    p.Coprime (witnessLevel B) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm : p ∈ (witnessLevel B).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩
  have hf := Nat.mem_primeFactors.mp hm
  have ht := (hp.pow_dvd_iff_le_factorization (NeZero.ne (witnessLevel B))).mp
    (show p^1 ∣ witnessLevel B by simpa using hd)
  unfold witnessLevel at ht
  rw [Finset.factorization_lcm (fun n hn => Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)] at ht
  have hz : ((Finset.Icc 1 B).sup fun n => n.factorization p) ≤ 0 := by
    apply Finset.sup_le
    intro x hx
    have hxd : ¬ p ∣ x := fun hp₀ =>
      (not_le_of_gt hB) ((Nat.le_of_dvd (Finset.mem_Icc.mp hx).1 hp₀).trans (Finset.mem_Icc.mp hx).2)
    simp [Nat.factorization_eq_zero_of_not_dvd hxd]
  change 1 ≤ ((Finset.Icc 1 B).sup fun n => n.factorization p) at ht
  omega

theorem progression_range {B : ℕ} (h : 840 ≤ B) :
    Set.range (fun u : ProgressionUnits => u.val.val (depthLevel B)) = (H B h : Set (G B)) := by
  ext x
  let hd : 840 ∣ witnessLevel B := witness_dvd_level (by decide : 1 ≤ 840) h
  change (∃ u : ProgressionUnits, u.val.val (depthLevel B) = x) ↔ ZMod.unitsMap hd x = 1
  constructor
  · rintro ⟨u,rfl⟩
    exact (u.val.property level840 (depthLevel B) hd).trans u.property
  · intro hx
    obtain ⟨u,hu⟩ := evaluation_surjective (depthLevel B) x
    have hup : u.val level840 = 1 := by
      rw [← u.property level840 (depthLevel B) hd,hu]
      exact hx
    exact ⟨⟨u,hup⟩,hu⟩

theorem uniform_event {U V : Type*} [MeasurableSpace U] [Fintype V] [Nonempty V]
    (μ : Measure U) (f : U → V)
    (hm : ∀ v, MeasurableSet {u | f u = v})
    (h : ∀ v, μ {u | f u = v} = (Fintype.card V : ℝ≥0∞)⁻¹)
    (P : V → Prop) :
    μ {u | P (f u)} = ENNReal.ofReal (avg (fun v => if P v then 1 else 0)) := by
  classical
  let S := (Finset.univ : Finset V).filter P
  have he : {u | P (f u)} = ⋃ v ∈ S, {u | f u = v} := by
    ext u
    simp [S]
  rw [he, measure_biUnion_finset]
  · simp only [h, Finset.sum_const, nsmul_eq_mul]
    unfold avg integral
    simp_rw [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    change _ = ENNReal.ofReal (∑ v ∈ S, weight v)
    unfold weight
    rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos (α := V))]
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun _ ha hb => hab (ha.symm.trans hb))
  · exact fun i _ => hm i

def escaped (p B : ℕ) : Set ProfiniteUnits := {u | ¬ ∃ R ≤ B, twistedWitness u p R}

theorem measure_escape_full (μ : Measure ProfiniteUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val n) μ)
    {p B : ℕ} (hp : p.Prime) (hB : B < p) :
    μ (escaped p B) = ENNReal.ofReal (mass B) := by
  classical
  let v : G B := ZMod.unitOfCoprime p (prime_coprime_level hp hB)
  let f₀ : ProfiniteUnits → G B := fun u => u.val (depthLevel B)
  let f := fun u => f₀ u * v
  have he (x : G B) : {u | f u = x} = {u | f₀ u = x*v⁻¹} := by
    ext u
    simp only [Set.mem_setOf_eq]
    change f₀ u * v = x ↔ f₀ u = x*v⁻¹
    exact eq_mul_inv_iff_mul_eq.symm
  have hr : Set.range f₀ = Set.univ :=
    Set.range_eq_univ.mpr (fun x => evaluation_surjective (depthLevel B) x)
  have hm (x : G B) : MeasurableSet {u | f u = x} := by
    rw [he]
    exact ((continuous_apply (depthLevel B)).comp continuous_subtype_val).measurable
      (measurableSet_singleton _)
  have hfinite (x : G B) : μ {u | f u = x} = (Fintype.card (G B) : ℝ≥0∞)⁻¹ := by
    rw [he]
    have hh := hμ.2 (depthLevel B) (x*v⁻¹)
    change μ {u | f₀ u = x*v⁻¹} = (if x*v⁻¹ ∈ Set.range f₀ then ((Set.range f₀).toFinset.card : ℝ≥0∞)⁻¹ else 0) at hh
    have hs : (Set.range f₀).toFinset = Finset.univ := by
      ext y
      simp [hr]
    have hin : x*v⁻¹ ∈ Set.range f₀ := by rw [hr]; trivial
    have hcard : (Set.range f₀).toFinset.card = Fintype.card (G B) := hs ▸ Finset.card_univ
    simpa only [if_pos hin,hcard] using hh
  let P : G B → Prop := fun x => ¬ TypeIIWitness B (x.val.val : ℤ)
  have hs : escaped p B = {u | P (f u)} := by
    ext u
    exact not_congr (cutoff_witness_equiv u (prime_coprime_level hp hB))
  rw [hs, uniform_event μ f hm hfinite P]
  congr 2
  funext x
  by_cases hx : TypeIIWitness B (x.val.val : ℤ)
  · simp only [P,hx,not_true_eq_false,if_false,F,Bool.false_eq_true,false_and,avoidance]
    rfl
  · simp only [P,hx,not_false_eq_true,if_true,F,Bool.false_eq_true,false_and,avoidance]
    rfl


def progEval {B : ℕ} (h : 840 ≤ B) (u : ProgressionUnits) : H B h :=
  ⟨u.val.val (depthLevel B), by
    change u.val.val (depthLevel B) ∈ (H B h : Set (G B))
    rw [← progression_range h]
    exact ⟨u,rfl⟩⟩

set_option maxHeartbeats 1000000 in
theorem measure_escape_progression (μ : Measure ProgressionUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val.val n) μ)
    {p B : ℕ} (hp : p.Prime) (hB : B < p) (h : 840 ≤ B) (hprog : p % 840 = 1) :
    μ (Subtype.val ⁻¹' escaped p B) = ENNReal.ofReal (condMass B h) := by
  classical
  let v₀ : G B := ZMod.unitOfCoprime p (prime_coprime_level hp hB)
  have hv : v₀ ∈ H B h := by
    apply Units.ext
    change ZMod.castHom (witness_dvd_level (by decide : 1 ≤ 840) h) (ZMod 840) v₀.val = 1
    rw [ZMod.coe_unitOfCoprime, map_natCast]
    exact (ZMod.natCast_eq_natCast_iff' p 1 840).mpr (by simpa using hprog)
  let v : H B h := ⟨v₀,hv⟩
  let f := fun u : ProgressionUnits => progEval h u * v
  have he (x : H B h) : {u | f u = x} = {u : ProgressionUnits |
      u.val.val (depthLevel B) = (x*v⁻¹).val} := by
    ext u
    change progEval h u * v = x ↔ (progEval h u).val = (x*v⁻¹).val
    rw [Subtype.val_inj]
    exact eq_mul_inv_iff_mul_eq.symm
  have hm (x : H B h) : MeasurableSet {u | f u = x} := by
    rw [he]
    exact (((continuous_apply (depthLevel B)).comp continuous_subtype_val).comp
      continuous_subtype_val).measurable (measurableSet_singleton _)
  let f₀ : ProgressionUnits → G B := fun u => u.val.val (depthLevel B)
  let S : Finset (G B) := (Set.range f₀).toFinset
  have hf₀ : Set.range f₀ = (H B h : Set (G B)) := progression_range h
  have hs' (x : G B) : x ∈ S ↔ x ∈ H B h := by
    change x ∈ (Set.range f₀).toFinset ↔ x ∈ (H B h : Set (G B))
    rw [Set.mem_toFinset,hf₀]
  let e : S ≃ H B h :=
    ⟨fun x => ⟨x.val,(hs' x.val).mp x.property⟩,
      fun x => ⟨x.val,(hs' x.val).mpr x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hr : S.card = Fintype.card (H B h) :=
    (Fintype.card_coe S).symm.trans (Fintype.card_congr e)
  have hfinite (x : H B h) : μ {u | f u = x} = (Fintype.card (H B h) : ℝ≥0∞)⁻¹ := by
    rw [he]
    have hh := hμ.2 (depthLevel B) (x*v⁻¹).val
    change μ {u : ProgressionUnits | u.val.val (depthLevel B) = (x*v⁻¹).val} =
      (if (x*v⁻¹).val ∈ Set.range f₀
        then (S.card : ℝ≥0∞)⁻¹ else 0) at hh
    have hx : (x*v⁻¹).val ∈ Set.range f₀ := by
      rw [hf₀]
      exact (x*v⁻¹).property
    simpa only [if_pos hx,hr] using hh
  let P : H B h → Prop := fun x => ¬ TypeIIWitness B (x.val.val.val : ℤ)
  have hs : Subtype.val ⁻¹' escaped p B = {u | P (f u)} := by
    ext u
    exact not_congr (cutoff_witness_equiv u.val (prime_coprime_level hp hB))
  rw [hs, uniform_event μ f hm hfinite P]
  congr 2
  funext x
  by_cases hx : TypeIIWitness B (x.val.val.val : ℤ)
  · simp only [P,hx,not_true_eq_false,if_false,F,Bool.false_eq_true,false_and,avoidance]
    rfl
  · simp only [P,hx,not_false_eq_true,if_true,F,Bool.false_eq_true,false_and,avoidance]
    rfl

theorem normalizedDepth_le_of_witness (u : ProfiniteUnits) {p B R : ℕ}
    (hp : 3 < p) (α : ℝ) (hB : (B:ℝ) ≤ Real.exp ((Real.log p)^α))
    (hR : R ≤ B) (hw : twistedWitness u p R) :
    normalizedDepth u p ≤ (α : EReal) := by
  have hd : twistedDepth u p ≤ (R : WithTop ℕ) :=
    sInf_le ⟨R,rfl,hw⟩
  have ha : (3:ℕ) ≤ twistedDepth u p := by
    apply le_sInf
    rintro _ ⟨n,rfl,a,b,t,ha,hb,ht,he,_⟩
    have hprod : 1 ≤ a*b*t := Nat.succ_le_of_lt (by positivity)
    exact WithTop.coe_le_coe.mpr (by nlinarith)
  unfold normalizedDepth
  cases hh : twistedDepth u p with
  | top => simpa [hh] using hd
  | coe r =>
    rw [hh] at hd ha
    have hsmall : r ≤ R := WithTop.coe_le_coe.mp hd
    have hbig : 3 ≤ r := WithTop.coe_le_coe.mp ha
    have hp1 : 1 < Real.log (p:ℝ) :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < p))).mpr
        (Real.exp_one_lt_three.trans (by exact_mod_cast hp))
    have hr1 : 1 < Real.log (r:ℝ) :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < r))).mpr
        (Real.exp_one_lt_three.trans_le (by exact_mod_cast hbig))
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ (Real.log_pos hp1)).mpr
    have hr : (r : ℝ) ≤ Real.exp ((Real.log p)^α) :=
      (by exact_mod_cast hsmall.trans hR : (r:ℝ) ≤ B).trans hB
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < r)) hr
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (by linarith : 0 < Real.log (r:ℝ)) h1
    rwa [Real.log_rpow (by linarith : 0 < Real.log (p:ℝ))] at h2


theorem eventually_cube_budget {α c : ℝ} (hα : 1/3 < α) (hα' : α < 1) (hc : 0 < c)
    (B₀ : ℕ) :
    ∀ᶠ p : ℕ in atTop, 3 < p ∧ B₀ ≤ cubeCutoff p α ∧ cubeCutoff p α < p ∧
      Real.exp (-c*(logB (cubeCutoff p α))^3) ≤ 1/(p:ℝ)^2 := by
  let L := fun p : ℕ => Real.log (p : ℝ)
  let V := fun p => (L p)^α
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hV : Tendsto V atTop atTop := (tendsto_rpow_atTop (by linarith : 0 < α)).comp hL
  have hE : Tendsto (fun p => Real.exp (V p)) atTop atTop := Real.tendsto_exp_atTop.comp hV
  have hR : Tendsto (fun p => (L p)^(3*α-1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 3*α-1)).comp hL
  filter_upwards [eventually_gt_atTop (3:ℕ), hL.eventually_ge_atTop 2,
    hV.eventually_ge_atTop (2*Real.log 2), hR.eventually_ge_atTop (16/c),
    hE.eventually_ge_atTop ((max B₀ 1 : ℕ):ℝ)] with p hp hl hv hr he
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hl₀ : 0 < L p := by linarith
  let B := cubeCutoff p α
  have hB₀ : max B₀ 1 ≤ B := Nat.le_floor he
  have hBp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B from (Nat.zero_lt_one).trans_le
    ((le_max_right _ _).trans hB₀))
  have hBfloor : (B:ℝ) ≤ Real.exp (V p) := Nat.floor_le (by positivity)
  have hVlt : V p < L p := Real.rpow_lt_self_of_one_lt (by linarith) hα'
  have hBp' : B < p := by
    exact_mod_cast hBfloor.trans_lt ((Real.exp_lt_exp.mpr hVlt).trans_eq (Real.exp_log hp₀))
  have hefloor := Nat.lt_floor_add_one (Real.exp (V p))
  change Real.exp (V p) < (B:ℝ)+1 at hefloor
  have hB₁ : (1:ℝ) ≤ B := by exact_mod_cast (le_max_right B₀ 1).trans hB₀
  have hlog := Real.log_le_log (Real.exp_pos (V p))
    (hefloor.le.trans (by linarith : (B:ℝ)+1 ≤ 2*B))
  rw [Real.log_exp, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hBp.ne'] at hlog
  have hvlog : V p/2 ≤ logB B := by unfold logB; linarith
  have hvnonneg : 0 ≤ V p := Real.rpow_nonneg hl₀.le _
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ V p/2) hvlog 3
  have hId : V p^3 / L p = (L p)^(3*α-1) := by
    rw [Real.rpow_sub hl₀, Real.rpow_one, mul_comm (3:ℝ), Real.rpow_mul hl₀.le]
    exact congrArg (fun y : ℝ => y / L p) (Real.rpow_natCast (L p ^ α) 3).symm
  rw [← hId] at hr
  have hR' := (le_div_iff₀ hl₀).mp hr
  have hc' := mul_le_mul_of_nonneg_right hR' hc.le
  rw [show 16/c*L p*c = 16*L p by field_simp] at hc'
  have hcle : 2*L p ≤ c*(logB B)^3 := by
    have ht := mul_le_mul_of_nonneg_left hpow hc.le
    have ht' : c*(V p/2)^3 = (c*V p^3)/8 := by ring
    rw [ht'] at ht
    linarith
  refine ⟨hp,(le_max_left _ _).trans hB₀,hBp', ?_⟩
  calc
    _ ≤ Real.exp (-(2*L p)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_neg, show 2*L p = ((2:ℕ):ℝ)*L p from rfl, Real.exp_nat_mul,
        show L p = Real.log (p:ℝ) from rfl, Real.exp_log hp₀, one_div]

/-- First Borel–Cantelli reduces the upper bound to finite cylinder
probabilities. The reduction is valid separately in either twist space. -/
theorem ae_upper_of_escape_bound {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : U → ProfiniteUnits) (progress : Bool) {c : ℝ} (hc : 0 < c) {B₀ : ℕ}
    (hbound : ∀ p B : ℕ, p.Prime → (progress = true → p % 840 = 1) → B₀ ≤ B → B < p →
      μ (f ⁻¹' escaped p B) ≤ ENNReal.ofReal (Real.exp (-c*(logB B)^3))) :
    ∀ᵐ u ∂μ, critical (f u) progress ≤ ((1/3 : ℝ) : EReal) := by
  have hα (α : ℚ) : ∀ᵐ u ∂μ, (1/3 : ℝ) < (α:ℝ) → (α:ℝ) < 1 →
      critical (f u) progress ≤ ((α:ℝ) : EReal) := by
    by_cases hα : (1/3 : ℝ) < (α:ℝ) ∧ (α:ℝ) < 1
    swap
    · exact Eventually.of_forall (fun u h1 h2 => (hα ⟨h1,h2⟩).elim)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_cube_budget hα.1 hα.2 hc B₀)
    let s := fun p : ℕ => if N ≤ p ∧ p.Prime ∧ (progress = true → p % 840 = 1) then
      f ⁻¹' escaped p (cubeCutoff p (α:ℝ)) else ∅
    have hs (p : ℕ) : μ (s p) ≤ ENNReal.ofReal (1/(p:ℝ)^2) := by
      unfold s
      split_ifs with H
      · obtain ⟨_,hbo,hbp,hex⟩ := hN p H.1
        exact (hbound p _ H.2.1 H.2.2 hbo hbp).trans (ENNReal.ofReal_le_ofReal hex)
      · simp
    have hsum : (∑' p, μ (s p)) ≠ ⊤ := ne_top_of_le_ne_top
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hs)
    filter_upwards [ae_eventually_notMem hsum] with u hu _ _
    apply limsup_le_of_le (by isBoundedDefault)
    rw [primesTowardsInfinity, eventually_inf_principal]
    filter_upwards [hu,eventually_ge_atTop N] with p hp₀ hp₁ hp
    have he := (hN p hp₁).1
    have hx : u ∉ f ⁻¹' escaped p (cubeCutoff p (α:ℝ)) := by
      have hh : N ≤ p ∧ p.Prime ∧ (progress = true → p % 840 = 1) := ⟨hp₁,hp.1,hp.2⟩
      simpa only [s,if_pos hh] using hp₀
    have hx' : ∃ R ≤ cubeCutoff p (α:ℝ), twistedWitness (f u) p R := by
      simpa [escaped] using hx
    obtain ⟨R,hR,hw⟩ := hx'
    exact normalizedDepth_le_of_witness (f u) he (α:ℝ) (Nat.floor_le (by positivity)) hR hw
  filter_upwards [eventually_countable_forall.mpr hα] with u hu
  by_contra! h
  have hlt : ((1/3:ℝ):EReal) < min (critical (f u) progress) (1:EReal) := by
    exact lt_min h (EReal.coe_lt_coe_iff.mpr (by norm_num : (1/3:ℝ) < 1))
  obtain ⟨q,hq,hq'⟩ := EReal.exists_rat_btwn_of_lt hlt
  have h1 : (1/3:ℝ) < (q:ℝ) := EReal.coe_lt_coe_iff.mp hq
  have h2 : (q:ℝ) < 1 := EReal.coe_lt_coe_iff.mp (hq'.trans_le (min_le_right _ _))
  exact (not_lt_of_ge (hu q h1 h2)) (hq'.trans_le (min_le_left _ _))

theorem metric_upper_from_narrow_mass (hm : UnconditionalIndependentMass) :
    (∀ ν : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) ν →
      ∀ᵐ u ∂ν, critical u false ≤ ((1/3 : ℝ) : EReal)) ∧
    (∀ ν : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) ν →
      ∀ᵐ u ∂ν, critical u.val true ≤ ((1/3 : ℝ) : EReal)) := by
  obtain ⟨c,hc,B₀,h₀,hsharp⟩ := sharp_density_upper_from_narrow_mass hm
  constructor
  · intro ν hν
    apply ae_upper_of_escape_bound ν id false hc (B₀ := B₀)
    intro p B hp _ hB₀ hBp
    rw [Set.preimage_id,measure_escape_full ν hν hp hBp]
    exact ENNReal.ofReal_le_ofReal (hsharp B hB₀).1
  · intro ν hν
    apply ae_upper_of_escape_bound ν Subtype.val true hc (B₀ := B₀)
    intro p B hp hprog hB₀ hBp
    rw [measure_escape_progression ν hν hp hBp (h₀.trans hB₀) (hprog rfl)]
    exact ENNReal.ofReal_le_ofReal ((hsharp B hB₀).2 _)

#print axioms measure_escape_progression
#print axioms ae_upper_of_escape_bound
#print axioms metric_upper_from_narrow_mass
#print axioms cutoff_witness_equiv
#print axioms progression_range
#print axioms uniform_event
#print axioms measure_escape_full
#print axioms normalizedDepth_le_of_witness
end
end QuarterBarrier.Manuscript
