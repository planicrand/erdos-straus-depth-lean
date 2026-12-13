import QuarterBarrier.Manuscript.ObstructionProof
import Mathlib.Analysis.Fourier.ZMod

open scoped BigOperators
open Filter
namespace QuarterBarrier.Bias
open Finset QuarterBarrier.Product QuarterBarrier.Selector QuarterBarrier.Construction
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]
set_option linter.unusedSectionVars false

theorem local_bounds_perturbed (Y : Type*) [Fintype Y]
    (u : Y → ℝ) (bad : Y → Bool) (w M : ℝ) (χ : Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) (hmass : ∑ x, u x = 1)
    (hχ : ∀ x, ‖χ x‖ ≤ 1) (hw : 0 ≤ w) (hwM : w ≤ M)
    (hbalance : w * (1 - ∑ x, if bad x then u x else 0) =
      ∑ x, if bad x then u x else 0) :
    let g := ∑ x, ((u x * (if bad x then 0 else 1) : ℝ) : ℂ) * χ x
    let c := ∑ x, ((u x * (if bad x then -1 else w) : ℝ) : ℂ) * χ x
    ‖g‖ ≤ 1 ∧
      ((‖∑ x, (u x : ℂ) * χ x‖ + w ≤ M) → ‖g‖ ≤ M) ∧ ‖c‖ ≤ 2 * M := by
  let a : Y → ℝ := fun x => if bad x then u x else 0
  let b : Y → ℝ := fun x => if bad x then 0 else u x
  let p : ℝ := ∑ x, a x
  have hb0 : ∀ x, 0 ≤ b x := by intro x; unfold b; split <;> simp [hu]
  have ha0 : ∀ x, 0 ≤ a x := by intro x; unfold a; split <;> simp [hu]
  have hab : ∀ x, a x + b x = u x := by
    intro x; cases h : bad x <;> simp [a,b,h]
  have hp : 0 ≤ p := Finset.sum_nonneg fun x _ => ha0 x
  have hpb : ∑ x, b x = 1 - p := by
    have hh : p + ∑ x, b x = 1 := by dsimp [p]; rw [← Finset.sum_add_distrib]; simp [hab, hmass]
    linarith
  have hpw : p ≤ w := by
    change w * (1-p) = p at hbalance
    nlinarith [mul_nonneg hw hp]
  have bound (k : Y → ℝ) (hk : ∀ x, 0 ≤ k x) :
      ‖∑ x, (k x : ℂ) * χ x‖ ≤ ∑ x, k x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk x)]
    simpa using mul_le_mul_of_nonneg_left (hχ x) (hk x)
  have hg : ∀ x, u x * (if bad x then (0:ℝ) else 1) = b x := by
    intro x; cases h : bad x <;> simp [b,h]
  have hc : ∀ x, u x * (if bad x then (-1:ℝ) else w) = w*b x - a x := by
    intro x; cases h : bad x <;> simp [a,b,h,mul_comm]
  simp only [hg, hc]
  refine ⟨(bound b hb0).trans (by rw [hpb]; linarith), ?_, ?_⟩
  · intro hχ0
    have ht : (∑ x, (a x : ℂ) * χ x) + (∑ x, (b x : ℂ) * χ x) =
        ∑ x, (u x : ℂ) * χ x := by
      rw [← Finset.sum_add_distrib]
      simp only [← add_mul, ← Complex.ofReal_add, hab]
    have he : (∑ x, (b x : ℂ) * χ x) = (∑ x, (u x : ℂ) * χ x) - (∑ x, (a x : ℂ) * χ x) := by
      linear_combination ht
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (le_refl _) ((bound a ha0).trans hpw)).trans hχ0)
  · simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    calc
      _ ≤ w * (∑ x, b x) + p :=
        add_le_add (mul_le_mul_of_nonneg_left (bound b hb0) hw) (bound a ha0)
      _ = 2*p := by
        rw [hpb]; change w * (1-p) = p at hbalance; linarith
      _ ≤ 2*M := by linarith [hpw.trans hwM]


theorem construct_bias_perturbed_by_support (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (ho : ∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p)
    (d : ℕ) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (W : ℝ)
    (hW : 0 ≤ W) (hW' : W < 1) (hwW : ∀ i, w i ≤ W)
    (hM : (2 : ℝ) * d ≤ ∑ i, w i)
    (χ : ∀ i, X i → ℂ) (S : Finset I)
    (hχ : ∀ i x, ‖χ i x‖ ≤ 1)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1)
    (hnontriv : ∀ i ∈ S, ‖∑ x, (u i x : ℂ) * χ i x‖ + w i ≤ W) :
    ‖moment (construct u bad w hu hmass (odds_balance u bad hmass w ho) d hd hw
      (fun i => (hwW i).trans hW'.le) hM).sigma (fun x => ∏ i, χ i (x i))‖ ≤
        if S.card < d then 0 else 2^d * (S.card.choose d : ℝ) * W^S.card := by
  let hb := odds_balance u bad hmass w ho
  have hw1 : ∀ i, w i ≤ 1 := fun i => (hwW i).trans hW'.le
  have hD : 1 ≤ esum (univ : Finset I) w d := by
    simpa using esum_mono_degree univ w hw hw1 (Nat.zero_le d) hM
  have hD' : 0 < esum (univ : Finset I) w d := by linarith
  let D := esum (univ : Finset I) w d
  let L := localData u bad w hmass hb
  let a : Finset I → ℝ := fun _ => D⁻¹
  change ‖moment (L.signed (univ.powersetCard d) a) (fun x => ∏ i, χ i (x i))‖ ≤ _
  by_cases hs : S.card < d
  · have hz := L.moment_vanish_of_card (univ.powersetCard d) a χ S d
      (fun _ hJ => (Finset.mem_powersetCard.mp hJ).2) hs hsupp
    simp [hz, hs]
  · have hle := L.moment_le_weighted (univ.powersetCard d) a χ S W
      (by
        intro J _ hJS
        have he : ∃ i ∈ J, i ∉ S := by
          by_contra! he
          exact hJS (by intro i hi; exact he i hi)
        obtain ⟨i, hi, hiS⟩ := he
        refine ⟨i, ?_⟩
        simp [Local.coordMoment, Local.tensor, hi, hsupp i hiS, ← Complex.ofReal_sum,
          L.contrast_zero])
      (by
        intro J _ _ i
        obtain ⟨hg1, hgM, hc⟩ := local_bounds_perturbed (X i) (u i) (bad i) (w i) W (χ i)
          (hu i) (hmass i) (hχ i) (hw i) (hwW i) (ho i)
        by_cases hi : i ∈ J
        · simpa [Local.coordMoment, Local.tensor, hi, L, localData] using hc
        · by_cases hiS : i ∈ S
          · simpa [Local.coordMoment, Local.tensor, hi, hiS, L, localData] using hgM (hnontriv i hiS)
          · simpa [Local.coordMoment, Local.tensor, hi, hiS, L, localData] using hg1)
      hW
    simp only [if_neg hs]
    refine hle.trans ?_
    rw [← Finset.sum_filter]
    have he : (univ.powersetCard d).filter (fun J => J ⊆ S) = S.powersetCard d := by
      ext J
      simp [and_comm]
    rw [he]
    have habs : |D⁻¹| ≤ 1 := by
      change |(esum (univ : Finset I) w d)⁻¹| ≤ 1
      rw [abs_of_nonneg (inv_nonneg.mpr hD'.le)]
      exact inv_le_one_of_one_le₀ hD
    calc
      _ ≤ ∑ _J ∈ S.powersetCard d, 2^d * W^S.card := by
        apply Finset.sum_le_sum
        intro J hJ
        obtain ⟨hJS,hJd⟩ := Finset.mem_powersetCard.mp hJ
        rw [product_bound J S hJS, hJd]
        simpa [a] using mul_le_mul_of_nonneg_right habs
          (show 0 ≤ (2 : ℝ)^d * W^S.card by positivity)
      _ = 2^d * W^S.card * (S.card.choose d : ℝ) := by
        simp [Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
      _ = _ := by ring

theorem construct_bias_perturbed (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (ho : ∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p)
    (d : ℕ) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (W : ℝ)
    (hW : 0 ≤ W) (hW' : W < 1) (hwW : ∀ i, w i ≤ W)
    (hM : (2 : ℝ) * d ≤ ∑ i, w i)
    (χ : ∀ i, X i → ℂ) (S : Finset I)
    (hχ : ∀ i x, ‖χ i x‖ ≤ 1)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1)
    (hnontriv : ∀ i ∈ S, ‖∑ x, (u i x : ℂ) * χ i x‖ + w i ≤ W) :
    ‖moment (construct u bad w hu hmass (odds_balance u bad hmass w ho) d hd hw
      (fun i => (hwW i).trans hW'.le) hM).sigma (fun x => ∏ i, χ i (x i))‖ ≤
        (2*W)^d / (1-W)^(d+1) := by
  refine (construct_bias_perturbed_by_support u bad w hu hmass ho d hd hw W hW hW' hwW hM
    χ S hχ hsupp hnontriv).trans ?_
  split_ifs with hs
  · positivity
  · convert geometric_bound d S.card (Nat.le_of_not_gt hs) W hW hW' using 1
    ring

#print axioms construct_bias_perturbed
end QuarterBarrier.Bias

namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem additive_inversion (B : ℕ) (P : RingResidue B → ℝ) :
    Expands P (fun k x => ZMod.stdAddChar (k*x)) (addCoefficient B P) := by
  intro x
  let Q : RingResidue B → ℂ := fun x => P x
  have h := congrFun ((ZMod.dft (N := witnessLevel B) (E := ℂ)).symm_apply_apply Q) x
  change _ = _ at h
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul, ZMod.dft_apply] at h
  change Q x = _
  rw [← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold addCoefficient
  have hs : (∑ j : RingResidue B, ZMod.stdAddChar (-(j*k))*Q j) =
      ∑ j : RingResidue B, (P j : ℂ) * ZMod.stdAddChar (-(k*j)) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [Q]
    rw [mul_comm j k, mul_comm]
  rw [hs]
  ring


def selectedAddLocal {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (q : Pick B) :
    AddChar (ZMod q.val) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    { toFun := fun x => (selectedRingFull hB).symm
        (0,Pi.single q ((selectedRingFull hB k).2 q * x))
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [mul_add, Pi.single_add, ← map_add]
        congr 1
        exact Prod.ext (zero_add _).symm rfl }

theorem selectedAddLocal_apply {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (q : Pick B)
    (x : ZMod q.val) :
    selectedAddLocal hB k q x = ZMod.stdAddChar ((selectedRingFull hB).symm
      (0,Pi.single q ((selectedRingFull hB k).2 q * x))) := rfl

theorem selectedAddLocal_trivial {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (q : Pick B) :
    selectedAddLocal hB k q = 1 ↔ (selectedRingFull hB k).2 q = 0 := by
  constructor
  · intro h
    have he := congrArg (fun ψ : AddChar (ZMod q.val) ℂ => ψ 1) h
    rw [selectedAddLocal_apply, show (1 : AddChar (ZMod q.val) ℂ) 1 = 1 from AddChar.one_apply _, mul_one, ← (ZMod.stdAddChar (N := witnessLevel B)).map_zero_eq_one] at he
    have hz := ZMod.injective_stdAddChar he
    have hp := congrArg (fun x => (selectedRingFull hB x).2 q) hz
    simpa using hp
  · intro h
    ext x
    rw [selectedAddLocal_apply,h,zero_mul,Pi.single_zero]
    change ZMod.stdAddChar ((selectedRingFull hB).symm 0) = _
    simp

theorem selectedAddLocal_norm {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (q : Pick B)
    (x : ZMod q.val) : ‖selectedAddLocal hB k q x‖ = 1 := by
  rw [selectedAddLocal_apply,ZMod.stdAddChar_apply,Circle.norm_coe]

theorem addConductor_pos {B : ℕ} (k : RingResidue B) : 0 < addConductor B k :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (NeZero.pos _))

theorem selectedAddLocal_conductor {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B)
    (q : Pick B) (h : selectedAddLocal hB k q ≠ 1) : q.val ∣ addConductor B k := by
  have hq := selected_prime q.property
  have he : (selectedRingFull hB k).2 q = (k.val : ZMod q.val) := by
    change (((Pi.evalRingHom (fun q : Pick B => ZMod q.val) q).comp (RingHom.snd _ _)).comp
      (selectedRingFull hB).toRingHom) k = _
    nth_rw 1 [← ZMod.natCast_zmod_val k]
    exact map_natCast _ _
  have hk : ¬ q.val ∣ k.val := fun hd => h ((selectedAddLocal_trivial hB k q).mpr
    (he.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)))
  have hmul : (k.val.gcd (witnessLevel B)) * addConductor B k = witnessLevel B :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ht := selected_dvd_level q.property
  rw [← hmul] at ht
  exact (hq.dvd_mul.mp ht).resolve_left (fun hh => hk (hh.trans (Nat.gcd_dvd_left _ _)))

def selectedAddOutside {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (z : exteriorAt B) : ℂ :=
  ZMod.stdAddChar ((selectedRingFull hB).symm ((selectedRingFull hB k).1 * z.val,0))

theorem selectedAdd_factor {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (x : G B) :
    ZMod.stdAddChar (k*x.val) = selectedAddOutside hB k (selectedUnitEquiv hB x).1 *
      ∏ q : Pick B, selectedAddLocal hB k q ((selectedUnitEquiv hB x).2 q).val := by
  classical
  let e := selectedRingFull hB
  let a := fun q : Pick B => (e k).2 q * (e x.val).2 q
  have he : k*x.val = e.symm ((e k).1*(e x.val).1,0) +
      ∑ q : Pick B, e.symm (0,Pi.single q (a q)) := by
    apply e.injective
    simp only [map_mul,map_add,map_sum,RingEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add,Prod.snd_sum]
      simp only [zero_add]
      exact (Finset.univ_sum_single a).symm
  rw [he,ZMod.stdAddChar.map_add_eq_mul]
  congr 1
  change ZMod.stdAddChar (∑ q ∈ (Finset.univ : Finset (Pick B)), e.symm (0,Pi.single q (a q))) = _
  have hsum (S : Finset (Pick B)) :
      ZMod.stdAddChar (∑ q ∈ S, e.symm (0,Pi.single q (a q))) =
        ∏ q ∈ S, ZMod.stdAddChar (e.symm (0,Pi.single q (a q))) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert q S hn ih => rw [Finset.sum_insert hn,Finset.prod_insert hn,ZMod.stdAddChar.map_add_eq_mul,ih]
  exact hsum _

theorem local_additive_unit_mean {B : ℕ} (hB : 2 ≤ B) (k : RingResidue B) (q : Pick B)
    (h : selectedAddLocal hB k q ≠ 1) :
    ‖∑ x : FiberUnit q, (weight x : ℂ) * selectedAddLocal hB k q x.val‖ =
      ((q.val-1 : ℕ) : ℝ)⁻¹ := by
  classical
  letI : Fact (q.val.Prime) := ⟨selected_prime q.property⟩
  let χ := selectedAddLocal hB k q
  let e₀ : FiberUnit q ≃ {x : ZMod q.val // x ≠ 0} :=
    ⟨fun u => ⟨u.val,u.ne_zero⟩,fun x => Units.mk0 x.val x.property,
      fun u => Units.ext rfl,fun x => Subtype.ext rfl⟩
  let e := (Equiv.optionCongr e₀).trans (Equiv.optionSubtypeNe (0 : ZMod q.val))
  have hs : ∑ x : FiberUnit q, χ x.val = -1 := by
    have he := Fintype.sum_equiv e (fun x : Option (FiberUnit q) => χ (e x)) χ (fun _ => rfl)
    rw [AddChar.sum_eq_zero_of_ne_one h, Fintype.sum_option] at he
    change χ 0 + (∑ x : FiberUnit q, χ x.val) = 0 at he
    rw [χ.map_zero_eq_one] at he
    linear_combination he
  change ‖∑ x : FiberUnit q, (weight x : ℂ) * χ x.val‖ = _
  simp only [weight,Complex.ofReal_inv,Complex.ofReal_natCast,← Finset.mul_sum,hs,
    mul_neg, mul_one,norm_neg,norm_inv,Complex.norm_natCast,
    ZMod.card_units_eq_totient, Nat.totient_prime (selected_prime q.property)]


def unitEmbedding (B : ℕ) : G B ↪ RingResidue B :=
  ⟨Units.val,fun _ _ => Units.ext⟩

def extendSigned {A E : Type*} (e : A ↪ E) (f : A → ℝ) : E → ℝ :=
  Function.extend e f 0

theorem extendSigned_sum {A E C : Type*} [Fintype A] [Fintype E] [AddCommMonoid C]
    (e : A ↪ E) (f : E → C) (hf : ∀ x ∉ Set.range e, f x = 0) :
    (∑ x, f x) = ∑ x : A, f (e x) := by
  classical
  rw [← Finset.sum_map Finset.univ e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hf x
  simpa using hx

def extendDual {A E : Type*} [Fintype A] [Fintype E] [Nonempty A] [Nonempty E]
    (e : A ↪ E) (F₀ : E → ℝ) (D : Dual weight (F₀ ∘ e))
    (hF : ∀ x, F₀ x ≠ 0 → x ∈ Set.range e) :
    Dual weight F₀ := by
  let c : ℝ := Fintype.card A / (Fintype.card E : ℝ)
  have hc : 0 ≤ c := by positivity
  have hw (a : A) : c*weight a = weight (e a) := by
    have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hE : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold c weight
    field_simp
  let σ := extendSigned e (fun a => c*D.sigma a)
  have he (a : A) : σ (e a) = c*D.sigma a := e.injective.extend_apply _ _ a
  have ho (x : E) (hx : x ∉ Set.range e) : σ x = 0 := Function.extend_apply' _ _ _ hx
  refine ⟨σ,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hx
      rw [he,abs_mul,abs_of_nonneg hc,← hw]
      exact mul_le_mul_of_nonneg_left (D.abs_le a) hc
    · rw [ho x hx,abs_zero]
      exact weight_nonneg _
  · rw [extendSigned_sum e σ ho]
    simp only [he, ← Finset.mul_sum, D.mass_zero, mul_zero]
  · intro x hx
    obtain ⟨a,rfl⟩ := hF x hx
    rw [he,D.agrees_on_support a hx,hw]

theorem extendDual_moment {A E : Type*} [Fintype A] [Fintype E] [Nonempty A] [Nonempty E]
    (e : A ↪ E) (F₀ : E → ℝ) (D : Dual weight (F₀ ∘ e))
    (hF : ∀ x, F₀ x ≠ 0 → x ∈ Set.range e) (χ : E → ℂ) :
    moment (extendDual e F₀ D hF).sigma χ =
      (Fintype.card A / (Fintype.card E : ℂ)) * moment D.sigma (χ ∘ e) := by
  unfold moment
  rw [extendSigned_sum e _ (by
    intro x hx
    change ((extendSigned e (fun a => (Fintype.card A / (Fintype.card E : ℝ))*D.sigma a) x : ℝ) : ℂ) * χ x = 0
    unfold extendSigned
    rw [Function.extend_apply' _ _ _ hx]
    simp)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change ((extendSigned e (fun a => (Fintype.card A / (Fintype.card E : ℝ))*D.sigma a) (e a) : ℝ) : ℂ) * χ (e a) = _
  unfold extendSigned
  rw [e.injective.extend_apply]
  simp [mul_assoc]

theorem addAvoidance_support (B : ℕ) (x : RingResidue B) :
    addAvoidance B x ≠ 0 → x ∈ Set.range (unitEmbedding B) := by
  intro h
  by_contra hn
  have hnon : ¬ IsUnit x := fun ⟨u,hu⟩ => hn ⟨u,hu⟩
  exact h (by simp [addAvoidance,hnon])

theorem addAvoidance_comp_unit (B : ℕ) : addAvoidance B ∘ unitEmbedding B = F B false := by
  funext u
  change addAvoidance B u.val = F B false u
  unfold addAvoidance F
  rw [if_pos u.isUnit,if_neg (by simp)]


open Product Construction Bias

/-- On every true CRT fiber the additive character has a small but nonzero
unit mean. The perturbation is charged in addition to the forbidden odds. -/
theorem selected_add_dual {B : ℕ} (hB : 2 ≤ B)
    (δ h W : ℝ) (d : ℕ) (T : ℝ) (hδ : δ < 1/100)
    (hh : h < 1) (hd : 0 < d) (hW : 0 ≤ W) (hW' : W < 1)
    (hw : h/(1-h) ≤ W)
    (hlocal : ∀ z, z.Coprime (outsideLevel B) → ∀ q ∈ selected B,
      narrowProb δ B q z ≤ h)
    (hmass : ∀ z, z.Coprime (outsideLevel B) →
      (2*(d : ℝ)) ≤ ∑ q ∈ selected B, narrowProb δ B q z)
    (hsmall : ∀ q : Pick B, ((q.val-1 : ℕ) : ℝ)⁻¹ + h/(1-h) ≤ W)
    (hT : T ≤ (d : ℝ)*((3/4)*logB B))
    (hExp : (2*W)^d/(1-W)^(d+1) ≤ Real.exp (-T)) :
    ∃ D : Dual weight (addAvoidance B),
      (∀ k, Real.log (addConductor B k : ℝ) < T →
        moment D.sigma (fun x => ZMod.stdAddChar (k*x)) = 0) ∧
      (∀ k, ‖moment D.sigma (fun x => ZMod.stdAddChar (k*x))‖ ≤ Real.exp (-T)) := by
  classical
  letI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
  let e := (selectedUnitEquiv hB).toEquiv
  let Z := exteriorAt B
  let bad := fun z : Z => actualBad δ B z.val.val
  let u := fun i : Pick B => (weight : FiberUnit i → ℝ)
  let v := (weight : Z → ℝ)
  have hp z q : localProb u (bad z) q ≤ h :=
    (local_probability_eq_narrow δ B _ q).trans_le (hlocal _ (ZMod.val_coe_unit_coprime z) _ q.property)
  have hm (z : Z) : (2*(d : ℝ)) ≤ ∑ q, localProb u (bad z) q := by
    simp_rw [show ∀ q, localProb u (bad z) q = _ from local_probability_eq_narrow δ B z.val.val]
    rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z.val.val)]
    exact hmass _ (ZMod.val_coe_unit_coprime z)
  let ff (z : Z) := Fiber.ofProbabilities u (bad z) (fun _ => weight_nonneg)
    (fun _ => weight_total) d h hh (hp z) (hm z)
  have hw' : h/(1-h) < 1 := hw.trans_lt hW'
  let DD := fun z => (ff z).cert hd hw'
  let D := mix DD v weight_nonneg
  have he : (fun x : Z × FiberPoint B => v x.1 * ∏ i, u i (x.2 i)) = weight :=
    funext fun x => (weight_split x).symm
  let D' : Dual weight (fun x : Z × FiberPoint B => allGood (bad x.1) x.2) :=
    ⟨D.sigma,fun x => he ▸ D.abs_le x,D.mass_zero,
      fun x hx => he ▸ D.agrees_on_support x hx⟩
  have hs (x : G B) (hx : (addAvoidance B ∘ unitEmbedding B) x ≠ 0) :
      allGood (bad (e x).1) (e x).2 ≠ 0 := by
    rw [addAvoidance_comp_unit] at hx
    unfold allGood
    have hgood : badPattern (bad (e x).1) (e x).2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hh := (Finset.mem_filter.mp hq).2
      have hn := actual_witness_from_selected_coordinate hB hδ x q
        (by
          change actualBad δ B (selectedUnitEquiv hB x).1.val.val q ((selectedUnitEquiv hB x).2 q) = true at hh
          exact of_decide_eq_true hh)
      apply hx
      unfold F
      rw [if_neg (by simp)]
      exact if_pos hn
    simp [hgood]
  let D₀ := (transportDual e D').restrictSupport hs
  let E := extendDual (unitEmbedding B) (addAvoidance B) D₀ (addAvoidance_support B)
  have hmoment (k : RingResidue B) :
      (Real.log (addConductor B k : ℝ) < T → moment E.sigma (fun x => ZMod.stdAddChar (k*x)) = 0) ∧
      ‖moment E.sigma (fun x => ZMod.stdAddChar (k*x))‖ ≤ Real.exp (-T) := by
    let ψ := fun q => selectedAddLocal hB k q
    let φ := selectedAddOutside hB k
    let χ := fun q (x : FiberUnit q) => ψ q x.val
    let S := Finset.univ.filter fun q => ψ q ≠ 1
    let b := if S.card < d then 0 else 2^d*(S.card.choose d : ℝ)*W^S.card
    have hb₀ : 0 ≤ b := by dsimp [b]; split <;> positivity
    have hl (z : Z) : ‖moment (DD z).sigma (fun x => ∏ i, χ i (x i))‖ ≤ b := by
      exact construct_bias_perturbed_by_support (ff z).u (ff z).bad (ff z).odds
        (ff z).u_nonneg (ff z).u_mass (ff z).odds_eq d hd (ff z).odds_nonneg
        W hW hW' (fun q => ((ff z).odds_le q).trans hw) (ff z).enough_mass
        χ S (fun i x => (selectedAddLocal_norm hB k i x.val).le)
        (by
          intro i hi x
          have hn : ψ i = 1 := by simpa [S] using hi
          simp [χ,hn])
        (by
          intro i hi
          have hn : ψ i ≠ 1 := (Finset.mem_filter.mp hi).2
          change ‖∑ x : FiberUnit i, (weight x : ℂ) * ψ i x.val‖ + (ff z).odds i ≤ W
          rw [local_additive_unit_mean hB k i hn]
          exact (add_le_add (le_refl _) ((ff z).odds_le i)).trans (hsmall i))
    have hφ z : ‖φ z‖ ≤ 1 := by
      dsimp [φ,selectedAddOutside]
      rw [ZMod.stdAddChar_apply,Circle.norm_coe]
    have hb := mix_bias DD v weight_nonneg weight_total φ
      (fun _ x => ∏ i, χ i (x i)) hφ hb₀ hl
    have hx : (fun x : RingResidue B => ZMod.stdAddChar (k*x)) ∘ unitEmbedding B =
        (fun x : Z × FiberPoint B => φ x.1 * ∏ i, χ i (x.2 i)) ∘ e :=
      funext (selectedAdd_factor hB k)
    rw [show E = _ from rfl,extendDual_moment,hx]
    change (_ → _ * moment (transportDual e D').sigma (_ ∘ e) = 0) ∧
      ‖_ * moment (transportDual e D').sigma (_ ∘ e)‖ ≤ _
    rw [transport_moment]
    have hcoef : ‖(Fintype.card (G B) / (Fintype.card (RingResidue B) : ℂ))‖ ≤ 1 := by
      rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
      exact (div_le_one (by exact_mod_cast Fintype.card_pos (α := RingResidue B))).mpr
        (by exact_mod_cast Fintype.card_le_of_injective (unitEmbedding B) (unitEmbedding B).injective)
    refine ⟨?_,?_⟩
    · intro hcost
      have hS : S.card < d := by
        by_contra! hn
        have hL : 0 ≤ (3/4 : ℝ)*logB B := by
          unfold logB
          exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B)))
        have hC := selected_log_bound hB (addConductor B) k (addConductor_pos k) S
          (fun q hq => selectedAddLocal_conductor hB k q (Finset.mem_filter.mp hq).2)
        exact (not_le_of_gt hcost) (hT.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hL).trans hC))
      have hzero := norm_le_zero_iff.mp (hb.trans (show b ≤ 0 by simp [b,hS]))
      change moment D'.sigma _ = 0 at hzero
      rw [hzero,mul_zero]
    · rw [norm_mul]
      have htotal : b ≤ (2*W)^d/(1-W)^(d+1) := by
        dsimp [b]
        split_ifs with hs
        · positivity
        · convert geometric_bound d S.card (Nat.le_of_not_gt hs) W hW hW' using 1
          ring
      refine (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans ?_
      rw [one_mul]
      exact hb.trans (htotal.trans hExp)
  exact ⟨E,fun k => (hmoment k).1,fun k => (hmoment k).2⟩

theorem additive_obstruction_from_lower_mass (hm : NarrowLowerMass) :
    AdditiveObstruction := by
  classical
  obtain ⟨δ,m,hδ₀,hδ,hm,B₁,hB₁⟩ := hm
  let C : ℝ := 2
  have hC : 0 < C := by norm_num [C]
  let K := C+2
  have hK : 0 < K := by dsimp [K]; positivity
  let γ : ℝ := 3/4-2*δ
  let β : ℝ := γ/2
  let c : ℝ := m/4*β/2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 3/4 := by dsimp [β,γ]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hlt : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : ∀ᶠ B : ℕ in atTop, 4 ≤ m*(logB B)^3 :=
    (tendsto_atTop.1 ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hlt |>.const_mul_atTop hm)) 4
  have h₂ : ∀ᶠ B : ℕ in atTop, 8*K ≤ Real.exp (β*logB B) :=
    (tendsto_atTop.1 (Real.tendsto_exp_atTop.comp (hlt.const_mul_atTop hβ))) (8*K)
  have h₃ : ∀ᶠ B : ℕ in atTop, Real.log 2 ≤ c*(logB B)^4 :=
    (tendsto_atTop.1 ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hlt |>.const_mul_atTop hc)) (Real.log 2)
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (h₁.and (h₂.and h₃))
  let Bmin := max (max B₁ B₀) 2
  refine ⟨c,hc,Bmin,?_⟩
  intro B hB P hP hPe
  have hB2 : 2 ≤ B := (le_max_right _ _).trans hB
  have hlog : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hlogpos : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  obtain ⟨hlarge,hdecay,hsz⟩ := hB₀ B ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  let h : ℝ := C*Real.exp (-γ*logB B)
  let a : ℝ := K*Real.exp (-γ*logB B)
  let W : ℝ := a/(1-a)
  let d : ℕ := ⌊m*(logB B)^3/2⌋₊
  let T := c*(logB B)^4
  have hsz' : Real.log 2 ≤ (m*(logB B)^3/4)*(γ/2*logB B)/2 := by
    convert hsz using 1
    dsimp [c,β]
    ring
  obtain ⟨hd,hdmass,hdlow,hw,hw',hbias,hl2⟩ :=
    scale_from_narrow_bounds hlog hm hK hγ hlarge hdecay hsz'
  have ha' : a < 1/2 := by
    have ht := mul_le_mul_of_nonneg_right hdecay (Real.exp_pos (-γ*logB B)).le
    rw [← Real.exp_add] at ht
    have hzero : β*logB B + -γ*logB B ≤ 0 := by
      dsimp [β]; nlinarith [mul_nonneg hγ.le hlog]
    have hx := ht.trans (Real.exp_le_one_iff.mpr hzero)
    dsimp [a]
    linarith
  have hscale : T ≤ (d:ℝ)*(β*logB B)/2 := by
    have ht := quarter_exponent hlog (by positivity : 0 ≤ m/4) hβ.le hdlow
    unfold T c
    linarith
  have hcut : T ≤ (d:ℝ)*((3/4)*logB B) := by
    refine hscale.trans ?_
    have hdiff : 0 ≤ ((d:ℝ)*logB B)*((3/4)-β/2) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hb : let w := a/(1-a); (2*w)^d/(1-w)^(d+1) ≤ Real.exp (-T) :=
    (geometric_exponential hw hw' hbias hl2).trans (Real.exp_le_exp.mpr (by change -(d:ℝ)*(β*logB B)/2 ≤ -T; linarith only [hscale]))
  have hB₁' : B₁ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hpoint (z : ℕ) (hz : z.Coprime (outsideLevel B)) (q : ℕ) (hq : q ∈ selected B) : narrowProb δ B q z ≤ h := by
    have ht := narrow_local_upper (z:=z) hB2 hδ₀ (by linarith) hq
    rw [Real.rpow_def_of_pos hlogpos] at ht
    convert ht using 1
    dsimp [h,γ,logB,C]
    ring_nf
  have hh : h ≤ a := by
    unfold h a K
    gcongr
    linarith
  have hh₀ : 0 ≤ h := by dsimp [h]; positivity
  have ha₀ : 0 ≤ a := hh₀.trans hh
  have hs (q : Pick B) : ((q.val-1 : ℕ) : ℝ)⁻¹ + h/(1-h) ≤ W := by
    have hq := (selected_prime q.property).two_le
    have hq₂ : (2:ℝ) ≤ q.val := by exact_mod_cast hq
    have hl := (Finset.mem_filter.mp q.property).2.2.1
    have hl' : (B:ℝ)^(3/4:ℝ)/2 ≤ (q.val-1:ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q.val),Nat.cast_one]
      linarith
    have hpow : 0 < (B:ℝ)^(3/4:ℝ)/2 := by positivity
    have hqinv := inv_anti₀ hpow hl'
    have ht : ((q.val-1 : ℕ) : ℝ)⁻¹ ≤ 2*Real.exp (-γ*logB B) := by
      refine hqinv.trans ?_
      rw [Real.rpow_def_of_pos hlogpos,inv_div,div_eq_mul_inv,← Real.exp_neg]
      gcongr
      dsimp [γ,logB]
      nlinarith [mul_nonneg hδ₀.le (show 0 ≤ Real.log (B:ℝ) from hlog)]
    have hden : 0 < 1-a := by linarith
    have hratio : h/(1-h) ≤ h/(1-a) := div_le_div_of_nonneg_left hh₀ hden (by linarith)
    have hx : 2*Real.exp (-γ*logB B) ≤ (2*Real.exp (-γ*logB B))/(1-a) :=
      (le_div_iff₀ hden).mpr (by nlinarith [mul_nonneg ha₀ (Real.exp_pos (-γ*logB B)).le])
    calc
      _ ≤ (2*Real.exp (-γ*logB B))/(1-a) + h/(1-a) := add_le_add (ht.trans hx) hratio
      _ = W := by unfold W h a K; rw [← add_div]; ring
  have hWmain : h/(1-h) ≤ W := by
    have hden : 0 < 1-a := by linarith
    exact (div_le_div_of_nonneg_left hh₀ hden (by linarith)).trans
      (div_le_div_of_nonneg_right hh hden.le)
  obtain ⟨D,hv,hbias⟩ := selected_add_dual hB2 δ h W d T hδ (by linarith) hd hw
    (lt_of_le_of_lt hw' (by norm_num : (1/2:ℝ) < 1)) hWmain hpoint
    (fun z hz => hdmass.trans (hB₁ B hB₁' z hz)) hs hcut hb
  exact quarter_minorant D (additive_inversion B P) hP hPe
    (fun k => Real.log (addConductor B k : ℝ)) (logB B) c hv hbias

theorem additive_obstruction_from_narrow_mass (hm : UnconditionalIndependentMass) :
    AdditiveObstruction :=
  additive_obstruction_from_lower_mass (narrow_lower_mass_of_full hm)

#print axioms additive_obstruction_from_lower_mass
#print axioms additive_obstruction_from_narrow_mass
#print axioms selected_add_dual
#print axioms extendDual_moment
#print axioms additive_inversion
#print axioms selectedAddLocal_conductor
#print axioms selectedAdd_factor
#print axioms local_additive_unit_mean
end
end QuarterBarrier.Manuscript
