import QuarterBarrier.V06Wave4GlobalBudgets
import QuarterBarrier.Manuscript.ConductorProof

open scoped BigOperators Topology
open Filter
namespace QuarterBarrier.PaperV06.BoxCRT
open QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev exteriorAt (K : Finset Box) (B : ℕ) := (ZMod (boxOutside K B))ˣ

def primeAxis {K : Finset Box} {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (q : Pick K B) (v : FiberUnit q) : G B :=
  (selectedUnitEquiv hv hB).symm (1,Pi.mulSingle q v)

/-- On a single selected axis, multiplication by its prime annihilates
the difference from the identity in the full CRT ring. -/
theorem primeAxis_annihilation {K : Finset Box} {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (q : Pick K B) (v : FiberUnit q) :
    (q.val : RingResidue B) * ((primeAxis hv hB q v).val - 1) = 0 := by
  classical
  let e := selectedRingFull hv hB
  let u := primeAxis hv hB q v
  have haxis : selectedUnitEquiv hv hB u = (1,Pi.mulSingle q v) :=
    (selectedUnitEquiv hv hB).apply_symm_apply _
  have he1 : (e u.val).1 = 1 :=
    congrArg (fun w : exteriorAt K B × FiberPoint K B => w.1.val) haxis
  have he2 (j : Pick K B) : (e u.val).2 j = (Pi.mulSingle q v j).val :=
    congrArg (fun w : exteriorAt K B × FiberPoint K B => (w.2 j).val) haxis
  apply e.injective
  rw [map_zero, map_mul, map_sub, map_one, map_natCast]
  change ((q.val : ZMod (boxOutside K B)) * ((e u.val).1 - 1),
    fun j : Pick K B => (q.val : ZMod j.val) * ((e u.val).2 j - 1)) = (0,0)
  refine Prod.ext (by simp [he1]) (funext fun j => ?_)
  by_cases hq : j = q
  · subst j
    simp
  · simp [he2, Pi.mulSingle_eq_of_ne hq]

theorem primeAxis_reduces {K : Finset Box} {B m : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (q : Pick K B) (v : FiberUnit q)
    (hd : m ∣ witnessLevel B) (hq : ¬ q.val ∣ m) :
    ZMod.unitsMap hd (primeAxis hv hB q v) = 1 := by
  let e := ZMod.castHom hd (ZMod m)
  have hq' : IsUnit (q.val : ZMod m) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((selected_prime q.property).coprime_iff_not_dvd.mpr hq)
  have he := congrArg e (primeAxis_annihilation hv hB q v)
  simp only [map_mul, map_sub, map_one, map_zero, map_natCast] at he
  apply Units.ext
  change e (primeAxis hv hB q v).val = 1
  rcases hq' with ⟨a,ha⟩
  rw [← ha] at he
  exact sub_eq_zero.mp ((Units.mul_right_inj a).mp (by simpa using he))

theorem no_axis_if_conductor_missing {K : Finset Box} {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (χ : GChar B)
    (q : Pick K B) (v : FiberUnit q) (hq : ¬ q.val ∣ χ.conductor) :
    χ (primeAxis hv hB q v).val = 1 := by
  rw [← χ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hu := congrArg Units.val (primeAxis_reduces hv hB q v χ.conductor_dvd_level hq)
  change ZMod.cast ((primeAxis hv hB q v).val) = 1 at hu
  rw [hu, map_one]

theorem selected_character_certificate {K : Finset Box} {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (χ : GChar B) :
    ∃ (φ : exteriorAt K B → ℂ) (ψ : ∀ q : Pick K B, FiberUnit q →* ℂˣ),
      (∀ z, ‖φ z‖ ≤ 1) ∧ (∀ q, ψ q ≠ 1 → q.val ∣ χ.conductor) ∧
      ∀ x : G B, χ x.val = φ (selectedUnitEquiv hv hB x).1 *
        ∏ q, (ψ q ((selectedUnitEquiv hv hB x).2 q) : ℂ) := by
  classical
  letI : NeZero (boxOutside K B) := ⟨(outside_pos K B).ne'⟩
  let f := χ.toUnitHom.comp (selectedUnitEquiv hv hB).symm.toMonoidHom
  refine ⟨fun z => (exteriorHom f z : ℂ), axisHom f,
    fun z => (finite_unit_hom_norm (exteriorHom f) z).le, ?_, ?_⟩
  · intro q h
    by_contra hq
    apply h
    ext v
    exact no_axis_if_conductor_missing hv hB χ q v hq
  · intro x
    have hf := congrArg Units.val (axis_factor f (selectedUnitEquiv hv hB x).1 (selectedUnitEquiv hv hB x).2)
    simpa [f, MulChar.coe_toUnitHom] using hf

/-- The same product model as the manuscript, using the unit alphabets
rather than their integer representatives. -/
def unitStage (K : Finset Box) (B z : ℕ) : Stage where
  I := Pick K B
  finiteI := inferInstance
  decidableI := inferInstance
  Ω q := FiberUnit q
  finiteΩ := fun _ => inferInstance
  localWeight _ := weight
  forbidden := actualBad K B z
  cost q := logB q.val
  scale := logB B

theorem unitStage_p (K : Finset Box) (B z : ℕ) (q : Pick K B) :
    (unitStage K B z).p q = boxLocalProb K B q.val z :=
  local_probability_eq_box B z q

theorem unitStage_valid {K : Finset Box} (hv : validUnion K) {B : ℕ} (hb : 2 ≤ B)
    (z : ℕ) : (unitStage K B z).Valid (1/2) := by
  have hB : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  refine ⟨hB, ?_,?_,?_⟩
  · intro q
    obtain ⟨_,_,b,hb,hu⟩ := Finset.mem_filter.mp q.property
    obtain ⟨h0,_,h1,_⟩ := hv.1 b hb
    exact ⟨(le_div_iff₀ hB).mp (h0.le.trans hu.1),
      by simpa using! (div_le_iff₀ hB).mp (hu.2.trans h1).le⟩
  · intro q
    change Pick K B at q
    change (∑ x : FiberUnit q, weight x) = 1
    exact weight_total
  · intro q x
    change Pick K B at q
    change 0 < (Fintype.card (FiberUnit q):ℝ)⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private theorem sum_active_le_conductor {K : Finset Box} {B : ℕ}
    (χ : GChar B) (S : Finset (Pick K B)) (hS : ∀ q ∈ S, q.val ∣ χ.conductor) :
    (∑ q ∈ S, logB q.val) ≤ logConductor B χ := by
  let e : Pick K B ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let U := S.map e
  have hsub : U ⊆ χ.conductor.primeFactors := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact Nat.mem_primeFactors.mpr ⟨selected_prime q.property,hS q hq,χ.conductor_ne_zero⟩
  have hd := (Finset.prod_dvd_prod_of_subset U χ.conductor.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd χ.conductor)
  have hp : 0 < ∏ q ∈ U, q := Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (hsub hq)).pos
  calc
    _ = ∑ q ∈ U, logB q := by simp [U,e]
    _ = logB (∏ q ∈ U, q) := by
      rw [logB,Nat.cast_prod,Real.log_prod]
      · rfl
      · intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub hq)).ne_zero
    _ ≤ _ := Real.log_le_log (by exact_mod_cast hp)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero) hd)

/-- If each actual exterior fiber has a signed certificate with the same
two thresholds, CRT mixing preserves both, including the conductor cost. -/
theorem full_dual_of_unit_fibers {K : Finset Box} (hv : validUnion K) {B : ℕ} (hB : 2 ≤ B)
    {T A : ℝ}
    (h : ∀ z : ℕ, z.Coprime (boxOutside K B) →
      ∃ D : SharpFactorTwoProof.StageDual (unitStage K B z),
        (unitStage K B z).KillsBelow T D.sigma ∧
        ∀ ψ : ∀ q : Pick K B, FiberUnit q →* ℂˣ,
          ‖moment D.sigma (fun x => ∏ q, (ψ q (x q) : ℂ))‖ ≤ Real.exp (-A)) :
    FullDualBudget B T A := by
  letI : NeZero (boxOutside K B) := ⟨(outside_pos K B).ne'⟩
  let Z := exteriorAt K B
  let e := (selectedUnitEquiv hv hB).toEquiv
  have get (z : Z) := h z.val.val (ZMod.val_coe_unit_coprime z)
  choose D Dkill Dbias using get
  let D₁ (z : Z) : Dual (fun x : FiberPoint K B => ∏ q, weight (x q))
      (fun x => (unitStage K B z.val.val).allGood x) := D z
  let DD := mix D₁ (weight : Z → ℝ) weight_nonneg
  have hw (x : Z × FiberPoint K B) :
      weight x = weight x.1 * ∏ q : Pick K B, weight (x.2 q) := by
    exact weight_split x
  let D' : Dual weight (fun x : Z × FiberPoint K B => (unitStage K B x.1.val.val).allGood x.2) :=
    { sigma := DD.sigma
      abs_le := fun x => (DD.abs_le x).trans_eq (hw x).symm
      mass_zero := DD.mass_zero
      agrees_on_support := fun x hx => (DD.agrees_on_support x hx).trans (hw x).symm }
  have hs (x : G B) (hx : F B false x ≠ 0) :
      (unitStage K B (e x).1.val.val).allGood (e x).2 ≠ 0 := by
    have hg (q : Pick K B) : actualBad K B (e x).1.val.val q ((e x).2 q) = false := by
      by_contra! hq
      have heq := actual_witness_from_selected_coordinate hv hB x q (by
        change (decide (((selectedUnitEquiv hv hB x).2 q).val.val ∈
          forbidden K B q.val ((selectedUnitEquiv hv hB x).1.val).val)) ≠ false at hq
        exact of_decide_eq_true (Bool.eq_true_of_ne_false hq))
      apply hx
      change (if TypeIIWitness B (x.val.val:ℤ) then (0:ℝ) else 1) = 0
      rw [if_pos heq]
    simp [Stage.allGood,unitStage,hg]
  let D₀ := (transportDual e D').restrictSupport hs
  have char (χ : GChar B) :
      (logConductor B χ < T → moment D₀.sigma (fun x => χ x.val) = 0) ∧
      ‖moment D₀.sigma (fun x => χ x.val)‖ ≤ Real.exp (-A) := by
    obtain ⟨φ,ψ,hφ,hdiv,hfact⟩ := selected_character_certificate hv hB χ
    let g := fun y : Z × FiberPoint K B => φ y.1 * ∏ q, (ψ q (y.2 q) : ℂ)
    have he : (fun x : G B => χ x.val) = g ∘ e := funext hfact
    change (_ → moment (transportDual e D').sigma (fun x => χ x.val) = 0) ∧
      ‖moment (transportDual e D').sigma (fun x => χ x.val)‖ ≤ _
    rw [he, transport_moment]
    change (_ → moment DD.sigma g = 0) ∧ ‖moment DD.sigma g‖ ≤ _
    refine ⟨?_,mix_bias D₁ weight weight_nonneg weight_total φ
      (fun _ x => ∏ q, (ψ q (x q) : ℂ)) hφ (Real.exp_pos _).le (fun z => Dbias z ψ)⟩
    intro hT
    apply mix_vanishing D₁ weight weight_nonneg φ (fun _ x => ∏ q, (ψ q (x q) : ℂ))
    intro z
    let J := Finset.univ.filter fun q : Pick K B => ψ q ≠ 1
    have hcost : (∑ q ∈ J, (unitStage K B z.val.val).cost q) < T := by
      exact (sum_active_le_conductor χ J (fun q hq => hdiv q (Finset.mem_filter.mp hq).2)).trans_lt hT
    let f := fun x : FiberPoint K B => ∏ q, (ψ q (x q) : ℂ)
    have hf (x y : FiberPoint K B) (hx : ∀ i ∈ J, x i = y i) : f x = f y := by
      apply Finset.prod_congr rfl
      intro q _
      by_cases hq : ψ q = 1
      · simp [hq]
      · rw [hx q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)]
    have hre := Dkill z J (fun x => (f x).re) hcost
      (fun x y hxy => congrArg Complex.re (hf x y hxy))
    have him := Dkill z J (fun x => (f x).im) hcost
      (fun x y hxy => congrArg Complex.im (hf x y hxy))
    change moment (D₁ z).sigma f = 0
    apply Complex.ext
    · simp only [moment,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Complex.zero_re,D₁]
      unfold integral at hre
      convert hre using 2 <;> try rfl <;> apply Subsingleton.elim
    · simp only [moment,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,zero_add,add_zero,Complex.zero_im,D₁]
      unfold integral at him
      convert him using 2 <;> try rfl <;> apply Subsingleton.elim
  exact ⟨D₀,fun χ => (char χ).1,fun χ => (char χ).2⟩

#print axioms selected_character_certificate
#print axioms unitStage_valid
#print axioms full_dual_of_unit_fibers
end
end QuarterBarrier.PaperV06.BoxCRT
