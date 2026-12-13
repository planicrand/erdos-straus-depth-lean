import QuarterBarrier.Manuscript.CRTProof
import QuarterBarrier.Manuscript.RelativeProof
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.FiniteAbelian.Duality

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

variable {I Z T : Type*} [Fintype I] [DecidableEq I] [CommGroup Z] [CommGroup T]
  {X : I → Type*} [∀ i, CommGroup (X i)]

def exteriorHom (f : Z × (∀ i, X i) →* T) : Z →* T where
  toFun z := f (z,1)
  map_one' := f.map_one
  map_mul' x y := by simpa using f.map_mul (x,1) (y,1)

def axisHom (f : Z × (∀ i, X i) →* T) (i : I) : X i →* T where
  toFun x := f (1,Pi.mulSingle i x)
  map_one' := by rw [Pi.mulSingle_one]; exact f.map_one
  map_mul' x y := by simp [Pi.mulSingle_mul, ← map_mul]

theorem axis_factor (f : Z × (∀ i, X i) →* T) (z : Z) (x : ∀ i, X i) :
    f (z,x) = exteriorHom f z * ∏ i, axisHom f i (x i) := by
  have hx : (z,x) = (z,1) * ∏ i, ((1,Pi.mulSingle i (x i)) : Z × (∀ i, X i)) := by
    ext
    · simp [Prod.fst_prod]
    · rw [Prod.snd_mul,Prod.snd_prod,Finset.univ_prod_mulSingle,one_mul]
  conv_lhs => rw [hx, map_mul, map_prod]
  rfl

theorem finite_unit_hom_norm {A : Type*} [Group A] [Finite A] (f : A →* ℂˣ) (x : A) :
    ‖(f x : ℂ)‖ = 1 := by
  have hp : (f x : ℂ)^orderOf x = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hh := congrArg norm hp
  rw [norm_pow, norm_one] at hh
  have hn : orderOf x ≠ 0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply le_antisymm
  · by_contra! h
    have hh' := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1) hn
    simpa [hh] using hh'
  · by_contra! h
    have hh' := pow_lt_pow_left₀ h (norm_nonneg _) hn
    simpa [hh] using hh'

abbrev exteriorAt (B : ℕ) := (ZMod (outsideLevel B))ˣ

def primeAxis {B : ℕ} (hB : 2 ≤ B) (q : Pick B) (v : FiberUnit q) : G B :=
  (selectedUnitEquiv hB).symm (1,Pi.mulSingle q v)

/-- On a single selected axis, multiplication by its prime annihilates
the difference from the identity in the full CRT ring. -/
theorem primeAxis_annihilation {B : ℕ} (hB : 2 ≤ B) (q : Pick B) (v : FiberUnit q) :
    (q.val : RingResidue B) * ((primeAxis hB q v).val - 1) = 0 := by
  classical
  let e := selectedRingFull hB
  let u := primeAxis hB q v
  have haxis : selectedUnitEquiv hB u = (1,Pi.mulSingle q v) :=
    (selectedUnitEquiv hB).apply_symm_apply _
  have he1 : (e u.val).1 = 1 :=
    congrArg (fun w : exteriorAt B × FiberPoint B => w.1.val) haxis
  have he2 (j : Pick B) : (e u.val).2 j = (Pi.mulSingle q v j).val :=
    congrArg (fun w : exteriorAt B × FiberPoint B => (w.2 j).val) haxis
  apply e.injective
  rw [map_zero, map_mul, map_sub, map_one, map_natCast]
  change ((q.val : ZMod (outsideLevel B)) * ((e u.val).1 - 1),
    fun j : Pick B => (q.val : ZMod j.val) * ((e u.val).2 j - 1)) = (0,0)
  refine Prod.ext (by simp [he1]) (funext fun j => ?_)
  by_cases hq : j = q
  · subst j
    simp
  · simp [he2, Pi.mulSingle_eq_of_ne hq]

theorem primeAxis_reduces {B m : ℕ} (hB : 2 ≤ B) (q : Pick B) (v : FiberUnit q)
    (hd : m ∣ witnessLevel B) (hq : ¬ q.val ∣ m) :
    ZMod.unitsMap hd (primeAxis hB q v) = 1 := by
  let e := ZMod.castHom hd (ZMod m)
  have hq' : IsUnit (q.val : ZMod m) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((selected_prime q.property).coprime_iff_not_dvd.mpr hq)
  have he := congrArg e (primeAxis_annihilation hB q v)
  simp only [map_mul, map_sub, map_one, map_zero, map_natCast] at he
  apply Units.ext
  change e (primeAxis hB q v).val = 1
  rcases hq' with ⟨a,ha⟩
  rw [← ha] at he
  exact sub_eq_zero.mp ((Units.mul_right_inj a).mp (by simpa using he))

theorem no_axis_if_conductor_missing {B : ℕ} (hB : 2 ≤ B) (χ : GChar B)
    (q : Pick B) (v : FiberUnit q) (hq : ¬ q.val ∣ χ.conductor) :
    χ (primeAxis hB q v).val = 1 := by
  rw [← χ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hu := congrArg Units.val (primeAxis_reduces hB q v χ.conductor_dvd_level hq)
  change ZMod.cast ((primeAxis hB q v).val) = 1 at hu
  rw [hu, map_one]

theorem selected_character_certificate {B : ℕ} (hB : 2 ≤ B) (χ : GChar B) :
    ∃ (φ : exteriorAt B → ℂ) (ψ : ∀ q : Pick B, FiberUnit q →* ℂˣ),
      (∀ z, ‖φ z‖ ≤ 1) ∧ (∀ q, ψ q ≠ 1 → q.val ∣ χ.conductor) ∧
      ∀ x : G B, χ x.val = φ (selectedUnitEquiv hB x).1 *
        ∏ q, (ψ q ((selectedUnitEquiv hB x).2 q) : ℂ) := by
  classical
  letI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
  let f := χ.toUnitHom.comp (selectedUnitEquiv hB).symm.toMonoidHom
  refine ⟨fun z => (exteriorHom f z : ℂ), axisHom f,
    fun z => (finite_unit_hom_norm (exteriorHom f) z).le, ?_, ?_⟩
  · intro q h
    by_contra hq
    apply h
    ext v
    exact no_axis_if_conductor_missing hB χ q v hq
  · intro x
    have hf := congrArg Units.val (axis_factor f (selectedUnitEquiv hB x).1 (selectedUnitEquiv hB x).2)
    simpa [f, MulChar.coe_toUnitHom] using hf


def progAxis {B : ℕ} (hB : 2 ≤ B) (h : 840 ≤ B) (hd : 840 ∣ outsideLevel B)
    (q : Pick B) (v : FiberUnit q) : H B h :=
  (selectedProgEquiv hB h hd).symm (1,Pi.mulSingle q v)

theorem restricted_conductor_attained (B : ℕ) (h : 840 ≤ B)
    (ψ : H B h →* ℂˣ) : ∃ χ : GChar B, χ.conductor = restrictedConductor B h ψ ∧
      ∀ x : H B h, χ x.val.val = (ψ x : ℂ) := by
  classical
  obtain ⟨φ,hφ⟩ := MonoidHom.domRestrict_surjective (M := ℂ) (H B h) ψ
  have hn : {d | ∃ χ : GChar B, χ.conductor = d ∧
      ∀ x : H B h, χ x.val.val = (ψ x : ℂ)}.Nonempty := by
    let χ : GChar B := MulChar.ofUnitHom φ
    refine ⟨χ.conductor,χ,rfl,?_⟩
    intro x
    rw [MulChar.ofUnitHom_coe]
    exact congrArg (fun g : H B h →* ℂˣ => (g x : ℂ)) hφ
  exact Nat.sInf_mem hn

theorem restricted_character_certificate {B : ℕ} (hB : 2 ≤ B) (h : 840 ≤ B)
    (hd : 840 ∣ outsideLevel B) (χ : H B h →* ℂˣ) :
    0 < restrictedConductor B h χ ∧
    ∃ (φ : outsideH B hd → ℂ) (ψ : ∀ q : Pick B, FiberUnit q →* ℂˣ),
      (∀ z, ‖φ z‖ ≤ 1) ∧ (∀ q, ψ q ≠ 1 → q.val ∣ restrictedConductor B h χ) ∧
      ∀ x : H B h, (χ x : ℂ) = φ (selectedProgEquiv hB h hd x).1 *
        ∏ q, (ψ q ((selectedProgEquiv hB h hd x).2 q) : ℂ) := by
  classical
  obtain ⟨lift,hlift,hagree⟩ := restricted_conductor_attained B h χ
  obtain ⟨φ,ψ,hφ,hψ,hfact⟩ := selected_character_certificate hB lift
  refine ⟨hlift ▸ Nat.pos_of_ne_zero lift.conductor_ne_zero,
    fun z => φ z.val,ψ,fun z => hφ z.val,fun q hq => hlift ▸ hψ q hq,?_⟩
  intro x
  rw [← hagree]
  exact hfact x.val

#print axioms primeAxis_reduces
#print axioms restricted_conductor_attained
#print axioms restricted_character_certificate
#print axioms selected_character_certificate
end
end QuarterBarrier.Manuscript
