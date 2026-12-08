import CRTNoncover.FiberInflation
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Prod

/-! Exact joint independence of events measurable in disjoint coordinate sets
on finite uniform product spaces. -/
namespace CRTNoncover
noncomputable section
open scoped BigOperators

/-- The predicate has the same value whenever its coordinates in `S` agree. -/
def dependsOn {ι : Type*} {A : ι → Type*} (S : Set ι)
    (P : ((i : ι) → A i) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (P x ↔ P y)

theorem dependsOn_avoid {ι κ : Type*} {A : ι → Type*}
    (S : Set ι) (T : Finset κ) (P : κ → ((i : ι) → A i) → Prop)
    (hP : ∀ j ∈ T, dependsOn S (P j)) :
    dependsOn S (fun x => ∀ j ∈ T, ¬ P j x) := by
  intro x y hxy
  constructor
  · intro h j hj hbad
    exact h j hj ((hP j hj x y hxy).mpr hbad)
  · intro h j hj hbad
    exact h j hj ((hP j hj x y hxy).mp hbad)

/-- Event as a finset in the entire finite space. -/
def eventFinset {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : Finset Ω := by
  classical
  exact Finset.univ.filter P

@[simp] theorem mem_eventFinset {Ω : Type*} [Fintype Ω]
    {P : Ω → Prop} {x : Ω} : x ∈ eventFinset P ↔ P x := by
  classical
  simp [eventFinset]

/-- Uniform probability of a predicate on the entire finite space. -/
def eventMass {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  uniformMass (eventFinset P)

private theorem eventMass_congr {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) {P : Ω → Prop} {Q : Ξ → Prop} (h : ∀ x, P x ↔ Q (e x)) :
    eventMass P = eventMass Q := by
  classical
  have hm : (eventFinset P).map e.toEmbedding = eventFinset Q := by
    ext y
    simp only [Finset.mem_map, mem_eventFinset,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨x,hx,he⟩ => he ▸ (h x).mp hx,
      fun hy => ⟨e.symm y,(h _).mpr (by simpa using hy),e.apply_symm_apply y⟩⟩
  unfold eventMass uniformMass
  rw [Fintype.card_congr e, ← hm, Finset.card_map]

private theorem eventMass_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X → Prop) (Q : Y → Prop) :
    eventMass (fun z : X × Y => P z.1 ∧ Q z.2) = eventMass P * eventMass Q := by
  classical
  have he : eventFinset (fun z : X × Y => P z.1 ∧ Q z.2) =
      eventFinset P ×ˢ eventFinset Q := by ext z; simp
  unfold eventMass uniformMass
  rw [he, Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm]

/-- An event on the coordinates in `S` is independent of any event on the
complement. The latter may itself be a simultaneous avoidance event. -/
theorem eventMass_inter_of_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (S : Set ι) (P Q : ((i : ι) → A i) → Prop)
    (hP : dependsOn S P) (hQ : dependsOn Sᶜ Q) :
    eventMass (fun x => P x ∧ Q x) = eventMass P * eventMass Q := by
  classical
  let X := (i : {i // i ∈ S}) → A i
  let Y := (i : {i // i ∉ S}) → A i
  let e : ((i : ι) → A i) ≃ X × Y := Equiv.piEquivPiSubtypeProd (· ∈ S) A
  let x₀ : X := fun i => Classical.choice (inferInstanceAs (Nonempty (A i)))
  let y₀ : Y := fun i => Classical.choice (inferInstanceAs (Nonempty (A i)))
  let p : X → Prop := fun x => P (e.symm (x,y₀))
  let q : Y → Prop := fun y => Q (e.symm (x₀,y))
  have hp (u : (i : ι) → A i) : P u ↔ p (e u).1 := by
    apply hP
    intro i hi
    change u i = (if h : i ∈ S then u i else y₀ ⟨i,h⟩)
    simp [hi]
  have hq (u : (i : ι) → A i) : Q u ↔ q (e u).2 := by
    apply hQ
    intro i hi
    change u i = (if h : i ∈ S then x₀ ⟨i,h⟩ else u i)
    have hn : i ∉ S := hi
    simp [hn]
  have htopX : eventMass (fun _ : X => True) = 1 := by
    simp only [eventMass, uniformMass, eventFinset, Finset.filter_true, Finset.card_univ]
    exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt (Fintype.card_pos_iff.mpr ⟨x₀⟩)))
  have htopY : eventMass (fun _ : Y => True) = 1 := by
    simp only [eventMass, uniformMass, eventFinset, Finset.filter_true, Finset.card_univ]
    exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt (Fintype.card_pos_iff.mpr ⟨y₀⟩)))
  have hP' : eventMass P = eventMass p := by
    have h := eventMass_congr e (P := P) (Q := fun z => p z.1 ∧ True) (by intro x; simpa only [and_true] using hp x)
    rw [eventMass_prod p (fun _ : Y => True), htopY, mul_one] at h
    exact h
  have hQ' : eventMass Q = eventMass q := by
    have h := eventMass_congr e (P := Q) (Q := fun z => True ∧ q z.2) (by intro x; simpa only [true_and] using hq x)
    rw [eventMass_prod (fun _ : X => True) q, htopX, one_mul] at h
    exact h
  rw [hP', hQ']
  exact (eventMass_congr e (fun x => (hp x).and (hq x))).trans (eventMass_prod p q)

end
end CRTNoncover
