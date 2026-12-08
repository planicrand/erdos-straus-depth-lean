import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite, additive-neighbourhood local lemma. No probability axioms.
    Development source: requires kernel verification in the pinned project. -/
namespace ESCDepthFiniteLLL
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]

/-- Avoidance set inside a finite universe. -/
def avoid (U : Finset Ω) (bad : ι → Ω → Prop) (S : Finset ι) : Finset Ω := by
  classical
  exact U.filter (fun x => ∀ i ∈ S, ¬ bad i x)

/-- Unconditional mass of the part of the avoidance set hit by one event. -/
def hit (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) : Finset Ω := by
  classical
  exact (avoid U bad S).filter (bad i)

def mass (U : Finset Ω) (V : Finset Ω) : ℝ := (V.card : ℝ) / (U.card : ℝ)

def A (U : Finset Ω) (bad : ι → Ω → Prop) (S : Finset ι) : ℝ :=
  mass U (avoid U bad S)

def u (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) : ℝ := mass U (hit U bad i ∅)

omit [DecidableEq ι] [DecidableEq Ω] in
@[simp] theorem mem_avoid {U : Finset Ω} {bad : ι → Ω → Prop} {S : Finset ι} {x : Ω} :
    x ∈ avoid U bad S ↔ x ∈ U ∧ ∀ i ∈ S, ¬ bad i x := by
  classical
  simp [avoid]

omit [DecidableEq ι] [DecidableEq Ω] in
@[simp] theorem mem_hit {U : Finset Ω} {bad : ι → Ω → Prop} {i : ι} {S : Finset ι} {x : Ω} :
    x ∈ hit U bad i S ↔ x ∈ avoid U bad S ∧ bad i x := by
  classical
  simp only [hit, Finset.mem_filter]

omit [DecidableEq ι] [DecidableEq Ω] in
theorem avoid_anti (U : Finset Ω) (bad : ι → Ω → Prop) {S T : Finset ι} (h : S ⊆ T) :
    avoid U bad T ⊆ avoid U bad S := by
  intro x hx
  obtain ⟨hxU,hxT⟩ := mem_avoid.mp hx
  exact mem_avoid.mpr ⟨hxU,fun i hi => hxT i (h hi)⟩

omit [DecidableEq Ω] in
theorem mass_mono (U : Finset Ω) {V W : Finset Ω} (h : V ⊆ W) :
    mass U V ≤ mass U W := by
  unfold mass
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

omit [DecidableEq Ω] in
theorem mass_nonneg (U V : Finset Ω) : 0 ≤ mass U V := by
  unfold mass
  positivity

theorem avoid_split (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) :
    (avoid U bad S).card = (avoid U bad (insert i S)).card + (hit U bad i S).card := by
  classical
  have hd : Disjoint (avoid U bad (insert i S)) (hit U bad i S) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_avoid.mp hx).2 i (Finset.mem_insert_self i S) (mem_hit.mp hy).2
  have he : avoid U bad (insert i S) ∪ hit U bad i S = avoid U bad S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact avoid_anti U bad (Finset.subset_insert i S) h
      · exact (mem_hit.mp h).1
    · intro hx
      by_cases h : bad i x
      · exact Finset.mem_union.mpr (Or.inr (mem_hit.mpr ⟨hx,h⟩))
      · apply Finset.mem_union.mpr
        left
        refine mem_avoid.mpr ⟨(mem_avoid.mp hx).1,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact (mem_avoid.mp hx).2 j hj
  rw [← he,Finset.card_union_of_disjoint hd]

theorem loss_eq (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) :
    A U bad S - A U bad (insert i S) = mass U (hit U bad i S) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (avoid_split U bad i S)
  push_cast at h
  unfold A mass
  rw [h,add_div]
  ring

theorem loss_mono (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) {S T : Finset ι} (h : T ⊆ S) :
    A U bad S - A U bad (insert i S) ≤ A U bad T - A U bad (insert i T) := by
  rw [loss_eq,loss_eq]
  apply mass_mono
  intro x hx
  exact mem_hit.mpr ⟨avoid_anti U bad h (mem_hit.mp hx).1,(mem_hit.mp hx).2⟩

/-- No division by conditional probabilities: only losses of avoidance mass.
    The neighbourhood need not be symmetric for this formulation. -/
theorem additive_local_lemma {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (a : Finset ι → ℝ) (p : ι → ℝ) (adj : ι → ι → Prop)
    (ha : ∀ S, 0 ≤ a S)
    (ha0 : a ∅ = 1)
    (hanti : ∀ S T, S ⊆ T → a T ≤ a S)
    (hloss : ∀ i S T, T ⊆ S → a S - a (insert i S) ≤ a T - a (insert i T))
    (hp : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1/4)
    (hnear : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => j ≠ i ∧ adj i j),p j) ≤ 1/4)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬ adj i j) →
      a T - a (insert i T) = p i * a T) :
    (∏ i ∈ I, (1-2*p i)) ≤ a I := by
  classical
  have hstep : ∀ n : ℕ, ∀ S : Finset ι, S.card = n → S ⊆ I →
      ∀ i ∈ I, i ∉ S → a S-a (insert i S) ≤ 2*p i*a S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hn hSI i hi hiS
      let T := S.filter (fun j => ¬ adj i j)
      let D := S.filter (fun j => adj i j)
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hDS : D ⊆ S := Finset.filter_subset _ _
      have hTD : Disjoint T D := by
        rw [Finset.disjoint_left]
        intro j hjT hjD
        exact (Finset.mem_filter.mp hjT).2 (Finset.mem_filter.mp hjD).2
      have hpart : T ∪ D = S := by
        ext j
        simp only [T,D,Finset.mem_union,Finset.mem_filter]
        tauto
      have hDnear : D ⊆ I.filter (fun j => j ≠ i ∧ adj i j) := by
        intro j hj
        obtain ⟨hjS,hjA⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨hSI hjS,?_,hjA⟩
        intro he
        exact hiS (he ▸ hjS)
      have hsum : (∑ j ∈ D,p j) ≤ 1/4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hDnear
          (fun j hj _ => (hp j (Finset.mem_filter.mp hj).1).1)).trans (hnear i hi)
      -- Telescope along the neighbours of i, applying the induction hypothesis
      -- only to avoidance conditions of strictly smaller cardinality.
      have hchain : ∀ V : Finset ι, V ⊆ D →
          a T-a (T ∪ V) ≤ 2*(∑ j ∈ V,p j)*a T := by
        intro V
        induction V using Finset.induction_on with
        | empty => intro _; simp
        | @insert j V hjV ihV =>
          intro hsub
          have hjD : j ∈ D := hsub (Finset.mem_insert_self _ _)
          have hjT : j ∉ T := fun hj => Finset.disjoint_left.mp hTD hj hjD
          have hVD : V ⊆ D := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          let W := T ∪ V
          have hjW : j ∉ W := by simp [W,hjT,hjV]
          have hWS : W ⊆ S := by
            intro x hx
            rcases Finset.mem_union.mp hx with hx | hx
            · exact hTS hx
            · exact hDS (hVD hx)
          have hjS : j ∈ S := hDS hjD
          have hinS : insert j W ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hjS
            · exact hWS hx
          have hlt : W.card < n := by
            have h := Finset.card_le_card hinS
            rw [Finset.card_insert_of_notMem hjW,hn] at h
            omega
          have hrec := ih W.card hlt W rfl (hWS.trans hSI) j (hSI hjS) hjW
          have hW : a W ≤ a T := hanti T W Finset.subset_union_left
          have hmul := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*p j by linarith [(hp j (hSI hjS)).1])
          have hprev := ihV hVD
          have he : T ∪ insert j V = insert j W := by
            ext x
            simp only [W,Finset.mem_union,Finset.mem_insert]
            tauto
          rw [he,Finset.sum_insert hjV]
          change a T - a (insert j W) ≤ 2*(p j+∑ x ∈ V,p x)*a T
          linarith [hrec,hmul,hprev]
      have hc := hchain D (by rfl)
      rw [hpart] at hc
      have half : a T ≤ 2*a S := by
        have hm := mul_le_mul_of_nonneg_right hsum (ha T)
        nlinarith [hc,hm]
      have hTi : i ∉ T := fun h => hiS (hTS h)
      have hI := hind i hi T (hTS.trans hSI) hTi (fun j hj => (Finset.mem_filter.mp hj).2)
      calc
        a S-a (insert i S) ≤ a T-a (insert i T) := hloss i S T hTS
        _ = p i*a T := hI
        _ ≤ 2*p i*a S := by
          have h := mul_le_mul_of_nonneg_left half (hp i hi).1
          nlinarith [h]
  have hprod : ∀ S : Finset ι, S ⊆ I → (∏ i ∈ S, (1-2*p i)) ≤ a S := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [ha0]
    | @insert i S hiS ih =>
      intro hsub
      have hi := hsub (Finset.mem_insert_self i S)
      have hSI : S ⊆ I := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      have hs := hstep S.card S rfl hSI i hi hiS
      rw [Finset.prod_insert hiS]
      have hm := mul_le_mul_of_nonneg_left (ih hSI) (show 0 ≤ 1-2*p i by linarith [(hp i hi).2])
      nlinarith [hm,hs]
  exact hprod I (by rfl)

/-- Concrete finite-space form. `hind` is exactly joint independence from
    avoidance of any set of non-neighbours, not just pairwise independence. -/
theorem finite_local_lemma (U : Finset Ω) (hU : U.Nonempty) (I : Finset ι)
    (bad : ι → Ω → Prop) (adj : ι → ι → Prop)
    (hp : ∀ i ∈ I, u U bad i ≤ 1/4)
    (hnear : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => j ≠ i ∧ adj i j),u U bad j) ≤ 1/4)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬ adj i j) →
      mass U (hit U bad i T) = u U bad i * A U bad T) :
    (∏ i ∈ I,(1-2*u U bad i)) ≤ A U bad I := by
  classical
  apply additive_local_lemma I (A U bad) (u U bad) adj
  · intro S; exact mass_nonneg _ _
  · have hpos : (U.card:ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
    have he : avoid U bad ∅ = U := by ext x; simp
    simp [A,mass,he,hpos]
  · intro S T h; exact mass_mono U (avoid_anti U bad h)
  · intro i S T h; exact loss_mono U bad i h
  · intro i hi; exact ⟨mass_nonneg _ _,hp i hi⟩
  · exact hnear
  · intro i hi T hT hiT hnon
    rw [loss_eq]
    exact hind i hi T hT hiT hnon

#print axioms additive_local_lemma
#print axioms finite_local_lemma
end
end ESCDepthFiniteLLL
