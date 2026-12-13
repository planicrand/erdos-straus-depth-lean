import QuarterBarrier.Manuscript.Approximation
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A nonempty subset of the two-element alphabet either specifies a single
literal or imposes no test. Empty conjunction terms are removed separately. -/
def booleanTestLiteral (A : Set Bool) : Option Bool :=
  if false ∈ A then (if true ∈ A then none else some false) else some true

theorem booleanTestLiteral_iff {A : Set Bool} (h : A.Nonempty) (x : Bool) :
    (∀ b, booleanTestLiteral A = some b → x = b) ↔ x ∈ A := by
  have hne : false ∈ A ∨ true ∈ A := by
    obtain ⟨y, hy⟩ := h
    cases y <;> simp_all
  cases x <;> simp_all [booleanTestLiteral] <;> split_ifs <;> simp_all

theorem boolean_tests_as_literals {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℝ) (W : ℝ) {s : ℕ} (C : Fin s → Finset I)
    (A : Fin s → I → Set Bool) (hm : ∀ i, 0 ≤ m i)
    (hW : ∀ j, ∑ i ∈ C j, m i ≤ W) :
    ∃ k : ℕ, ∃ term : Fin k → I → Option Bool,
      (∀ j, ∑ i ∈ Finset.univ.filter (fun i => term j i ≠ none), m i ≤ W) ∧
      ∀ x : I → Bool, (∃ j, ∀ i b, term j i = some b → x i = b) ↔
        ∃ j, ∀ i ∈ C j, x i ∈ A j i := by
  classical
  let Good := {j : Fin s // ∀ i ∈ C j, (A j i).Nonempty}
  let e := Fintype.equivFin Good
  let term : Fin (Fintype.card Good) → I → Option Bool :=
    fun j i => if i ∈ C (e.symm j).val then booleanTestLiteral (A (e.symm j).val i) else none
  refine ⟨_,term,?_,?_⟩
  · intro j
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hm i)).trans (hW (e.symm j).val)
    intro i hi
    have h : term j i ≠ none := (Finset.mem_filter.mp hi).2
    by_contra hn
    exact h (by simp [term,hn])
  · intro x
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨(e.symm j).val,fun i hi => ?_⟩
      apply (booleanTestLiteral_iff ((e.symm j).property i hi) (x i)).mp
      intro b hb
      exact hj i b (by simpa [term,hi] using hb)
    · rintro ⟨j,hj⟩
      let gj : Good := ⟨j,fun i hi => ⟨x i,hj i hi⟩⟩
      refine ⟨e gj,fun i b hb => ?_⟩
      by_cases hi : i ∈ C j
      · have hc : booleanTestLiteral (A j i) = some b := by simpa [term,gj,hi] using hb
        exact (booleanTestLiteral_iff (gj.property i hi) (x i)).mpr (hj i hi) b hc
      · simp [term,gj,hi] at hb

#print axioms boolean_tests_as_literals
end
end QuarterBarrier.Manuscript
