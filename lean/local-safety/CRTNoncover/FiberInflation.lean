import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! The elementary measure comparison behind inflated CRT events. The two
coordinate spaces can differ: arithmetic residues on the left, bit cells on
the right. The original rectangles must be disjoint; expanded ones need not be. -/

namespace CRTNoncover
open scoped BigOperators
noncomputable section

/-- Uniform mass on a finite ambient type. -/
def uniformMass {A : Type*} [Fintype A] (s : Finset A) : ℝ :=
  (s.card : ℝ) / Fintype.card A

theorem uniformMass_nonneg {A : Type*} [Fintype A] (s : Finset A) :
    0 ≤ uniformMass s := by
  unfold uniformMass
  positivity

theorem uniformMass_biUnion_le {A T : Type*} [Fintype A] [DecidableEq A]
    (P : Finset T) (C : T → Finset A) :
    uniformMass (P.biUnion C) ≤ ∑ t ∈ P, uniformMass (C t) := by
  simp only [uniformMass, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_biUnion_le (s := P) (t := C))) (Nat.cast_nonneg _)

theorem uniformMass_biUnion {A T : Type*} [Fintype A] [DecidableEq A]
    (P : Finset T) (C : T → Finset A) (hC : (P : Set T).PairwiseDisjoint C) :
    uniformMass (P.biUnion C) = ∑ t ∈ P, uniformMass (C t) := by
  simp only [uniformMass, Finset.card_biUnion hC, Nat.cast_sum, Finset.sum_div]

theorem uniformMass_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (C : ∀ i, Finset (A i)) :
    uniformMass (Fintype.piFinset C) = ∏ i, uniformMass (C i) := by
  simp only [uniformMass, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_div_distrib]

theorem weighted_rectangle_union_inflation
    {ι T : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (P : Finset T) (C : T → ∀ i, Finset (A i)) (D : T → ∀ i, Finset (B i))
    (gain : ι → ℝ)
    (hC : (P : Set T).PairwiseDisjoint (fun t => Fintype.piFinset (C t)))
    (hgain : ∀ t ∈ P, ∀ i, uniformMass (D t i) ≤ gain i * uniformMass (C t i)) :
    uniformMass (P.biUnion (fun t => Fintype.piFinset (D t))) ≤
      (∏ i, gain i) * uniformMass (P.biUnion (fun t => Fintype.piFinset (C t))) := by
  calc
    _ ≤ ∑ t ∈ P, uniformMass (Fintype.piFinset (D t)) :=
      uniformMass_biUnion_le _ _
    _ ≤ ∑ t ∈ P, (∏ i, gain i) * uniformMass (Fintype.piFinset (C t)) := by
      apply Finset.sum_le_sum
      intro t ht
      simp only [uniformMass_piFinset, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => uniformMass_nonneg _) (fun i _ => hgain t ht i)
    _ = _ := by rw [← Finset.mul_sum, ← uniformMass_biUnion P _ hC]

/-- Dilation by at most `β` on the active coordinates and no increase elsewhere
implies an overall factor `β ^ active.card`, even when dilated rectangles overlap. -/
theorem rectangle_union_inflation
    {ι T : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (P : Finset T) (active : Finset ι) (β : ℝ)
    (C : T → ∀ i, Finset (A i)) (D : T → ∀ i, Finset (B i))
    (hC : (P : Set T).PairwiseDisjoint (fun t => Fintype.piFinset (C t)))
    (hgain : ∀ t ∈ P, ∀ i,
      uniformMass (D t i) ≤ (if i ∈ active then β else 1) * uniformMass (C t i)) :
    uniformMass (P.biUnion (fun t => Fintype.piFinset (D t))) ≤
      β ^ active.card * uniformMass (P.biUnion (fun t => Fintype.piFinset (C t))) := by
  simpa only [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
    using weighted_rectangle_union_inflation P C D (fun i => if i ∈ active then β else 1) hC hgain

end
end CRTNoncover
