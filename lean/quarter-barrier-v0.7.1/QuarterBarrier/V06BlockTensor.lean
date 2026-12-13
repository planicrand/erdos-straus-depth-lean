import QuarterBarrier.Product
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Tensoring signed block certificates, with arbitrary untouched blocks. -/
namespace QuarterBarrier.PaperV06.BlockTensor
open Finset
noncomputable section
variable {B : Type*} [Fintype B] [DecidableEq B]
    {Y : B → Type*} [∀ b, Fintype (Y b)]

def tensor (w : ∀ b, Y b → ℝ) (x : ∀ b, Y b) : ℝ := ∏ b, w b (x b)

/-- A single zero-mass factor suffices; all remaining factors may be the
unmodified base law. The support test need not factor into local tests. -/
def assemble (u σ : ∀ b, Y b → ℝ) (F : (∀ b, Y b) → ℝ)
    (hbound : ∀ b x, |σ b x| ≤ u b x)
    (hgood : ∀ x, F x ≠ 0 → ∀ b, σ b (x b) = u b (x b))
    (hzero : ∃ b, ∑ x, σ b x = 0) : Dual (tensor u) F where
  sigma := tensor σ
  abs_le := by
    intro x
    unfold tensor
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) (fun b _ => hbound b _)
  mass_zero := by
    obtain ⟨b,hb⟩ := hzero
    unfold tensor
    rw [← Fintype.prod_sum σ]
    exact Finset.prod_eq_zero (Finset.mem_univ b) hb
  agrees_on_support := fun x hx => Finset.prod_congr rfl (fun b _ => hgood x hx b)

/-- In particular the tensor of genuine block certificates is itself a
genuine certificate whenever at least one block is present. -/
def tensorDual [Nonempty B] {u F : ∀ b, Y b → ℝ} (D : ∀ b, Dual (u b) (F b)) :
    Dual (tensor u) (tensor F) :=
  assemble u (fun b => (D b).sigma) (tensor F) (fun b => (D b).abs_le)
    (fun x hx b => (D b).agrees_on_support (x b) (fun hb => hx
      (Finset.prod_eq_zero (Finset.mem_univ b) hb)))
    ⟨Classical.arbitrary B, (D _).mass_zero⟩

/-- Integrating one block first. There is no product restriction on the test. -/
theorem one_block_zero (σ : ∀ b, Y b → ℝ) (f : (∀ b, Y b) → ℝ) (b : B)
    (h : ∀ z : ∀ j : {j // j ≠ b}, Y j.val,
      integral (σ b) (fun y => f ((Equiv.piSplitAt b Y).symm (y,z))) = 0) :
    integral (tensor σ) f = 0 := by
  let e := Equiv.piSplitAt b Y
  let R := fun z : ∀ j : {j // j ≠ b}, Y j.val =>
    ∏ j : {j // j ≠ b}, σ j.val (z j)
  have hrest (x : ∀ b, Y b) : (∏ j ∈ univ.erase b, σ j (x j)) = R (e x).2 := by
    unfold R
    exact Finset.prod_subtype (p := fun i => i ≠ b) (univ.erase b) (by simp) (fun j => σ j (x j))
  unfold integral tensor
  calc
    _ = ∑ p : Y b × (∀ j : {j // j ≠ b}, Y j.val),
          R p.2 * (σ b p.1 * f (e.symm p)) := by
      apply Fintype.sum_equiv e
      intro x
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), hrest,
        e.symm_apply_apply, ← mul_assoc]
      rfl
    _ = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      change (∑ x, R z * (σ b x * f (e.symm (x,z)))) = 0
      rw [← Finset.mul_sum, show (∑ y, σ b y * f (e.symm (y,z))) = 0 from h z, mul_zero]

/-- A global cylinder is killed as soon as one complete block sees fewer
than d coordinates. Other blocks can be arbitrary, including the leftover. -/
theorem short_block_zero {I : B → Type*} {X : ∀ b, I b → Type*}
    [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)] [∀ b i, Fintype (X b i)]
    (σ : ∀ b, (∀ i, X b i) → ℝ) (f : (∀ b i, X b i) → ℝ)
    (J : ∀ b, Finset (I b)) (b : B) {d : ℕ} (hshort : (J b).card < d)
    (hkill : ∀ (S : Finset (I b)) (g : (∀ i, X b i) → ℝ), S.card < d →
      (∀ x y, (∀ i ∈ S, x i = y i) → g x = g y) → integral (σ b) g = 0)
    (hf : ∀ x y, (∀ j, ∀ i ∈ J j, x j i = y j i) → f x = f y) :
    integral (tensor σ) f = 0 := by
  apply one_block_zero σ f b
  intro z
  apply hkill (J b) _ hshort
  intro x y hxy
  apply hf
  intro j i hi
  by_cases he : j = b
  · subst j
    simpa [Equiv.piSplitAt] using hxy i hi
  · simp [Equiv.piSplitAt, he]

/-- Exact factorization of the character integral; no estimate is lost. -/
theorem tensor_moment (σ : ∀ b, Y b → ℝ) (χ : ∀ b, Y b → ℂ) :
    moment (tensor σ) (fun x => ∏ b, χ b (x b)) = ∏ b, moment (σ b) (χ b) := by
  simp only [moment, tensor, Complex.ofReal_prod]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_mul_distrib.symm)

#print axioms tensor_moment
#print axioms assemble
#print axioms tensorDual
#print axioms short_block_zero
end
end QuarterBarrier.PaperV06.BlockTensor
