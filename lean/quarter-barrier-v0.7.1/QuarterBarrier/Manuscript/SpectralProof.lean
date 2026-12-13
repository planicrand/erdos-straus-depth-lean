import QuarterBarrier.Manuscript.Spectral
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact product pushforward law under the local principal/nonprincipal
classifier; local weights need not be uniform. -/
theorem support_pushforward {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (c : ∀ i, X i → Bool) (v : ∀ i, X i → ℝ) (p : I → ℝ)
    (h : ∀ i b, (∑ x, if c i x = b then v i x else 0) = if b then p i else 1-p i)
    (f : (I → Bool) → ℝ) :
    (∑ x : ∀ i, X i, f (fun i => c i (x i)) * ∏ i, v i (x i)) =
      ∑ b : I → Bool, f b * bernoulliWeight p b := by
  classical
  let W := fun (b : I → Bool) (x : ∀ i, X i) =>
    ∏ i, (if c i (x i) = b i then v i (x i) else 0)
  have hW (b : I → Bool) : ∑ x, W b x = bernoulliWeight p b := by
    unfold W bernoulliWeight
    rw [← Fintype.prod_sum (fun i x => if c i x = b i then v i x else 0)]
    simp only [h]
  have hs (x : ∀ i, X i) : ∑ b, f b * W b x = f (fun i => c i (x i)) * ∏ i, v i (x i) := by
    rw [Finset.sum_eq_single (fun i => c i (x i))]
    · simp [W]
    · intro b _ hb
      have hn : ∃ i, c i (x i) ≠ b i := by
        by_contra! hh
        exact hb (funext fun i => (hh i).symm)
      obtain ⟨i,hi⟩ := hn
      have hz : (if c i (x i) = b i then v i (x i) else (0:ℝ)) = 0 := by simp [hi]
      unfold W
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    · simp
  simp_rw [← hs]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hW]

/-- Orthogonal truncation written as a finite least-error calculation in
coordinates. The proof exhibits the minimizer, rather than postulating
attainment of the infimum. -/
theorem finite_projection_error {J : Type*} [Fintype J]
    (a : J → ℝ) (S : Set J) :
    IsLeast {e : ℝ | ∃ b : J → ℝ,
      (∀ j, j ∉ S → b j = 0) ∧ e = ∑ j, (b j-a j)^2}
      (∑ j, if j ∈ S then 0 else (a j)^2) := by
  classical
  refine ⟨⟨fun j => if j ∈ S then a j else 0, by simp +contextual, ?_⟩, ?_⟩
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ∈ S
    · simp [h]
    · simp [h]
  · rintro e ⟨b,hb,rfl⟩
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j ∈ S
    · simpa [h] using sq_nonneg (b j-a j)
    · simp [h, hb j h]

/-- Exact normalized Fourier tail on a finite tensor family, once the local
energy and the threshold classifier are identified. -/
theorem normalized_energy_tail {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (c : ∀ i, X i → Bool) (v : ∀ i, X i → ℝ) (p ℓ : I → ℝ) (D : ℝ)
    (h : ∀ i b, (∑ x, if c i x = b then v i x else 0) = if b then p i else 1-p i) :
    (∑ x : ∀ i, X i, if D < (∑ i, if c i (x i) then ℓ i else 0)
      then ∏ i, v i (x i) else 0) = bernoulliTail p ℓ D := by
  have he := support_pushforward c v p h (fun b => if D < (∑ i, if b i then ℓ i else 0) then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at he
  rw [he]
  unfold bernoulliTail
  apply Finset.sum_congr
  · ext b; simp
  · intro b _; rfl

#print axioms support_pushforward
#print axioms finite_projection_error
#print axioms normalized_energy_tail
end
end QuarterBarrier.Manuscript
