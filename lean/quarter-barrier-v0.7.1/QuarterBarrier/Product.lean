import QuarterBarrier.Duality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators
namespace QuarterBarrier.Product

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

/-- `u` is the baseline point mass, `good` is a local conditional point mass,
and `contrast` is the difference between good and bad conditional point masses. -/
structure Local where
  u : ∀ i, X i → ℝ
  good : ∀ i, X i → ℝ
  contrast : ∀ i, X i → ℝ
  mass : ∀ i, ∑ x, u i x = 1
  contrast_zero : ∀ i, ∑ x, contrast i x = 0

namespace Local

variable (L : Local (X := X))

def tensor (J : Finset I) (i : I) (x : X i) : ℝ :=
  if i ∈ J then L.contrast i x else L.good i x

/-- Selection weights absorb the common factor given by the probability of all-good. -/
def signed (W : Finset (Finset I)) (a : Finset I → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ J ∈ W, a J * ∏ i, L.tensor J i (x i)

def baseline (x : ∀ i, X i) : ℝ := ∏ i, L.u i (x i)

theorem baseline_mass : ∑ x, L.baseline x = 1 := by
  unfold baseline
  rw [← Fintype.prod_sum]
  simp [L.mass]

theorem signed_mass_zero (W : Finset (Finset I)) (a : Finset I → ℝ)
    (hne : ∀ J ∈ W, J.Nonempty) :
    ∑ x, L.signed W a x = 0 := by
  unfold signed
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro J hJ
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  obtain ⟨i, hi⟩ := hne J hJ
  have hz : ∑ x, L.tensor J i x = 0 := by simp [tensor, hi, L.contrast_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

def coordMoment (χ : ∀ i, X i → ℂ) (J : Finset I) (i : I) : ℂ :=
  ∑ x, (L.tensor J i x : ℂ) * χ i x

theorem product_moment (W : Finset (Finset I)) (a : Finset I → ℝ)
    (χ : ∀ i, X i → ℂ) :
    moment (L.signed W a) (fun x => ∏ i, χ i (x i)) =
      ∑ J ∈ W, (a J : ℂ) * ∏ i, L.coordMoment χ J i := by
  simp only [moment, signed, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold coordMoment
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.prod_mul_distrib).symm

theorem moment_vanish_of_card (W : Finset (Finset I)) (a : Finset I → ℝ)
    (χ : ∀ i, X i → ℂ) (S : Finset I) (d : ℕ)
    (hsize : ∀ J ∈ W, J.card = d) (hS : S.card < d)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1) :
    moment (L.signed W a) (fun x => ∏ i, χ i (x i)) = 0 := by
  rw [L.product_moment]
  apply Finset.sum_eq_zero
  intro J hJ
  have hs : ¬ J ⊆ S := by
    intro h
    exact (not_lt_of_ge ((hsize J hJ).symm.trans_le (Finset.card_le_card h))) hS
  obtain ⟨i, hi, hiS⟩ : ∃ i ∈ J, i ∉ S := by
    by_contra! h
    exact hs (by intro i hi; exact h i hi)
  have hz : L.coordMoment χ J i = 0 := by
    simp [coordMoment, tensor, hi, hsupp i hiS, ← Complex.ofReal_sum, L.contrast_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

/-- Factorwise character bounds, before summing the weighted choices. -/
theorem moment_le_weighted (W : Finset (Finset I)) (a : Finset I → ℝ)
    (χ : ∀ i, X i → ℂ) (J₀ : Finset I) (w : ℝ)
    (hvanish : ∀ J ∈ W, ¬ J ⊆ J₀ → ∃ i, L.coordMoment χ J i = 0)
    (hbound : ∀ J ∈ W, J ⊆ J₀ →
       ∀ i, ‖L.coordMoment χ J i‖ ≤
         if i ∈ J then 2*w else if i ∈ J₀ then w else 1)
    (_hw : 0 ≤ w) :
    ‖moment (L.signed W a) (fun x => ∏ i, χ i (x i))‖ ≤
      ∑ J ∈ W, if J ⊆ J₀ then |a J| *
        ∏ i, (if i ∈ J then 2*w else if i ∈ J₀ then w else 1) else 0 := by
  rw [L.product_moment]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro J hJ
  split_ifs with hsub
  · rw [norm_mul, Complex.norm_real, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Finset.prod_le_prod₀
    · exact fun _ _ => norm_nonneg _
    · exact fun i _ => hbound J hJ hsub i
  · obtain ⟨i, hi⟩ := hvanish J hJ hsub
    simp [Finset.prod_eq_zero (Finset.mem_univ i) hi]

end Local

end QuarterBarrier.Product
