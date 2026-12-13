import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Finset
namespace QuarterBarrier.PaperV06.PrimeBridge
noncomputable section

def signedRamp (a : ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ n ∈ range x, ((x : ℂ)-n)*a n

def signedPrefix (a : ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ n ∈ range x, a n

theorem signedRamp_difference (a : ℕ → ℂ) (x h : ℕ) :
    signedRamp a (x+h) - signedRamp a x =
      (h:ℂ)*signedPrefix a x + ∑ i ∈ range h, ((h:ℂ)-i)*a (x+i) := by
  unfold signedRamp signedPrefix
  rw [Finset.sum_range_add]
  have hp : (∑ n ∈ range x, (↑(x+h) - (n:ℂ))*a n) -
      (∑ n ∈ range x, ((x:ℂ)-n)*a n) =
        (h:ℂ) * ∑ n ∈ range x, a n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  have ht : (∑ i ∈ range h, (↑(x+h) - ((x+i:ℕ):ℂ))*a (x+i)) =
      ∑ i ∈ range h, ((h:ℂ)-i)*a (x+i) := by
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [add_sub_right_comm, hp, ht]

/-- Finite differencing works for a signed or complex sequence, without
positivity of the prefix. The only local input is on the short boundary. -/
theorem signedPrefix_from_ramp (a : ℕ → ℂ) (x h : ℕ) (hh : 0 < h)
    (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ i < h, ‖a (x+i)‖ ≤ M) :
    ‖(signedRamp a (x+h) - signedRamp a x)/(h:ℂ) - signedPrefix a x‖ ≤ (h:ℝ)*M := by
  let T := ∑ i ∈ range h, ((h:ℂ)-i)*a (x+i)
  have hhC : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
  rw [signedRamp_difference, show (h:ℂ)*signedPrefix a x +
      ∑ i ∈ range h, ((h:ℂ)-i)*a (x+i) = (h:ℂ)*signedPrefix a x + T from rfl]
  rw [add_div, mul_comm (h:ℂ), mul_div_cancel_right₀ _ hhC, add_sub_cancel_left, norm_div,
    Complex.norm_natCast, div_le_iff₀ hhR]
  calc
    ‖T‖ ≤ ∑ i ∈ range h, ‖((h:ℂ)-i)*a (x+i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range h, (h:ℝ)*M := by
      apply sum_le_sum
      intro i hi
      have hi' : (i:ℝ) ≤ h := by exact_mod_cast (mem_range.mp hi).le
      rw [norm_mul, ← Complex.ofReal_natCast h, ← Complex.ofReal_natCast i,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi')]
      exact mul_le_mul (sub_le_self _ (by positivity)) (hb i (mem_range.mp hi))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem signedPrefix_bound (a : ℕ → ℂ) (x h : ℕ) (hh : 0 < h)
    (M E₀ E₁ : ℝ) (_hM : 0 ≤ M) (hb : ∀ i < h, ‖a (x+i)‖ ≤ M)
    (h₀ : ‖signedRamp a x‖ ≤ E₀) (h₁ : ‖signedRamp a (x+h)‖ ≤ E₁) :
    ‖signedPrefix a x‖ ≤ (E₀+E₁)/(h:ℝ) + (h:ℝ)*M := by
  let b := (signedRamp a (x+h) - signedRamp a x)/(h:ℂ)
  have he := signedPrefix_from_ramp a x h hh M _hM hb
  have hb' : ‖b‖ ≤ (E₀+E₁)/(h:ℝ) := by
    unfold b
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (by positivity)
  calc
    ‖signedPrefix a x‖ = ‖b-(b-signedPrefix a x)‖ := by congr 1; ring
    _ ≤ ‖b‖ + ‖b-signedPrefix a x‖ := norm_sub_le _ _
    _ ≤ (E₀+E₁)/(h:ℝ)+(h:ℝ)*M := add_le_add hb' he

#print axioms signedRamp_difference
#print axioms signedPrefix_from_ramp
#print axioms signedPrefix_bound

end
end QuarterBarrier.PaperV06.PrimeBridge
