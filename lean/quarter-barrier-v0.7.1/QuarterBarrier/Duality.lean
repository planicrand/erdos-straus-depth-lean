import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace QuarterBarrier

/-- Integral against an arbitrary real finite measure/density on a counting space. -/
def integral {X : Type*} [Fintype X] (u f : X → ℝ) : ℝ :=
  ∑ x, u x * f x

/-- An actual signed measure, specified by its point masses. -/
structure Dual {X : Type*} [Fintype X] (u F : X → ℝ) where
  sigma : X → ℝ
  abs_le : ∀ x, |sigma x| ≤ u x
  mass_zero : ∑ x, sigma x = 0
  agrees_on_support : ∀ x, F x ≠ 0 → sigma x = u x

variable {X I : Type*} [Fintype X] [Fintype I]

theorem integral_sub (u s f : X → ℝ) :
    integral (fun x => u x - s x) f = integral u f - integral s f := by
  simp only [integral, sub_mul, Finset.sum_sub_distrib]

theorem integral_sub_fun (s f g : X → ℝ) :
    integral s (fun x => f x - g x) = integral s f - integral s g := by
  simp only [integral, mul_sub, Finset.sum_sub_distrib]

namespace Dual

def nu {u F : X → ℝ} (D : Dual u F) : X → ℝ := fun x => u x - D.sigma x

theorem nu_nonneg {u F : X → ℝ} (D : Dual u F) (x : X) :
    0 ≤ D.nu x := sub_nonneg.mpr ((le_abs_self _).trans (D.abs_le x))

theorem nu_le {u F : X → ℝ} (D : Dual u F) (x : X) :
    D.nu x ≤ 2 * u x := by
  have h := (neg_le_abs (D.sigma x)).trans (D.abs_le x)
  dsimp [nu]
  linarith

theorem nu_mass {u F : X → ℝ} (D : Dual u F) :
    ∑ x, D.nu x = ∑ x, u x := by
  simp [nu, Finset.sum_sub_distrib, D.mass_zero]

theorem integral_nu_zero {u F : X → ℝ} (D : Dual u F) :
    integral D.nu F = 0 := by
  unfold integral
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : F x = 0
  · rw [hx, mul_zero]
  · simp [nu, D.agrees_on_support x hx]

theorem minorant_le_dual {u F P : X → ℝ} (D : Dual u F) (hP : ∀ x, P x ≤ F x) :
    integral u P ≤ integral D.sigma P := by
  have h : integral D.nu P ≤ integral D.nu F :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hP x) (D.nu_nonneg x)
  rw [D.integral_nu_zero] at h
  change integral (fun x => u x - D.sigma x) P ≤ 0 at h
  rw [integral_sub] at h
  linarith

theorem approximation_le_dual {u F P : X → ℝ} (D : Dual u F) :
    integral u F - integral u (fun x => |P x - F x|) ≤ integral D.sigma P := by
  have hF : integral D.sigma F = integral u F := by
    unfold integral
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : F x = 0
    · simp [hx]
    · rw [D.agrees_on_support x hx]
  have h : -integral u (fun x => |P x - F x|) ≤
      integral D.sigma (fun x => P x - F x) := by
    rw [integral, integral, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x _
    have h₁ := mul_le_mul_of_nonneg_right (D.abs_le x) (abs_nonneg (P x - F x))
    rw [← abs_mul] at h₁
    linarith [neg_le_abs (D.sigma x * (P x - F x))]
  rw [integral_sub_fun, hF] at h
  linarith

end Dual

/-- Complex character moment of the signed point masses. -/
def moment (s : X → ℝ) (χ : X → ℂ) : ℂ :=
  ∑ x, (s x : ℂ) * χ x

/-- A character expansion specified by its exact reconstruction identity. -/
def Expands (P : X → ℝ) (χ : I → X → ℂ) (a : I → ℂ) : Prop :=
  ∀ x, (P x : ℂ) = ∑ i, a i * χ i x

theorem expansion_integral {P : X → ℝ} {χ : I → X → ℂ} {a : I → ℂ}
    (s : X → ℝ) (hex : Expands P χ a) :
    (integral s P : ℂ) = ∑ i, a i * moment s (χ i) := by
  unfold Expands at hex
  simp only [integral, Complex.ofReal_sum, Complex.ofReal_mul, hex, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [moment, Finset.mul_sum]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem spectral_bound {P : X → ℝ} {χ : I → X → ℂ} {a : I → ℂ}
    (s : X → ℝ) (hex : Expands P χ a) (ε : ℝ)
    (hbias : ∀ i, ‖moment s (χ i)‖ ≤ ε) :
    integral s P ≤ (∑ i, ‖a i‖) * ε := by
  calc
    integral s P ≤ ‖(integral s P : ℂ)‖ := by
      rw [Complex.norm_real]
      exact le_abs_self _
    _ = ‖∑ i, a i * moment s (χ i)‖ := by rw [expansion_integral s hex]
    _ ≤ ∑ i, ‖a i * moment s (χ i)‖ := norm_sum_le _ _
    _ ≤ (∑ i, ‖a i‖) * ε := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbias i) (norm_nonneg _)

theorem exists_large_cost {u F P : X → ℝ} {χ : I → X → ℂ} {a : I → ℂ}
    (D : Dual u F) (hex : Expands P χ a) (cost : I → ℝ) (T : ℝ)
    (hvanish : ∀ i, cost i < T → moment D.sigma (χ i) = 0)
    (hpositive : 0 < integral D.sigma P) :
    ∃ i, a i ≠ 0 ∧ T ≤ cost i := by
  by_contra! hn
  have hz : (integral D.sigma P : ℂ) = 0 := by
    rw [expansion_integral _ hex]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : a i = 0
    · simp [ha]
    · simp [hvanish i (hn i ha)]
  exact (ne_of_gt hpositive) (Complex.ofReal_eq_zero.mp hz)

/-- Both minorant lower bounds, for any threshold and any uniform character-moment bound. -/
theorem minorant_obstruction {u F P : X → ℝ} {χ : I → X → ℂ} {a : I → ℂ}
    (D : Dual u F) (hex : Expands P χ a) (hP : ∀ x, P x ≤ F x)
    (hpos : 0 < integral u P) (cost : I → ℝ) (T ε : ℝ)
    (hvanish : ∀ i, cost i < T → moment D.sigma (χ i) = 0)
    (hbias : ∀ i, ‖moment D.sigma (χ i)‖ ≤ ε) :
    (∃ i, a i ≠ 0 ∧ T ≤ cost i) ∧
      integral u P ≤ (∑ i, ‖a i‖) * ε :=
  ⟨exists_large_cost D hex cost T hvanish (hpos.trans_le (D.minorant_le_dual hP)),
    (D.minorant_le_dual hP).trans (spectral_bound D.sigma hex ε hbias)⟩

/-- Relative L1 obstruction, with no pointwise ordering assumption. -/
theorem relative_obstruction {u F P : X → ℝ} {χ : I → X → ℂ} {a : I → ℂ}
    (D : Dual u F) (hex : Expands P χ a)
    (hF : 0 < integral u F) (η : ℝ) (hη : η < 1)
    (herr : integral u (fun x => |P x - F x|) ≤ η * integral u F)
    (cost : I → ℝ) (T ε : ℝ)
    (hvanish : ∀ i, cost i < T → moment D.sigma (χ i) = 0)
    (hbias : ∀ i, ‖moment D.sigma (χ i)‖ ≤ ε) :
    (∃ i, a i ≠ 0 ∧ T ≤ cost i) ∧
      (1 - η) * integral u F ≤ (∑ i, ‖a i‖) * ε := by
  have h : (1 - η) * integral u F ≤ integral D.sigma P := by
    calc
      (1 - η) * integral u F ≤ integral u F - integral u (fun x => |P x - F x|) := by
        rw [sub_mul, one_mul]
        linarith
      _ ≤ integral D.sigma P := D.approximation_le_dual
  exact ⟨exists_large_cost D hex cost T hvanish ((mul_pos (sub_pos.mpr hη) hF).trans_le h),
    h.trans (spectral_bound D.sigma hex ε hbias)⟩

/-- With the paper's exponential bias, the abstract norm inequality becomes its
quarter-barrier exponential lower bound. -/
theorem exponential_norm {μ A T : ℝ} (h : μ ≤ A * Real.exp (-T)) :
    Real.exp T * μ ≤ A := by
  calc
    Real.exp T * μ ≤ Real.exp T * (A * Real.exp (-T)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = A := by
      rw [show Real.exp T * (A * Real.exp (-T)) =
        A * (Real.exp T * Real.exp (-T)) by ring, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]

#print axioms minorant_obstruction
#print axioms relative_obstruction
#print axioms exponential_norm

end QuarterBarrier
