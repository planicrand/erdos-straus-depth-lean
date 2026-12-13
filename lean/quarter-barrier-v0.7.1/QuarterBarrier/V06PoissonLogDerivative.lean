import QuarterBarrier.V06Poisson
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The exact logarithmic derivative recurrence for the Poisson certificate
The analytic generating identity determines every coefficient of the formal
power series. Differentiating *formally* avoids a nonvanishing assumption and
any choice of logarithm, including for repeated roots.
-/

open PowerSeries Finset
open scoped BigOperators Topology
namespace QuarterBarrier.PaperV06.Poisson
noncomputable section

private def exponential (w : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => w ^ n / (n.factorial : ℂ))

private def linear (u : ℂ) : PowerSeries ℂ := 1 - C u * X

private def pole (u : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => u ^ (n+1))

private theorem D_exponential (w : ℂ) :
    derivative (exponential w) = C w * exponential w := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_C_mul, exponential, coeff_mk, coeff_mk, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private theorem linear_pole (u : ℂ) : linear u * pole u = C u := by
  unfold linear
  rw [sub_mul, one_mul, mul_right_comm (C u) X]
  apply PowerSeries.ext
  rintro (_ | n)
  · simp [coeff_zero_eq_constantCoeff, pole, constantCoeff_mk]
  · rw [map_sub, show C u * pole u * X = C u * pole u * X ^ 1 by simp,
      coeff_mul_X_pow, coeff_C_mul, coeff_C, pole, coeff_mk, coeff_mk]
    simp [pow_succ']

private theorem D_product {s : ℕ} (a : Fin s → ℂ) (w : ℂ) (t : Finset (Fin s)) :
    derivative (exponential w * ∏ j ∈ t, linear (a j)) =
      (exponential w * ∏ j ∈ t, linear (a j)) * (C w - ∑ j ∈ t, pole (a j)) := by
  induction t using Finset.induction_on with
  | empty => simp [D_exponential, mul_comm]
  | @insert j t hj ih =>
    rw [prod_insert hj, sum_insert hj, mul_left_comm (exponential w), Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, ih]
    have hlin : derivative (linear (a j)) = - (C (a j) : PowerSeries ℂ) := by
      rw [linear, map_sub, derivative_one, derivative_C_mul_X, zero_sub]
    rw [hlin, ← linear_pole (a j)]
    ring

private theorem sum_times_X (p : PowerSeries ℂ) (u z w : ℂ)
    (hp : HasSum (fun n : ℕ => coeff n p * z^n) w) :
    HasSum (fun n : ℕ => coeff n (C u * p * X) * z^n) (u*w*z) := by
  let f := fun n : ℕ => coeff n (C u * p * X) * z^n
  have ht : HasSum (fun n => f (n+1)) (u*w*z) := by
    refine ((hp.mul_left u).mul_right z).congr_fun fun n => ?_
    dsimp [f]
    rw [show C u * p * X = C u * p * X ^ 1 by simp, coeff_mul_X_pow, coeff_C_mul, pow_succ]
    ring
  have h0 : f 0 = 0 := by simp [f, coeff_zero_eq_constantCoeff]
  simpa only [sum_range_one, h0, add_zero] using (hasSum_nat_add_iff (f := f) 1).mp ht

private theorem sum_product {s : ℕ} (a : Fin s → ℂ) (w z : ℂ) (t : Finset (Fin s)) :
    HasSum (fun n : ℕ => coeff n (exponential w * ∏ j ∈ t, linear (a j)) * z^n)
      (Complex.exp (w*z) * ∏ j ∈ t, (1 - a j * z)) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, mul_one, mul_one, Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp (w*z)).congr_fun fun n => ?_
    rw [exponential, coeff_mk, mul_pow]
    ring
  | @insert j t hj ih =>
    rw [prod_insert hj, prod_insert hj, mul_left_comm (exponential w),
      mul_left_comm (Complex.exp (w*z)), linear, sub_mul, one_mul, mul_right_comm (C (a j)) X,
      sub_mul, one_mul, mul_right_comm (a j) z]
    refine (ih.sub (sum_times_X _ _ _ _ ih)).congr_fun fun n => ?_
    rw [map_sub, sub_mul]

private theorem analytic_coeff_unique {h k : ℕ → ℂ} {F : ℂ → ℂ}
    (hh : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => h n * z^n) (F z))
    (hk : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => k n * z^n) (F z)) : h = k := by
  have H (c : ℕ → ℂ) (hc : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => c n * z^n) (F z)) :
      HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [zero_add]
    refine (hc z (mem_ball_zero_iff.mp hz)).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((H h hh).eq_formalMultilinearSeries (H k hk))

/-- Analytic equality on the disk suffices for the exact triangular recurrence.
In particular no quantitative estimates on the inverse roots are needed. -/
theorem logderiv_recurrence_of_hasSum {s : ℕ} (a : Fin s → ℂ) (Λ : ℝ) (h : ℕ → ℂ)
    (hH : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => h n * z^n)
      (Complex.exp (Λ*z) * ∏ j, (1 - a j * z))) (n : ℕ) :
    logderiv a Λ n = (n+1 : ℂ) * h (n+1) -
      ∑ i ∈ range n, h (i+1) * logderiv a Λ (n-1-i) := by
  let H := exponential Λ * ∏ j, linear (a j)
  let B := C (Λ : ℂ) - ∑ j, pole (a j)
  have hc : h = fun k => coeff k H :=
    analytic_coeff_unique (F := fun z => Complex.exp (Λ*z) * ∏ j, (1 - a j * z))
      hH (fun z _ => sum_product a Λ z univ)
  have hb (k : ℕ) : coeff k B = logderiv a Λ k := by
    simp only [B, map_sub, map_sum, coeff_C, pole, coeff_mk, logderiv]
  have h0 : coeff 0 H = 1 := by
    simp [H, coeff_zero_eq_constantCoeff, linear, exponential, constantCoeff_mk]
  have hd : derivative H = H * B := D_product a Λ univ
  have e := congrArg (coeff n) hd
  rw [coeff_derivative, coeff_mul n H B, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at e
  have hi (i : ℕ) : n - (i + 1) = n - 1 - i := by omega
  simp only [h0, hb, one_mul, Nat.sub_zero] at e
  have he : (∑ i ∈ range n, coeff (i+1) H * logderiv a Λ (n-(i+1))) =
      ∑ i ∈ range n, coeff (i+1) H * logderiv a Λ (n-1-i) :=
    sum_congr rfl fun i _ => by rw [hi i]
  rw [he] at e
  rw [hc]
  rw [mul_comm ((n : ℂ) + 1), e, add_sub_cancel_left]

/-- Remove the recurrence obligation from the Poisson representation. -/
theorem egfRepresentation_of_hasSum {P : Polynomial ℝ} {Λ : ℝ} {s : ℕ}
    (a : Fin s → ℂ) (hs : s ≤ P.natDegree)
    (hH : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => egfCoeff P Λ n * z^n)
      (Complex.exp (Λ*z) * ∏ j, (1 - a j * z))) : EGFRepresentation P Λ :=
  ⟨s, a, hs, hH, logderiv_recurrence_of_hasSum a Λ _ hH⟩

end
end QuarterBarrier.PaperV06.Poisson
#print axioms QuarterBarrier.PaperV06.Poisson.egfRepresentation_of_hasSum
