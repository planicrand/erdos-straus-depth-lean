import QuarterBarrier.V06PoissonGenerating
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open scoped Polynomial
open Polynomial Finset
namespace QuarterBarrier.PaperV06
noncomputable section

/-- Absolute summability, with no use of the weighted evaluation hypothesis. -/
theorem poisson_weighted_summable {Λ : ℝ} (hΛ : 0 ≤ Λ) (P : ℝ[X]) :
    Summable (fun n : ℕ => Λ^n / (n.factorial:ℝ) * |P.eval (n:ℝ)|) := by
  obtain ⟨Q,_,_,h⟩ := poisson_generating_polynomial (P.map Complex.ofRealHom) (Λ:ℂ)
  refine (h 1).summable.norm.congr fun n => ?_
  have he : (P.map Complex.ofRealHom).eval (n:ℂ) = Complex.ofReal (P.eval (n:ℝ)) := by
    simpa using eval_map_apply (p := P) (f := Complex.ofRealHom) (n:ℝ)
  rw [he, mul_one, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΛ]
  ring

theorem poisson_weighted_tail_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (P : ℝ[X])
    (h : (∑' i : ℕ, Λ^(i+1)/((i+1).factorial : ℝ) * |P.eval ((i+1 : ℕ) : ℝ)|) ≤ |P.eval 0|)
    (N : ℕ) : ∑ i ∈ range N, Λ^(i+1)/((i+1).factorial : ℝ) *
          |P.eval ((i+1 : ℕ) : ℝ)| ≤ |P.eval 0| := by
  have hs := (summable_nat_add_iff 1).mpr (poisson_weighted_summable hΛ P)
  exact (hs.sum_le_tsum (range N) (fun i _ => by positivity)).trans h

#print axioms poisson_weighted_summable
#print axioms poisson_weighted_tail_le
end
end QuarterBarrier.PaperV06
