import QuarterBarrier.V06PoissonSummable
import QuarterBarrier.V06PoissonGenerating
import QuarterBarrier.V06InverseRoots
import QuarterBarrier.V06PoissonLogDerivative
import QuarterBarrier.V06PoissonDual
import QuarterBarrier.V06BlockLift

open scoped Polynomial BigOperators Topology
open Polynomial Finset Filter
namespace QuarterBarrier.PaperV06
noncomputable section

private theorem normalized_egf (P : ℝ[X]) (Λ : ℝ) (hP : P.eval 0 ≠ 0) :
    ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧ Q.eval 0 = 1 ∧
      ∀ z : ℂ, HasSum (fun n : ℕ => Poisson.egfCoeff P Λ n * z^n)
        (Complex.exp ((Λ:ℂ)*z) * Q.eval z) := by
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let p := P.map f * C ((Complex.ofReal (P.eval 0))⁻¹)
  have hdeg : p.natDegree ≤ P.natDegree := by
    change (P.map f * C _).natDegree ≤ P.natDegree
    exact natDegree_mul_le.trans (by simpa only [natDegree_C, add_zero] using
      (natDegree_map_le (p := P) (f := f)))
  have hev (n : ℕ) : p.eval (n : ℂ) =
      Complex.ofReal (P.eval (n : ℝ)) * ((Complex.ofReal (P.eval 0))⁻¹) := by
    have h := eval_map_apply (p := P) (f := f) (n : ℝ)
    simp [p, show (P.map f).eval (n : ℂ) = Complex.ofReal (P.eval (n : ℝ)) by
      simpa [f] using h]
  obtain ⟨Q,hQ,h0,hH⟩ := poisson_generating_polynomial p (Λ:ℂ)
  refine ⟨Q,hQ.trans hdeg,?_,?_⟩
  · rw [h0, ← Nat.cast_zero, hev]
    simpa using mul_inv_cancel₀ (show (Complex.ofReal (P.eval 0)) ≠ 0 by exact_mod_cast hP)
  · intro z
    convert hH z using 1
    ext n
    rw [hev]
    simp only [Poisson.egfCoeff, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
    ring

theorem poisson_weighted_evaluation_finite {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (P : ℝ[X]) (hP : P.eval 0 ≠ 0)
    (h : ∀ N : ℕ, ∑ i ∈ range N, Λ^(i+1)/((i+1).factorial : ℝ) *
          |P.eval ((i+1 : ℕ) : ℝ)| ≤ |P.eval 0|) :
    2 * Λ - 4 * Λ ^ (2/3 : ℝ) ≤ P.natDegree := by
  obtain ⟨Q,hQ,hq0,hH⟩ := normalized_egf P Λ hP
  have hfree (z : ℂ) (hz : ‖z‖ < 1) : Q.eval z ≠ 0 := by
    intro hz0
    have he := Poisson.egf_disk (Poisson.coeff_zero P Λ hP)
      (Poisson.coeff_tail P Λ (by linarith) hP h) hz.le (hH z)
    rw [hz0, mul_zero] at he
    have he' : 1 ≤ ‖z‖ := by simpa using he
    exact (not_le_of_gt hz) he'
  obtain ⟨s,a,hs,_,hf⟩ := inverse_root_factors_on_disk Q hq0 hfree
  apply Poisson.poisson_of_egf hΛ P hP _ h
  apply Poisson.egfRepresentation_of_hasSum a (hs.trans_le hQ)
  intro z _
  have hval : Q.eval z = ∏ j, (1 - a j * z) := by
    rw [hf]
    simp [eval_prod]
  simpa only [hval] using hH z

/-- Manuscript v0.6 Poisson weighted evaluation, with explicit C=4. -/
theorem poisson_weighted_evaluation {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (P : ℝ[X]) (hP : P.eval 0 ≠ 0)
    (h : (∑' i : ℕ, Λ^(i+1)/((i+1).factorial : ℝ) *
          |P.eval ((i+1 : ℕ) : ℝ)|) ≤ |P.eval 0|) :
    2 * Λ - 4 * Λ ^ (2/3 : ℝ) ≤ P.natDegree :=
  poisson_weighted_evaluation_finite hΛ P hP
    (poisson_weighted_tail_le (by linarith) P h)

theorem poisson_dual_eventually {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ Λ : ℝ in atTop, ∃ N g, StrictPoissonCertificate Λ ⌊(2-ε)*Λ⌋₊ N g := by
  apply poissondual_of_weighted_evaluation (C := 4) hε hε'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with Λ hΛ
  intro d hd P hP h
  exact_mod_cast hd.trans (poisson_weighted_evaluation_finite hΛ P hP h)

theorem poisson_block_of_certificate {Λ : ℝ} {d N : ℕ} {g : ℕ → ℝ}
    (hΛ : 0 < Λ) (hd : 0 < d) (h : StrictPoissonCertificate Λ d N g) :
    BlockLift.LiftConclusion Λ d := by
  obtain ⟨hN,h0,hb,hp⟩ := h
  apply BlockLift.poisson_block_lift hΛ hd h0 hb
  simpa [polynomialMomentVanishing, poissonCoefficientWeight] using hp

theorem poisson_block_eventually {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ Λ : ℝ in atTop, BlockLift.LiftConclusion Λ ⌊(2-ε)*Λ⌋₊ := by
  filter_upwards [eventually_ge_atTop (1:ℝ), poisson_dual_eventually hε hε'] with Λ hΛ h
  obtain ⟨N,g,hg⟩ := h
  apply poisson_block_of_certificate (lt_of_lt_of_le zero_lt_one hΛ) _ hg
  apply Nat.floor_pos.mpr
  calc
    1 ≤ Λ := hΛ
    _ = 1 * Λ := (one_mul _).symm
    _ ≤ (2 - ε) * Λ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end
end QuarterBarrier.PaperV06

#print axioms QuarterBarrier.PaperV06.poisson_weighted_evaluation_finite
#print axioms QuarterBarrier.PaperV06.poisson_dual_eventually
#print axioms QuarterBarrier.PaperV06.poisson_block_eventually

#print axioms QuarterBarrier.PaperV06.poisson_weighted_evaluation
