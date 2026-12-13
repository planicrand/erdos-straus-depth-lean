import QuarterBarrier.Bias
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace QuarterBarrier
open Product Construction Bias

variable {Z Y : Type*} [Fintype Z] [Fintype Y]

/-- Mix signed certificates over the unselected coordinates. -/
def mix {u F : Z → Y → ℝ} (D : ∀ z, Dual (u z) (F z)) (v : Z → ℝ)
    (hv : ∀ z, 0 ≤ v z) :
    Dual (fun x : Z × Y => v x.1 * u x.1 x.2) (fun x => F x.1 x.2) where
  sigma := fun x => v x.1 * (D x.1).sigma x.2
  abs_le := by
    intro x
    rw [abs_mul, abs_of_nonneg (hv _)]
    exact mul_le_mul_of_nonneg_left ((D _).abs_le _) (hv _)
  mass_zero := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    simp only [Dual.mass_zero, mul_zero, Finset.sum_const_zero]
  agrees_on_support := fun _ hx => by rw [(D _).agrees_on_support _ hx]

theorem mix_moment {u F : Z → Y → ℝ} (D : ∀ z, Dual (u z) (F z)) (v : Z → ℝ)
    (hv : ∀ z, 0 ≤ v z) (φ : Z → ℂ) (χ : Z → Y → ℂ) :
    moment (mix D v hv).sigma (fun x => φ x.1 * χ x.1 x.2) =
      ∑ z, (v z : ℂ) * φ z * moment (D z).sigma (χ z) := by
  unfold moment
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [mix, Complex.ofReal_mul]
  ring

theorem mix_bias {u F : Z → Y → ℝ} (D : ∀ z, Dual (u z) (F z)) (v : Z → ℝ)
    (hv : ∀ z, 0 ≤ v z) (hmass : ∑ z, v z = 1) (φ : Z → ℂ) (χ : Z → Y → ℂ)
    (hφ : ∀ z, ‖φ z‖ ≤ 1) {ε : ℝ} (_he : 0 ≤ ε)
    (hχ : ∀ z, ‖moment (D z).sigma (χ z)‖ ≤ ε) :
    ‖moment (mix D v hv).sigma (fun x => φ x.1 * χ x.1 x.2)‖ ≤ ε := by
  rw [mix_moment]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z, v z * ε := by
      apply Finset.sum_le_sum
      intro z _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv z)]
      have h₁ : v z * ‖φ z‖ ≤ v z := by
        simpa using mul_le_mul_of_nonneg_left (hφ z) (hv z)
      exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hχ z) (hv z))
    _ = ε := by rw [← Finset.sum_mul, hmass, one_mul]

theorem mix_vanishing {u F : Z → Y → ℝ} (D : ∀ z, Dual (u z) (F z)) (v : Z → ℝ)
    (hv : ∀ z, 0 ≤ v z) (φ : Z → ℂ) (χ : Z → Y → ℂ)
    (hχ : ∀ z, moment (D z).sigma (χ z) = 0) :
    moment (mix D v hv).sigma (fun x => φ x.1 * χ x.1 x.2) = 0 := by
  rw [mix_moment]
  simp [hχ]

/-- Replace the all-good indicator by any function supported on the actual
avoidance set, which can impose additional forbidden congruences. -/
def Dual.restrictSupport {X : Type*} [Fintype X] {u A F : X → ℝ} (D : Dual u A)
    (h : ∀ x, F x ≠ 0 → A x ≠ 0) : Dual u F :=
  ⟨D.sigma, D.abs_le, D.mass_zero, fun x hx => D.agrees_on_support x (h x hx)⟩

theorem geometric_exponential {d : ℕ} {w T : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hdecay : 4*w ≤ Real.exp (-T)) (hT : Real.log 2 ≤ (d : ℝ) * T / 2) :
    (2*w)^d / (1-w)^(d+1) ≤ Real.exp (-(d : ℝ) * T / 2) := by
  have hp : 0 < 1-w := by linarith
  have hden : (1/2 : ℝ)^(d+1) ≤ (1-w)^(d+1) :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith) (d+1)
  calc
    _ ≤ (2*w)^d / (1/2 : ℝ)^(d+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 * (4*w)^d := by
      rw [pow_succ, div_mul_eq_div_div, ← div_pow, show 2*w/(1/2:ℝ) = 4*w by ring]
      ring
    _ ≤ 2 * (Real.exp (-T))^d := by
      gcongr
    _ = Real.exp (Real.log 2 - (d : ℝ)*T) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem quarter_exponent {L δ β : ℝ} {d : ℕ} (hL : 0 ≤ L)
    (_hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hd : δ*L^3 ≤ d) :
    δ*β*L^4 ≤ (d:ℝ)*(β*L) := by
  calc
    _ = (δ*L^3)*(β*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (mul_nonneg hβ hL)

/-- Exponential barrier with explicit, separate inputs for the cost threshold
and exponential bias. The degree and mass estimates feeding this statement
are not postulated as axioms. -/
theorem quarter_minorant {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    {U F P : Ω → ℝ} {χ : Ψ → Ω → ℂ} {a : Ψ → ℂ} (D : Dual U F)
    (hex : Expands P χ a) (hP : ∀ x, P x ≤ F x) (hpos : 0 < integral U P)
    (cost : Ψ → ℝ) (scale c : ℝ)
    (hv : ∀ i, cost i < c*scale^4 → moment D.sigma (χ i) = 0)
    (hb : ∀ i, ‖moment D.sigma (χ i)‖ ≤ Real.exp (-(c*scale^4))) :
    (∃ i, a i ≠ 0 ∧ c*scale^4 ≤ cost i) ∧
      Real.exp (c*scale^4) * integral U P ≤ ∑ i, ‖a i‖ := by
  obtain ⟨hc, hn⟩ := minorant_obstruction D hex hP hpos cost _ _ hv hb
  exact ⟨hc, exponential_norm hn⟩

#print axioms mix
#print axioms mix_bias
#print axioms geometric_exponential
#print axioms quarter_exponent
#print axioms quarter_minorant
end QuarterBarrier
