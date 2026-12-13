import QuarterBarrier.Duality
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped BigOperators
namespace QuarterBarrier

variable {n : ℕ} [NeZero n]

noncomputable def unitUniform (n : ℕ) [NeZero n] : (ZMod n)ˣ → ℝ :=
  fun _ => (n.totient : ℝ)⁻¹

/-- Normalized coefficient, written with the inverse unit. For complex
Dirichlet characters this is also the complex conjugate. -/
noncomputable def unitFourier (P : (ZMod n)ˣ → ℝ) (χ : DirichletCharacter ℂ n) : ℂ :=
  (n.totient : ℂ)⁻¹ * ∑ x : (ZMod n)ˣ, (P x : ℂ) * χ (↑(x⁻¹) : ZMod n)

theorem unit_fourier_inversion (P : (ZMod n)ˣ → ℝ)
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ)] :
    Expands P (fun (χ : DirichletCharacter ℂ n) (x : (ZMod n)ˣ) => χ (x : ZMod n))
      (unitFourier P) := by
  intro y
  symm
  unfold unitFourier
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hterm (x : (ZMod n)ˣ) : ∑ χ : DirichletCharacter ℂ n,
      χ (↑(x⁻¹) : ZMod n) * χ (↑y : ZMod n) =
      if x = y then (n.totient : ℂ) else 0 := by
    simpa only [ZMod.inv_coe_unit, Units.val_inj] using
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit (↑y : ZMod n)
  simp_rw [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hn : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.totient_pos.mpr (NeZero.pos n))
  field_simp

/-- The paper's concrete positive witness parameter, before CRT decompositions. -/
def TypeIIWitness (B : ℕ) (p : ℤ) : Prop :=
  ∃ a b t R : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ 2 ≤ R ∧ R ≤ B ∧
    R + 1 = 4 * a * b * t ∧ (R : ℤ) ∣ p * t + a

/-- The joint modulus, with the empty lcm convention at B = 0. -/
def witnessLevel (B : ℕ) : ℕ := (Finset.Icc 1 B).lcm id

theorem witness_dvd_level {B R : ℕ} (hR : 1 ≤ R) (hRB : R ≤ B) :
    R ∣ witnessLevel B :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hR, hRB⟩)

theorem unit_char_inverse_conj (χ : DirichletCharacter ℂ n) (x : (ZMod n)ˣ) :
    χ (↑(x⁻¹) : ZMod n) = star (χ (x : ZMod n)) := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

#print axioms unit_fourier_inversion
#print axioms witness_dvd_level
end QuarterBarrier
