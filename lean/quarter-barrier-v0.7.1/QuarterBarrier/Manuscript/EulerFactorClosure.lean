import QuarterBarrier.Manuscript.TwoAdicClosure
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

/-- For a positive real argument the finite extra Euler product cannot
create a zero, even when the larger modulus is not squarefree. -/
theorem positive_axis_euler_factor_ne_zero {m p : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime) {β : ℝ} (hβ : 0 < β) :
    1-χ (p:ZMod m)*(p:ℂ)^(-(β:ℂ)) ≠ 0 := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : ‖(p:ℂ)^(-(β:ℂ))‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp only [Complex.neg_re,Complex.ofReal_re]
    have h := Real.rpow_lt_rpow_of_exponent_lt hpR (neg_neg_of_pos hβ)
    rwa [Real.rpow_zero] at h
  have hn : ‖χ (p:ZMod m)*(p:ℂ)^(-(β:ℂ))‖ < 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖(p:ℂ)^(-(β:ℂ))‖ :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ < 1 := by simpa using hpow
  intro h
  have he := sub_eq_zero.mp h
  rw [← he,norm_one] at hn
  exact (lt_irrefl _ hn)

/-- A nonprincipal quadratic character with a positive real zero induces
a primitive quadratic character with the very same zero. -/
theorem primitive_character_positive_real_zero {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1) (hquad : χ^2 = 1)
    {β : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ) = 0) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.IsPrimitive ∧ χ.primitiveCharacter ≠ 1 ∧
      χ.primitiveCharacter^2 = 1 ∧ χ.primitiveCharacter.LFunction (β:ℂ) = 0 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ξ := χ.primitiveCharacter
  let hm := χ.conductor_dvd_level
  have hlev : (DirichletCharacter.changeLevel hm) ξ = χ := χ.changeLevel_primitiveCharacter
  have hne' : ξ ≠ 1 := by
    intro he
    exact hne (hlev.symm.trans (he ▸ map_one _))
  have hquad' : ξ^2 = 1 := by
    apply DirichletCharacter.changeLevel_injective hm
    rw [map_pow,map_one,hlev,hquad]
  refine ⟨χ.primitiveCharacter_isPrimitive,hne',hquad',?_⟩
  have he := DirichletCharacter.LFunction_changeLevel hm ξ (s:=(β:ℂ)) (Or.inl hne')
  rw [hlev,hz] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (Finset.prod_ne_zero_iff.mpr
    fun p hp => positive_axis_euler_factor_ne_zero ξ (Nat.prime_of_mem_primeFactors hp) hβ)

#print axioms positive_axis_euler_factor_ne_zero
#print axioms primitive_character_positive_real_zero
end
end QuarterBarrier.Manuscript
