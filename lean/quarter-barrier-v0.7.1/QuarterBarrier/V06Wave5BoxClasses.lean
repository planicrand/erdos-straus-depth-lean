import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Cancellation in the two witness congruences, used after eliminating
the largest variable from a regular dyadic box. -/
namespace QuarterBarrier.Manuscript.BoxClasses

variable {R : Type*} [CommRing R]

theorem fixed_t_determines_a {a a' z t : R} (h : a+z*t=0) (h' : a'+z*t=0) :
    a = a' := by linear_combination h-h'

theorem fixed_t_determines_b {a a' b b' z t : R}
    (h : a+z*t=0) (h' : a'+z*t=0)
    (m : 4*a*b*t=1) (m' : 4*a'*b'*t=1) : b=b' := by
  have he := fixed_t_determines_a h h'
  subst a'
  have h₁ : (4*a*t)*b=1 := by linear_combination m
  have h₂ : (4*a*t)*b'=1 := by linear_combination m'
  exact (IsUnit.of_mul_eq_one b h₁).mul_left_cancel (h₁.trans h₂.symm)

theorem fixed_a_determines_b {a b b' z t t' : R}
    (h : a+z*t=0) (h' : a+z*t'=0)
    (m : 4*a*b*t=1) (m' : 4*a*b'*t'=1) : b=b' := by
  have h₁ : (4*a^2)*b = -z := by linear_combination (4*a*b)*h-z*m
  have h₂ : (4*a^2)*b' = -z := by linear_combination (4*a*b')*h'-z*m'
  have hi : (4*a)*(b*t)=1 := by linear_combination m
  have hj : a*(4*b*t)=1 := by linear_combination m
  have hu : IsUnit (4*a^2) := by
    rw [show (4:R)*a^2=(4*a)*a by ring]
    exact (IsUnit.of_mul_eq_one _ hi).mul (IsUnit.of_mul_eq_one _ hj)
  exact hu.mul_left_cancel (h₁.trans h₂.symm)

#print axioms fixed_t_determines_a
#print axioms fixed_t_determines_b
#print axioms fixed_a_determines_b
end QuarterBarrier.Manuscript.BoxClasses
