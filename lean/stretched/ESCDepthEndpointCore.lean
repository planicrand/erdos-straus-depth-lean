import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

/-! The endpoint definitions and elementary lemmas used by Stretched v5.
The declarations below are copied unchanged from the bundled endpoint.
Full analytic results import this common module separately. -/
namespace ESCDepthMain
open scoped BigOperators
set_option maxHeartbeats 1000000
noncomputable section

/-- The congruence witness, written without modular inverses. -/
def Witness (p R : ℕ) : Prop :=
  R % 4 = 3 ∧ ∃ a t : ℕ, 0 < a ∧ 0 < t ∧
    a * t ∣ (R + 1) / 4 ∧ R ∣ p * t + a

private theorem jacobi_neg_one_mod4 (b : ℕ) (hb : b % 2 = 1) :
    jacobiSym (-1) b = if b % 4 = 3 then -1 else 1 := by
  have ho : Odd b := ⟨b / 2, by omega⟩
  rw [jacobiSym.at_neg_one ho]
  by_cases h : b % 4 = 3
  · have hc : (b : ZMod 4) = (3 : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' b 3 4).2 (by simpa using h)
    rw [hc, ite_eq_left h]
    decide
  · have h1 : b % 4 = 1 := by omega
    have hc : (b : ZMod 4) = (1 : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' b 1 4).2 (by simpa using h1)
    rw [hc, ite_eq_right h]
    decide

/-- If 4a divides R+1, then a has Jacobi symbol +1 modulo R.
    Proof by halving a when even, and quadratic reciprocity when odd. -/
theorem jacobi_div_four_succ (R a : ℕ) (hR : R % 4 = 3)
    (ha : 0 < a) (hd : 4*a ∣ R+1) : jacobiSym (a : ℤ) R = 1 := by
  induction' a using Nat.strong_induction_on with a ih
  obtain ⟨k, hk⟩ := hd
  have hr2 : R % 2 = 1 := by omega
  by_cases he : a % 2 = 0
  · have haeq : a = 2 * (a/2) := by omega
    have hk8 : R+1 = 8 * ((a/2)*k) := by
      calc
        R+1 = (4*a)*k := hk
        _ = 8*((a/2)*k) := by
          calc
            (4*a)*k = (4*(2*(a/2)))*k := by nth_rw 1 [haeq]
            _ = _ := by ring
    have hr8 : R % 8 = 7 := by omega
    have hdiv : 4*(a/2) ∣ R+1 := by
      refine ⟨2*k, ?_⟩
      rw [hk8]
      ring
    have hsmall := ih (a/2) (by omega) (by omega) hdiv
    have hez : (a : ℤ) % 2 = 0 := by exact_mod_cast he
    have hhalf : (a : ℤ) / 2 = ((a/2 : ℕ) : ℤ) := by omega
    have h := jacobiSym.even_odd hez hr2
    rw [hr8, ite_eq_right (by decide), hhalf, hsmall] at h
    exact h.symm
  · have ha2 : a % 2 = 1 := by omega
    have hkz : (R : ℤ)+1 = 4*(a : ℤ)*(k : ℤ) := by exact_mod_cast hk
    have hmod : (R : ℤ) ≡ (-1 : ℤ) [ZMOD (a : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-4*(k : ℤ), ?_⟩
      linarith [hkz]
    have hj : jacobiSym (R : ℤ) a = jacobiSym (-1) a :=
      jacobiSym.mod_left' hmod
    have hrec := jacobiSym.quadratic_reciprocity_if ha2 hr2
    rw [hR, hj, jacobi_neg_one_mod4 a ha2] at hrec
    by_cases h3 : a % 4 = 3
    · simpa [h3] using hrec.symm
    · simpa [h3] using hrec.symm

/-- Every admissible witness class is a Jacobi nonresidue. -/
theorem witness_jacobi (p R : ℕ) (hw : Witness p R) :
    jacobiSym (p : ℤ) R = -1 := by
  obtain ⟨hR, a, t, ha, ht, hat, hp⟩ := hw
  obtain ⟨h, hh⟩ := hat
  have heq : R+1 = 4*(a*t*h) := by omega
  have hda : 4*a ∣ R+1 := ⟨t*h, by rw [heq]; ring⟩
  have hdt : 4*t ∣ R+1 := ⟨a*h, by rw [heq]; ring⟩
  have ja := jacobi_div_four_succ R a hR ha hda
  have jt := jacobi_div_four_succ R t hR ht hdt
  have jn : jacobiSym (-1) R = -1 := by
    rw [jacobi_neg_one_mod4 R (by omega), ite_eq_left hR]
  obtain ⟨d, hd⟩ := hp
  have hdz : (p : ℤ)*(t : ℤ)+(a : ℤ) = (R : ℤ)*(d : ℤ) := by
    exact_mod_cast hd
  have hmod : (p : ℤ)*(t : ℤ) ≡ -(a : ℤ) [ZMOD (R : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(d : ℤ), ?_⟩
    linarith
  have h := jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, show -(a : ℤ) = (-1 : ℤ)*(a : ℤ) by ring,
      jacobiSym.mul_left, ja, jt, jn] at h
  simpa using h

/-- Dirichlet GRH in the open critical strip, for every modulus. -/
def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2

/-- A compact tent, expressed using three integrated counting kernels.
    The parameter X is the right endpoint. -/
def tentKernel (X t : ℝ) : ℝ :=
  max (X-t) 0 - 2 * max (3*X/4-t) 0 + max (X/2-t) 0

theorem tent_piecewise (X t : ℝ) (hX : 0 ≤ X) :
    tentKernel X t =
      if t ≤ X/2 then 0 else if t ≤ 3*X/4 then t-X/2
      else if t ≤ X then X-t else 0 := by
  unfold tentKernel
  split_ifs with h1 h2 h3
  · rw [max_eq_left (by linarith : 0 ≤ X-t),
      max_eq_left (by linarith : 0 ≤ 3*X/4-t),
      max_eq_left (by linarith : 0 ≤ X/2-t)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ X-t),
      max_eq_left (by linarith : 0 ≤ 3*X/4-t),
      max_eq_right (by linarith : X/2-t ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ X-t),
      max_eq_right (by linarith : 3*X/4-t ≤ 0),
      max_eq_right (by linarith : X/2-t ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : X-t ≤ 0),
      max_eq_right (by linarith : 3*X/4-t ≤ 0),
      max_eq_right (by linarith : X/2-t ≤ 0)]
    ring

theorem tent_nonneg (X t : ℝ) (hX : 0 ≤ X) : 0 ≤ tentKernel X t := by
  rw [tent_piecewise X t hX]
  split_ifs <;> linarith

theorem tent_pos_support (X t : ℝ) (hX : 0 ≤ X)
    (ht : 0 < tentKernel X t) : X/2 < t ∧ t < X := by
  rw [tent_piecewise X t hX] at ht
  split_ifs at ht <;> constructor <;> linarith


end
end ESCDepthMain
