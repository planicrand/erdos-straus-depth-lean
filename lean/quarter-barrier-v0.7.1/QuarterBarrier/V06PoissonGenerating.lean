import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

open scoped Polynomial BigOperators Topology
open Polynomial Finset
namespace QuarterBarrier.PaperV06
noncomputable section

theorem exists_descPochhammer_expansion (p : ℂ[X]) (N : ℕ) (hp : p.natDegree ≤ N) :
    ∃ a : ℕ → ℂ, p = ∑ j ∈ Finset.range (N+1), C (a j)*descPochhammer ℂ j := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0,?_⟩
    rw [Finset.sum_range_one,descPochhammer_zero,mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ N ih =>
    let r : ℂ[X] := descPochhammer ℂ (N+1)
    let q := p - C (p.coeff (N+1))*r
    have hr : r.natDegree = N+1 := descPochhammer_natDegree _ _
    have hrM : r.Monic := monic_descPochhammer _ _
    have hq : q.natDegree ≤ N := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      by_cases he : m = N+1
      · subst m
        rw [show q = p-C (p.coeff (N+1))*r by rfl,coeff_sub,coeff_C_mul,
          ← hr,hrM.coeff_natDegree,mul_one,sub_self]
      · have hmn : N+1 < m := by omega
        have hpm : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hmn)
        have hrm : r.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hr ▸ hmn)
        rw [show q = p-C (p.coeff (N+1))*r by rfl,coeff_sub,coeff_C_mul,hpm,hrm,mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih q hq
    refine ⟨fun j => if j=N+1 then p.coeff j else a j,?_⟩
    rw [show N.succ+1 = (N+1)+1 by omega, Finset.sum_range_succ]
    simp only [ite_true]
    have he : (∑ j ∈ Finset.range (N+1),
        C (if j=N+1 then p.coeff j else a j)*descPochhammer ℂ j) = q := by
      rw [ha]
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
    rw [he]
    dsimp [q,r]
    abel

private theorem falling_factorial_exp_sum (j : ℕ) (w : ℂ) :
    HasSum (fun n : ℕ => (n.descFactorial j:ℂ)*w^n/(n.factorial:ℂ))
      (w^j*Complex.exp w) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp w).mul_left (w^j)
  let f := fun n : ℕ => (n.descFactorial j:ℂ)*w^n/(n.factorial:ℂ)
  have hterm (n : ℕ) : f (n+j) = w^j*(w^n/(n.factorial:ℂ)) := by
    dsimp [f]
    have h₁ := Nat.factorial_mul_descFactorial (Nat.le_add_left j n)
    rw [Nat.add_sub_cancel_right] at h₁
    have h₂ : ((n.factorial:ℕ):ℂ)*(((n+j).descFactorial j:ℕ):ℂ) =
        (((n+j).factorial:ℕ):ℂ) := by exact_mod_cast h₁
    rw [← h₂,pow_add]
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    have hd : (((n+j).descFactorial j:ℕ):ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left j n)).ne'
    field_simp [hn,hd] <;> ring
  have hshift : HasSum (fun n : ℕ => f (n+j)) (w^j*Complex.exp w) := by
    simpa only [hterm, ← Complex.exp_eq_exp_ℂ] using hs
  have hzero : ∑ n ∈ Finset.range j, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    dsimp [f]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn),Nat.cast_zero,zero_mul,zero_div]
  change HasSum f _
  apply (hasSum_nat_add_iff' j).mp
  simpa only [hzero, sub_zero] using hshift

/-- The exponential generating function of polynomial evaluations. In
the polynomial factor the variable is scaled by `Λ` as in the manuscript. -/
theorem poisson_generating_polynomial (p : ℂ[X]) (Λ : ℂ) :
    ∃ Q : ℂ[X], Q.natDegree ≤ p.natDegree ∧ Q.eval 0 = p.eval 0 ∧
      ∀ z : ℂ, HasSum
        (fun n : ℕ => p.eval (n:ℂ)*(Λ*z)^n/(n.factorial:ℂ))
        (Complex.exp (Λ*z)*Q.eval z) := by
  obtain ⟨a,ha⟩ := exists_descPochhammer_expansion p p.natDegree le_rfl
  let I := Finset.range (p.natDegree+1)
  let Q : ℂ[X] := ∑ j ∈ I, monomial j (a j*Λ^j)
  have hdeg : Q.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ (fun j hj =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have heval (x : ℂ) : p.eval x = ∑ j ∈ I, a j * (descPochhammer ℂ j).eval x := by
    conv_lhs => rw [ha]
    simp [I, eval_finsetSum, eval_mul]
  refine ⟨Q,hdeg,?_,?_⟩
  · rw [heval]
    dsimp [Q]
    simp only [eval_finsetSum,eval_monomial]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz : j=0
    · subst j
      simp
    · rw [descPochhammer_ne_zero_eval_zero _ hz, zero_pow hz, mul_zero,mul_zero]
  · intro z
    let w := Λ*z
    have hss (j : ℕ) (_ : j ∈ I) :=
      (falling_factorial_exp_sum j w).mul_left (a j)
    have hs := hasSum_sum hss
    have hterm (n : ℕ) : p.eval (n:ℂ)*w^n/(n.factorial:ℂ) =
        ∑ j ∈ I,a j*((n.descFactorial j:ℂ)*w^n/(n.factorial:ℂ)) := by
      rw [heval,Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [descPochhammer_eval_eq_descFactorial]
      ring
    have hval : (∑ j ∈ I, a j*(w^j*Complex.exp w)) =
        Complex.exp (Λ*z)*Q.eval z := by
      dsimp [Q,w]
      rw [eval_finsetSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_monomial,mul_pow]
      ring
    simpa only [← hterm,hval,w] using hs

#print axioms exists_descPochhammer_expansion
#print axioms poisson_generating_polynomial
end
end QuarterBarrier.PaperV06
