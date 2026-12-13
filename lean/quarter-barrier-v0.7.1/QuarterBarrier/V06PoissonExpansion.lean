import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic
open scoped BigOperators Polynomial
open Polynomial Finset
namespace QuarterBarrier.PaperV06
noncomputable section

def poissonCoefficientWeight (Λ : ℝ) (n : ℕ) : ℝ := Λ^n/(n.factorial:ℝ)

def poissonMomentPolynomial (Λ : ℝ) (N : ℕ) (g : ℕ → ℝ) : ℝ[X] :=
  ∑ n ∈ Finset.range (N+1), Polynomial.monomial n (poissonCoefficientWeight Λ n*g n)

def polynomialMomentVanishing (Λ : ℝ) (d N : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ P : ℝ[X], P.natDegree < d →
    ∑ n ∈ Finset.range (N+1), poissonCoefficientWeight Λ n*g n*P.eval (n:ℝ) = 0

private theorem coeff_one_sub_X_pow (j k : ℕ) :
    (((1:ℝ[X])-X)^j).coeff k = (-1:ℝ)^k*(j.choose k:ℝ) := by
  have he : (1:ℝ[X])-X = -(X+C (-1:ℝ)) := by simp; ring
  have hs : (-(X+C (-1:ℝ)))^j = C ((-1:ℝ)^j)*(X+C (-1:ℝ))^j := by
    calc
      _ = ((-1:ℝ[X])*(X+C (-1:ℝ)))^j := by rw [neg_one_mul]
      _ = (-1:ℝ[X])^j*(X+C (-1:ℝ))^j := mul_pow _ _ _
      _ = _ := by rw [map_pow,C_neg,C_1]
  rw [he,hs,coeff_C_mul,coeff_X_add_C_pow]
  by_cases h : k ≤ j
  · have ha : (-1:ℝ)^j = (-1:ℝ)^k*(-1:ℝ)^(j-k) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [ha]
    have hh : (-1:ℝ)^(j-k)*(-1:ℝ)^(j-k)=1 := by rw [← mul_pow]; norm_num
    calc
      _ = (-1:ℝ)^k*((-1:ℝ)^(j-k)*(-1:ℝ)^(j-k))*(j.choose k:ℝ) := by ring
      _ = _ := by rw [hh,mul_one]
  · rw [Nat.choose_eq_zero_of_lt (by omega : j<k)]
    simp

private theorem poisson_poly_coeff (Λ : ℝ) (N : ℕ) (g : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) :
    (poissonMomentPolynomial Λ N g).coeff k = poissonCoefficientWeight Λ k*g k := by
  unfold poissonMomentPolynomial
  rw [finsetSum_coeff,Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [coeff_monomial,Ne.symm hb]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem poisson_shift_coeff (Λ : ℝ) (N : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    ((poissonMomentPolynomial Λ N g).comp (1-X)).coeff k =
      ∑ n ∈ Finset.range (N+1), poissonCoefficientWeight Λ n*g n*((-1:ℝ)^k*(n.choose k:ℝ)) := by
  unfold poissonMomentPolynomial
  rw [Polynomial.sum_comp,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro n _
  rw [monomial_comp,coeff_C_mul,coeff_one_sub_X_pow]

theorem poisson_shift_low_coeff_zero {Λ : ℝ} {d N : ℕ} {g : ℕ → ℝ}
    (hv : polynomialMomentVanishing Λ d N g) {k : ℕ} (hk : k < d) :
    ((poissonMomentPolynomial Λ N g).comp (1-X)).coeff k = 0 := by
  have h := hv (descPochhammer ℝ k) (by simpa [descPochhammer_natDegree] using hk)
  rw [poisson_shift_coeff]
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  have hm (n : ℕ) : poissonCoefficientWeight Λ n*g n*((-1:ℝ)^k*(n.choose k:ℝ)) =
        (((-1:ℝ)^k)/(k.factorial:ℝ)) *
          (poissonCoefficientWeight Λ n*g n*(descPochhammer ℝ k).eval (n:ℝ)) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp [hf]
    <;> ring
  simp_rw [hm,← Finset.mul_sum, h, mul_zero]

private theorem poisson_poly_degree (Λ : ℝ) (N : ℕ) (g : ℕ → ℝ) :
    (poissonMomentPolynomial Λ N g).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

theorem poisson_shift_supported {Λ : ℝ} {d N : ℕ} {g : ℕ → ℝ}
    (hv : polynomialMomentVanishing Λ d N g) :
    ∃ b : ℕ → ℝ, poissonMomentPolynomial Λ N g =
      ∑ j ∈ Finset.Icc d N, C (b j)*(1-X)^j := by
  let A := poissonMomentPolynomial Λ N g
  let P := A.comp (1-X)
  let b := P.coeff
  have hdeg : P.natDegree ≤ N := by
    have hD : ((1:ℝ[X])-X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    change (A.comp (1-X)).natDegree ≤ N
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (poisson_poly_degree Λ N g) hD).trans_eq (Nat.mul_one N))
  have hId : P.comp (1-X) = A := by
    dsimp [P]
    rw [comp_assoc,sub_comp,one_comp,X_comp,sub_sub_cancel,comp_X]
  refine ⟨b, hId.symm.trans ?_⟩
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg),Polynomial.sum_comp]
  simp only [mul_comp,C_comp,X_pow_comp, b]
  symm
  apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
  intro j hj hj'
  have h := Finset.mem_range.mp hj
  have hjd : j < d := by
    rw [Finset.mem_Icc] at hj'
    omega
  change C (((poissonMomentPolynomial Λ N g).comp (1-X)).coeff j)*_ = 0
  rw [poisson_shift_low_coeff_zero hv hjd, C_0,zero_mul]

/-- The exact coefficient transform used by the strict-margin block lift. -/
theorem poisson_certificate_density_transform {Λ : ℝ} {d N : ℕ} {g : ℕ → ℝ}
    (hΛ : 0 < Λ) (hg₀ : g 0 = 1) (hv : polynomialMomentVanishing Λ d N g) :
    ∃ b : ℕ → ℝ, (∑ j ∈ Finset.Icc d N,b j) = 1 ∧
      ∀ k ≤ N, (∑ j ∈ Finset.Icc d N,b j*
        ((Λ^j/(j.factorial:ℝ))⁻¹ *
          (if k ≤ j then (-1:ℝ)^k*(Λ^(j-k)/((j-k).factorial:ℝ)) else 0))) = g k := by
  obtain ⟨b,hb⟩ := poisson_shift_supported hv
  refine ⟨b,?_,?_⟩
  · have he := congrArg (fun f : ℝ[X] => f.coeff 0) hb
    change (poissonMomentPolynomial Λ N g).coeff 0 = _ at he
    rw [poisson_poly_coeff Λ N g (Nat.zero_le N)] at he
    simp only [poissonCoefficientWeight,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,hg₀,
      finsetSum_coeff,coeff_C_mul,coeff_one_sub_X_pow,Nat.choose_zero_right] at he
    simpa using he.symm
  · intro k hk
    have he := congrArg (fun f : ℝ[X] => f.coeff k) hb
    change (poissonMomentPolynomial Λ N g).coeff k = _ at he
    rw [poisson_poly_coeff Λ N g hk] at he
    simp only [finsetSum_coeff,coeff_C_mul,coeff_one_sub_X_pow] at he
    have hpos : 0 < poissonCoefficientWeight Λ k := by unfold poissonCoefficientWeight; positivity
    apply (mul_left_cancel₀ hpos.ne')
    rw [Finset.mul_sum,he]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : k ≤ j
    · rw [if_pos hj,Nat.cast_choose ℝ hj]
      unfold poissonCoefficientWeight
      have hp : Λ^j = Λ^k*Λ^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hj]
      rw [hp]
      field_simp [hΛ.ne'] <;> ring
    · rw [if_neg hj,Nat.choose_eq_zero_of_lt (by omega : j<k)]
      simp

#print axioms poisson_shift_low_coeff_zero
#print axioms poisson_certificate_density_transform

end
end QuarterBarrier.PaperV06
