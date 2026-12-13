import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped Polynomial BigOperators
open Polynomial
namespace QuarterBarrier.PaperV06
noncomputable section

/-- The roots of a polynomial normalized to value one at zero give a
factorization into unit-normalized inverse-root linear factors. -/
theorem inverse_root_factors_on_disk (Q : ℂ[X]) (h₀ : Q.eval 0 = 1)
    (hfree : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) :
    ∃ s : ℕ, ∃ a : Fin s → ℂ,
      s = Q.natDegree ∧ (∀ j, ‖a j‖ ≤ 1) ∧ Q = ∏ j, (1-C (a j)*X) := by
  classical
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,eval_zero] at h₀
    norm_num at h₀
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  let R := Q.roots
  let l := R.toList
  have hcard : l.length = Q.natDegree := by
    dsimp [l,R]
    simpa using hsplit.natDegree_eq_card_roots.symm
  have hr (z : ℂ) (hz : z ∈ R) : 1 ≤ ‖z‖ := by
    by_contra! h
    exact hfree z h ((Polynomial.mem_roots hQ).mp hz)
  have hr₀ (z : ℂ) (hz : z ∈ R) : z ≠ 0 := by
    intro hz0
    have h := hr z hz
    norm_num [hz0] at h
  have hf (z : ℂ) (hz : z ∈ R) :
      X-C z = C (-z)*(1-C z⁻¹*X) := by
    rw [mul_sub,mul_one,← mul_assoc,← C_mul,neg_mul,mul_inv_cancel₀ (hr₀ z hz)]
    simp
    <;> ring
  have hprod : (R.map (fun z => X-C z)).prod =
      (R.map (fun z => C (-z)*(1-C z⁻¹*X))).prod := by
    congr 1
    exact Multiset.map_congr rfl (fun z hz => hf z hz)
  have hvalue : Q.leadingCoeff*(R.map (fun z => -z)).prod = 1 := by
    have hv := hsplit.eval_eq_prod_roots 0
    rw [h₀] at hv
    simpa only [zero_sub] using hv.symm
  have hnorm : Q = (R.map (fun z => 1-C z⁻¹*X)).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots,hprod,Multiset.prod_map_mul]
    have hR : (R.map (fun z => C (-z))).prod = C ((R.map (fun z => -z)).prod) := by
      simpa only [Multiset.map_map,Function.comp_apply] using
        (map_multiset_prod (C : ℂ →+* ℂ[X]) (R.map (fun z => -z))).symm
    rw [hR,← mul_assoc,← C_mul,hvalue,C_1,one_mul]
  refine ⟨l.length,fun j => (l.get j)⁻¹,hcard,?_,?_⟩
  · intro j
    have hmem : l.get j ∈ R := Multiset.mem_toList.mp (List.get_mem l j)
    have h := hr _ hmem
    rw [norm_inv,inv_le_one_iff₀]
    exact Or.inr h
  · rw [hnorm,← List.prod_ofFn]
    rw [show (List.ofFn fun j : Fin l.length => 1-C ((l.get j)⁻¹)*X) =
        l.map (fun z => 1-C z⁻¹*X) by
      simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map l
        (fun z => 1-C z⁻¹*X)]
    simp [l]

#print axioms inverse_root_factors_on_disk
end
end QuarterBarrier.PaperV06
