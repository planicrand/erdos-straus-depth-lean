import PrimeAvoidanceV9CNF
import PrimeAvoidanceV9Balance

/-! The arithmetic decoder and each prefix box use the same ordered bit
addresses. Union of the outer boxes incurs at most the product of the
per-active-coordinate mass increases. -/
namespace PrimeAvoidanceV9.PrefixCNF
open ESCDepthStretched
open scoped BigOperators
noncomputable section

theorem address_eq_balanced_bitAddress {t : ℕ} (b : Fin t → Bool) :
    address t b = bitAddress b := by
  apply (address t).symm.injective
  rw [Equiv.symm_apply_apply]
  change b = addressBits (bitAddress b)
  rw [addressBits_bitAddress]

theorem pattern_union_inflation {ι : Type*}
    {m d : ℕ} (P : Finset ι) (S : Finset (Fin m)) (β : ℝ)
    (N : Fin m → ℝ) (box : ι → PrefixBox m d)
    (hlocal : ∀ j ∈ P, ∀ i, ((box j).allowed i).card / (2:ℝ)^((box j).depth i) ≤
      (if i ∈ S then β else 1)/N i) :
    eventMass (fun b => ∃ j ∈ P, (box j).bad b) ≤
      β^S.card * ((P.card:ℝ)/(∏ i, N i)) := by
  classical
  have hbox (j : ι) (hj : j ∈ P) : eventMass (box j).bad ≤ β^S.card/(∏ i, N i) := by
    rw [PrefixBox.eventMass_bad]
    calc
      _ ≤ ∏ i, (if i ∈ S then β else 1)/N i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hlocal j hj i)
      _ = _ := by simp only [Finset.prod_div_distrib, ← Finset.prod_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  calc
    _ ≤ ∑ j ∈ P, eventMass (box j).bad := PrefixBox.eventMass_union_le P _
    _ ≤ ∑ _j ∈ P, β^S.card/(∏ i, N i) := Finset.sum_le_sum hbox
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

open CRTNoncover.NestedCRTIntervalEncoding in
@[simp] theorem unitRep_cast_val {q n m : ℕ} (h : n = m) (r : UnitRep q n) :
    ((h ▸ r : UnitRep q m).val.val) = r.val.val := by subst m; rfl

open CRTNoncover.NestedCRTIntervalEncoding in
@[simp] theorem unitRep_cast_left {q n m : ℕ} (h : n = m) (r : UnitRep q n) :
    leftEndpoint (h ▸ r : UnitRep q m) = leftEndpoint r := by subst m; rfl

open CRTNoncover.NestedCRTIntervalEncoding in
@[simp] theorem unitRep_cast_right {q n m : ℕ} (h : n = m) (r : UnitRep q n) :
    rightEndpoint (h ▸ r : UnitRep q m) = rightEndpoint r := by subst m; rfl

end
end PrimeAvoidanceV9.PrefixCNF
