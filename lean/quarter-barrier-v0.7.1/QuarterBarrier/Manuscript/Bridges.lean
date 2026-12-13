import QuarterBarrier.Manuscript.Spectral
import QuarterBarrier.Manuscript.Approximation

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

/-- Once the two positive pairings have been computed, the sign of the
Rayleigh threshold follows without any eigenvalue normalization. -/
theorem rayleigh_sign_bridge {ρ lam k A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (h : (ρ-1)*A = (lam-k-1)*C) :
    SignType.sign (ρ-1) = SignType.sign (lam-k-1) := by
  have h' : ρ - 1 = ((lam-k-1)*C)/A := (eq_div_iff hA.ne').mpr h
  rw [h', div_eq_mul_inv, sign_mul, sign_mul]
  simp [sign_pos (inv_pos.mpr hA), sign_pos hC]

/-- The final square-form degree calculation includes exactly the integer
boundary: the test is strict, not non-strict. -/
theorem least_degree_of_strict_test (lam : ℝ) (h : 0 ≤ lam) :
    IsLeast {k : ℕ | lam-1 < (k : ℝ)} ⌊lam⌋₊ := by
  refine ⟨?_, ?_⟩
  · change lam - 1 < (⌊lam⌋₊ : ℝ)
    have := Nat.lt_floor_add_one lam
    linarith
  · intro k hk
    change lam - 1 < (k : ℝ) at hk
    apply (Nat.floor_lt h).mpr ?_ |> Nat.le_of_lt_succ
    push_cast
    linarith

/-- At square-form witnesses the pointwise constraint reduces exactly to the
single all-zero level of S; no optimization theorem is assumed here. -/
theorem square_scaling_bound (Q S c : ℝ) (hS : S = 0 ∨ 1 ≤ S)
    (hc : 0 ≤ c) (hz : S = 0 → c*Q^2 ≤ 1) :
    c*(1-S)*Q^2 ≤ (if S = 0 then 1 else 0) := by
  rcases hS with h | h
  · simpa [h] using hz h
  · have hn : S ≠ 0 := by linarith
    simp only [ite_eq_right hn]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)) (sq_nonneg _)

/-- Exact gap identity behind the pref-to-two-sided construction. -/
theorem upper_sandwich_prefix
    {X J : Type*} [Fintype X] [Fintype J] (U F : X → ℝ)
    (C pref A : J → X → ℝ)
    (hU : ∀ x, 0 ≤ U x) (hC : ∀ j x, 0 ≤ C j x ∧ C j x ≤ 1)
    (hA : ∀ j x, A j x ≤ pref j x)
    (hTel : ∀ x, 1-F x = ∑ j, C j x*pref j x) :
    let P := fun x => 1-∑ j, C j x*A j x
    (∀ x, F x ≤ P x) ∧ integral U (fun x => P x-F x) ≤
        ∑ j, integral U (fun x => pref j x-A j x) := by
  have he (x : X) :
      (1-∑ j, C j x*A j x)-F x = ∑ j, C j x*(pref j x-A j x) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [hTel x]
  refine ⟨fun x => sub_nonneg.mp ((he x).symm ▸ Finset.sum_nonneg
    (fun j _ => mul_nonneg (hC j x).1 (sub_nonneg.mpr (hA j x)))), ?_⟩
  dsimp
  simp only [integral, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hU x)
  simpa using mul_le_mul_of_nonneg_right (hC j x).2 (sub_nonneg.mpr (hA j x))

#print axioms rayleigh_sign_bridge
#print axioms least_degree_of_strict_test
#print axioms square_scaling_bound
#print axioms upper_sandwich_prefix
end
end QuarterBarrier.Manuscript
