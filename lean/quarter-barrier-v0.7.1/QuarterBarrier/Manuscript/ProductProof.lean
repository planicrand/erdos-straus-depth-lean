import QuarterBarrier.Manuscript.Finite
import Mathlib.Logic.Equiv.Prod

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
open Product Construction Bias

theorem weight_nonneg {A : Type*} [Fintype A] (x : A) : 0 ≤ weight x := by
  unfold weight
  positivity

theorem weight_total {A : Type*} [Fintype A] [Nonempty A] :
    ∑ x : A, weight x = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [weight, nsmul_eq_mul, h]

theorem weight_split {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    {X : I → Type*} [∀ i, Fintype (X i)] (x : Z × (∀ i, X i)) :
    weight x = weight x.1 * ∏ i, weight (x.2 i) := by
  simp only [weight, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod,
    mul_inv, Finset.prod_inv_distrib]

theorem char_unit_norm {A : Type*} [Group A] [Fintype A] (χ : A →* ℂˣ) (a : A) :
    ‖(χ a : ℂ)‖ = 1 := by
  have hp : (χ a : ℂ) ^ Fintype.card A = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (show χ a ∈ rootsOfUnity (Fintype.card A) ℂ by
    rw [mem_rootsOfUnity]; apply Units.ext; simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hp)

theorem char_weight_zero {A : Type*} [Group A] [Fintype A] (χ : A →* ℂˣ)
    (hn : χ ≠ 1) : ∑ a, (weight a : ℂ) * (χ a : ℂ) = 0 := by
  have he : ∃ a : A, (χ a : ℂ) ≠ 1 := by
    by_contra! h
    apply hn
    ext a
    exact h a
  obtain ⟨a,ha⟩ := he
  apply eq_zero_of_mul_eq_self_left ha
  simp only [Finset.mul_sum]
  apply Fintype.sum_bijective (fun x : A => a*x) (Group.mulLeft_bijective a)
  intro x
  rw [map_mul, Units.val_mul]
  simp only [weight]
  ring

/-- Summing a signed tensor against any function invariant under changing
one selected coordinate gives zero. -/
theorem tensor_integral_zero {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (L : Local (X := X)) (J : Finset I) (i : I) (hi : i ∈ J)
    (f : (∀ j, X j) → ℝ)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ∑ x, (∏ j, L.tensor J j (x j)) * f x = 0 := by
  let e := Equiv.piSplitAt i X
  let a : X i := Classical.choice inferInstance
  let F₀ := fun y : (∀ j : {j // j ≠ i}, X j.val) =>
    (∏ j ∈ (Finset.univ : Finset I).erase i, L.tensor J j ((e.symm (a,y)) j)) *
      f (e.symm (a,y))
  have he (x : (∀ j, X j)) :
      (∏ j, L.tensor J j (x j)) * f x =
        F₀ (e x).2 * L.contrast i (e x).1 := by
    have ht (j : I) (hj : j ≠ i) : (e.symm (a,(e x).2)) j = x j := by
      simp [e, Equiv.piSplitAt, hj]
    have hh : (∏ j ∈ (Finset.univ : Finset I).erase i, L.tensor J j ((e.symm (a,(e x).2)) j)) =
      ∏ j ∈ (Finset.univ : Finset I).erase i, L.tensor J j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [ht j (Finset.mem_erase.mp hj).1]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Local.tensor, if_pos hi]
    dsimp [F₀]
    rw [hh, hf _ _ ht]
    rw [show (e x).1 = x i from rfl]
    ring
  calc
    _ = ∑ p : X i × (∀ j : {j // j ≠ i}, X j.val), F₀ p.2 * L.contrast i p.1 :=
      Fintype.sum_equiv e _ _ he
    _ = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [← Finset.mul_sum, L.contrast_zero]

theorem signed_integral_zero {I Z : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (L : Local (X := X)) (d : ℕ) (a : Finset I → ℝ)
    (S : Finset I) (hS : S.card < d)
    (f : Z × (∀ j, X j) → ℝ) (h : dependsOn X S f) (z : Z) :
    integral (L.signed (Finset.univ.powersetCard d) a) (fun x => f (z,x)) = 0 := by
  simp only [integral, Local.signed, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro J hJ
  have hJc := (Finset.mem_powersetCard.mp hJ).2
  have hnot : ¬ J ⊆ S := fun hh => (not_le_of_gt hS) (hJc ▸ Finset.card_le_card hh)
  obtain ⟨i,hi,hiS⟩ : ∃ i ∈ J, i ∉ S := by
    by_contra! hh
    exact hnot (fun i hi => hh i hi)
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [tensor_integral_zero L J i hi _ (fun x y hxy => h z x y
    (fun j hj => hxy j (fun he => hiS (he ▸ hj)))), mul_zero]


theorem product_dual_proved : ProductDualMeasure := by
  classical
  intro I Z _ _ _ _ X _ _ bad h m d hh hh' hd hdm hpoint hmass
  let u := fun i => (weight : X i → ℝ)
  let v := (weight : Z → ℝ)
  let W := h/(1-h)
  have hW : 0 ≤ W := div_nonneg hh (by linarith)
  have hW' : W < 1 := (div_lt_one (by linarith : 0 < 1-h)).mpr (by linarith)
  let ff (z : Z) : Fiber (X := X) d W :=
    Fiber.ofProbabilities u (bad z) (fun _ => weight_nonneg) (fun _ => weight_total)
      d h (by linarith) (hpoint z) (by linarith [hmass z])
  let DD := fun z => (ff z).cert hd hW'
  have he : (fun x : Z × (∀ i, X i) => v x.1 * ∏ i, u i (x.2 i)) = weight := by
    funext x
    exact (weight_split x).symm
  let D := mix DD v weight_nonneg
  let D' : Dual (weight : Z × (∀ i, X i) → ℝ)
      (fun x => allGood (bad x.1) x.2) :=
    ⟨D.sigma, fun x => he ▸ D.abs_le x, D.mass_zero,
      fun x hx => he ▸ D.agrees_on_support x hx⟩
  refine ⟨D', ?_, ?_⟩
  · intro S f hS hf
    change integral D.sigma f = 0
    unfold integral
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro z _
    simp only [D, mix, mul_assoc, ← Finset.mul_sum]
    have hz : integral (DD z).sigma (fun x => f (z,x)) = 0 :=
      signed_integral_zero _ d _ S hS f hf z
    change v z * integral (DD z).sigma (fun x => f (z,x)) = 0
    simp [hz]
  · intro φ hφ χ
    dsimp only
    let S : Finset I := Finset.univ.filter (fun i => χ i ≠ 1)
    let expr := fun x : Z × (∀ i, X i) => φ x.1 * ∏ i, (χ i (x.2 i) : ℂ)
    have hb₀ : 0 ≤ (if S.card < d then 0 else 2^d*(S.card.choose d : ℝ)*W^S.card) := by
      split <;> positivity
    have hb (z : Z) : ‖moment (DD z).sigma (fun x => ∏ i, (χ i (x i) : ℂ))‖ ≤
        if S.card < d then 0 else 2^d*(S.card.choose d : ℝ)*W^S.card := by
      have hlocal := construct_bias_by_support (ff z).u (ff z).bad (ff z).odds
        (ff z).u_nonneg (ff z).u_mass (ff z).odds_eq d hd (ff z).odds_nonneg
        W hW hW' (ff z).odds_le (ff z).enough_mass
        (fun i x => (χ i x : ℂ)) S (fun i x => (char_unit_norm (χ i) x).le)
        (by
          intro i hi x
          have hn : χ i = 1 := by simpa [S] using hi
          simp [hn])
        (by
          intro i hi
          exact char_weight_zero (χ i) (by simpa [S] using hi))
      exact hlocal
    have h := mix_bias DD v weight_nonneg weight_total φ
      (fun _ x => ∏ i, (χ i (x i) : ℂ)) hφ hb₀ hb
    change ‖moment D.sigma expr‖ ≤ _ ∧ ‖moment D.sigma expr‖ ≤ _
    refine ⟨h, h.trans ?_⟩
    change (if S.card < d then 0 else 2^d*(S.card.choose d : ℝ)*W^S.card) ≤
      (2*W)^d/(1-W)^(d+1)
    split_ifs with hs
    · positivity
    · convert geometric_bound d S.card (Nat.le_of_not_gt hs) W hW hW' using 1
      ring

#print axioms product_dual_proved
end
end QuarterBarrier.Manuscript
