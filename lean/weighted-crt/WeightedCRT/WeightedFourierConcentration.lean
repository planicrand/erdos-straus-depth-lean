import WeightedCRT.WeightedSwitchingLemma

/-! The finite probability part of weighted Fourier concentration. The
spectral thinning identity is supplied separately, not built into the tail
conclusion. All bounds here use the exact inhomogeneous Bernoulli law. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def thinMass (p : ι → ℝ) (S U : Finset ι) : ℝ :=
  (∏ i ∈ U, p i)*(∏ i ∈ S \ U, (1-p i))

def thinHigh (p : ι → ℝ) (S : Finset ι) (t : ℕ) : ℝ :=
  ∑ U ∈ S.powerset.filter (fun U => t ≤ U.card), thinMass p S U

theorem thinMass_nonneg (p : ι → ℝ) (S U : Finset ι)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) : 0 ≤ thinMass p S U := by
  unfold thinMass
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hp i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp' i))

theorem thinMass_total (p : ι → ℝ) (S : Finset ι) :
    (∑ U ∈ S.powerset, thinMass p S U) = 1 := by
  unfold thinMass
  rw [← Finset.prod_add]
  simp

theorem thinMass_halfMoment (p : ι → ℝ) (S : Finset ι) :
    (∑ U ∈ S.powerset, thinMass p S U * (1/2:ℝ)^U.card) =
      ∏ i ∈ S, (1-p i/2) := by
  calc
    _ = ∑ U ∈ S.powerset, (∏ i ∈ U, (p i/2))*(∏ i ∈ S \ U, (1-p i)) := by
      apply Finset.sum_congr rfl
      intro U _
      simp only [thinMass, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
        one_div]
      ring
    _ = ∏ i ∈ S, (p i/2+(1-p i)) := by rw [Finset.prod_add]
    _ = _ := by apply Finset.prod_congr rfl; intro i _; ring

theorem thinMass_halfMoment_le (p : ι → ℝ) (S : Finset ι)
    (hp' : ∀ i, p i ≤ 1) :
    (∑ U ∈ S.powerset, thinMass p S U * (1/2:ℝ)^U.card) ≤
      Real.exp (-(∑ i ∈ S, p i)/2) := by
  rw [thinMass_halfMoment]
  calc
    _ ≤ ∏ i ∈ S, Real.exp (-p i/2) := by
      apply Finset.prod_le_prod₀
      · intro i _; linarith [hp' i]
      · intro i _; linarith [Real.add_one_le_exp (-p i/2)]
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

private theorem halfPow_antitone {a b : ℕ} (h : a ≤ b) :
    (1/2:ℝ)^b ≤ (1/2:ℝ)^a := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem exp_neg_nat_le_half (t : ℕ) : Real.exp (-(t:ℝ)) ≤ (1/2:ℝ)^t := by
  have h : Real.exp (-1) ≤ (1/2:ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  calc
    _ = Real.exp (-1)^t := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h _

/-- Elementary Chernoff lower-tail estimate. If the expected size of the
thinned support is at least 2(t+1), then at least half its mass has size ≥ t. -/
theorem thinHigh_ge_half (p : ι → ℝ) (S : Finset ι) (t : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hmean : 2*((t:ℝ)+1) ≤ ∑ i ∈ S, p i) : 1/2 ≤ thinHigh p S t := by
  classical
  let A := S.powerset.filter (fun U => U.card < t)
  let low := ∑ U ∈ A, thinMass p S U
  have hpart : low + thinHigh p S t = 1 := by
    unfold low A thinHigh
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← thinMass_total p S]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : U.card < t
    · simp [h, not_le_of_gt h]
    · simp [h, Nat.le_of_not_gt h]
  have hl : (1/2:ℝ)^t*low ≤
      ∑ U ∈ S.powerset, thinMass p S U*(1/2:ℝ)^U.card := by
    unfold low
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ U ∈ A, thinMass p S U*(1/2:ℝ)^U.card := by
        apply Finset.sum_le_sum
        intro U hU
        rw [mul_comm ((1/2:ℝ)^t)]
        exact mul_le_mul_of_nonneg_left (halfPow_antitone (Finset.mem_filter.mp hU).2.le)
          (thinMass_nonneg p S U hp hp')
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun U _ _ => mul_nonneg (thinMass_nonneg p S U hp hp') (by positivity))
  have hu := thinMass_halfMoment_le p S hp'
  have he : Real.exp (-(∑ i ∈ S, p i)/2) ≤ (1/2:ℝ)^(t+1) := by
    apply le_trans (Real.exp_le_exp.mpr (show -(∑ i ∈ S, p i)/2 ≤ -((t+1:ℕ):ℝ) by push_cast; linarith))
    exact exp_neg_nat_le_half (t+1)
  have hb : (1/2:ℝ)^t*low ≤ (1/2:ℝ)^t*(1/2:ℝ) := by
    simpa only [pow_succ] using hl.trans (hu.trans he)
  have hlow : low ≤ 1/2 := (mul_le_mul_iff_right₀ (by positivity : 0 < (1/2:ℝ)^t)).mp hb
  linarith

/-- Given the spectral thinning identity and the decision-tree bound, obtain
weighted Fourier concentration. No independent-coordinate assumption on the
spectral energy is made. `energy` is an arbitrary nonnegative measure. -/
theorem weightedTail_of_thinning {J : Type*} (I : Finset J) (support : J → Finset ι)
    (energy : J → ℝ) (p w : ι → ℝ) (D δ : ℝ) (t : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (henergy : ∀ j ∈ I, 0 ≤ energy j)
    (hmean : ∀ j ∈ I, D < ∑ i ∈ support j, w i →
      2*((t:ℝ)+1) ≤ ∑ i ∈ support j, p i)
    (hthin : (∑ j ∈ I, energy j * thinHigh p (support j) t) ≤ δ) :
    (∑ j ∈ I.filter (fun j => D < ∑ i ∈ support j, w i), energy j) ≤ 2*δ := by
  classical
  have h : (1/2:ℝ)*(∑ j ∈ I.filter (fun j => D < ∑ i ∈ support j, w i), energy j) ≤ δ := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply le_trans _ hthin
    apply Finset.sum_le_sum
    intro j hj
    by_cases hD : D < ∑ i ∈ support j, w i
    · rw [if_pos hD, mul_comm (1/2:ℝ)]
      exact mul_le_mul_of_nonneg_left (thinHigh_ge_half p (support j) t hp hp' (hmean j hj hD))
        (henergy j hj)
    · rw [if_neg hD]
      exact mul_nonneg (henergy j hj) (Finset.sum_nonneg (fun U _ => thinMass_nonneg p (support j) U hp hp'))
  linarith

/-- The quantitative v10 cutoff: if each support is thinned with probability
w_i/(200 W), mass above 400 W(t+1) costs at most twice the restricted tail. -/
theorem weightedTail_v10 {J : Type*} (I : Finset J) (support : J → Finset ι)
    (energy : J → ℝ) (w : ι → ℝ) (W δ : ℝ) (t : ℕ) (hW : 0 < W)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) (henergy : ∀ j ∈ I, 0 ≤ energy j)
    (hthin : (∑ j ∈ I, energy j * thinHigh (fun i => w i/(200*W)) (support j) t) ≤ δ) :
    (∑ j ∈ I.filter (fun j => 400*W*((t:ℝ)+1) < ∑ i ∈ support j, w i), energy j) ≤ 2*δ := by
  apply weightedTail_of_thinning I support energy (fun i => w i/(200*W)) w _ δ t
  · intro i; exact div_nonneg (hw i).1 (by positivity)
  · intro i; exact (div_le_one (by positivity)).2 (by linarith [(hw i).2])
  · exact henergy
  · intro j _ hj
    rw [← Finset.sum_div]
    apply (le_div_iff₀ (by positivity : 0 < 200*W)).2
    nlinarith
  · exact hthin

end
end WeightedCRT
