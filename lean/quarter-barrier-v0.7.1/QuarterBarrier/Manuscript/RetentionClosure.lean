import QuarterBarrier.Manuscript.SpectralProof

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I]

private def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
private def bitR (b : Bool) : ℝ := if b then 1 else 0

private theorem bw_sum (p : ℝ) : (∑ b : Bool,bw p b)=1 := by
  rw [Fintype.sum_bool]
  simp [bw]
private theorem bw_center_sum (p : ℝ) :
    (∑ b : Bool,bw p b*(bitR b-p))=0 := by
  rw [Fintype.sum_bool]
  simp [bw,bitR]
  ring
private theorem bw_center_square (p : ℝ) :
    (∑ b : Bool,bw p b*(bitR b-p)^2)=p*(1-p) := by
  rw [Fintype.sum_bool]
  simp [bw,bitR]
  ring

private theorem bernoulli_product_expectation (p : I → ℝ) (g : I → Bool → ℝ) :
    (∑ b : I → Bool, bernoulliWeight p b * ∏ i, g i (b i)) =
      ∏ i, ∑ b : Bool,bw (p i) b*g i b := by
  unfold bernoulliWeight bw
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => (if b then p i else 1-p i)*g i b)).symm

private theorem bernoulli_center_cross (p : I → ℝ) (i j : I) :
    (∑ b : I → Bool, bernoulliWeight p b*(bitR (b i)-p i)*(bitR (b j)-p j)) =
      if i=j then p i*(1-p i) else 0 := by
  classical
  by_cases h : i=j
  · subst j
    have he (b : I → Bool) :
        (bitR (b i)-p i)*(bitR (b i)-p i) =
          ∏ k, if k=i then (bitR (b k)-p k)^2 else 1 := by
      rw [Finset.prod_eq_single i (fun k _ hki => if_neg hki) (fun hi => (hi (Finset.mem_univ i)).elim)]
      rw [if_pos rfl,pow_two]
    simp_rw [mul_assoc,he]
    rw [bernoulli_product_expectation p (fun k b => if k=i then (bitR b-p k)^2 else 1)]
    rw [Finset.prod_eq_single i]
    · simpa using bw_center_square (p i)
    · intro k _ hki
      simpa only [if_neg hki,mul_one] using bw_sum (p k)
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · have he (b : I → Bool) :
        (bitR (b i)-p i)*(bitR (b j)-p j) =
          ∏ k, (if k=i then bitR (b k)-p k else 1)*(if k=j then bitR (b k)-p k else 1) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · symm
        rw [Finset.prod_eq_single i (fun k _ hk => if_neg hk) (fun hi => (hi (Finset.mem_univ i)).elim),
          if_pos rfl]
      · symm
        rw [Finset.prod_eq_single j (fun k _ hk => if_neg hk) (fun hj => (hj (Finset.mem_univ j)).elim),
          if_pos rfl]
    simp_rw [mul_assoc,he]
    rw [bernoulli_product_expectation p (fun k b =>
      (if k=i then bitR b-p k else 1)*(if k=j then bitR b-p k else 1)),if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [h] using bw_center_sum (p i)

theorem bernoulli_count_variance (p : I → ℝ) (S : Finset I) :
    (∑ b : I → Bool, bernoulliWeight p b *
      ((∑ i ∈ S, bitR (b i)) - ∑ i ∈ S, p i)^2) =
        ∑ i ∈ S, p i*(1-p i) := by
  classical
  simp_rw [← Finset.sum_sub_distrib,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,bernoulli_center_cross]
  simp [hi,eq_comm]

/-- When the expected number of retained coordinates of S is at least
2(t+1), at least half the product mass retains t or more coordinates. -/
theorem bernoulli_retained_at_least_half (p : I → ℝ) (S : Finset I) (t : ℕ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hm : 2*((t:ℝ)+1) ≤ ∑ i ∈ S,p i) :
    (1/2:ℝ) ≤ ∑ b : I → Bool,
      if (t:ℝ) ≤ ∑ i ∈ S, (if b i then (1:ℝ) else 0) then bernoulliWeight p b else 0 := by
  classical
  let μ := ∑ i ∈ S,p i
  let n := fun b : I → Bool => ∑ i ∈ S,bitR (b i)
  have hμ : 0 < μ := by linarith [show 0 ≤ (t:ℝ) by positivity]
  have hw (b : I → Bool) : 0 ≤ bernoulliWeight p b := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith [(hp i).1,(hp i).2]
  have hvar : (∑ b : I → Bool, bernoulliWeight p b*(n b-μ)^2) ≤ μ := by
    rw [bernoulli_count_variance]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (p i)])
  have he (b : I → Bool) :
      (if n b < (t:ℝ) then bernoulliWeight p b*(2*μ) else 0) ≤
        bernoulliWeight p b*(n b-μ)^2 := by
    split_ifs with ht
    · apply mul_le_mul_of_nonneg_left _ (hw _)
      have h₁ : 0 ≤ μ/2+1 := by linarith
      have h₂ : μ/2+1 ≤ μ-n b := by linarith only [hm,ht]
      have hs := pow_le_pow_left₀ h₁ h₂ 2
      nlinarith [sq_nonneg (μ/2-1)]
    · exact mul_nonneg (hw b) (sq_nonneg _)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ => he b)
  have hbad :
      (∑ b : I → Bool, if n b < (t:ℝ) then bernoulliWeight p b else 0) ≤ 1/2 := by
    have hEq (b : I → Bool) :
        (if n b < (t:ℝ) then bernoulliWeight p b*(2*μ) else 0) =
          (if n b < (t:ℝ) then bernoulliWeight p b else 0)*(2*μ) := by split_ifs <;> simp
    simp_rw [hEq,← Finset.sum_mul] at hb
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*μ)).mpr (hb.trans hvar)
    have hz : μ / (2*μ) = 1/2 := by field_simp
    exact h.trans_eq hz
  have htot : (∑ b : I → Bool, bernoulliWeight p b) = 1 := by
    have h := bernoulli_product_expectation p (fun _ _ => 1)
    simpa only [mul_one,bw_sum,Finset.prod_const_one] using h
  have heq : (∑ b : I → Bool, bernoulliWeight p b) =
      (∑ b : I → Bool, if n b < (t:ℝ) then bernoulliWeight p b else 0)+
        (∑ b : I → Bool, if (t:ℝ) ≤ n b then bernoulliWeight p b else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => by
      by_cases h : n b < (t:ℝ)
      · simp [h,not_le_of_gt h]
      · simp [h,le_of_not_gt h])
  change 1/2 ≤ ∑ b : I → Bool, if (t:ℝ) ≤ n b then bernoulliWeight p b else 0
  rw [htot] at heq
  calc
    (1/2:ℝ) = 1 - 1/2 := by norm_num
    _ ≤ 1 - (∑ b : I → Bool, if n b < (t:ℝ) then bernoulliWeight p b else 0) :=
      sub_le_sub_left hbad 1
    _ = _ := by rw [heq, add_sub_cancel_left]


/-- The Fourier tail follows from the expected restricted tail by
retaining coordinate i with probability m_i/(100 W). Coordinates not
used in any test may be assigned probability zero. -/
theorem weighted_tail_from_expected_restriction (m p : I → ℝ) (a : Finset I → ℝ)
    (W : ℝ) (t : ℕ) (hW : 0 < W) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hpM : ∀ S, a S ≠ 0 → ∀ i ∈ S, p i = m i/(100*W))
    (hE : (∑ S : Finset I, (a S)^2 *
      ∑ b : I → Bool, if (t:ℝ) ≤ ∑ i ∈ S, (if b i then (1:ℝ) else 0)
         then bernoulliWeight p b else 0) ≤ (1/2:ℝ)^t) :
    (∑ S : Finset I, if 200*W*(1+(t:ℝ)) < ∑ i ∈ S,m i then (a S)^2 else 0)
       ≤ 2*(1/2:ℝ)^t := by
  classical
  have hw (b : I → Bool) : 0 ≤ bernoulliWeight p b := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith [(hp i).1,(hp i).2]
  have hpoint (S : Finset I) :
      (1/2:ℝ)*(if 200*W*(1+(t:ℝ)) < ∑ i ∈ S,m i then (a S)^2 else 0) ≤
      (a S)^2 * ∑ b : I → Bool, if (t:ℝ) ≤ ∑ i ∈ S,(if b i then (1:ℝ) else 0)
         then bernoulliWeight p b else 0 := by
    split_ifs with hcost
    · by_cases ha : a S = 0
      · simp [ha]
      · have hmass : 2*((t:ℝ)+1) ≤ ∑ i ∈ S, p i := by
          rw [show (∑ i ∈ S,p i) = ∑ i ∈ S,m i/(100*W) from
            Finset.sum_congr rfl (hpM S ha)]
          rw [← Finset.sum_div]
          exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hcost,
            show 2*((t:ℝ)+1)*(100*W) = 200*W*(1+(t:ℝ)) by ring])
        rw [mul_comm (1/2:ℝ)]
        exact mul_le_mul_of_nonneg_left (bernoulli_retained_at_least_half p S t hp hmass) (sq_nonneg _)
    · rw [mul_zero]
      apply mul_nonneg (sq_nonneg _)
      exact Finset.sum_nonneg (fun b _ => by split_ifs; exacts [hw b,le_rfl])
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun S _ => hpoint S)
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum,hE]


/-- The same retention probability, indexed by the retained finite set. -/
theorem retained_finset_at_least_half (p : I → ℝ) (U : Finset I)
    (t : ℕ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hm : 2*((t:ℝ)+1) ≤ ∑ i ∈ U,p i) :
    (1/2:ℝ) ≤ ∑ S : Finset I, if t ≤ (U ∩ S).card then
      ∏ i, if i ∈ S then p i else 1-p i else 0 := by
  classical
  let e : (I → Bool) ≃ Finset I :=
    { toFun := fun b => Finset.univ.filter (fun i => b i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun b => by funext i; cases h : b i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have eMem (b : I → Bool) (i : I) : i ∈ e b ↔ b i = true := by simp [e]
  have hW (b : I → Bool) :
      (∏ i, if i ∈ e b then p i else 1-p i) = bernoulliWeight p b := by
    unfold bernoulliWeight
    exact Finset.prod_congr rfl (fun i _ => by simp only [eMem])
  have hn (b : I → Bool) :
      ((U ∩ e b).card:ℝ) = ∑ i ∈ U, (if b i then (1:ℝ) else 0) := by
    have he : U ∩ e b = U.filter (fun i => b i = true) := by ext i; simp [eMem]
    rw [he, ← Finset.sum_filter]
    simp
  have he := e.bijective.sum_comp (fun S : Finset I =>
    if t ≤ (U ∩ S).card then ∏ i, if i ∈ S then p i else 1-p i else 0)
  rw [← he]
  convert bernoulli_retained_at_least_half p U t hp hm using 1
  apply Finset.sum_congr rfl
  intro b _
  rw [hW, ← hn]
  have hle : (t ≤ (U ∩ e b).card) ↔ (t:ℝ) ≤ ((U ∩ e b).card:ℝ) := by simp
  simp only [hle]

#print axioms retained_finset_at_least_half
#print axioms weighted_tail_from_expected_restriction
#print axioms bernoulli_count_variance
#print axioms bernoulli_retained_at_least_half
end
end QuarterBarrier.Manuscript
