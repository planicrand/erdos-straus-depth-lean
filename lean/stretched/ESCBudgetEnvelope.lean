import ESCBudgetGrowth

open Filter
open scoped BigOperators
noncomputable section
namespace ESCBudgetGrowth

/-- Counting supports by degree. No bound on the total number 2^N of monomials
is used in the AP estimate. -/
theorem support_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset (Finset ι)) (k : ℕ) (hs : ∀ a ∈ s, a.card ≤ k) :
    s.card ≤ (k+1)*(Fintype.card ι+1)^k := by
  classical
  let u : Finset ι := Finset.univ
  have hsub : s ⊆ (Finset.range (k+1)).biUnion (fun j => u.powersetCard j) := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨a.card, Finset.mem_range.mpr (by have := hs a ha; omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (k+1), (Fintype.card ι+1)^k := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) hj'))
    _ = _ := by simp

/-- Coefficient L¹ bound to be used with the BR statement's |coeff| ≤ 2. -/
theorem coeff_l1_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset (Finset ι)) (f : Finset ι → ℝ) (k : ℕ)
    (hs : ∀ a ∈ s, a.card ≤ k) (hf : ∀ a ∈ s, |f a| ≤ 2) :
    ∑ a ∈ s, |f a| ≤ 2 * ((k:ℝ)+1) * ((Fintype.card ι:ℝ)+1)^k := by
  have hh : (s.card : ℝ) ≤ ((k:ℝ)+1)*((Fintype.card ι:ℝ)+1)^k := by
    exact_mod_cast support_card_le s k hs
  calc
    _ ≤ ∑ _a ∈ s, (2:ℝ) := Finset.sum_le_sum hf
    _ = 2 * (s.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := by linarith

/-- An L¹ bound without computing or dividing by the norm (which may be 0). -/
theorem exp_support_bound (N k : ℕ) (W : ℝ)
    (hW : W ≤ 2*((k:ℝ)+1)*((N:ℝ)+1)^k) :
    W ≤ Real.exp (Real.log 2 + k + k*Real.log ((N:ℝ)+1)) := by
  refine hW.trans ?_
  have hk : (k:ℝ)+1 ≤ Real.exp (k:ℝ) := by
    simpa [add_comm] using Real.add_one_le_exp (k : ℝ)
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2),
    Real.exp_nat_mul, Real.exp_log (by positivity : (0:ℝ)<(N:ℝ)+1)]
  gcongr

private theorem pow_scale (L α : ℝ) (hL : 0 < L) (m n : ℝ) :
    L^(m*α)*L^(n*α)=L^((m+n)*α) := by rw [← Real.rpow_add hL]; congr 1; ring

/-- Growth bounds: density exponent 40, CRT exponent 42, degree exponent 82,
and logged AP/coefficients 83. Q abbreviates H + 1 + log B. -/
theorem envelope (D K α : ℝ) (hD : 1 ≤ D) (hK : 0 < K) (hα : 0 < α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L B M H m : ℝ) (N k : ℕ),
    1 ≤ L → 1 ≤ B → 1 ≤ M → Real.log B ≤ L^α →
    H ≤ D*(1+Real.log B)^40 → 0 ≤ H →
    Real.log M ≤ 204*H*(1+Real.log B)^2 →
    0 ≤ m → m ≤ 300*(H+1+Real.log B)*(1+Real.log B) →
    (N:ℝ) ≤ B*(100*(H+1+Real.log B)) →
    (k:ℝ) ≤ K*(m+10*H)^2 →
    H ≤ A*L^(42*α) ∧ Real.log M ≤ A*L^(42*α) ∧
    H ≤ A*L^(83*α) ∧ Real.log M + k*Real.log B ≤ A*L^(83*α) ∧
    Real.log 2 + k + k*Real.log ((N:ℝ)+1) ≤ A*L^(83*α) := by
  let C₀ : ℝ := D*2^40
  let Cq : ℝ := C₀+2
  let Cm : ℝ := 204*C₀*4
  let Ck : ℝ := K*(600*Cq+10*C₀)^2
  let Cn : ℝ := Real.log (100*Cq+1) + 1 + 40
  let A := C₀+Cm+Ck*(2+Cn)+1
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; norm_num; linarith
  have hCq : 1 ≤ Cq := by dsimp [Cq]; linarith
  have hCm : 0 ≤ Cm := by dsimp [Cm]; positivity
  have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hCn : 0 ≤ Cn := by
    unfold Cn
    have := Real.log_nonneg (show 1 ≤ 100*Cq+1 by linarith)
    linarith
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro L B M H m N k hL hB hM hBpow hH hH0 hML hm0 hm hN hk
  have hLp : 0 < L := by linarith
  have hlogB := Real.log_nonneg hB
  have hp (a b : ℝ) (hab : a ≤ b) : L^(a*α) ≤ L^(b*α) :=
    Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_right hab hα.le)
  have hOne (a : ℝ) (ha : 0 ≤ a) : 1 ≤ L^(a*α) := by
    simpa using hp 0 a ha
  have hUp : 1+Real.log B ≤ 2 * L^α := by
    have := hOne 1 (by norm_num)
    simp only [one_mul] at this
    linarith
  have hP (j : ℕ) : (1+Real.log B)^j ≤ (2:ℝ)^j*L^((j:ℝ)*α) := by
    apply (pow_le_pow_left₀ (by positivity) hUp j).trans
    rw [mul_pow]
    have he : (L^α)^j = L^((j:ℝ)*α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le, mul_comm α]
    rw [he]
  have hH40 : H ≤ C₀*L^(40*α) := by
    exact hH.trans (by
      have hb := mul_le_mul_of_nonneg_left (hP 40) (by linarith : 0 ≤ D)
      push_cast at hb
      simpa [C₀,mul_assoc] using hb)
  have hQ : H+1+Real.log B ≤ Cq*L^(40*α) := by
    have hh := hOne 40 (by norm_num)
    have hh' := hp 1 40 (by norm_num)
    simp only [one_mul] at hh'
    dsimp [Cq]
    linarith
  have hM42 : Real.log M ≤ Cm*L^(42*α) := by
    refine hML.trans ?_
    calc
      _ ≤ (204*(C₀*L^(40*α)))*(4*L^(2*α)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hH40 (by norm_num)
        · simpa only [Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num] using hP 2
        · positivity
        · positivity
      _ = _ := by
        rw [show 204*(C₀*L^(40*α))*(4*L^(2*α)) = Cm*(L^(40*α)*L^(2*α)) by dsimp [Cm]; ring]
        rw [pow_scale L α hLp]; norm_num
  have hm41 : m ≤ (600*Cq)*L^(41*α) := by
    refine hm.trans ?_
    calc
      _ ≤ (300*(Cq*L^(40*α)))*(2*L^α) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num)) hUp
        all_goals positivity
      _ = _ := by
        rw [show 300*(Cq*L^(40*α))*(2*L^α) = (600*Cq)*(L^(40*α)*L^(1*α)) by simp; ring]
        rw [pow_scale L α hLp]; norm_num
  have hplus : m+10*H ≤ (600*Cq+10*C₀)*L^(41*α) := by
    have hh := mul_le_mul_of_nonneg_left (hp 40 41 (by norm_num)) (show 0 ≤ C₀ by linarith)
    linarith
  have hk82 : (k:ℝ) ≤ Ck*L^(82*α) := by
    refine hk.trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hplus 2) hK.le).trans_eq ?_
    rw [mul_pow]
    have he : (L^(41*α))^2 = L^(82*α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
      push_cast
      congr 1
      ring
    rw [he]
    simp [Ck,mul_assoc]
  have hNbound : (N:ℝ)+1 ≤ B*((100*Cq+1)*L^(40*α)) := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ
      (show (0:ℝ)≤100 by norm_num)) (show 0 ≤ B by linarith)
    have hh' := mul_le_mul hB (hOne 40 (by norm_num)) (by norm_num) (by linarith)
    linarith only [hN, hh, hh']
  have hlogL : α*Real.log L ≤ L^α := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLp α)
    rw [Real.log_rpow hLp] at hh
    linarith
  have hNlog : Real.log ((N:ℝ)+1) ≤ Cn*L^α := by
    refine (Real.log_le_log (by positivity : 0 < (N:ℝ)+1) hNbound).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hLp]
    have h₀ := Real.log_nonneg (show 1 ≤ 100*Cq+1 by linarith)
    have h₁ := hOne 1 (by norm_num)
    simp only [one_mul] at h₁
    have hh := mul_le_mul_of_nonneg_left h₁ h₀
    dsimp [Cn]
    linarith
  have hM83 := hM42.trans (mul_le_mul_of_nonneg_left (hp 42 83 (by norm_num)) hCm)
  have hH42 := hH40.trans (mul_le_mul_of_nonneg_left (hp 40 42 (by norm_num)) (show 0 ≤ C₀ by linarith))
  have hH83 := hH42.trans (mul_le_mul_of_nonneg_left (hp 42 83 (by norm_num)) (show 0 ≤ C₀ by linarith))
  have hk83 := hk82.trans (mul_le_mul_of_nonneg_left (hp 82 83 (by norm_num)) hCk)
  have htimes (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ c*L^α) :
      (k:ℝ)*a ≤ (Ck*c)*L^(83*α) := by
    refine (mul_le_mul hk82 h ha (by positivity)).trans_eq ?_
    rw [show Ck*L^(82*α)*(c*L^α) = Ck*c*(L^(82*α)*L^(1*α)) by simp; ring]
    rw [pow_scale L α hLp]; norm_num
  have hBk := htimes _ 1 hlogB (by norm_num) (by simpa using hBpow)
  have hNk := htimes _ Cn (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1:ℝ)≤(N:ℝ)+1)) hCn hNlog
  have hA0 : C₀ ≤ A := by dsimp [A]; nlinarith only [hCm, hCk, hCn, mul_nonneg hCk hCn]
  have hAm : Cm ≤ A := by dsimp [A]; nlinarith only [hC₀, hCk, hCn, mul_nonneg hCk hCn]
  have hAp : Cm+Ck ≤ A := by dsimp [A]; nlinarith only [hC₀, hCk, hCn, mul_nonneg hCk hCn]
  have hAn : 1+Ck+Ck*Cn ≤ A := by dsimp [A]; nlinarith only [hC₀, hCm, hCk]
  refine ⟨hH42.trans (mul_le_mul_of_nonneg_right hA0 (by positivity)),
    hM42.trans (mul_le_mul_of_nonneg_right hAm (by positivity)),
    hH83.trans (mul_le_mul_of_nonneg_right hA0 (by positivity)), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hAp (show 0 ≤ L^(83*α) by positivity)
    linarith
  · have htwo : Real.log 2 ≤ L^(83*α) :=
      (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith : Real.log 2 ≤ 1).trans
      (hOne 83 (by norm_num))
    have h := mul_le_mul_of_nonneg_right hAn (show 0 ≤ L^(83*α) by positivity)
    linarith

#print axioms support_card_le
#print axioms envelope
end ESCBudgetGrowth
