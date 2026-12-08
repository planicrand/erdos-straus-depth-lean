import ESCDensityShifted

/-! A finite Euler-product and dyadic bridge to ShiftedMeanInput.
Only the localized Henriot sieve estimate and a weak Mertens product
estimate are explicit inputs here. See SHIFTED_SIEVE_README.md.
Unverified Lean proof candidate. -/
namespace ESCShiftedSieveBridge
open scoped BigOperators
open ESCDensityShifted ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

/-- The p=2 factor is absorbed into the fixed sieve constant. -/
def localFactor (c : ℝ) (p : ℕ) : ℝ :=
  if p = 2 then 1 else
    (1-2/(p:ℝ))*(1+c/((p:ℝ)-1))*(1+3/(p:ℝ))

def sieveProduct (c : ℝ) (x : ℕ) : ℝ :=
  ∏ p ∈ x.primesLE, localFactor c p

def mertensProduct (x : ℕ) : ℝ :=
  ∏ p ∈ x.primesLE, (1-((p:ℝ)⁻¹))⁻¹

/-- The genuinely analytic input: a special case of Henriot's Corollary 2.
No logarithmic growth or conclusion about prime avoidance is postulated. -/
def ShiftedSieveInput : Prop :=
  ∀ c : ℝ, 2 < c → c ≤ 3 → ∃ A : ℝ, 0 < A ∧ ∃ x₀ : ℕ, ∀ x : ℕ, 1 ≤ x → x₀ ≤ x →
    (∑ m ∈ Finset.Ioc x (2*x), shifted c m) ≤ A*(x:ℝ)*sieveProduct c x

/-- A standard weak Mertens bound (a separate, reusable theorem). -/
def WeakMertensProductInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
    mertensProduct x ≤ C*(1+Real.log (x:ℝ))

private theorem inv_factor_pos (p : ℕ) (hp : p.Prime) :
    0 < 1-((p:ℝ)⁻¹) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have h : (p:ℝ)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hp0).2 (by linarith)
  linarith

theorem localFactor_nonneg (c : ℝ) (hc : 2 < c) (p : ℕ) (hp : p.Prime) :
    0 ≤ localFactor c p := by
  unfold localFactor
  split_ifs with h
  · norm_num
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h3
    have hp0 : (0:ℝ) < p := by positivity
    have h1 : 0 ≤ 1-2/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp0).2 (by linarith))
    have hc0 : 0 ≤ c := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    exact mul_nonneg (mul_nonneg h1 (by positivity)) (by positivity)

/-- Exact first-order coefficient: no asymptotic O(1/p^2) input. -/
theorem local_factor_le_exp (c : ℝ) (hc : 2 < c) (p : ℕ) (hp : p.Prime) :
    localFactor c p ≤ Real.exp ((c+1)/(p:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hc2 : 0 ≤ c-2 := by linarith
  unfold localFactor
  split_ifs with h
  · calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr (by positivity)
  · have he : (1-2/(p:ℝ))*(1+c/((p:ℝ)-1)) =
        1+(c-2)/(p:ℝ)-c/((p:ℝ)*((p:ℝ)-1)) := by
      field_simp [hp0.ne',hp1.ne'] <;> ring
    rw [he]
    have hsmall : 0 ≤ c/((p:ℝ)*((p:ℝ)-1)) := by positivity
    have h1 : 1+(c-2)/(p:ℝ) ≤ Real.exp ((c-2)/(p:ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp ((c-2)/(p:ℝ))
    have h2 : 1+3/(p:ℝ) ≤ Real.exp (3/(p:ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (3/(p:ℝ))
    calc
      _ ≤ (1+(c-2)/(p:ℝ))*(1+3/(p:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ Real.exp ((c-2)/(p:ℝ))*Real.exp (3/(p:ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem prime_inv_le_log_factor (p : ℕ) (hp : p.Prime) :
    (p:ℝ)⁻¹ ≤ Real.log ((1-((p:ℝ)⁻¹))⁻¹) := by
  rw [Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (inv_factor_pos p hp)
  linarith

theorem mertensProduct_pos (x : ℕ) : 0 < mertensProduct x := by
  unfold mertensProduct
  exact Finset.prod_pos (fun p hp => inv_pos.mpr (inv_factor_pos p (Nat.mem_primesLE.mp hp).2))

/-- All Euler-product algebra is proved from elementary inequalities. -/
theorem sieve_product_le_mertens (c : ℝ) (hc : 2 < c) (x : ℕ) :
    sieveProduct c x ≤ (mertensProduct x)^(c+1) := by
  have hnonzero : ∀ p ∈ x.primesLE, ((1-((p:ℝ)⁻¹))⁻¹ : ℝ) ≠ 0 :=
    fun p hp => (inv_pos.mpr (inv_factor_pos p (Nat.mem_primesLE.mp hp).2)).ne'
  have hlog : (∑ p ∈ x.primesLE, (p:ℝ)⁻¹) ≤ Real.log (mertensProduct x) := by
    unfold mertensProduct
    rw [Real.log_prod hnonzero]
    exact Finset.sum_le_sum (fun p hp => prime_inv_le_log_factor p (Nat.mem_primesLE.mp hp).2)
  unfold sieveProduct
  calc
    _ ≤ ∏ p ∈ x.primesLE, Real.exp ((c+1)/(p:ℝ)) := by
      apply Finset.prod_le_prod₀
      · exact fun p hp => localFactor_nonneg c hc p (Nat.mem_primesLE.mp hp).2
      · exact fun p hp => local_factor_le_exp c hc p (Nat.mem_primesLE.mp hp).2
    _ = Real.exp ((c+1)*(∑ p ∈ x.primesLE, (p:ℝ)⁻¹)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
      simp only [div_eq_mul_inv]
    _ ≤ Real.exp ((c+1)*Real.log (mertensProduct x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by linarith))
    _ = (mertensProduct x)^(c+1) := by
      rw [Real.rpow_def_of_pos (mertensProduct_pos x), mul_comm]

/-- Extend the Mertens input to x=1 and obtain the sharp exponent c+1. -/
theorem sieve_product_log_bound (hM : WeakMertensProductInput) (c : ℝ) (hc : 2 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℕ, 1 ≤ x →
      sieveProduct c x ≤ D*(1+Real.log (x:ℝ))^(c+1) := by
  obtain ⟨C,hC,hbound⟩ := hM
  let D := max 1 C
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D^(c+1),Real.rpow_pos_of_pos hD _,?_⟩
  intro x hx
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 ≤ 1+Real.log (x:ℝ) := by linarith [Real.log_nonneg hxR]
  have hprod : mertensProduct x ≤ D*(1+Real.log (x:ℝ)) := by
    by_cases h : 2 ≤ x
    · exact (hbound x h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
    · have he : x=1 := by omega
      subst x
      have hempty : (1:ℕ).primesLE = ∅ := by decide
      simp only [mertensProduct,hempty,Finset.prod_empty,Nat.cast_one,Real.log_one,add_zero,mul_one]
      exact le_max_left _ _
  calc
    _ ≤ mertensProduct x ^ (c+1) := sieve_product_le_mertens c hc x
    _ ≤ (D*(1+Real.log (x:ℝ)))^(c+1) :=
      Real.rpow_le_rpow (mertensProduct_pos x).le hprod (by linarith)
    _ = _ := Real.mul_rpow hD.le hL

/-- Pass from a bound on each (x,2x] to all prefix sums, without real
integration, big-O, or an assumption on the initial interval. -/
theorem prefix_of_dyadic (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (r : ℝ) (hr : 0 ≤ r) (A : ℝ) (hA : 0 < A)
    (hdy : ∀ x : ℕ, 1 ≤ x →
      (∑ m ∈ Finset.Ioc x (2*x),a m) ≤ A*(x:ℝ)*(1+Real.log (x:ℝ))^r) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, 1 ≤ T →
      (∑ m ∈ Finset.Ioc 0 T,a m) ≤ D*(T:ℝ)*(1+Real.log (T:ℝ))^r := by
  classical
  let D := 2*A+a 1
  have hD : 0 < D := by dsimp [D]; linarith [ha 1]
  refine ⟨D,hD,?_⟩
  intro T
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    intro hT
    by_cases h1 : T=1
    · subst T
      have he : Finset.Ioc (0:ℕ) 1 = {1} := by decide
      simp only [he,Finset.sum_singleton,Nat.cast_one,Real.log_one,add_zero,Real.one_rpow,mul_one]
      dsimp [D]; linarith
    · let x := (T+1)/2
      have hx : 1 ≤ x := by dsimp [x]; omega
      have hxT : x < T := by dsimp [x]; omega
      have hx2 : T ≤ 2*x := by dsimp [x]; omega
      have hx3 : 3*x ≤ 2*T := by dsimp [x]; omega
      have hsub : Finset.Ioc 0 T ⊆ Finset.Ioc 0 x ∪ Finset.Ioc x (2*x) := by
        intro n hn
        have hn' := Finset.mem_Ioc.mp hn
        by_cases hnx : n ≤ x
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Ioc.mpr ⟨hn'.1,hnx⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Ioc.mpr ⟨by omega,by omega⟩))
      have hdj : Disjoint (Finset.Ioc 0 x) (Finset.Ioc x (2*x)) := by
        apply Finset.disjoint_left.mpr
        intro n hn hm
        have h := (Finset.mem_Ioc.mp hn).2
        have h' := (Finset.mem_Ioc.mp hm).1
        omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ha n)
      rw [Finset.sum_union hdj] at hsum
      have hlog := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
        (show (x:ℝ) ≤ T by exact_mod_cast hxT.le)
      have hLx : 0 ≤ 1+Real.log (x:ℝ) := by
        linarith [Real.log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hx)]
      have hp := Real.rpow_le_rpow hLx (show 1+Real.log (x:ℝ) ≤ 1+Real.log (T:ℝ) by linarith) hr
      have hDx : (D+A)*(x:ℝ) ≤ D*(T:ℝ) := by
        have hx3' : (3:ℝ)*(x:ℝ) ≤ 2*(T:ℝ) := by exact_mod_cast hx3
        have hD2 : 2*A ≤ D := by dsimp [D]; linarith [ha 1]
        have h := mul_le_mul_of_nonneg_right hD2 (show (0:ℝ) ≤ x by positivity)
        have h' := mul_le_mul_of_nonneg_left hx3' hD.le
        nlinarith only [h,h']
      calc
        _ ≤ (∑ m ∈ Finset.Ioc 0 x,a m)+(∑ m ∈ Finset.Ioc x (2*x),a m) := hsum
        _ ≤ D*(x:ℝ)*(1+Real.log (x:ℝ))^r+A*(x:ℝ)*(1+Real.log (x:ℝ))^r :=
          add_le_add (ih x hxT hx) (hdy x hx)
        _ = (D+A)*(x:ℝ)*(1+Real.log (x:ℝ))^r := by ring
        _ ≤ (D+A)*(x:ℝ)*(1+Real.log (T:ℝ))^r :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hDx (Real.rpow_nonneg (hLx.trans (by linarith [hlog])) _)

/-- The former mean input is now a consequence of two independent estimates. -/
theorem shifted_mean_from_sieve (hS : ShiftedSieveInput) (hM : WeakMertensProductInput) :
    ShiftedMeanInput := by
  intro c hc hc3
  obtain ⟨A,hA,x₀,hS⟩ := hS c hc hc3
  obtain ⟨D,hD,hDprod⟩ := sieve_product_log_bound hM c hc
  have hc0 : 0 ≤ c := by linarith
  let E : ℝ := ∑ m ∈ Finset.Ioc 0 (2*x₀), shifted c m
  have hE : 0 ≤ E := Finset.sum_nonneg (fun m _ => shifted_nonneg c hc0 m)
  have hAD : 0 < A*D := mul_pos hA hD
  apply prefix_of_dyadic (shifted c) (shifted_nonneg c hc0) (c+1) (by linarith)
    (A*D+E) (by linarith)
  intro x hx
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hL : 1 ≤ 1+Real.log (x:ℝ) := by linarith [Real.log_nonneg hxR]
  have hr : 1 ≤ (1+Real.log (x:ℝ))^(c+1) := by
    have h := Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num) hL (show 0 ≤ c+1 by linarith)
    simpa using h
  by_cases hh : x₀ ≤ x
  · calc
      _ ≤ A*(x:ℝ)*sieveProduct c x := hS x hx hh
      _ ≤ A*(x:ℝ)*(D*(1+Real.log (x:ℝ))^(c+1)) :=
        mul_le_mul_of_nonneg_left (hDprod x hx) (by positivity)
      _ = (A*D)*(x:ℝ)*(1+Real.log (x:ℝ))^(c+1) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsub : Finset.Ioc x (2*x) ⊆ Finset.Ioc 0 (2*x₀) := by
      intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    have hsum : (∑ m ∈ Finset.Ioc x (2*x), shifted c m) ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => shifted_nonneg c hc0 m)
    have hEx : E ≤ (A*D+E)*(x:ℝ) := by
      calc
        E ≤ A*D+E := by linarith
        _ = (A*D+E)*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hxR (by linarith)
    exact hsum.trans (hEx.trans (by
      calc
        _ = (A*D+E)*(x:ℝ)*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)))

#print axioms local_factor_le_exp
#print axioms sieve_product_le_mertens
#print axioms prefix_of_dyadic
#print axioms shifted_mean_from_sieve
end
end ESCShiftedSieveBridge
