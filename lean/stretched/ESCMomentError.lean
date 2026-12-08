import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace ESCMoment

def primeClass (X Q a : ℕ) : Finset ℕ :=
  (Finset.Ioc (X/2) X).filter (fun p => p.Prime ∧ p % Q = a)

def tentSum (tent : ℝ → ℝ → ℝ) (X Y Q a : ℕ) : ℝ :=
  ∑ p ∈ primeClass X Q a, Real.log (p:ℝ) * tent (Y:ℝ) (p:ℝ)/(Y:ℝ)

theorem tent_rounding (tent : ℝ → ℝ → ℝ) (X Q a : ℕ) (hX : 576 ≤ X)
    (h0 : ∀ p : ℕ, 0 ≤ tent (4*(X/4):ℕ) p)
    (h1 : ∀ p : ℕ, tent (4*(X/4):ℕ) p ≤ (4*(X/4):ℕ))
    (hsupp : ∀ p : ℕ, 4*(X/4) < p → tent (4*(X/4):ℕ) p = 0) :
    |tentSum tent X (4*(X/4)) Q a - tentSum tent (4*(X/4)) (4*(X/4)) Q a|
      ≤ Real.log (X:ℝ) := by
  classical
  let Y := 4*(X/4)
  have hYX : Y ≤ X := by dsimp [Y]; omega
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by dsimp [Y]; omega)
  let U := (primeClass X Q a).filter (fun p => p ≤ Y)
  let V := primeClass Y Q a
  let w (p : ℕ) := Real.log (p:ℝ)*tent (Y:ℝ) (p:ℝ)/(Y:ℝ)
  have huv : U ⊆ V := by
    intro p hp
    simp only [U, V, primeClass, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨lt_of_le_of_lt (Nat.div_le_div_right hYX) hp.1.1.1,hp.2⟩,hp.1.2⟩
  have hdiff : V \ U ⊆ Finset.Ioc (Y/2) (X/2) := by
    intro p hp
    have hp0 := (Finset.mem_sdiff.mp hp).1
    have hpu := (Finset.mem_sdiff.mp hp).2
    simp only [V, primeClass, Finset.mem_filter, Finset.mem_Ioc] at hp0
    refine Finset.mem_Ioc.mpr ⟨hp0.1.1, ?_⟩
    by_contra! hn
    apply hpu
    simp only [U, primeClass, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨⟨hn,hp0.1.2.trans hYX⟩,hp0.2⟩,hp0.1.2⟩
  have hcard : (V \ U).card ≤ 1 := by
    refine (Finset.card_le_card hdiff).trans ?_
    rw [Nat.card_Ioc]
    dsimp [Y]
    omega
  have hw (p : ℕ) (hp : p ∈ V \ U) : 0 ≤ w p ∧ w p ≤ Real.log (X:ℝ) := by
    have hv := (Finset.mem_sdiff.mp hp).1
    simp only [V, primeClass, Finset.mem_filter, Finset.mem_Ioc] at hv
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := hv.2.1.two_le; omega)
    have hpx : (p:ℝ) ≤ X := by exact_mod_cast hv.1.2.trans hYX
    have hl : Real.log (p:ℝ) ≤ Real.log (X:ℝ) := Real.log_le_log (by linarith) hpx
    have hn : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp1
    refine ⟨div_nonneg (mul_nonneg hn (h0 p)) hY0.le, ?_⟩
    refine le_trans ?_ hl
    apply (div_le_iff₀ hY0).2
    exact mul_le_mul_of_nonneg_left (h1 p) hn
  have hXeq : tentSum tent X Y Q a = ∑ p ∈ U,w p := by
    unfold tentSum U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ≤ Y
    · simp [hp,w]
    · have ht : tent (Y:ℝ) (p:ℝ) = 0 := hsupp p (Nat.lt_of_not_ge hp)
      simp [hp,w,ht]
  have hYeq : tentSum tent Y Y Q a = ∑ p ∈ V,w p := rfl
  have hsplit := Finset.sum_sdiff (f := w) huv
  have hsum0 : 0 ≤ ∑ p ∈ V \ U,w p := Finset.sum_nonneg fun p hp => (hw p hp).1
  have hsum : ∑ p ∈ V \ U,w p ≤ Real.log (X:ℝ) := by
    refine (Finset.sum_le_sum (fun p hp => (hw p hp).2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast (show 1≤X by omega)))
      (by exact_mod_cast hcard)
  change |tentSum tent X Y Q a - tentSum tent Y Y Q a| ≤ _
  rw [hXeq,hYeq,← hsplit,show (∑ p ∈ U,w p)-((∑ p ∈ V \ U,w p)+(∑ p ∈ U,w p)) =
    -(∑ p ∈ V \ U,w p) by ring,abs_neg,abs_of_nonneg hsum0]
  exact hsum

/-- Summing AP errors against signed coefficients of modulus at most one. -/
theorem weighted_error {R : Type*} [Fintype R] (f A : R → ℝ) (a err : ℝ)
    (hf : ∀ r, |f r| ≤ 1) (hA : ∀ r, |A r-a| ≤ err) (he : 0 ≤ err) :
    |(∑ r, A r*f r) - a*(∑ r, f r)| ≤ (Fintype.card R:ℝ)*err := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r : R, err := by
      apply Finset.sum_le_sum
      intro r _
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul (hA r) (hf r) (abs_nonneg _) he).trans_eq (mul_one _)
    _ = _ := by simp

/-- v3's quantitative envelope, including a rounding cost of log X per class. -/
theorem numerical_error (X Y Q U : ℝ)
    (hX : 1 ≤ X) (hY : X/2 ≤ Y) (hYX : Y ≤ X)
    (hY1 : 1 ≤ Y) (hQ : 1 ≤ Q) (hQU : Q ≤ U) :
    16*Q/Y * (800*Real.sqrt Y*(Real.log (Y*Q))^2 + Real.log X) ≤
      100000*U/Real.sqrt X*(1+Real.log (2*X*U))^2 := by
  let L := 1+Real.log (2*X*U)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hU1 : 1 ≤ U := hQ.trans hQU
  have hU : 0 ≤ U := by linarith
  have hYQ : 1 ≤ Y*Q := one_le_mul_of_one_le_of_one_le hY1 hQ
  have hL0 : 1 ≤ L := by
    have hi : X ≤ 2*X*U := by nlinarith [mul_nonneg hX0.le (sub_nonneg.mpr hU1)]
    exact le_add_of_nonneg_right (Real.log_nonneg (hX.trans hi))
  have hv : Y*Q ≤ 2*X*U := by
    have hh := mul_le_mul hYX hQU (by linarith : 0 ≤ Q) hX0.le
    nlinarith [mul_nonneg hX0.le hU]
  have hlog1 : Real.log (Y*Q) ≤ L := by
    have hh := Real.log_le_log (by positivity : 0 < Y*Q) hv
    dsimp [L]; linarith
  have hlog2 : Real.log X ≤ L := by
    have hi : X ≤ 2*X*U := by nlinarith [mul_nonneg hX0.le (sub_nonneg.mpr hU1)]
    have hh := Real.log_le_log hX0 hi
    dsimp [L]; linarith
  have hs1 : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  have hLL : L ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL0) (show 0 ≤ L by linarith)]
  have hpar : 800*Real.sqrt Y*(Real.log (Y*Q))^2 + Real.log X ≤ 801*Real.sqrt X*L^2 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYX) (by norm_num : (0:ℝ)≤800))
      (pow_le_pow_left₀ (Real.log_nonneg hYQ) hlog1 2) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hs1 (sq_nonneg L)
    linarith only [h1,h2,hLL,hlog2]
  have hratio : 16*Q/Y ≤ 32*U/X := by
    apply (div_le_div_iff₀ hY0 hX0).2
    have hh := mul_le_mul_of_nonneg_right hQU hX0.le
    have hh2 := mul_le_mul_of_nonneg_left hY hU
    linarith
  have hpart0 : 0 ≤ 800*Real.sqrt Y*(Real.log (Y*Q))^2 + Real.log X :=
    add_nonneg (by positivity) (Real.log_nonneg hX)
  calc
    _ ≤ (32*U/X)*(801*Real.sqrt X*L^2) :=
      mul_le_mul hratio hpar hpart0 (by positivity)
    _ = 25632*U/Real.sqrt X*L^2 := by
      have hsq := Real.sq_sqrt hX0.le
      have hsn := (Real.sqrt_pos.mpr hX0).ne'
      field_simp [hX0.ne',hsn]
      nlinarith only [hsq]
    _ ≤ _ := by
      change (25632*U/Real.sqrt X)*L^2 ≤ (100000*U/Real.sqrt X)*L^2
      gcongr
      norm_num

#print axioms tent_rounding
#print axioms weighted_error
#print axioms numerical_error
end ESCMoment
