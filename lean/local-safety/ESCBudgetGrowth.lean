import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

open Filter Asymptotics
open scoped Topology BigOperators
noncomputable section
namespace ESCBudgetGrowth

theorem eventually_pow_absorbed (A β δ : ℝ) (hβ : β < 1) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, A * L^β ≤ δ * L := by
  have ht := tendsto_rpow_atTop (show 0 < 1-β by linarith)
  filter_upwards [ht.eventually (eventually_ge_atTop (A/δ)), eventually_ge_atTop (1:ℝ)]
    with L hL h1
  have hL' : A ≤ δ * L^(1-β) := by
    have hh := (div_le_iff₀ hδ).mp hL
    simpa [mul_comm] using hh
  calc
    _ ≤ (δ * L^(1-β)) * L^β := mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg (by linarith) _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]

theorem log_poly_eventually :
    ∀ᶠ L : ℝ in atTop, 1600000 * L^2 ≤ Real.exp (L/8) := by
  have ho := (isLittleO_rpow_exp_pos_mul_atTop (2 : ℝ)
    (show 0 < (1/8:ℝ) by norm_num)).const_mul_left (1600000 : ℝ)
  filter_upwards [ho.def (show (0:ℝ)<1 by norm_num)] with L hL
  change ‖1600000 * L^(2:ℝ)‖ ≤ 1 * ‖Real.exp ((1/8)*L)‖ at hL
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] at hL
  calc
    _ ≤ Real.exp ((1/8)*L) := hL
    _ = _ := congrArg Real.exp (by ring)

def apError (X M B : ℝ) (k : ℕ) : ℝ :=
  100000 * M * B^k / Real.sqrt X * (1 + Real.log (2*X*M*B^k))^2

private theorem approx_at_most_quarter (H : ℝ) (hH : 1 ≤ H) :
    (1+Real.exp (-10*H))*Real.exp (-10*H) ≤ Real.exp (-4*H)/4 := by
  have h0 : Real.exp (-10*H) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have he8 : (8:ℝ) ≤ Real.exp (6*H) := by
    have h3 : (8:ℝ) ≤ (Real.exp 1)^3 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ (2:ℝ) by norm_num) he 3
      norm_num at hh ⊢; exact hh
    rw [← Real.exp_nat_mul] at h3
    exact h3.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
  have hinv : Real.exp (-6*H) ≤ (1:ℝ)/8 := by
    rw [show -6*H = -(6*H) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he8
  calc
    _ ≤ 2 * Real.exp (-10*H) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = 2 * (Real.exp (-4*H) * Real.exp (-6*H)) := by
      rw [← Real.exp_add]; congr 2; ring
    _ ≤ 2 * (Real.exp (-4*H) * (1/8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- Exact v3 AP error and coefficient norm budget. -/
theorem margin_eventually (A β : ℝ) (hβ : β < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (H M B W : ℝ) (k : ℕ),
      1 ≤ H → 1 ≤ M → 1 ≤ B → 0 ≤ W →
      H ≤ A*L^β → Real.log M + k*Real.log B ≤ A*L^β →
      W ≤ Real.exp (A*L^β) →
      (1+Real.exp (-10*H))*Real.exp (-10*H) + W*apError (Real.exp L) M B k
        ≤ Real.exp (-4*H)/2 := by
  filter_upwards [eventually_pow_absorbed A β (1/128) hβ (by norm_num),
     log_poly_eventually, eventually_ge_atTop (8:ℝ)] with L hsmall hpoly hL
  intro H M B W k hH hM hB hW hHlarge hT hWlarge
  let T : ℝ := Real.log M + k*Real.log B
  have hTsmall : T ≤ L/128 := by dsimp [T]; linarith
  have hHsmall : H ≤ L/128 := by linarith
  have hWsmall : W ≤ Real.exp (L/128) :=
    hWlarge.trans (Real.exp_le_exp.mpr (by linarith))
  have hM0 : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have hMB : M * B^k = Real.exp T := by
    dsimp [T]
    rw [Real.exp_add, Real.exp_log hM0, Real.exp_nat_mul, Real.exp_log hB0]
  have hlog : Real.log (2*Real.exp L*M*B^k) = Real.log 2+L+T := by
    rw [show 2*Real.exp L*M*B^k = (2*Real.exp L)*(M*B^k) by ring, hMB,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_exp]
  have hlog0 : 0 ≤ Real.log (2*Real.exp L*M*B^k) := by
    rw [hlog]
    dsimp [T]
    have := Real.log_nonneg hM
    have := Real.log_nonneg hB
    have := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
    positivity
  have hlogb : 1+Real.log (2*Real.exp L*M*B^k) ≤ 4*L := by
    rw [hlog]
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hsquare : (1+Real.log (2*Real.exp L*M*B^k))^2 ≤ 16*L^2 := by
    calc
      _ ≤ (4*L)^2 := pow_le_pow_left₀ (by linarith) hlogb 2
      _ = _ := by ring
  have hE : apError (Real.exp L) M B k ≤ Real.exp (T - L/2 + L/8) := by
    unfold apError
    rw [show 100000*M*B^k = 100000*(M*B^k) by ring, hMB, ← Real.exp_half,
      mul_div_assoc, ← Real.exp_sub]
    calc
      _ ≤ Real.exp (T-L/2)*(1600000*L^2) := by
        convert mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsquare (show (0:ℝ)≤100000 by norm_num))
          (Real.exp_nonneg (T-L/2)) using 1 <;> ring
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
  have hWE : W * apError (Real.exp L) M B k ≤ Real.exp (-L/4) := by
    calc
      _ ≤ Real.exp (L/128) * Real.exp (T-L/2+L/8) :=
        mul_le_mul hWsmall hE (by unfold apError; positivity) (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have h4 : (4:ℝ) ≤ Real.exp (L/4-4*H) := by
    have hLbig : 128 ≤ L := by linarith
    calc
      _ ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hWE' : W * apError (Real.exp L) M B k ≤ Real.exp (-4*H)/4 := by
    refine hWE.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<4)).2 ?_)
    calc
      _ ≤ Real.exp (-L/4)*Real.exp (L/4-4*H) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith [approx_at_most_quarter H hH]

/-- Exact v3 final scalar comparison at exponent γ. -/
theorem main_eventually (A γ : ℝ) (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (H M φ Y : ℝ), H ≤ A*L^γ → Real.log M ≤ A*L^γ →
      0 < M → 0 ≤ φ → φ ≤ M → Real.exp L/2 ≤ Y →
      (Real.exp L * Real.exp (-C*L^γ)) * ((16*φ/Y)*L)
        ≤ Real.exp (-4*H)/2 := by
  have hlog := (isLittleO_log_rpow_atTop hγ).def (show (0:ℝ)<1 by norm_num)
  have hpow := (tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (Real.log 64))
  refine ⟨5*A+2, by linarith, ?_⟩
  filter_upwards [hlog, hpow, eventually_ge_atTop (1:ℝ)] with L hl hp hL
  intro H M φ Y hH hM hM0 hφ hφM hY
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := (half_pos (Real.exp_pos _)).trans_le hY
  have hlogL : Real.log L ≤ L^γ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] using hl
  have hratio : Real.exp L/Y ≤ 2 := (div_le_iff₀ hY0).2 (by linarith)
  have hφM' : φ ≤ Real.exp (Real.log M) := by simpa [Real.exp_log hM0] using hφM
  have hcompare : Real.log 64 + Real.log L + Real.log M - (5*A+2)*L^γ ≤ -4*H := by
    linarith only [hH,hM,hlogL,hp]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  calc
    _ = (Real.exp L/Y) * (32 * φ * L * Real.exp (-(5*A+2)*L^γ)) := by ring
    _ ≤ 2 * (32 * φ * L * Real.exp (-(5*A+2)*L^γ)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ 64 * Real.exp (Real.log M) * L * Real.exp (-(5*A+2)*L^γ) := by
      have hh := mul_le_mul_of_nonneg_right hφM' (show 0 ≤ 64*L*Real.exp (-(5*A+2)*L^γ) by positivity)
      convert hh using 1 <;> ring
    _ = Real.exp (Real.log 64 + Real.log L + Real.log M -(5*A+2)*L^γ) := by
      rw [show Real.log 64 + Real.log L + Real.log M -(5*A+2)*L^γ =
        Real.log 64 + Real.log L + Real.log M + (-(5*A+2)*L^γ) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<64), Real.exp_log hL0]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hcompare

#print axioms margin_eventually
#print axioms main_eventually
end ESCBudgetGrowth
