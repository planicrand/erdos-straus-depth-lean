import QuarterBarrier.V06Wave5FiberLoads

/-! Logarithmic scale comparisons for the §4 dyadic witness decomposition.
The rounded cutoff and the final partial progression are both retained. -/
open Filter
namespace QuarterBarrier.Manuscript.LowerCRT.FiberLoads
noncomputable section
set_option maxHeartbeats 800000

private lemma prelim {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ B : ℕ in atTop, 2 ≤ logB B ∧ 10000 ≤ (logB B)^ρ ∧
      Real.log ⌈(logB B)^D⌉₊ ≤ (logB B)^ρ/200 ∧
      250*K*(Real.log (logB B))^2 ≤ (logB B)^ρ := by
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : 0 < 200*((D:ℝ)+1) := by positivity
  filter_upwards [hl.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hρ).comp hl).eventually_ge_atTop 10000,
    hl.eventually ((isLittleO_log_rpow_atTop hρ).bound (inv_pos.mpr hc)),
    hl.eventually ((isLittleO_log_rpow_rpow_atTop 2 hρ).bound
      (by positivity : 0 < (250*K)⁻¹))] with B hL hll hbig h₁ h₂
  let L := logB B
  have hp : 0 < L := by unfold L; linarith
  have hu : 1 ≤ L := by unfold L; linarith
  change 1 ≤ Real.log L at hll
  change ‖Real.log L‖ ≤ _ * ‖L^ρ‖ at h₁
  change ‖Real.log L ^ (2:ℝ)‖ ≤ _ * ‖L^ρ‖ at h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu),
    abs_of_nonneg (Real.rpow_nonneg hp.le _), ← div_eq_inv_mul, le_div_iff₀ hc] at h₁
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hp.le _),← div_eq_inv_mul,le_div_iff₀ (by positivity)] at h₂
  refine ⟨hL,hbig,?_,by simpa only [L,mul_comm] using h₂⟩
  have he : (⌈L^D⌉₊ : ℝ) ≤ 2*L^D :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^D)).le.trans (by linarith [show 1 ≤ L^D from one_le_pow₀ hu])
  have hh := Real.log_le_log (lt_of_lt_of_le (by positivity : 0 < L^D) (Nat.le_ceil _)) he
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  change Real.log ⌈L^D⌉₊ ≤ L^ρ/200
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private lemma N_log {N : ℕ} {Z : ℝ} (hN : ⌊Real.exp Z⌋₊ < 32*N^3) :
    Z ≤ 31+3*Real.log N := by
  have hn : 0 < N := Nat.pos_iff_ne_zero.mpr (by intro e; simp [e] at hN)
  have hu := (Nat.floor_lt (Real.exp_pos Z).le).mp hN
  push_cast at hu
  have hx := Real.log_le_log (Real.exp_pos _) hu.le
  rw [Real.log_exp,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hx
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

/-- Every contributing dyadic block can use the quotient progression
and the affine sieve, uniformly in q, s and the fixed coordinates. -/
theorem local_scales {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ B : ℕ in atTop, ∀ y : ℕ, (logB B)^3 ≤ (y:ℝ) → (y:ℝ) ≤ (logB B)^5 →
    ∀ N s q : ℕ, ⌊Real.exp ((logB B)^ρ)⌋₊ < 32*N^3 →
    0 < s → (s:ℝ) ≤ Real.exp ((logB B)^ρ/10) → 0 < q → q ≤ ⌈(logB B)^D⌉₊ →
    (s*q)^3 ≤ N ∧ 64 ≤ N ∧ K*logB y*(1+Real.log (logB y)) ≤ logB (N/(s*q)+1) := by
  filter_upwards [prelim hρ D K hK] with B h y hy hy' N s q hN hs hs' hq hq'
  obtain ⟨hL,hZ,hQ,hK'⟩ := h
  have hN' := N_log hN
  have hn : 0 < N := Nat.pos_iff_ne_zero.mpr (by intro e; simp [e] at hN)
  have hsq : Real.log ((s*q:ℕ):ℝ) ≤ (logB B)^ρ/10 + (logB B)^ρ/200 := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    exact add_le_add ((Real.log_le_iff_le_exp (by positivity)).mpr hs')
      ((Real.log_le_log (by positivity) (by exact_mod_cast hq' : (q:ℝ) ≤ ⌈(logB B)^D⌉₊)).trans hQ)
  refine ⟨?_,?_,?_⟩
  · have : ((s*q:ℕ):ℝ)^3 ≤ (N:ℝ) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
      linarith
    exact_mod_cast this
  · have : (64:ℝ) ≤ N := by
      rw [← Real.log_le_log_iff (by norm_num) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]
    exact_mod_cast this
  let U := N/(s*q)+1
  have hu : N ≤ (s*q)*U := by
    unfold U
    rw [Nat.mul_add,mul_one]
    have := Nat.div_add_mod N (s*q)
    have := Nat.mod_lt N (show 0 < s*q by positivity)
    omega
  have hu0 : 0 < U := Nat.succ_pos _
  have hu' := Real.log_le_log (by positivity : 0 < (N:ℝ))
    (by exact_mod_cast hu : (N:ℝ) ≤ ((s*q:ℕ):ℝ)*U)
  rw [Real.log_mul (by positivity) (by positivity)] at hu'
  have hx : 1 < (y:ℝ) := lt_of_lt_of_le
    (one_lt_pow₀ (by linarith : 1 < logB B) (by decide : 3 ≠ 0)) hy
  have hlog : 0 < logB y := Real.log_pos hx
  have he := Real.log_le_log (by linarith : 0 < (y:ℝ)) hy'
  rw [Real.log_pow,Nat.cast_ofNat] at he
  change logB y ≤ 5*Real.log (logB B) at he
  calc
    _ ≤ K*logB y*logB y := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos hlog]) (by positivity)
    _ ≤ K*(5*Real.log (logB B))^2 := by rw [mul_assoc,←sq]; gcongr
    _ ≤ logB U := by change _ ≤ Real.log U; linarith only [hK',hZ,hu',hsq,hN']

#print axioms local_scales
end
end QuarterBarrier.Manuscript.LowerCRT.FiberLoads
