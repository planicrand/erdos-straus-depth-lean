import QuarterBarrier.Manuscript.Sieve
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators
open Filter

namespace QuarterBarrier.Manuscript.ResidueSample
noncomputable section

/-- A simple lower bound for the size of the unit group, ignoring prime powers
and bounding each odd factor via p ≤ (p-1)^2. -/
theorem primorial_le_twice_unit_card_squared (B : ℕ) :
    primorial B ≤ 2 * (Fintype.card (G B))^2 := by
  classical
  let M := primorial B
  let S := M.primeFactors
  have hM : M ∣ witnessLevel B := Nat.primorial_dvd_lcmUpto B
  have hcard : M.totient ≤ Fintype.card (G B) := by
    rw [ZMod.card_units_eq_totient]
    exact Nat.le_of_dvd (Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (NeZero.ne (witnessLevel B)))) (Nat.totient_dvd_of_dvd hM)
  have he : M = ∏ p ∈ S, p := (Nat.prod_primeFactors_of_squarefree
    (squarefree_primorial B)).symm
  have ht : M.totient = ∏ p ∈ S, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, ← he, Nat.div_self (primorial_pos B),one_mul]
  refine le_trans (b := 2*M.totient^2) ?_ (by gcongr)
  change M ≤ 2*M.totient^2
  rw [ht,← Finset.prod_pow]
  nth_rw 1 [he]
  have hp (p : ℕ) (h : p ∈ S.erase 2) : p ≤ (p-1)^2 := by
    have h₁ := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2
    have h₂ := (Finset.mem_erase.mp h).1
    have h₃ := h₁.two_le
    have h₄ : 2 ≤ p-1 := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  by_cases h₂ : 2 ∈ S
  · rw [← Finset.mul_prod_erase _ _ h₂,← Finset.mul_prod_erase _ _ h₂]
    norm_num
    exact Finset.prod_le_prod' hp
  · have he₂ : S.erase 2 = S := Finset.erase_eq_of_notMem h₂
    refine le_trans (Finset.prod_le_prod' (s := S) fun p h => hp p (he₂.symm ▸ h)) ?_
    omega

#print axioms primorial_le_twice_unit_card_squared

private theorem pow_ratio_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (t^a)/t) atTop atTop := by
  refine ((tendsto_exp_div_rpow_atTop (1/a)).comp (tendsto_rpow_atTop ha)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change Real.exp (t^a)/(t^a)^(1/a) = _
  rw [← Real.rpow_mul ht.le,show a*(1/a)=1 by field_simp,Real.rpow_one]

private theorem n_floor_bounds :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧
      let n := ⌊X/Real.log X⌋₊
      Real.exp (Real.log X/2) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X := by
  have hl := Real.tendsto_log_atTop
  have hj : Tendsto (fun X : ℝ => Real.log X/2) atTop atTop := by
    simpa [div_eq_mul_inv] using hl.atTop_mul_const (by norm_num : 0 < (2:ℝ)⁻¹)
  have he := ((tendsto_exp_div_rpow_atTop 1).comp hj).eventually_ge_atTop 4
  filter_upwards [he,hl.eventually_ge_atTop 1,eventually_ge_atTop (2:ℝ)] with X h hx hX
  have hp : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  change 4 ≤ Real.exp (Real.log X/2) / (Real.log X/2)^ (1:ℝ) at h
  rw [Real.rpow_one] at h
  have hh := (le_div_iff₀ (show 0 < Real.log X/2 by positivity)).mp h
  have hE : 1 ≤ Real.exp (Real.log X/2) := Real.one_le_exp (by positivity)
  have hsq : Real.exp (Real.log X/2)*Real.exp (Real.log X/2)=X := by
    rw [← Real.exp_add,add_halves,Real.exp_log hx']
  have hf := Nat.lt_floor_add_one (X/Real.log X)
  have h₁ : 2*Real.exp (Real.log X/2) ≤ X/Real.log X := by
    apply (le_div_iff₀ hp).mpr
    nlinarith
  have h₂ : ((⌊X/Real.log X⌋₊ : ℕ):ℝ) ≤ X := (Nat.floor_le (by positivity)).trans
    ((div_le_iff₀ hp).mpr (by nlinarith))
  exact ⟨hX,by linarith,h₂⟩

/-- Cutoff, collision, bias and frequency estimates for the regime
1/4 < α < 1/3. All logarithms use the same real parameter X. -/
theorem cubic_scalar_budgets {α c C ε : ℝ} (ha : 1/4 < α) (ha' : α < 1/3)
    (hc : 0 < c) (hC : 0 < C) (he : 0 < ε) (B₀ : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      let B := cubeCutoff X α
      let n := ⌊X/Real.log X⌋₊
      2 ≤ X ∧ B₀ ≤ B ∧ 0 < n ∧
      4*(n:ℝ)^2 ≤ Fintype.card (G B) ∧
      (n:ℝ)*Real.exp (-c*(logB B)^4) ≤ 1 ∧
      12*Real.sqrt n ≤ ε*n*Real.exp (-C*(logB B)^3) := by
  let l := fun X : ℝ => Real.log X
  let v := fun X => (l X)^α
  let b := fun X => cubeCutoff X α
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop
  have hv : Tendsto v atTop atTop := (tendsto_rpow_atTop (by linarith : 0 < α)).comp hl
  have hve : Tendsto (fun X => Real.exp (v X)) atTop atTop := Real.tendsto_exp_atTop.comp hv
  have hba : Tendsto b atTop atTop := tendsto_atTop.2 fun D =>
    (hve.eventually_ge_atTop (D:ℝ)).mono fun _ h => Nat.le_floor h
  have hpr : ∀ᶠ B : ℕ in atTop, (B:ℝ)/2 ≤ Real.log (primorial B) := by
    have ht := (tendsto_order.1 Nat.tendsto_log_primorial_div_atTop).1 (1/2) (by norm_num)
    filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with B hb hB
    have h := (le_div_iff₀ (by exact_mod_cast hB : (0:ℝ)<B)).mp hb.le
    linarith
  have hbig := ((pow_ratio_atTop (by linarith : 0 < α)).comp hl).eventually_ge_atTop 32
  have h4 := ((tendsto_rpow_atTop (by linarith : 0 < 4*α-1)).comp hl).eventually_ge_atTop (16/c)
  have h3 := ((tendsto_rpow_atTop (by linarith : 0 < 1-3*α)).comp hl).eventually_ge_atTop (8*C)
  have hexp : Tendsto (fun X : ℝ => Real.exp (l X/8)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (by
      simpa [div_eq_mul_inv] using hl.atTop_mul_const (by norm_num : 0 < (8:ℝ)⁻¹))
  filter_upwards [n_floor_bounds,hba.eventually_ge_atTop (max B₀ 1),hba.eventually hpr,
    hv.eventually_ge_atTop (2*Real.log 2),hl.eventually_ge_atTop (max 1 (Real.log 32)),
    hbig,h4,h3,hexp.eventually_ge_atTop (12/ε)] with X hn hB hp hV hL hbig h4 h3 hε
  let B := b X
  let n := ⌊X/l X⌋₊
  have hX : 0 < X := by linarith [hn.1]
  have hl₁ : 1 ≤ l X := (le_max_left _ _).trans hL
  have hl₀ : 0 < l X := by linarith
  have hv₀ : 0 ≤ v X := by positivity
  have hb₁ : (1:ℝ) ≤ B := by exact_mod_cast (le_max_right B₀ 1).trans hB
  have hb₀ : 0 < (B:ℝ) := by linarith
  have hf : Real.exp (v X) < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : logB B ≤ v X := by
    exact (Real.log_le_log hb₀ (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hd : v X/2 ≤ logB B := by
    have h := Real.log_le_log (Real.exp_pos _) (hf.le.trans (show (B:ℝ)+1 ≤ 2*B by linarith))
    rw [Real.log_exp,Real.log_mul (by norm_num : (2:ℝ)≠0) hb₀.ne'] at h
    unfold logB
    linarith
  have hn₀ : 0 < n := by
    have h := (Real.exp_pos _).trans_le hn.2.1
    exact_mod_cast h
  refine ⟨hn.1,(le_max_left B₀ 1).trans hB,hn₀,?_,?_,?_⟩
  · change 32 ≤ Real.exp (v X)/l X at hbig
    have h₁ := (le_div_iff₀ hl₀).mp hbig
    have h₂ : 8*l X ≤ Real.log (primorial B) := by
      change (B:ℝ)/2 ≤ _ at hp
      linarith
    have hhlog : Real.log (32*X^4) ≤ Real.log (primorial B) := by
      rw [Real.log_mul (by norm_num : (32:ℝ)≠0) (pow_ne_zero _ hX.ne'), Real.log_pow]
      change Real.log 32 + (4:ℝ)*l X ≤ _
      linarith [(le_max_right 1 (Real.log 32)).trans hL]
    have hh := (Real.log_le_log_iff (by positivity) (by exact_mod_cast primorial_pos B)).mp hhlog
    have hg : (primorial B:ℝ) ≤ 2*(Fintype.card (G B):ℝ)^2 := by
      exact_mod_cast primorial_le_twice_unit_card_squared B
    have h₃ : (4*X^2)^2 ≤ (Fintype.card (G B):ℝ)^2 := by
      linarith [show (4*X^2)^2 = (32*X^4)/2 by ring]
    exact (by gcongr; exact hn.2.2 : 4*(n:ℝ)^2 ≤ 4*X^2).trans
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h₃)
  · change 16/c ≤ (l X)^(4*α-1) at h4
    have hpow : (v X)^4 = (l X)^(4*α-1)*l X := by
      conv_rhs => rhs; rw [← Real.rpow_one (l X)]
      rw [← Real.rpow_add hl₀,show 4*α-1+1 = α*4 by ring,Real.rpow_mul hl₀.le]
      norm_num [v]
    have hlower := mul_le_mul_of_nonneg_right h4 hl₀.le
    have h4₂ := pow_le_pow_left₀ (by positivity : 0 ≤ v X/2) hd 4
    have h₁ : l X ≤ c*(logB B)^4 := by
      rw [← hpow] at hlower
      have h := mul_le_mul_of_nonneg_left hlower hc.le
      rw [show c*(16/c*l X)=16*l X by field_simp] at h
      have h' := mul_le_mul_of_nonneg_left h4₂ hc.le
      rw [div_pow] at h'
      norm_num at h'
      linarith
    have h₂ : Real.exp (-c*(logB B)^4) ≤ Real.exp (-l X) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ X*Real.exp (-l X) := mul_le_mul hn.2.2 h₂ (Real.exp_pos _).le hX.le
      _ = 1 := by rw [Real.exp_neg,show Real.exp (l X)=X from Real.exp_log hX,mul_inv_cancel₀ hX.ne']
  · change 8*C ≤ (l X)^(1-3*α) at h3
    have hpow : (v X)^3*(l X)^(1-3*α) = l X := by
      change ((l X)^α)^3*(l X)^(1-3*α) = _
      rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hl₀.le,← Real.rpow_add hl₀]
      rw [show α*(↑(3:ℕ):ℝ)+(1-3*α)=1 by norm_num; ring,Real.rpow_one]
    have h₁ : C*(logB B)^3 ≤ l X/8 := by
      have h := mul_le_mul_of_nonneg_left h3 (pow_nonneg hv₀ 3)
      rw [hpow] at h
      have h' := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hb₁) hu 3) hC.le
      change C*Real.log (B:ℝ)^3 ≤ l X/8
      linarith
    have h₂ : Real.exp (l X/4) ≤ Real.sqrt (n:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two,← Real.exp_add,show l X/4+l X/4=l X/2 by ring]
      exact hn.2.1
    have h₃ : 12 ≤ ε*Real.sqrt (n:ℝ)*Real.exp (-C*(logB B)^3) := by
      have ha := (div_le_iff₀ he).mp hε
      rw [mul_comm] at ha
      refine ha.trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ he.le
      calc
        _ ≤ Real.exp (l X/4 - C*(logB B)^3) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (l X/4)*Real.exp (-C*(logB B)^3) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg (n:ℝ))
    calc
      _ ≤ (ε * Real.sqrt (n:ℝ) * Real.exp (-C*(logB B)^3))*Real.sqrt n := h
      _ = _ := by rw [mul_right_comm (ε*Real.sqrt (n:ℝ)),mul_assoc ε,← sq,
        Real.sq_sqrt (Nat.cast_nonneg n)]

#print axioms cubic_scalar_budgets

end
end QuarterBarrier.Manuscript.ResidueSample
