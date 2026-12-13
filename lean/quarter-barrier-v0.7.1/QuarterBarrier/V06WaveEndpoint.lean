import QuarterBarrier.Manuscript.PrimeDistributionClosure
import Mathlib.NumberTheory.Chebyshev
import QuarterBarrier.V06EndpointTransfer

open scoped BigOperators Topology
open Filter Finset ArithmeticFunction
namespace QuarterBarrier.Manuscript
noncomputable section
set_option maxHeartbeats 1200000

/-- Smoothed principal sum at modulus one, in the relative accuracy
needed for finite differencing. -/
private theorem ep_ramp_one (hs : SmoothedPrimeAPInput) :
    ∀ᶠ x : ℕ in atTop,
    |apRamp 1 1 x - ((x:ℝ)^2)/(2*((1:ℕ).totient:ℝ))| ≤
      (x:ℝ)^2/(100*((1:ℕ).totient:ℝ)) := by
  obtain ⟨C,hC,h⟩ := hs
  have hsmall : Tendsto (fun B : ℝ => Real.log B ^ (2:ℕ) / B^(1/2:ℝ)) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    simpa only [show (2:ℝ) = (2:ℕ) from by norm_num, Real.rpow_natCast] using h'
  filter_upwards [eventually_ge_atTop (144:ℕ),
    (hsmall.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const
      (by positivity : (0:ℝ) < (100*C)⁻¹)] with x hx hs'
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  apply (h 1 1 x (by decide) (by decide) hx).trans
  change Real.log (x:ℝ)^2 / (x:ℝ)^(1/2:ℝ) ≤ (100*C)⁻¹ at hs'
  rw [← Real.sqrt_eq_rpow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)] at hs'
  have ht := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (x:ℝ)*Real.sqrt x by positivity)
  norm_num
  linarith only [ht,congrArg (fun y => (x:ℝ)*y) (Real.sq_sqrt hx0.le)]

private theorem ep_growth :
    ∀ᶠ X : ℝ in atTop, 128 * Real.log X ≤ X ∧
      32 * Real.log X ≤ Real.exp ((Real.log X)^(3/4:ℝ)) := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/128)
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).bound
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually ht,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop (2*Real.log 32),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)]
    with X ha hb hc hl hx
  change ‖Real.log X‖ ≤ (1/128:ℝ)*‖X‖ at ha
  change ‖Real.log (Real.log X)‖ ≤ (1/2:ℝ)*‖(Real.log X)^(3/4:ℝ)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hx,abs_of_pos hl] at ha
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (Real.log X)^(3/4:ℝ))] at hb
  change 2*Real.log 32 ≤ (Real.log X)^(3/4:ℝ) at hc
  refine ⟨by linarith only [ha],(Real.log_le_iff_le_exp (by positivity)).mp ?_⟩
  rw [Real.log_mul (by norm_num) hl.ne']
  linarith only [hb,hc,le_abs_self (Real.log (Real.log X))]

/-- No additional PNT required: three ramps at 2h,3h,4h give a dyadic
prime count after losing at most two integers to the left-end rounding. -/
theorem interval_prime_lower_from_ramps (hs : SmoothedPrimeAPInput) :
    ∀ᶠ X : ℝ in atTop,
      X * Real.exp (-(Real.log X)^(3/4:ℝ)) ≤ ((intervalPrimes X false).card : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ep_ramp_one hs)
  have ht : Tendsto (fun X : ℝ => ⌊X/4⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<4))
  filter_upwards [ep_growth,ht.eventually_ge_atTop N,ht.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,eventually_ge_atTop (16:ℝ)]
    with X hX hn hp hlog hx
  let h := ⌊X/4⌋₊
  let S := (Ico (2*h) (4*h)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD 1])
  have hlow : (h:ℝ)/2 ≤ ∑ q ∈ S, Real.log (q:ℝ) := by
    have hh := ap_log_mass_from_three_ramps (m:=1) (r:=1) (h:=h) (by decide) hp (by
      intro k hk
      have hk' : 1 ≤ k := by simp at hk; omega
      exact hN _ (hn.trans (Nat.le_mul_of_pos_left h hk')))
    simpa only [Nat.totient_one,Nat.cast_one,mul_one] using hh
  have hlt : X/4 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : (h:ℝ) ≤ X/4 := Nat.floor_le (by linarith)
  have hlq (q : ℕ) (hq : q ∈ S) : (q:ℝ) ≤ X := by
    have hq' : (q:ℝ) < 4*(h:ℝ) := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).2
    linarith
  have hsub : S ⊆ intervalPrimes X false ∪ Ico (2*h) (2*h+2) := by
    intro q hq
    have hq' := mem_Ico.mp (mem_filter.mp hq).1
    by_cases hh : q < 2*h+2
    · exact mem_union_right _ (mem_Ico.mpr ⟨hq'.1,hh⟩)
    have hqr : 2*(h:ℝ)+2 ≤ q := by exact_mod_cast le_of_not_gt hh
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (hlq q hq))), (mem_filter.mp hq).2.1,by linarith,by simp⟩)
  have hcard : (S.card:ℝ) ≤ (intervalPrimes X false).card + (2:ℝ) := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hh
    exact_mod_cast hh
  have hsum : (h:ℝ)/2 ≤ ((intervalPrimes X false).card + (2:ℝ))*Real.log X := by
    apply hlow.trans
    calc
      _ ≤ ∑ _q ∈ S, Real.log X := by
        apply sum_le_sum
        intro q hq
        exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hq).2.1.pos) (hlq q hq)
      _ = (S.card:ℝ) * Real.log X := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hlog.le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hX.2 (by positivity))
  linarith only [hX.1,hsum,hlt,hx]

#print axioms interval_prime_lower_from_ramps

/-- Numerical form of the Bach–Sorenson character estimate. -/
def epBach (m x : ℕ) : ℝ :=
  (Real.sqrt x + 2 + 3 / x) * ((2 / 3) * (Real.log m + 5 / 3)) +
    (Real.log x + 1) + 0.6

def EndpointUnsmoothed : Prop :=
  ∀ {m x h : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 →
    144 ≤ x → 0 < h →
    ‖∑ n ∈ range x, (Λ n : ℂ) * χ n‖ ≤
      ((x:ℝ)*epBach m x + (x+h:ℕ)*epBach m (x+h))/(h:ℝ) +
        (h:ℝ)*Real.log (x+h:ℕ)

private theorem ep_log {X : ℝ} (hx : 144 ≤ X) :
    1 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).mpr
      (by linarith [Real.exp_one_lt_d9])

private theorem ep_bach {m y : ℕ} [NeZero m] {X : ℝ} (hx : 144 ≤ X)
    (hm : Real.log m ≤ Real.log X/32) (hy : 144 ≤ y) (hy' : (y:ℝ) ≤ 3*X) :
    epBach m y ≤ 20*Real.sqrt X*Real.log X ∧ Real.log y ≤ 2*Real.log X := by
  have hx0 : 0 < X := by linarith
  have hy₀ : (144:ℝ) ≤ y := by exact_mod_cast hy
  have hy₁ : (0:ℝ) < y := by positivity
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hl := ep_log hx
  have hu : Real.log y ≤ 2 * Real.log X := by
    have h := Real.log_le_log hy₁ (show (y:ℝ) ≤ X^2 by nlinarith)
    simpa using (by rw [Real.log_pow] at h; norm_num at h; exact h :
      Real.log (y:ℝ) ≤ 2 * Real.log X)
  have hr : Real.sqrt y ≤ 2*Real.sqrt X := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt hx0.le]
    linarith
  have hfrac : 3/(y:ℝ) ≤ 1 := (div_le_one hy₁).mpr (by linarith)
  have ht : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos m)
  have ha : Real.sqrt y + 2 + 3/(y:ℝ) ≤ 5 * Real.sqrt X := by linarith
  have hb : (2/3:ℝ)*(Real.log m+5/3) ≤ 2*Real.log X := by linarith
  have hp := mul_le_mul ha hb (by positivity) (by positivity)
  have hq := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.log X by linarith)
  refine ⟨?_,hu⟩
  unfold epBach
  linarith only [hp,hq,hu,hl]

theorem ep_prefix_mangoldt (hu : EndpointUnsmoothed)
    {m x : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1)
    {X : ℝ} (hx : 144 ≤ X) (hm : Real.log m ≤ Real.log X/32)
    (hy : 144 ≤ x) (hy' : (x:ℝ) ≤ 2*X) :
    ‖∑ n ∈ range x, (Λ n : ℂ) * χ n‖ ≤ 210*X^(3/4:ℝ)*Real.log X := by
  let P := X^(3/4:ℝ)
  let h := ⌊P⌋₊
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hL := ep_log hx
  have hL0 : 0 ≤ Real.log X := by linarith
  have hs : Real.sqrt X ≤ P := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hP : 2 ≤ P := (Real.le_sqrt_of_sq_le (by linarith : (2:ℝ)^2 ≤ X)).trans hs
  have hP0 : 0 < P := by linarith
  have hPu : P ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (3/4:ℝ) ≤ 1 by norm_num)
  have hh : (h:ℝ) ≤ P := Nat.floor_le hP0.le
  have hhl : P < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hh0 : (0:ℝ) < h := by linarith
  have hxhu : ((x+h:ℕ):ℝ) ≤ 3*X := by push_cast; linarith
  have h1 := ep_bach hx hm hy (by linarith)
  have h2 := ep_bach hx hm (by omega : 144 ≤ x+h) hxhu
  have h3 : P^2 = X*Real.sqrt X := by
    unfold P
    rw [← Real.rpow_mul_natCast hx0.le, Real.sqrt_eq_rpow,
      show (3/4:ℝ)*(↑(2:ℕ)) = 1 + 1/2 by norm_num,Real.rpow_add hx0,Real.rpow_one]
  apply (hu (x:=x) (h:=h) χ hne hy (by exact_mod_cast hh0)).trans
  have hb : ((x:ℝ)*epBach m x + (x+h:ℕ)*epBach m (x+h))/(h:ℝ) ≤
      200*P*Real.log X := by
    rw [div_le_iff₀ hh0]
    have hc : 0 ≤ 20*Real.sqrt X*Real.log X := by positivity
    have ha := (mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hy' hc)
    have hb := (mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (x+h))).trans
      (mul_le_mul_of_nonneg_right hxhu hc)
    have hd := mul_le_mul_of_nonneg_left (show P ≤ 2*(h:ℝ) by linarith)
      (show 0 ≤ P*Real.log X by positivity)
    have he := congrArg (fun y => y * Real.log X) h3
    linarith only [ha,hb,hd,he]
  have hd := (mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg h)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  change _ ≤ 210*P*Real.log X
  linarith only [hb,hd,mul_nonneg hP0.le hL0]

#print axioms ep_prefix_mangoldt

/-- Prime powers cost only the classical Chebyshev remainder. -/
private theorem ep_prefix_theta (hu : EndpointUnsmoothed)
    {m x : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1)
    {X : ℝ} (hx : 144 ≤ X) (hm : Real.log m ≤ Real.log X/32)
    (hy : 144 ≤ x) (hy' : (x:ℝ) ≤ 2*X) :
    ‖∑ n ∈ range x, if n.Prime then (Real.log n : ℂ) * χ n else 0‖ ≤
      220*X^(3/4:ℝ)*Real.log X := by
  let F (n : ℕ) := (Λ n : ℂ) * χ n
  have he : (∑ n ∈ range x, if n.Prime then (Real.log n : ℂ) * χ n else 0) =
      ∑ n ∈ (range x).filter Nat.Prime, F n := by
    rw [← sum_filter]
    apply sum_congr rfl
    intro n hn
    unfold F
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  have hpr : ‖∑ n ∈ (range x).filter (fun n => ¬n.Prime), F n‖ ≤
      2*Real.sqrt x*Real.log x := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ n ∈ (range x).filter (fun n => ¬n.Prime), (Λ n : ℝ) := by
        apply sum_le_sum
        intro n _
        unfold F
        rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ Chebyshev.psi (x:ℝ) - Chebyshev.theta (x:ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
        have he' : (∑ n ∈ (range x).filter (fun n => ¬n.Prime), (Λ n : ℝ)) =
          ∑ n ∈ ((range x).filter (fun n => ¬n.Prime)).erase 0, (Λ n : ℝ) := by
          by_cases h : 0 ∈ (range x).filter (fun n => ¬n.Prime)
          · rw [← sum_erase_add _ _ h, ArithmeticFunction.map_zero, add_zero]
          · rw [erase_eq_of_notMem h]
        rw [he']
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        intro q hq
        obtain ⟨h0,hq⟩ := mem_erase.mp hq
        obtain ⟨hqx,hp⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(mem_range.mp hqx).le⟩,hp⟩
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ x by omega))
  rw [he,eq_sub_of_add_eq (sum_filter_add_sum_filter_not (range x) Nat.Prime F)]
  apply (norm_sub_le _ _).trans
  have hx0 : 0 < X := by linarith
  have hs : Real.sqrt x ≤ 2*Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx0.le]
    linarith
  have hb : Real.sqrt X ≤ X^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog := (ep_bach hx hm hy (by linarith)).2
  have hlx : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hp : 2*Real.sqrt x*Real.log x ≤ 2*(2*X^(3/4:ℝ))*(2*Real.log X) := by
    have ht := hs.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    gcongr
  apply (add_le_add (ep_prefix_mangoldt hu χ hne hx hm hy hy') (hpr.trans hp)).trans
  linarith only [show 0 ≤ X^(3/4:ℝ)*Real.log X by positivity]

/-- Abel summation with a decreasing nonnegative weight, using absolute
prefixes. The summation never divides by a character sum. -/
private theorem ep_abel (f : ℕ → ℂ) (b : ℕ → ℝ) {l r : ℕ} {K : ℝ}
    (hlr : l ≤ r) (_hk : 0 ≤ K)
    (hb : ∀ n ≥ l, 0 ≤ b n ∧ b (n+1) ≤ b n)
    (hs : ∀ n, l ≤ n → n ≤ r → ‖∑ j ∈ range n, f j‖ ≤ K) :
    ‖∑ j ∈ Ico l r, (b j:ℂ) * f j‖ ≤ 2*b l*K := by
  let A (n : ℕ) := ∑ j ∈ range n, f j
  have he (n : ℕ) (hn : l ≤ n) (hn' : n ≤ r) :
      ‖(∑ j ∈ Ico l n, (b j:ℂ)*f j) - (b n:ℂ)*A n‖ ≤ (2*b l-b n)*K := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Ico_self,sum_empty,zero_sub,norm_neg,norm_mul,Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hb l le_rfl).1]
      rw [show 2*b l-b l = b l by ring]
      exact mul_le_mul_of_nonneg_left (hs _ le_rfl hn') (hb _ le_rfl).1
    | succ n hn ih =>
      have hs' : A (n+1) = A n + f n := sum_range_succ _ _
      rw [sum_Ico_succ_top hn,show (∑ j ∈ Ico l n, (b j:ℂ)*f j) + (b n:ℂ)*f n -
          (b (n+1):ℂ)*A (n+1) =
        ((∑ j ∈ Ico l n, (b j:ℂ)*f j) - (b n:ℂ)*A n) +
          ((b n-b (n+1):ℝ):ℂ)*A (n+1) by rw [hs']; push_cast; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hb n hn).2)]
      apply (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_left (show ‖A (n+1)‖ ≤ K from hs _ (by omega) hn')
          (sub_nonneg.mpr (hb n hn).2))).trans
      exact le_of_eq (by ring)
  let S := ∑ j ∈ Ico l r, (b j:ℂ)*f j
  have h := norm_sub_le (S-(b r:ℂ)*A r) (-((b r:ℂ)*A r))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_mul,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hb r hlr).1] at h
  exact h.trans ((add_le_add (he r hlr le_rfl) (mul_le_mul_of_nonneg_left
    (show ‖A r‖ ≤ K from hs r hlr le_rfl) (hb r hlr).1)).trans_eq (by ring))

/-- Power saving for ordinary prime characters uniformly up to X^(1/32).
The weighted bound is used throughout the exact interval [floor(X/2)+1,floor(X)+1). -/
theorem ep_prime_character_power (hu : EndpointUnsmoothed) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, [NeZero m] → ∀ χ : DirichletCharacter ℂ m,
      χ ≠ 1 → Real.log m ≤ Real.log X/32 →
        ‖∑ p ∈ intervalPrimes X false, χ p‖ ≤ X^(4/5:ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).bound
    (by norm_num : (0:ℝ) < 1/440)
  filter_upwards [hsmall,eventually_ge_atTop (300:ℝ)] with X hsm hx m _ χ hne hm
  have hx0 : 0 < X := by linarith
  have hL := ep_log (show 144 ≤ X by linarith)
  have hL0 : 0 < Real.log X := by linarith
  change ‖Real.log X‖ ≤ (1/440:ℝ)*‖X^(1/20:ℝ)‖ at hsm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0, abs_of_pos (by positivity)] at hsm
  let l := ⌊X/2⌋₊ + 1
  let r := ⌊X⌋₊ + 1
  have hlr : l ≤ r := Nat.succ_le_succ (Nat.floor_mono (by linarith : X/2 ≤ X))
  have hl : X/2 < (l:ℝ) := by unfold l; push_cast; exact Nat.lt_floor_add_one _
  have hr : (r:ℝ) ≤ 2*X := by unfold r; push_cast; linarith [Nat.floor_le hx0.le]
  have hn (n : ℕ) (hn : l ≤ n) : 144 ≤ n := by
    have hn' : (l:ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (show (144:ℝ) ≤ n by linarith)
  have hln (n : ℕ) (h : l ≤ n) : 1 ≤ Real.log n :=
    ep_log (by exact_mod_cast hn n h)
  let f (n : ℕ) := if n.Prime then (Real.log n : ℂ)*χ n else 0
  let b (n : ℕ) := (Real.log n)⁻¹
  let K := 220*X^(3/4:ℝ)*Real.log X
  have hk : 0 ≤ K := by unfold K; positivity
  have hb (n : ℕ) (h : l ≤ n) : 0 ≤ b n ∧ b (n+1) ≤ b n := by
    have ht := hln n h
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hn n h; omega)
    unfold b
    exact ⟨inv_nonneg.mpr (by linarith),inv_anti₀ (by linarith)
      (Real.log_le_log hn0 (by push_cast; linarith))⟩
  have hs (n : ℕ) (h₁ : l ≤ n) (h₂ : n ≤ r) : ‖∑ j ∈ range n, f j‖ ≤ K :=
    ep_prefix_theta hu χ hne (by linarith : 144 ≤ X) hm (hn n h₁)
      ((show (n:ℝ) ≤ r by exact_mod_cast h₂).trans hr)
  have he : intervalPrimes X false = (Ico l r).filter Nat.Prime := by
    ext p
    simp only [intervalPrimes,mem_filter,mem_range,mem_Ico,l,r,
      Bool.false_eq_true, IsEmpty.forall_iff,and_true]
    rw [← Nat.floor_lt (by linarith : 0 ≤ X/2)]
    rw [Nat.succ_le_iff]
    tauto
  have hf : (∑ p ∈ intervalPrimes X false, χ p) = ∑ j ∈ Ico l r, (b j:ℂ) * f j := by
    rw [he,sum_filter]
    apply sum_congr rfl
    intro p hp
    have ht := hln p (mem_Ico.mp hp).1
    have hu' : Real.log p ≠ 0 := by linarith
    unfold f b
    split_ifs
    · rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hu', Complex.ofReal_one,one_mul]
    · rw [mul_zero]
  rw [hf]
  apply (ep_abel f b hlr hk hb hs).trans
  have hbl : b l ≤ 1 := inv_le_one_of_one_le₀ (hln l le_rfl)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl
    (by norm_num : (0:ℝ) ≤ 2)) hk).trans
  rw [show X^(4/5:ℝ) = X^(3/4:ℝ)*X^(1/20:ℝ) by
    rw [← Real.rpow_add hx0]; norm_num]
  unfold K
  linarith only [mul_le_mul_of_nonneg_left hsm (show 0 ≤ X^(3/4:ℝ) by positivity)]

theorem endpoint_primitive_from_bach
    (h : DirichletGRH → SmoothedPrimeAPInput ∧ EndpointUnsmoothed) :
    EndpointPrimitivePowerInput := by
  intro hg
  obtain ⟨hs,hu⟩ := h hg
  filter_upwards [interval_prime_lower_from_ramps hs,ep_prime_character_power hu] with X hp hc
  exact ⟨hp,fun m _ χ _ hne hm => hc m χ hne hm⟩

#print axioms endpoint_primitive_from_bach
end
end QuarterBarrier.Manuscript
