import V14DeterministicFinite

/-! A finite smooth-divisor Rankin bound. It uses the existing elementary
Mertens product, not a distribution theorem for smooth numbers. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open ArithmeticFunction ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def tiltWeight (u : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (n:ℝ)^(u-1)
def tiltAF (u : ℝ) : ArithmeticFunction ℝ := ⟨tiltWeight u, by simp [tiltWeight]⟩

theorem tiltAF_mult (u : ℝ) : (tiltAF u).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [tiltAF,tiltWeight],?_⟩
  intro a b ha hb _
  change tiltWeight u (a*b) = tiltWeight u a*tiltWeight u b
  simp only [tiltWeight,if_neg ha,if_neg hb,if_neg (mul_ne_zero ha hb),Nat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

theorem tiltWeight_nonneg (u : ℝ) (n : ℕ) : 0 ≤ tiltWeight u n := by
  unfold tiltWeight; split_ifs <;> positivity

def tiltLocal (u : ℝ) (p a : ℕ) : ℝ := ∑ j ∈ Finset.range (a+1), ((p:ℝ)^(u-1))^j

theorem tilt_divisor_euler (u : ℝ) (M : ℕ) (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, tiltWeight u d) =
      ∏ p ∈ M.primeFactors, tiltLocal u p (M.factorization p) := by
  let F := (tiltAF u) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hz : (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative := by arith_mult
  have hf : F.IsMultiplicative := (tiltAF_mult u).mul hz
  change (∑ d ∈ M.divisors, tiltAF u d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  change F M = _
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization F hf hM
  rw [show F M = ∏ p ∈ M.primeFactors, F (p^M.factorization p) from
    by simpa only [Finsupp.prod,Nat.support_factorization] using h]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  change (tiltAF u * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p^M.factorization p) = _
  rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.divisors_prime_pow hprime,Finset.sum_map]
  unfold tiltLocal
  apply Finset.sum_congr rfl
  intro j _
  change tiltWeight u (p^j) = _
  rw [tiltWeight,if_neg (pow_ne_zero _ hprime.ne_zero),Nat.cast_pow,
    ← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ (p:ℝ)),mul_comm (j:ℝ) (u-1),
    Real.rpow_mul (by positivity : 0 ≤ (p:ℝ)),Real.rpow_natCast]

/-- Local bound 1+4t, valid uniformly for any truncation of the series. -/
theorem geometric_local_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3/4) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1), t^j) ≤ 1+4*t := by
  have h (N : ℕ) : (∑ j ∈ Finset.range N,t^j)+4*t^N ≤ 4 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,pow_succ]
      nlinarith [mul_nonneg (pow_nonneg ht N) (show 0 ≤ 3-4*t by linarith)]
  rw [Finset.sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.range a,t^j) ≤ 4 := by linarith [h a,pow_nonneg ht a]
  linarith [mul_le_mul_of_nonneg_left hsum ht]

theorem tiltLocal_le_mertens (u : ℝ) (p a : ℕ) (hp : p.Prime)
    (hu : u ≤ 1/2) (hcost : u*Real.log (p:ℝ) ≤ 1) :
    tiltLocal u p a ≤ ((1-(p:ℝ)⁻¹)⁻¹)^12 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  let t := (p:ℝ)^(u-1)
  have ht : 0 ≤ t := Real.rpow_nonneg hp0.le _
  have ht2 : t^2 ≤ (p:ℝ)⁻¹ := by
    dsimp [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hp0.le,← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num; linarith
  have hinv : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact (div_le_div_iff₀ hp0 (by norm_num)).mpr (by linarith)
  have ht' : t ≤ 3/4 := by nlinarith [ht2.trans hinv]
  have htp : t ≤ 3/(p:ℝ) := by
    have he : Real.exp 1 ≤ 3 := by
      -- Mathlib's standard numerical bound for exp 1.
      exact (Real.exp_one_lt_d9).le.trans (by norm_num)
    calc
      t = Real.exp (u*Real.log (p:ℝ))/(p:ℝ) := by
        dsimp [t]
        rw [Real.rpow_def_of_pos hp0,show Real.log (p:ℝ)*(u-1) = u*Real.log (p:ℝ)-Real.log (p:ℝ) by ring,
          Real.exp_sub,Real.exp_log hp0]
      _ ≤ _ := div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr hcost).trans he) hp0.le
  have hden : 0 < 1-(p:ℝ)⁻¹ := by linarith
  have hcmp : 1+(p:ℝ)⁻¹ ≤ (1-(p:ℝ)⁻¹)⁻¹ := by
    rw [← one_div (1-(p:ℝ)⁻¹)]
    apply (le_div_iff₀ hden).mpr
    nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  calc
    _ ≤ 1+4*t := geometric_local_bound t ht ht' a
    _ ≤ 1+12*(p:ℝ)⁻¹ := by rw [div_eq_mul_inv] at htp; linarith
    _ ≤ (1+(p:ℝ)⁻¹)^12 := by convert bernoulli_nat 12 ((p:ℝ)⁻¹) (by positivity) using 1 <;> norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hcmp _

/-- Uniform tilted reciprocal sum over all divisors of M, independent of
its prime-power exponents. -/
theorem tilt_divisor_bound (M y : ℕ) (u : ℝ) (hM : M ≠ 0) (hy : 2 ≤ y)
    (hs : M.primeFactors ⊆ y.primesLE) (hu : 0 ≤ u) (hu2 : u ≤ 1/2)
    (hcost : u*Real.log (y:ℝ) ≤ 1) :
    (∑ d ∈ M.divisors, tiltWeight u d) ≤ (Real.exp 6*(1+Real.log (y:ℝ)))^12 := by
  rw [tilt_divisor_euler u M hM]
  let f (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹
  have hf (p : ℕ) (hp : p ∈ y.primesLE) : 1 ≤ f p := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hi : (p:ℝ)⁻¹ < 1 := (inv_lt_one₀ hp0).mpr (by linarith)
    dsimp [f]
    rw [← one_div (1-(p:ℝ)⁻¹)]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith [inv_nonneg.mpr hp0.le])
  calc
    _ ≤ ∏ p ∈ M.primeFactors,(f p)^12 := by
      apply Finset.prod_le_prod₀
      · intro p hp; unfold tiltLocal; positivity
      · intro p hp
        have hpp := (Nat.mem_primesLE.mp (hs hp)).2
        have hpy := (Nat.mem_primesLE.mp (hs hp)).1
        exact tiltLocal_le_mertens u p _ hpp hu2
          ((mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpy)) hu).trans hcost)
    _ = (∏ p ∈ M.primeFactors,f p)^12 := by rw [Finset.prod_pow]
    _ ≤ (∏ p ∈ y.primesLE,f p)^12 := by
      apply pow_le_pow_left₀ (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hf p (hs hp))))
      exact Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun p hp => zero_le_one.trans (hf p (hs hp))) (fun p hp _ => hf p hp)
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hf p hp)))
      simpa only [ESCRankinPrimeEstimates.eulerProduct,Real.rpow_neg_one,f] using
        (ESCRankinPrimeEstimates.eulerProduct_one_le (N := y) hy)

/-- Rankin's trick at a finite divisor cutoff. -/
theorem smooth_reciprocal_tail (B y : ℕ) (S u : ℝ) (hS : 0 < S)
    (hy : 2 ≤ y) (hu : 0 ≤ u) (hu2 : u ≤ 1/2) (hcost : u*Real.log (y:ℝ) ≤ 1) :
    (∑ d ∈ (fixedMod B y).divisors.filter (fun d : ℕ => S < (d:ℝ)), (d:ℝ)⁻¹) ≤
      S^(-u)*(Real.exp 6*(1+Real.log (y:ℝ)))^12 := by
  let M := fixedMod B y
  have hM : M ≠ 0 := (smallPart_pos y _).ne'
  have h := tilt_divisor_bound M y u hM hy (fixedMod_prime_subset B y) hu hu2 hcost
  calc
    _ ≤ ∑ d ∈ M.divisors.filter (fun d : ℕ => S < (d:ℝ)), S^(-u)*tiltWeight u d := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hdN : d ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
      have hpow := Real.rpow_le_rpow hS.le (Finset.mem_filter.mp hd).2.le hu
      have hS0 : 0 < S^u := Real.rpow_pos_of_pos hS _
      have hi : 0 ≤ (d:ℝ)⁻¹ := by positivity
      rw [tiltWeight,if_neg hdN,Real.rpow_neg hS.le,Real.rpow_sub hd0]
      rw [Real.rpow_one]
      have hh : 1 ≤ (d:ℝ)^u / S^u := (le_div_iff₀ hS0).mpr (by simpa using hpow)
      calc
        (d:ℝ)⁻¹ = 1*(d:ℝ)⁻¹ := by ring
        _ ≤ ((d:ℝ)^u / S^u)*(d:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hh hi
        _ = _ := by ring
    _ ≤ ∑ d ∈ M.divisors,S^(-u)*tiltWeight u d := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => mul_nonneg (Real.rpow_nonneg hS.le _) (tiltWeight_nonneg _ _))
    _ = S^(-u)*∑ d ∈ M.divisors,tiltWeight u d := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hS.le _)

end
end PrimeAvoidanceV11
