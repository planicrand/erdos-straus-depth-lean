-- Affine Rankin clone: derived from ESCShiftedRankinUniform.lean.
import V13RankinEuler

/-! Uniform mass bound for the finite tilted divisor majorants. The only
prime estimates used are weak Mertens and sum log(p)/p <= log x + log 4;
these are provided by the separate public-Lean adapter. -/
namespace ESCAffineRankin
open ESCDensityShifted ESCDensityK7 ESCShiftedSieveBridge ESCDepthCRTCounting
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def PrimeLogBound : Prop := ∀ N : ℕ, 1 ≤ N →
  (∑ p ∈ N.primesLE, Real.log (p:ℝ)/(p:ℝ)) ≤ Real.log N+Real.log 4

def UniformMassInput : Prop := ∀ c : ℝ, 1 < c → c ≤ 3 →
  ∃ D : ℝ, 0 < D ∧ ∀ (T : ℕ) (z r : ℝ), 1 ≤ T → 1 ≤ z → z ≤ T →
    0 ≤ r → r ≤ 1/4 → r*Real.log z ≤ 100 →
    harmonicMass (smoothPairs T z) (coeff (firstWeight c) r) (coeff secondWeight r) ≤
      D*(1+Real.log (T:ℝ))^(c+1)

theorem firstWeight_poly_bound (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (p : ℕ) (hp : p.Prime) (j : ℕ) : firstWeight c (p^j) ≤ 6*((j:ℝ)+2)^2 := by
  cases j with
  | zero => norm_num [firstWeight_one]
  | succ j =>
    rw [firstWeight_local c p hp]
    have hh : (1:ℝ) ≤ ((j.succ:ℕ):ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) j.succ]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
    have h6 : (6:ℝ) ≤ 6*(((j.succ:ℕ):ℝ)+2)^2 := by nlinarith
    exact (firstWeight_local_bounds c hc hc3 p hp).2.trans h6

theorem secondWeight_poly_bound (p : ℕ) (hp : p.Prime) (j : ℕ) :
    secondWeight (p^j) ≤ 6*((j:ℝ)+2)^2 := by
  rw [secondWeight_local_formula p hp]
  nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]

theorem tilt_q_sq (p r : ℝ) (hp : 2 ≤ p) (hr : r ≤ 1/4) :
    (Real.exp ((r-1)*Real.log p))^2 ≤ p^(-3/2:ℝ) := by
  have hl := Real.log_nonneg (show 1 ≤ p by linarith)
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith : 0 < p)]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ 1/4-r by linarith) hl]

theorem tilt_q_le (p r : ℝ) (hp : 2 ≤ p) (hr : r ≤ 1/4) :
    Real.exp ((r-1)*Real.log p) ≤ 3/4 := by
  let q := Real.exp ((r-1)*Real.log p)
  have h : q^2 ≤ p^(-3/2:ℝ) := tilt_q_sq p r hp hr
  have h' : p^(-3/2:ℝ) ≤ 1/2 := by
    calc
      _ ≤ p^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = p⁻¹ := Real.rpow_neg_one p
      _ ≤ _ := by rw [← one_div]; exact (div_le_iff₀ (by linarith : 0 < p)).2 (by linarith)
  change q ≤ 3/4
  by_contra! hn
  have hh := mul_nonneg (show 0 ≤ q-3/4 by linarith) (show 0 ≤ q+3/4 by linarith)
  nlinarith [h.trans h']

theorem normalizedCoeff_one (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) (r : ℝ) :
    normalizedCoeff f r 1 = 1 := by
  change coeff f r 1/(1:ℕ) = 1
  simp [(coeff_mul f hf r).1]

theorem normalizedCoeff_prime (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (r : ℝ) (p : ℕ) (hp : p.Prime) :
    normalizedCoeff f r p = ((p:ℝ)^r*f p-1)/(p:ℝ) := by
  change coeff f r p/(p:ℝ) = _
  have h := divisorIncrement_prime_pow (tilted f r) p hp 0
  simp only [Nat.zero_add, pow_one,pow_zero] at h
  change coeff f r p = tilted f r p-tilted f r 1 at h
  rw [h]
  change ((p:ℝ)^r*f p-(1:ℝ)^r*f 1)/(p:ℝ) = _
  simp [hf.1]

theorem localSum_bound (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (r : ℝ) (p k : ℕ) (hp : p.Prime) (hr : r ≤ 1/4)
    (hn : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ coeff f r n)
    (hpoly : ∀ j : ℕ, f (p^j) ≤ 6*((j:ℝ)+2)^2) :
    localSum f r p k ≤ 1+((p:ℝ)^r*f p-1)/(p:ℝ)+1464*(p:ℝ)^(-3/2:ℝ) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : Finset.range (k+1) ⊆ Finset.range (2+k) := by
    intro i hi
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  unfold localSum
  calc
    _ ≤ ∑ i ∈ Finset.range (2+k), normalizedCoeff f r (p^i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => div_nonneg (hg _) (by positivity))
    _ = 1+((p:ℝ)^r*f p-1)/(p:ℝ)+
        ∑ i ∈ Finset.range k, normalizedCoeff f r (p^(i+2)) := by
      rw [Finset.sum_range_add]
      simp [Finset.sum_range_succ,normalizedCoeff_one f hf r,normalizedCoeff_prime f hf r p hp,Nat.add_comm]
    _ ≤ _ := by
      have htail := local_tail_bound f r p k hp hn hpoly (tilt_q_le p r hp2 hr)
      have hh := mul_le_mul_of_nonneg_left (tilt_q_sq (p:ℝ) r hp2 hr) (by norm_num : (0:ℝ) ≤ 1464)
      linarith

/-- Exact control of the tilt factor, from exp(-x) >= 1-x. -/
theorem exp_tilt_delta (v A : ℝ) (hv : 0 ≤ v) (hA : v ≤ A) :
    Real.exp v-1 ≤ v*Real.exp A := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_nonneg v)
  have he : Real.exp (-v)*Real.exp v = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [he] at hh
  calc
    _ ≤ v*Real.exp v := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) hv

/-- Combined Euler factor with the correct leading coefficient c+1. -/
theorem combined_local_bound (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (p k : ℕ) (hp : p.Prime) (r : ℝ) (hr : 0 ≤ r) (hr4 : r ≤ 1/4)
    (hcost : r*Real.log (p:ℝ) ≤ 100) :
    localSum (firstWeight c) r p k * localSum secondWeight r p k ≤
      Real.exp ((c+1)/(p:ℝ) + 9*Real.exp 100*r*(Real.log (p:ℝ)/(p:ℝ)) +
        2934*(p:ℝ)^(-3/2:ℝ)) := by
  have h1 := coeff_nonneg (firstWeight c) (firstWeight_mul c) (firstWeight_nonneg c (by linarith))
    (firstWeight_local_mono c hc hc3) r hr
  have h2 := coeff_nonneg secondWeight secondWeight_mul secondWeight_nonneg secondWeight_local_mono r hr
  let u := (p:ℝ)^r*firstWeight c p-1
  let v := (p:ℝ)^r*secondWeight p-1
  let w := (p:ℝ)^(-3/2:ℝ)
  let A := u/(p:ℝ)+1464*w
  let B := v/(p:ℝ)+1464*w
  have ha : localSum (firstWeight c) r p k ≤ 1+A := by
    have h := localSum_bound (firstWeight c) (firstWeight_mul c) r p k hp hr4
      (firstWeight_nonneg c (by linarith)) h1 (firstWeight_poly_bound c hc hc3 p hp)
    dsimp [A,u,w]; linarith
  have hb : localSum secondWeight r p k ≤ 1+B := by
    have h := localSum_bound secondWeight secondWeight_mul r p k hp hr4 secondWeight_nonneg h2 (secondWeight_poly_bound p hp)
    dsimp [B,v,w]; linarith
  have ha' : localSum (firstWeight c) r p k ≤ Real.exp A := ha.trans (by linarith [Real.add_one_le_exp A])
  have hb' : localSum secondWeight r p k ≤ Real.exp B := hb.trans (by linarith [Real.add_one_le_exp B])
  refine (mul_le_mul ha' hb' (localSum_nonneg _ _ _ _ h2) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hl0 := Real.log_nonneg (show 1 ≤ (p:ℝ) by linarith)
  have hf : firstWeight c p = c*(p:ℝ)/((p:ℝ)-1) := by simpa using firstWeight_local c p hp 0
  have hg : secondWeight p = 3 := by
    have h := secondWeight_local_formula p hp 1
    norm_num at h
    exact h
  have hf6 := (firstWeight_local_bounds c hc hc3 p hp).2
  have hx : 0 ≤ (p:ℝ)^r-1 := by
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_zero]; apply sub_nonneg.mpr
    exact Real.exp_le_exp.mpr (by positivity)
  have hdelta : (p:ℝ)^r-1 ≤ r*Real.log p*Real.exp 100 := by
    rw [Real.rpow_def_of_pos hp0,mul_comm (Real.log (p:ℝ)) r]
    exact exp_tilt_delta _ _ (by positivity) hcost
  have htilt : ((p:ℝ)^r-1)*(firstWeight c p+secondWeight p)/(p:ℝ) ≤
      9*Real.exp 100*r*(Real.log (p:ℝ)/(p:ℝ)) := by
    have hsum : firstWeight c p+secondWeight p ≤ 9 := by rw [hf,hg]; linarith
    have hsum0 : 0 ≤ firstWeight c p+secondWeight p := add_nonneg (firstWeight_nonneg c (by linarith) _) (secondWeight_nonneg _)
    have h := mul_le_mul hdelta hsum hsum0 (by positivity : 0 ≤ r*Real.log p*Real.exp 100)
    have hh := div_le_div_of_nonneg_right h hp0.le
    convert hh using 1 <;> ring
  have hcorr : c/((p:ℝ)*((p:ℝ)-1)) ≤ 6*w := by
    have h₀ : c/((p:ℝ)*((p:ℝ)-1)) ≤ 6/((p:ℝ)^2) := by
      apply (div_le_div_iff₀ (mul_pos hp0 hp1) (pow_pos hp0 _)).2
      nlinarith [mul_nonneg (show 0 ≤ 3-c by linarith) (sq_nonneg (p:ℝ)),
        mul_nonneg (sub_nonneg.mpr hp2) hp0.le]
    have hw : ((p:ℝ)^2)⁻¹ ≤ w := by
      dsimp [w]
      rw [← Real.rpow_natCast, ← Real.rpow_neg hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h₀.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 6))
  have he : A+B = (c+1)/(p:ℝ)+c/((p:ℝ)*((p:ℝ)-1))+
      ((p:ℝ)^r-1)*(firstWeight c p+secondWeight p)/(p:ℝ)+2928*w := by
    dsimp [A,B,u,v]
    rw [hf,hg]
    field_simp [hp0.ne',hp1.ne'] <;> ring
  rw [he]
  change _ ≤ (c+1)/(p:ℝ)+9*Real.exp 100*r*(Real.log (p:ℝ)/(p:ℝ))+2934*w
  linarith

/-- A fixed constant for the convergent prime-square-tail term; no numerical
value of zeta(3/2) is required. -/
def tailConst : ℝ := ∑' n : ℕ, (n:ℝ)^(-3/2:ℝ)

theorem tailConst_nonneg : 0 ≤ tailConst := tsum_nonneg (fun _ => by positivity)

theorem prime_tail_sum_le (S : Finset ℕ) :
    (∑ p ∈ S,(p:ℝ)^(-3/2:ℝ)) ≤ tailConst := by
  exact (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).sum_le_tsum S (fun _ _ => by positivity)

private theorem mertens_log_bound (N : ℕ) :
    (∑ p ∈ N.primesLE, (p:ℝ)⁻¹) ≤ Real.log (mertensProduct N) := by
  have hpos (p : ℕ) (hp : p ∈ N.primesLE) : 0 < 1-(p:ℝ)⁻¹ := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have h : (1:ℝ)/(p:ℝ) < 1 := (div_lt_iff₀ (by linarith : 0 < (p:ℝ))).2 (by linarith)
    rw [← one_div]
    exact sub_pos.mpr h
  unfold mertensProduct
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (hpos p hp)).ne')]
  apply Finset.sum_le_sum
  intro p hp
  rw [Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (hpos p hp)]

/-- Uniform harmonic mass estimate from the two elementary prime bounds. -/
theorem uniform_mass_from_prime_bounds (hM : WeakMertensProductInput) (hP : PrimeLogBound) : UniformMassInput := by
  obtain ⟨C,hC,hM⟩ := hM
  intro c hc hc3
  let D := Real.exp (9*Real.exp 100*(100+Real.log 4/4)+2934*tailConst)*(max 1 C)^(c+1)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro T z r hT hz hzT hr hr4 hcost
  let N := ⌊z⌋₊
  let S := (Nat.lcmUpto T).primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ z)
  have hN : 1 ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr (by simpa using hz)
  have hNz : (N:ℝ) ≤ z := Nat.floor_le (by linarith)
  have hNT : (N:ℝ) ≤ T := hNz.trans hzT
  have hsub : S ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hpa,hpb⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr hpb,Nat.prime_of_mem_primeFactors hpa⟩
  have hlogz := Real.log_nonneg hz
  have hlogN : Real.log (N:ℝ) ≤ Real.log z := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNz
  have hprimeLog : (∑ p ∈ S,Real.log (p:ℝ)/(p:ℝ)) ≤ Real.log z+Real.log 4 := by
    have hnonneg (p : ℕ) (hp : p ∈ N.primesLE) : 0 ≤ Real.log (p:ℝ)/(p:ℝ) := by
      have := (Nat.mem_primesLE.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast this.one_lt.le)) (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp)).trans
      ((hP N hN).trans (by linarith))
  have hsmall : r*(∑ p ∈ S,Real.log (p:ℝ)/(p:ℝ)) ≤ 100+Real.log 4/4 := by
    have hh := mul_le_mul_of_nonneg_left hprimeLog hr
    have hh' := mul_le_mul_of_nonneg_right hr4 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    linarith
  have hrecip : (∑ p ∈ S,(p:ℝ)⁻¹) ≤ Real.log (mertensProduct N) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (mertens_log_bound N)
  have hMbound : mertensProduct N ≤ (max 1 C)*(1+Real.log (T:ℝ)) := by
    have hL : 1 ≤ 1+Real.log (T:ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hT : (1:ℝ) ≤ T)]
    by_cases hN2 : 2 ≤ N
    · have hlog := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNT
      exact (hM N hN2).trans (mul_le_mul (le_max_right _ _) (by linarith)
        (by linarith [Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)]) (by linarith [le_max_left 1 C]))
    · have he : N=1 := by omega
      have hempty : (1:ℕ).primesLE = ∅ := by decide
      rw [he]
      simp only [mertensProduct,hempty,Finset.prod_empty]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL
  have hlocal (p : ℕ) (hp : p ∈ S) := combined_local_bound c hc hc3 p ((Nat.lcmUpto T).factorization p)
    (Nat.mem_primesLE.mp (hsub hp)).2 r hr hr4
    (by have hh := (Finset.mem_filter.mp hp).2
        have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp (hsub hp)).2.pos
        exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hh) hr).trans hcost)
  have h1 := coeff_nonneg (firstWeight c) (firstWeight_mul c) (firstWeight_nonneg c (by linarith))
    (firstWeight_local_mono c hc hc3) r hr
  have h2 := coeff_nonneg secondWeight secondWeight_mul secondWeight_nonneg secondWeight_local_mono r hr
  refine (harmonic_mass_le_euler c hc hc3 T r z hr).trans ?_
  calc
    _ ≤ ∏ p ∈ S, Real.exp ((c+1)/(p:ℝ)+9*Real.exp 100*r*(Real.log (p:ℝ)/(p:ℝ))+2934*(p:ℝ)^(-3/2:ℝ)) := by
      apply Finset.prod_le_prod₀
      · exact fun p _ => mul_nonneg (localSum_nonneg _ _ _ _ h1) (localSum_nonneg _ _ _ _ h2)
      · exact hlocal
    _ = Real.exp ((c+1)*(∑ p ∈ S,(p:ℝ)⁻¹)+9*Real.exp 100*(r*(∑ p ∈ S,Real.log (p:ℝ)/(p:ℝ)))+
        2934*(∑ p ∈ S,(p:ℝ)^(-3/2:ℝ))) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.mul_sum,mul_assoc]
    _ ≤ Real.exp ((c+1)*Real.log (mertensProduct N)+9*Real.exp 100*(100+Real.log 4/4)+2934*tailConst) := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left hrecip (show 0 ≤ c+1 by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 9*Real.exp 100 by positivity)
      have h₃ := mul_le_mul_of_nonneg_left (prime_tail_sum_le S) (show (0:ℝ) ≤ 2934 by norm_num)
      linarith
    _ = Real.exp (9*Real.exp 100*(100+Real.log 4/4)+2934*tailConst)*mertensProduct N^(c+1) := by
      rw [Real.rpow_def_of_pos (mertensProduct_pos N), ← Real.exp_add]
      congr 1 <;> ring
    _ ≤ _ := by
      have hh := Real.rpow_le_rpow (mertensProduct_pos N).le hMbound (show 0 ≤ c+1 by linarith)
      rw [Real.mul_rpow (by positivity : 0 ≤ max 1 C) (by linarith [Real.log_nonneg (by exact_mod_cast hT : (1:ℝ) ≤ T)])] at hh
      dsimp [D]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)

#print axioms localSum_bound
#print axioms combined_local_bound
#print axioms uniform_mass_from_prime_bounds
end
end ESCAffineRankin
