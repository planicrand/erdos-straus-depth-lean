-- Affine Rankin clone: derived from ESCShiftedRankinEuler.lean.
import V13RankinCover
import ESCShiftedSieveBridge
import ESCDepthCRTCounting
import Mathlib.Analysis.PSeries

/-! Finite Euler-factor estimates. The polynomial certificate avoids an
infinite geometric-series computation at each prime. -/
namespace ESCAffineRankin
open ESCDensityShifted ESCDensityK7 ESCDepthCRTCounting ESCShiftedSieveBridge
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def tailCertificate (n : ℕ) : ℝ := 4*(n:ℝ)^2+56*(n:ℝ)+244

theorem tailCertificate_nonneg (n : ℕ) : 0 ≤ tailCertificate n := by
  unfold tailCertificate; positivity

/-- P(n) - (3/4)P(n+1) = (n+4)^2 exactly. -/
theorem tailCertificate_step (n : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 3/4) :
    ((n:ℝ)+4)^2+q*tailCertificate (n+1) ≤ tailCertificate n := by
  have h := mul_le_mul_of_nonneg_right hq' (tailCertificate_nonneg (n+1))
  unfold tailCertificate at *
  push_cast at *
  linarith [show ((n:ℝ)+4)^2 + (3/4:ℝ)*(4*((n:ℝ)+1)^2+56*((n:ℝ)+1)+244) =
    4*(n:ℝ)^2+56*(n:ℝ)+244 by ring]

theorem finite_poly_geom (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 3/4) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j:ℝ)+4)^2*q^j) ≤ 244 := by
  have h : (∑ j ∈ Finset.range N, ((j:ℝ)+4)^2*q^j)+q^N*tailCertificate N ≤ 244 := by
    induction N with
    | zero => norm_num [tailCertificate]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hh := mul_le_mul_of_nonneg_left (tailCertificate_step n q hq hq') (pow_nonneg hq n)
      calc
        _ = (∑ j ∈ Finset.range n, ((j:ℝ)+4)^2*q^j) +
            q^n*(((n:ℝ)+4)^2+q*tailCertificate (n+1)) := by rw [pow_succ]; ring
        _ ≤ _ := by linarith only [hh, ih]
  linarith [mul_nonneg (pow_nonneg hq N) (tailCertificate_nonneg N)]

/-- The normalized coefficients remain multiplicative. -/
def normalizedCoeff (f : ArithmeticFunction ℝ) (r : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => coeff f r n/(n:ℝ), by simp⟩

theorem normalizedCoeff_mul (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) (r : ℝ) :
    (normalizedCoeff f r).IsMultiplicative := by
  constructor
  · change coeff f r 1/(1:ℕ) = 1
    simp [(coeff_mul f hf r).1]
  · intro a b hab
    change coeff f r (a*b)/((a*b:ℕ):ℝ) = (coeff f r a/(a:ℝ))*(coeff f r b/(b:ℝ))
    rw [(coeff_mul f hf r).map_mul_of_coprime hab,Nat.cast_mul,div_mul_div_comm]

def localSum (f : ArithmeticFunction ℝ) (r : ℝ) (p k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), normalizedCoeff f r (p^i)

theorem localSum_nonneg (f : ArithmeticFunction ℝ) (r : ℝ) (p k : ℕ)
    (h : ∀ n, 0 ≤ coeff f r n) : 0 ≤ localSum f r p k := by
  exact Finset.sum_nonneg (fun i _ => div_nonneg (h _) (by positivity))

theorem localSum_eq (f : ArithmeticFunction ℝ) (r : ℝ) (p k : ℕ) (hp : p.Prime) :
    (normalizedCoeff f r * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p^k) = localSum f r p k := by
  rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.divisors_prime_pow hp,Finset.sum_map] <;> rfl

/-- Exact finite Euler factorization of the divisor sum over a saturated block. -/
theorem sum_normalized_block (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (r : ℝ) (L : ℕ) (P : Finset ℕ) (hP : P ⊆ L.primeFactors) :
    (∑ d ∈ (block L P).divisors, normalizedCoeff f r d) =
      ∏ p ∈ P,localSum f r p (L.factorization p) := by
  let F := normalizedCoeff f r * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hz : (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative := by arith_mult
  have hm : F.IsMultiplicative := (normalizedCoeff_mul f hf r).mul hz
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  change F (block L P) = _
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization F hm (block_pos L P hP).ne'
  rw [show F (block L P) = ∏ p ∈ (block L P).primeFactors, F (p^((block L P).factorization p)) from
    by simpa only [Finsupp.prod,Nat.support_factorization] using h]
  rw [block_primeFactors L P hP]
  apply Finset.prod_congr rfl
  intro p hp
  rw [block_factor L P hP p,if_pos hp]
  exact localSum_eq f r p _ (Nat.prime_of_mem_primeFactors (hP hp))

/-- Every pair in the majorant is contained in the smooth saturated lcm block. -/
theorem harmonic_mass_le_euler (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (T : ℕ) (r z : ℝ) (hr : 0 ≤ r) :
    harmonicMass (smoothPairs T z) (coeff (firstWeight c) r) (coeff secondWeight r) ≤
      ∏ p ∈ (Nat.lcmUpto T).primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ z),
        localSum (firstWeight c) r p ((Nat.lcmUpto T).factorization p)*
        localSum secondWeight r p ((Nat.lcmUpto T).factorization p) := by
  classical
  let L := Nat.lcmUpto T
  let P := L.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ z)
  have hP : P ⊆ L.primeFactors := Finset.filter_subset _ _
  let Q := block L P
  have hQ := (block_pos L P hP).ne'
  have hsub : smoothPairs T z ⊆ Q.divisors ×ˢ Q.divisors := by
    intro x hx
    obtain ⟨ha,hb,hab⟩ := smoothPairs_spec hx
    have hs := (Finset.mem_filter.mp hx).2.2
    have habL : x.1*x.2 ∣ L := by
      unfold L Nat.lcmUpto
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hb,hab⟩)
    have hsupport : (x.1*x.2).primeFactors ⊆ P := by
      intro p hp
      have h := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1,h.2.1.trans habL,Nat.lcmUpto_ne_zero T⟩,hs p hp⟩
    have hdiv := dvd_block L (x.1*x.2) (Nat.lcmUpto_ne_zero T) (Nat.mul_pos ha hb).ne'
      habL P hP hsupport
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hdiv,hQ⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hdiv,hQ⟩⟩
  have h1 := coeff_nonneg (firstWeight c) (firstWeight_mul c) (firstWeight_nonneg c (by linarith))
    (firstWeight_local_mono c hc hc3) r hr
  have h2 := coeff_nonneg secondWeight secondWeight_mul secondWeight_nonneg secondWeight_local_mono r hr
  unfold harmonicMass
  calc
    _ ≤ ∑ a ∈ Q.divisors ×ˢ Q.divisors, coeff (firstWeight c) r a.1*coeff secondWeight r a.2/((a.1:ℝ)*(a.2:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => div_nonneg (mul_nonneg (h1 _) (h2 _)) (by positivity))
    _ = (∑ a ∈ Q.divisors,normalizedCoeff (firstWeight c) r a)*
        (∑ a ∈ Q.divisors,normalizedCoeff secondWeight r a) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product' Q.divisors Q.divisors
        (fun i j => normalizedCoeff (firstWeight c) r i * normalizedCoeff secondWeight r j)]
      apply Finset.sum_congr rfl
      intro a _
      unfold normalizedCoeff
      change _ = (coeff (firstWeight c) r a.1/(a.1:ℝ))*(coeff secondWeight r a.2/(a.2:ℝ))
      rw [div_mul_div_comm]
    _ = _ := by
      rw [sum_normalized_block (firstWeight c) (firstWeight_mul c) r L P hP,
        sum_normalized_block secondWeight secondWeight_mul r L P hP,← Finset.prod_mul_distrib]

/-- Local coefficient divided by p^j, bounded by the positive tilted law. -/
theorem coeff_power_upper (f : ArithmeticFunction ℝ) (r : ℝ) (p j : ℕ)
    (hp : p.Prime) (hn : ∀ n, 0 ≤ f n) :
    normalizedCoeff f r (p^(j+1)) ≤ f (p^(j+1))*Real.exp ((r-1)*Real.log p)^(j+1) := by
  change coeff f r (p^(j+1))/((p^(j+1):ℕ):ℝ) ≤ _
  rw [coeff,divisorIncrement_prime_pow (tilted f r) p hp]
  change (((p^(j+1):ℕ):ℝ)^r*f (p^(j+1))-((p^j:ℕ):ℝ)^r*f (p^j))/((p^(j+1):ℕ):ℝ) ≤ _
  have hp0 : 0 < ((p^(j+1):ℕ):ℝ) := by exact_mod_cast pow_pos hp.pos _
  calc
    _ ≤ (((p^(j+1):ℕ):ℝ)^r*f (p^(j+1)))/((p^(j+1):ℕ):ℝ) :=
      div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (by positivity) (hn _))) hp0.le
    _ = _ := by
      have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
      have hpow : (p:ℝ)^(j+1) = Real.exp (((j+1:ℕ):ℝ)*Real.log p) := by
        rw [Real.exp_nat_mul, Real.exp_log hpR]
      have htilt : ((p:ℝ)^(j+1))^r = Real.exp (r*(((j+1:ℕ):ℝ)*Real.log p)) := by
        rw [Real.rpow_def_of_pos (pow_pos hpR _),Real.log_pow]
        ring
      rw [Nat.cast_pow,htilt,hpow,← Real.exp_nat_mul]
      calc
        _ = f (p^(j+1))*(Real.exp (r*(((j+1:ℕ):ℝ)*Real.log p))/
            Real.exp (((j+1:ℕ):ℝ)*Real.log p)) := by ring
        _ = _ := by rw [← Real.exp_sub]; congr 2; ring

/-- The tail is bounded by 1464*q², for arbitrary cutoff length. -/
theorem local_tail_bound (f : ArithmeticFunction ℝ) (r : ℝ) (p N : ℕ)
    (hp : p.Prime) (hn : ∀ n, 0 ≤ f n)
    (hf : ∀ j : ℕ, f (p^j) ≤ 6*((j:ℝ)+2)^2)
    (hq : Real.exp ((r-1)*Real.log p) ≤ 3/4) :
    (∑ j ∈ Finset.range N, normalizedCoeff f r (p^(j+2))) ≤
      1464*(Real.exp ((r-1)*Real.log p))^2 := by
  let q := Real.exp ((r-1)*Real.log p)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  calc
    _ ≤ ∑ j ∈ Finset.range N, 6*((j:ℝ)+4)^2*q^(j+2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := coeff_power_upper f r p (j+1) hp hn
      have hh := mul_le_mul_of_nonneg_right (hf (j+2)) (pow_nonneg hq0 (j+2))
      exact h.trans (by simpa [q,Nat.cast_add,add_assoc,show (2:ℝ)+2=4 by norm_num] using hh)
    _ = 6*q^2*(∑ j ∈ Finset.range N, ((j:ℝ)+4)^2*q^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (finite_poly_geom q hq0 hq N) (by positivity : 0 ≤ 6*q^2)
      change _ ≤ 1464*q^2
      linarith

#print axioms finite_poly_geom
#print axioms sum_normalized_block
#print axioms harmonic_mass_le_euler
#print axioms coeff_power_upper
#print axioms local_tail_bound
end
end ESCAffineRankin
