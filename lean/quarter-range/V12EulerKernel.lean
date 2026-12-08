import V12FixingFiber
import ESCRankinPrimeEstimates
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed

/-! Euler products for the exact divisor-cover kernel. The normalization
    factor 840 is outside the multiplicative function. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open ArithmeticFunction ESCDepthCRTCounting
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def eulerWeight (k d : ℕ) : ℝ :=
  (2:ℝ)^d.primeFactors.card * (d.divisors.card:ℝ)^k / (d.totient:ℝ)

theorem eulerWeight_nonneg (k d : ℕ) : 0 ≤ eulerWeight k d := by
  unfold eulerWeight; positivity

theorem eulerWeight_zero (k : ℕ) : eulerWeight k 0 = 0 := by simp [eulerWeight]

theorem eulerWeight_one (k : ℕ) : eulerWeight k 1 = 1 := by simp [eulerWeight]

def eulerAF (k : ℕ) : ArithmeticFunction ℝ := ⟨eulerWeight k, eulerWeight_zero k⟩

theorem eulerAF_mult (k : ℕ) : (eulerAF k).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨eulerWeight_one k,?_⟩
  intro m n hm hn hco
  change eulerWeight k (m*n) = eulerWeight k m * eulerWeight k n
  unfold eulerWeight
  rw [primeFactors_card_mul_of_coprime' hm hn hco, Nat.totient_mul hco,
    hco.card_divisors_mul, Nat.cast_mul, Nat.cast_mul, pow_add, mul_pow]
  rw [div_mul_div_comm]
  ring

def eulerLocal (k p a : ℕ) : ℝ :=
  ∑ e ∈ Finset.range (a+1), eulerWeight k (p^e)

theorem eulerLocal_eq (k p a : ℕ) (hp : p.Prime) :
    ((eulerAF k) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p^a) =
      eulerLocal k p a := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

/-- Exact finite factorization: no analytic estimates or independence premises. -/
theorem divisor_euler_exact (k M : ℕ) (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, eulerWeight k d) =
      ∏ p ∈ M.primeFactors, eulerLocal k p (M.factorization p) := by
  let F := (eulerAF k) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hz : (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative := by arith_mult
  have hmult : F.IsMultiplicative := (eulerAF_mult k).mul hz
  change (∑ d ∈ M.divisors, eulerAF k d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  change F M = _
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization F hmult hM
  rw [show F M = ∏ p ∈ M.primeFactors, F (p^M.factorization p) from
    by simpa only [Finsupp.prod,Nat.support_factorization] using h]
  apply Finset.prod_congr rfl
  intro p hp
  exact eulerLocal_eq k p _ (Nat.prime_of_mem_primeFactors hp)

theorem eulerWeight_prime_pow_succ (k p j : ℕ) (hp : p.Prime) :
    eulerWeight k (p^(j+1)) =
      2*((j:ℝ)+2)^k / ((p:ℝ)^j*((p:ℝ)-1)) := by
  have hcard : (p^(j+1)).divisors.card = j+2 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  unfold eulerWeight
  rw [Nat.primeFactors_prime_pow (by omega : j+1 ≠ 0) hp, Finset.card_singleton,
    pow_one, hcard, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hp.one_lt.le]
  push_cast
  ring

/-- A fixed polynomial-geometric majorant controls all prime-power tails. -/
theorem eulerWeight_prime_pow_tail (k p j : ℕ) (hp : p.Prime) :
    eulerWeight k (p^(j+1)) ≤
      (4/(p:ℝ))*(((j:ℝ)+2)^k*(1/2:ℝ)^j) := by
  rw [eulerWeight_prime_pow_succ k p j hp]
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hm : 0 < (p:ℝ)-1 := by linarith
  have h1 : 2/((p:ℝ)-1) ≤ 4/(p:ℝ) := by
    apply (div_le_div_iff₀ hm hp0).mpr; linarith
  have h2 : (p:ℝ)⁻¹ ≤ (1/2:ℝ) := by
    rw [← one_div (p:ℝ)]
    exact (div_le_div_iff₀ hp0 (by norm_num)).mpr (by linarith)
  calc
    _ = (2/((p:ℝ)-1))*(((j:ℝ)+2)^k*((p:ℝ)⁻¹)^j) := by
      rw [inv_pow]
      field_simp [hp0.ne', hm.ne'] <;> ring
    _ ≤ _ := by
      apply mul_le_mul h1
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) h2 _) (by positivity)
      · positivity
      · positivity

def geometricMajorant (k : ℕ) : ℝ := ∑' j : ℕ, ((j:ℝ)+2)^k*(1/2:ℝ)^j

theorem geometricMajorant_summable (k : ℕ) :
    Summable (fun j : ℕ => ((j:ℝ)+2)^k*(1/2:ℝ)^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (r := (1/2:ℝ)) (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have hh : Summable (fun j : ℕ => ((j+2:ℕ):ℝ)^k*(1/2:ℝ)^(j+2)) :=
    (summable_nat_add_iff 2).mpr h
  convert hh.mul_left (4:ℝ) using 1
  ext j
  push_cast
  rw [pow_add]
  norm_num <;> ring

theorem geometricMajorant_nonneg (k : ℕ) : 0 ≤ geometricMajorant k := by
  unfold geometricMajorant
  exact tsum_nonneg (fun _ => by positivity)

theorem eulerLocal_le (k p a : ℕ) (hp : p.Prime) :
    eulerLocal k p a ≤ 1 + 4*geometricMajorant k/(p:ℝ) := by
  unfold eulerLocal
  rw [Finset.sum_range_succ']
  simp only [pow_zero,eulerWeight_one]
  have h := Finset.sum_le_sum (s := Finset.range a)
    (fun j _ => eulerWeight_prime_pow_tail k p j hp)
  rw [← Finset.mul_sum] at h
  have hh := (geometricMajorant_summable k).sum_le_tsum (Finset.range a) (fun _ _ => by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4/(p:ℝ) by positivity)
  unfold geometricMajorant
  convert add_le_add_right (h.trans hh') 1 using 1 <;> ring

/-- A version of Bernoulli's inequality whose exponent is a natural number. -/
theorem bernoulli_nat (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 + (n:ℝ)*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith)
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hx) hx]

def eulerExponent (k : ℕ) : ℕ := ⌈4*geometricMajorant k⌉₊

theorem eulerLocal_mertens (k p a : ℕ) (hp : p.Prime) :
    eulerLocal k p a ≤ ((1-(p:ℝ)⁻¹)⁻¹)^(eulerExponent k) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (1:ℝ) < p := by linarith
  have hden : 0 < 1-(p:ℝ)⁻¹ := by
    have h := (inv_lt_one₀ hp0).mpr hp1
    linarith
  have hce : 4*geometricMajorant k ≤ (eulerExponent k:ℝ) := Nat.le_ceil _
  have hcmp : 1+(p:ℝ)⁻¹ ≤ (1-(p:ℝ)⁻¹)⁻¹ := by
    rw [← one_div (1-(p:ℝ)⁻¹)]
    apply (le_div_iff₀ hden).mpr
    nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  calc
    _ ≤ 1+4*geometricMajorant k/(p:ℝ) := eulerLocal_le k p a hp
    _ ≤ 1+(eulerExponent k:ℝ)*(p:ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_right hce (inv_nonneg.mpr hp0.le)]
    _ ≤ (1+(p:ℝ)⁻¹)^(eulerExponent k) := bernoulli_nat _ _ (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hcmp _

/-- Polylogarithmic Euler estimate using the existing elementary Mertens
    product bound from the Rankin release, not a new analytic hypothesis. -/
theorem divisor_euler_bound (k M y : ℕ) (hM : M ≠ 0) (hy : 2 ≤ y)
    (hs : M.primeFactors ⊆ y.primesLE) :
    (∑ d ∈ M.divisors, eulerWeight k d) ≤
      (Real.exp 6 * (1+Real.log (y:ℝ)))^(eulerExponent k) := by
  rw [divisor_euler_exact k M hM]
  let f (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹
  have hf (p : ℕ) (hp : p ∈ y.primesLE) : 1 ≤ f p := by
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hden : 0 < 1-(p:ℝ)⁻¹ := by
      have h := (inv_lt_one₀ hp0).mpr (show (1:ℝ)<p by linarith)
      linarith
    dsimp [f]
    rw [← one_div (1-(p:ℝ)⁻¹)]
    exact (le_div_iff₀ hden).mpr (by have h := inv_nonneg.mpr hp0.le; linarith)
  calc
    _ ≤ ∏ p ∈ M.primeFactors, (f p)^(eulerExponent k) := by
      apply Finset.prod_le_prod₀
      · intro p hp; exact Finset.sum_nonneg (fun _ _ => eulerWeight_nonneg _ _)
      · intro p hp; exact eulerLocal_mertens k p _ (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ M.primeFactors, f p)^(eulerExponent k) := by rw [Finset.prod_pow]
    _ ≤ (∏ p ∈ y.primesLE, f p)^(eulerExponent k) := by
      apply pow_le_pow_left₀
      · exact Finset.prod_nonneg (fun p hp => (zero_le_one.trans (hf p (hs hp))))
      · have he : y.primesLE.filter (fun p => p ∈ M.primeFactors) = M.primeFactors := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun hp => ⟨hs hp,hp⟩⟩
        rw [← he, Finset.prod_filter]
        apply Finset.prod_le_prod₀
        · intro p hp; split_ifs <;> linarith [hf p hp]
        · intro p hp; split_ifs <;> linarith [hf p hp]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hf p hp)))
      simpa only [ESCRankinPrimeEstimates.eulerProduct,Real.rpow_neg_one,f] using
        (ESCRankinPrimeEstimates.eulerProduct_one_le (N := y) hy)

/-- Extend the divisor-count product to a larger prime set by inserting
    factors equal to one. -/
private theorem tau_prod_on (n : ℕ) (P : Finset ℕ) (hn : n ≠ 0)
    (hP : n.primeFactors ⊆ P) : n.divisors.card = ∏ p ∈ P, (n.factorization p+1) := by
  rw [Nat.card_divisors hn]
  apply Finset.prod_subset hP
  intro p _ hp
  have h0 : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hp
  simp [h0]

theorem tau_submultiplicative (s t : ℕ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (s*t).divisors.card ≤ s.divisors.card*t.divisors.card := by
  classical
  let P := s.primeFactors ∪ t.primeFactors
  have hP : (s*t).primeFactors = P := Nat.primeFactors_mul hs ht
  rw [tau_prod_on (s*t) P (mul_ne_zero hs ht) (by simpa [hP]),
    tau_prod_on s P hs Finset.subset_union_left, tau_prod_on t P ht Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p _; positivity
  · intro p _
    rw [Nat.factorization_mul hs ht,Finsupp.add_apply]
    nlinarith [Nat.zero_le (s.factorization p*t.factorization p)]

theorem omega_subadditive (s t : ℕ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (s*t).primeFactors.card ≤ s.primeFactors.card+t.primeFactors.card := by
  rw [Nat.primeFactors_mul hs ht]
  exact Finset.card_union_le _ _

/-- The normalized kernel is submultiplicative even for shared primes. -/
theorem eulerWeight_submul (k s t : ℕ) (hs : s ≠ 0) (ht : t ≠ 0) :
    eulerWeight k (s*t) ≤ eulerWeight k s * eulerWeight k t := by
  have hsφ : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs)
  have htφ : 0 < (t.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht)
  have hφ : (s.totient:ℝ)*(t.totient:ℝ) ≤ ((s*t).totient:ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative s t
  have ho := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (omega_subadditive s t hs ht)
  have hτ : ((s*t).divisors.card:ℝ) ≤ (s.divisors.card:ℝ)*(t.divisors.card:ℝ) := by
    exact_mod_cast tau_submultiplicative s t hs ht
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ ((s*t).divisors.card:ℝ)) hτ k
  unfold eulerWeight
  calc
    _ ≤ ((2:ℝ)^(s.primeFactors.card+t.primeFactors.card) *
        ((s.divisors.card:ℝ)*(t.divisors.card:ℝ))^k) / ((s*t).totient:ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul ho hn (by positivity) (by positivity)) (by positivity)
    _ ≤ ((2:ℝ)^(s.primeFactors.card+t.primeFactors.card) *
        ((s.divisors.card:ℝ)*(t.divisors.card:ℝ))^k) / ((s.totient:ℝ)*(t.totient:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hsφ htφ) hφ
    _ = _ := by rw [pow_add,mul_pow,div_mul_div_comm]; ring

/-- A single fixed divisor in the cover can be removed by d=s*t, without
    requiring s and t to be coprime. -/
theorem euler_marginal_le (k M s : ℕ) (hM : M ≠ 0) (hs : s ≠ 0) :
    (∑ d ∈ M.divisors.filter (fun d => s ∣ d), eulerWeight k d) ≤
      eulerWeight k s * ∑ t ∈ M.divisors, eulerWeight k t := by
  classical
  let S := M.divisors.filter (fun d => s ∣ d)
  let T := S.image (fun d => d/s)
  have he (d : ℕ) (hd : d ∈ S) : s*(d/s)=d := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
  have hT : T ⊆ M.divisors := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
    have hdt : d/s ∣ d := ⟨s, by rw [mul_comm,he d hd]⟩
    exact Nat.mem_divisors.mpr ⟨hdt.trans (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1,hM⟩
  have hinj : Set.InjOn (fun d : ℕ => d/s) (S : Set ℕ) := by
    intro d hd b hb h
    exact (he d hd).symm.trans ((congrArg (fun u => s*u) h).trans (he b hb))
  change (∑ d ∈ S, eulerWeight k d) ≤ _
  calc
    _ ≤ ∑ d ∈ S, eulerWeight k s * eulerWeight k (d/s) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
      have ht0 : d/s ≠ 0 := by
        intro h; have hh := he d hd; rw [h,mul_zero] at hh; exact hd0 hh.symm
      conv_lhs => rw [← he d hd]
      exact eulerWeight_submul k s (d/s) hs ht0
    _ = eulerWeight k s * ∑ t ∈ T, eulerWeight k t := by
      rw [Finset.mul_sum]
      exact (Finset.sum_image (f := fun t => eulerWeight k s * eulerWeight k t) hinj).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hT (fun t _ _ => eulerWeight_nonneg k t))
      (eulerWeight_nonneg k s)

/-- Elementary pointwise bound for the marginal factor. -/
theorem totient_half_each_prime (n : ℕ) : n ≤ 2^n.primeFactors.card*n.totient := by
  classical
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ j =>
      rw [Nat.primeFactors_prime_pow (by omega : j+1 ≠ 0) hp,Finset.card_singleton,pow_one,
        Nat.totient_prime_pow_succ hp,pow_succ]
      have h : p ≤ 2*(p-1) := by have := hp.two_le; omega
      calc
        _ ≤ p^j*(2*(p-1)) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
  | coprime a b ha hb hab iha ihb =>
    rw [primeFactors_card_mul_of_coprime' (by omega : a ≠ 0) (by omega : b ≠ 0) hab,
      Nat.totient_mul hab,pow_add]
    exact (Nat.mul_le_mul iha ihb).trans_eq (by ring)

theorem eulerWeight_pointwise (k s : ℕ) (hs : s ≠ 0) :
    eulerWeight k s ≤ (4:ℝ)^s.primeFactors.card*(s.divisors.card:ℝ)^k/(s:ℝ) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hφ : 0 < (s.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs)
  have h := totient_half_each_prime s
  have h' : (s:ℝ) ≤ (2:ℝ)^s.primeFactors.card*(s.totient:ℝ) := by exact_mod_cast h
  unfold eulerWeight
  apply (div_le_div_iff₀ hφ hs0).mpr
  have hh := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ (2:ℝ)^s.primeFactors.card*(s.divisors.card:ℝ)^k by positivity)
  convert hh using 1 <;> rw [show (4:ℝ) = 2*2 by norm_num, mul_pow] <;> ring

theorem fixedMod_prime_subset (B y : ℕ) : (fixedMod B y).primeFactors ⊆ y.primesLE := by
  intro p hp
  have hne : (fixedMod B y).factorization p ≠ 0 := by
    simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
  have hp' : p ∈ (Nat.lcmUpto B).primeFactors ∧ p ≤ y := by
    by_contra h
    apply hne
    rw [fixedMod,smallPart_factorization,if_neg h]
  exact Nat.mem_primesLE.mpr ⟨hp'.2, Nat.prime_of_mem_primeFactors hp'.1⟩

/-- The actual 840-normalized cover kernel required by V11.1. -/
theorem fiberKernel_euler_bound (B y k : ℕ) (hy : 2 ≤ y) :
    (∑ d ∈ (fixedMod B y).divisors, fiberKernel d*(d.divisors.card:ℝ)^k) ≤
      840*(Real.exp 6*(1+Real.log (y:ℝ)))^(eulerExponent k) := by
  have h := divisor_euler_bound k (fixedMod B y) y (smallPart_pos y _).ne' hy
    (fixedMod_prime_subset B y)
  calc
    _ = 840*∑ d ∈ (fixedMod B y).divisors,eulerWeight k d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _; unfold fiberKernel eulerWeight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem fiberKernel_marginal_bound (B y k s : ℕ) (hy : 2 ≤ y) (hs : s ≠ 0) :
    (∑ d ∈ (fixedMod B y).divisors.filter (fun d => s ∣ d),
       fiberKernel d*(d.divisors.card:ℝ)^k) ≤
      840*((4:ℝ)^s.primeFactors.card*(s.divisors.card:ℝ)^k/(s:ℝ))*
        (Real.exp 6*(1+Real.log (y:ℝ)))^(eulerExponent k) := by
  let M := fixedMod B y
  have h := euler_marginal_le k M s (smallPart_pos y _).ne' hs
  have hE := divisor_euler_bound k M y (smallPart_pos y _).ne' hy (fixedMod_prime_subset B y)
  calc
    _ = 840*∑ d ∈ M.divisors.filter (fun d => s ∣ d),eulerWeight k d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _; unfold fiberKernel eulerWeight; ring
    _ ≤ 840*(eulerWeight k s * ∑ t ∈ M.divisors,eulerWeight k t) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul (eulerWeight_pointwise k s hs) hE
      · exact Finset.sum_nonneg (fun _ _ => eulerWeight_nonneg _ _)
      · positivity

end
end PrimeAvoidanceV11
