import ESCShiftedRankin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Local arithmetic laws for the elementary Rankin cover.
    Candidate source; no kernel verification is available in this environment. -/
namespace ESCShiftedRankin
open ESCDensityShifted ESCDensityK7
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

def firstWeight (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨weightAt c, by simp [weightAt]⟩

def secondWeight : ArithmeticFunction ℝ :=
  ⟨fun n => (tau 3 n : ℝ), by simp⟩

theorem firstWeight_one (c : ℝ) : firstWeight c 1 = 1 := by
  simp [firstWeight, weightAt]

theorem secondWeight_one : secondWeight 1 = 1 := by
  change ((tau 3 1:ℕ):ℝ) = 1
  exact_mod_cast (ArithmeticFunction.isMultiplicative_zeta.pow (k := 3)).map_one

theorem firstWeight_mul (c : ℝ) : (firstWeight c).IsMultiplicative := by
  constructor
  · exact firstWeight_one c
  · intro a b hab
    change weightAt c (a*b) = weightAt c a * weightAt c b
    by_cases ha : a = 0
    · simp [ha,weightAt]
    by_cases hb : b = 0
    · simp [hb,weightAt]
    have hd : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hp := Nat.prime_of_mem_primeFactors hpa
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,Nat.dvd_of_mem_primeFactors hpa,Nat.dvd_of_mem_primeFactors hpb⟩) hab
    rw [weightAt_product c _ (mul_ne_zero ha hb),weightAt_product c _ ha,
      weightAt_product c _ hb,Nat.primeFactors_mul ha hb,Finset.prod_union hd]

theorem secondWeight_mul : secondWeight.IsMultiplicative := by
  constructor
  · exact secondWeight_one
  · intro a b hab
    have h : (tau 3).IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
    change (tau 3 (a*b):ℝ) = (tau 3 a:ℝ)*(tau 3 b:ℝ)
    exact_mod_cast h.map_mul_of_coprime hab

theorem firstWeight_nonneg (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ firstWeight c n := by
  change 0 ≤ weightAt c n
  unfold weightAt
  positivity

theorem secondWeight_nonneg (n : ℕ) : 0 ≤ secondWeight n := by
  change 0 ≤ (tau 3 n:ℝ)
  positivity

theorem firstWeight_local (c : ℝ) (p : ℕ) (hp : p.Prime) (j : ℕ) :
    firstWeight c (p^(j+1)) = c*(p:ℝ)/((p:ℝ)-1) :=
  weightAt_prime_pow c p (j+1) hp (by omega)

theorem firstWeight_local_bounds (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3)
    (p : ℕ) (hp : p.Prime) : 1 ≤ c*(p:ℝ)/((p:ℝ)-1) ∧ c*(p:ℝ)/((p:ℝ)-1) ≤ 6 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  constructor
  · apply (le_div_iff₀ hp1).2
    nlinarith [mul_nonneg (show 0 ≤ c-1 by linarith) (show 0 ≤ (p:ℝ) by positivity)]
  · apply (div_le_iff₀ hp1).2
    nlinarith [mul_nonneg (show 0 ≤ 3-c by linarith) (show 0 ≤ (p:ℝ) by positivity)]

theorem firstWeight_local_mono (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3)
    (p : ℕ) (hp : p.Prime) : Monotone (fun j : ℕ => firstWeight c (p^j)) := by
  intro i j hij
  change firstWeight c (p^i) ≤ firstWeight c (p^j)
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simpa [firstWeight_one, firstWeight_local c p hp] using
        (firstWeight_local_bounds c hc hc3 p hp).1
  | succ i =>
    cases j with
    | zero => omega
    | succ j => rw [firstWeight_local c p hp, firstWeight_local c p hp]

theorem secondWeight_local_formula (p : ℕ) (hp : p.Prime) (j : ℕ) :
    secondWeight (p^j) = ((j:ℝ)+1)*((j:ℝ)+2)/2 := by
  change (tau 3 (p^j):ℝ) = _
  rw [show (3:ℕ)=2+1 by decide, tau_prime_pow p hp]
  have h' : (j+2).choose 2 * 2 = (j+2)*(j+1) := by
    simpa [Nat.choose_one_right, Nat.mul_comm, show j+2-1=j+1 by omega] using
      (Nat.choose_succ_right_eq (j+2) 1)
  have hh : (((j+2).choose 2:ℕ):ℝ)*2 = ((j:ℝ)+2)*((j:ℝ)+1) := by exact_mod_cast h'
  linarith

theorem secondWeight_local_mono (p : ℕ) (hp : p.Prime) :
    Monotone (fun j : ℕ => secondWeight (p^j)) := tau3_prime_pow_mono p hp

/-- For each p the two weight laws are submultiplicative on p-powers. -/
theorem firstWeight_local_submul (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3)
    (p : ℕ) (hp : p.Prime) (i j : ℕ) :
    firstWeight c (p^(i+j)) ≤ firstWeight c (p^i)*firstWeight c (p^j) := by
  cases i with
  | zero => simp [firstWeight_one]
  | succ i =>
    cases j with
    | zero => simp [firstWeight_one]
    | succ j =>
      rw [show i.succ+j.succ = (i+j+1)+1 by omega,
        firstWeight_local c p hp,firstWeight_local c p hp,firstWeight_local c p hp]
      have h := (firstWeight_local_bounds c hc hc3 p hp).1
      nlinarith [mul_nonneg (show 0 ≤ c*(p:ℝ)/((p:ℝ)-1) by linarith) (sub_nonneg.mpr h)]

theorem secondWeight_local_submul (p : ℕ) (hp : p.Prime) (i j : ℕ) :
    secondWeight (p^(i+j)) ≤ secondWeight (p^i)*secondWeight (p^j) := by
  simp only [secondWeight_local_formula p hp, Nat.cast_add]
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hj : 0 ≤ (j:ℝ) := by positivity
  nlinarith [mul_nonneg hi hj, mul_nonneg (sq_nonneg (i:ℝ)) hj,
    mul_nonneg hi (sq_nonneg (j:ℝ)), mul_nonneg (sq_nonneg (i:ℝ)) (sq_nonneg (j:ℝ))]

/-- A generic promotion of the local submultiplicative laws to all positive integers. -/
theorem submul_of_local (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hlocal : ∀ p : ℕ, p.Prime → ∀ i j : ℕ, f (p^(i+j)) ≤ f (p^i)*f (p^j))
    (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : f (a*b) ≤ f a*f b := by
  classical
  let P := a.primeFactors ∪ b.primeFactors
  have hprod (n : ℕ) (hn : n ≠ 0) (hsub : n.primeFactors ⊆ P) :
      f n = ∏ p ∈ P, f (p^(n.factorization p)) := by
    have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn
    rw [show f n = ∏ p ∈ n.primeFactors, f (p^(n.factorization p)) from
      by simpa only [Finsupp.prod, Nat.support_factorization] using h]
    apply Finset.prod_subset hsub
    intro p _ hp
    have hz : n.factorization p = 0 := by
      simpa only [← Nat.support_factorization,Finsupp.notMem_support_iff] using hp
    simp [hz,hf.1]
  have haP : a.primeFactors ⊆ P := Finset.subset_union_left
  have hbP : b.primeFactors ⊆ P := Finset.subset_union_right
  have habP : (a*b).primeFactors ⊆ P := by rw [Nat.primeFactors_mul ha hb]
  rw [hprod (a*b) (mul_ne_zero ha hb) habP,hprod a ha haP,hprod b hb hbP,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp; exact hnonneg _
  · intro p hp
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
    rw [Nat.factorization_mul ha hb,Finsupp.add_apply]
    exact hlocal p hpr _ _

theorem firstWeight_submul (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3)
    (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    firstWeight c (a*b) ≤ firstWeight c a * firstWeight c b :=
  submul_of_local _ (firstWeight_mul c) (firstWeight_nonneg c (by linarith))
    (firstWeight_local_submul c hc hc3) a b ha hb

theorem secondWeight_submul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    secondWeight (a*b) ≤ secondWeight a * secondWeight b :=
  submul_of_local _ secondWeight_mul secondWeight_nonneg secondWeight_local_submul a b ha hb

private theorem primeList_prod_ne_zero (l : List ℕ) (hl : ∀ p ∈ l,p.Prime) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hl p (by simp)).ne_zero (ih (fun q hq => hl q (by simp [hq])))

/-- Bound the weights of a prime list, including repeated primes. -/
theorem weight_prime_list_le (f : ArithmeticFunction ℝ) (hf : f 1 = 1)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hsub : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a*b) ≤ f a*f b)
    (hp : ∀ p : ℕ, p.Prime → f p ≤ 6) (l : List ℕ)
    (hl : ∀ p ∈ l,p.Prime) : f l.prod ≤ (6:ℝ)^l.length := by
  induction l with
  | nil => simp [hf]
  | cons p l ih =>
    have hpr := hl p (by simp)
    have htail : ∀ q ∈ l,q.Prime := fun q hq => hl q (by simp [hq])
    have hprod : l.prod ≠ 0 := primeList_prod_ne_zero l htail
    rw [List.prod_cons,List.length_cons,pow_succ]
    exact (hsub p l.prod hpr.ne_zero hprod).trans
      (by simpa [mul_comm] using mul_le_mul (hp p hpr) (ih htail) (hnonneg _) (by norm_num : (0:ℝ) ≤ 6))

/-- A uniform coarse divisor-card bound for the first weight. -/
theorem firstWeight_le_divisor_four (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3)
    (n : ℕ) (hn : n ≠ 0) : firstWeight c n ≤ (n.divisors.card:ℝ)^4 := by
  change weightAt c n ≤ _
  rw [weightAt_product c n hn, Nat.card_divisors hn, Nat.cast_prod, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by positivity) (by linarith)
  · intro p hp
    have he : n.factorization p ≠ 0 := by
      simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
    have he2 : (2:ℝ) ≤ ((n.factorization p+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n.factorization p+1 by omega)
    exact (firstWeight_local_bounds c hc hc3 p (Nat.prime_of_mem_primeFactors hp)).2.trans
      ((by norm_num : (6:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) he2 4))

theorem secondWeight_le_divisor_two (n : ℕ) (hn : n ≠ 0) : secondWeight n ≤ (n.divisors.card:ℝ)^2 := by
  change (tau 3 n:ℝ) ≤ _
  rw [show (3:ℕ)=2+1 by decide, tau_succ]
  push_cast
  calc
    _ ≤ ∑ _d ∈ n.divisors, (n.divisors.card:ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [tau_two]
      have hsub : d.divisors ⊆ n.divisors := by
        intro k hk
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hk).trans (Nat.dvd_of_mem_divisors hd),hn⟩
      exact_mod_cast Finset.card_le_card hsub
    _ = _ := by simp [pow_two]

/-- Reuse the explicit subpower divisor estimate already in the verified v7
    endpoint. This removes the need for a new infinite family of local suprema. -/
theorem weights_subpower (c η : ℝ) (hc : 2 < c) (hc3 : c ≤ 3) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      firstWeight c n ≤ C*(n:ℝ)^η ∧ secondWeight n ≤ C*(n:ℝ)^η := by
  obtain ⟨D,hD,hbound⟩ := ESCDepthDivisorBounds.divisor_pairs_rpow_bound (η/2) (by positivity)
  refine ⟨D^2,by nlinarith,?_⟩
  intro n hn
  have h := hbound n hn
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (n.divisors.card:ℝ)^2) h 2
  have hpow : ((n:ℝ)^(η/2))^2 = (n:ℝ)^η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
    norm_num
  rw [mul_pow,hpow] at hh
  have hfour : firstWeight c n ≤ D^2*(n:ℝ)^η :=
    (firstWeight_le_divisor_four c hc hc3 n hn.ne').trans (by simpa [← pow_mul] using hh)
  have hcard1 : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  have htwo : (n.divisors.card:ℝ)^2 ≤ (n.divisors.card:ℝ)^4 :=
    pow_le_pow_right₀ hcard1 (by decide)
  exact ⟨hfour,(secondWeight_le_divisor_two n hn.ne').trans (htwo.trans (by simpa [← pow_mul] using hh))⟩

def tilted (f : ArithmeticFunction ℝ) (r : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ)^r*f n,by simp⟩

theorem tilted_mul (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) (r : ℝ) :
    (tilted f r).IsMultiplicative := by
  constructor
  · simp [tilted,hf.1]
  · intro a b hab
    change ((a*b:ℕ):ℝ)^r*f (a*b) = ((a:ℝ)^r*f a)*((b:ℝ)^r*f b)
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),hf.map_mul_of_coprime hab]
    ring

theorem tilted_local_mono (f : ArithmeticFunction ℝ) (hnonneg : ∀ n, 0 ≤ f n)
    (hmono : ∀ p : ℕ,p.Prime → Monotone (fun j : ℕ => f (p^j)))
    (r : ℝ) (hr : 0 ≤ r) (p : ℕ) (hp : p.Prime) :
    Monotone (fun j : ℕ => tilted f r (p^j)) := by
  intro i j hij
  change ((p^i:ℕ):ℝ)^r*f (p^i) ≤ ((p^j:ℕ):ℝ)^r*f (p^j)
  exact mul_le_mul (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right hp.pos hij) hr) (hmono p hp hij)
      (hnonneg _) (by positivity)

def coeff (f : ArithmeticFunction ℝ) (r : ℝ) : ArithmeticFunction ℝ := divisorIncrement (tilted f r)

theorem coeff_nonneg (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hmono : ∀ p : ℕ,p.Prime → Monotone (fun j : ℕ => f (p^j)))
    (r : ℝ) (hr : 0 ≤ r) : ∀ n, 0 ≤ coeff f r n :=
  divisorIncrement_nonneg _ (tilted_mul f hf r) (tilted_local_mono f hnonneg hmono r hr)

theorem coeff_sum (f : ArithmeticFunction ℝ) (r : ℝ) (n : ℕ) :
    ∑ d ∈ n.divisors, coeff f r d = (n:ℝ)^r*f n :=
  divisorIncrement_sum (tilted f r) n

theorem coeff_mul (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) (r : ℝ) :
    (coeff f r).IsMultiplicative := by
  unfold coeff divisorIncrement
  have hμ : (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ).IsMultiplicative := by arith_mult
  exact (tilted_mul f hf r).mul hμ

#print axioms firstWeight_mul
#print axioms secondWeight_mul
#print axioms secondWeight_local_submul
#print axioms submul_of_local
#print axioms weights_subpower
#print axioms coeff_nonneg
#print axioms coeff_sum
end
end ESCShiftedRankin
