import QuarterBarrier.V06WaveRough
import Mathlib.Analysis.PSeries
import QuarterBarrier.Manuscript.NarrowAnalyticClosure

open scoped BigOperators
namespace QuarterBarrier.Manuscript.WaveEuler
noncomputable section

theorem prime_prod_one_add {U : ℕ} (hU : 3 ≤ U) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ U) :
    (∏ p ∈ P, (1+(p:ℝ)⁻¹)) ≤ 96*Real.exp 48*(1+logB U) := by
  classical
  let M := ∏ p ∈ P, p
  have hM : M ≠ 0 := (Finset.prod_pos fun p hp => (hP p hp).1.pos).ne'
  have hpM : M.primeFactors = P := Nat.primeFactors_prod fun p hp => (hP p hp).1
  let f (J : Finset ℕ) := ∏ p ∈ J, p
  have hinj : Set.InjOn f ↑P.powerset := by
    intro J hJ J' hJ' he
    have h₀ := Nat.primeFactors_prod fun p hp => (hP p ((Finset.mem_powerset.mp hJ) hp)).1
    have h₁ := Nat.primeFactors_prod fun p hp => (hP p ((Finset.mem_powerset.mp hJ') hp)).1
    rw [← h₀,← h₁]
    exact congrArg Nat.primeFactors he
  have hsub : P.powerset.image f ⊆ M.divisors := by
    intro n hn
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset J P id (Finset.mem_powerset.mp hJ),hM⟩
  have h1 := wave_smooth_harmonic (M := M) hU (fun p hp => hP p (hpM ▸ hp))
    (θ := 0) le_rfl (by norm_num) (by simp)
  simp only [Real.rpow_zero, one_div] at h1
  rw [Finset.prod_one_add]
  calc
    _ = ∑ n ∈ P.powerset.image f, (n:ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro J hJ
      change _ = ((∏ p ∈ J, p : ℕ) : ℝ)⁻¹
      rw [Nat.cast_prod,Finset.prod_inv_distrib]
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans h1

theorem prime_log_sum {y : ℕ} (hy : 3 ≤ y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ y) :
    (∑ p ∈ P, Real.log p / p) ≤ 2*logB y := by
  have hy0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hsub : P ⊆ y.factorial.primeFactors := by
    intro p hp
    have h := hP p hp
    exact Nat.mem_primeFactors.mpr ⟨h.1, Nat.dvd_factorial h.1.pos h.2, y.factorial_ne_zero⟩
  apply le_of_mul_le_mul_left _ hy0
  calc
    _ ≤ 2 * ∑ p ∈ P, (y.factorial.factorization p:ℝ) * Real.log p := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp',hpy⟩ := hP p hp
      have hd : y/p ≤ y.factorial.factorization p := by
        rw [Nat.factorization_factorial hp' (show Nat.log p y < Nat.log p y + 2 by omega)]
        simpa using (Finset.single_le_sum (f := fun i => y/p^i)
          (s := Finset.Ico 1 (Nat.log p y + 2)) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Finset.Ico 1 (Nat.log p y + 2) by simp))
      have ht : y ≤ 2 * y.factorial.factorization p * p := by
        have h1 : 1 ≤ y/p := (Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa)
        have h2 := Nat.mod_lt y hp'.pos
        have h3 := Nat.mod_add_div y p
        nlinarith
      have hdiv : (y:ℝ) / p ≤ 2 * y.factorial.factorization p :=
        (div_le_iff₀ (by exact_mod_cast hp'.pos)).mpr (by exact_mod_cast ht)
      have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.pos)
      convert mul_le_mul_of_nonneg_right hdiv hl using 1 <;> ring
    _ ≤ 2 * Real.log y.factorial := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))
    _ ≤ _ := by
      have h := Real.log_le_log
        (show (0:ℝ) < y.factorial by exact_mod_cast Nat.factorial_pos y)
        (show (y.factorial:ℝ) ≤ (y:ℝ)^y by exact_mod_cast Nat.factorial_le_pow y)
      rw [Real.log_pow] at h
      unfold logB
      linarith

def factor (c : ℝ) (p : ℕ) : ℝ := c/(1-(p:ℝ)⁻¹)
def delta (c r : ℝ) (p : ℕ) : ℝ := factor c p * Real.exp (r*Real.log p) - 1

private theorem reciprocal_sq_sum {U : ℕ} (hU : 1 ≤ U) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ U) :
    ∑ p ∈ P, ((p:ℝ)⁻¹)^2 ≤ 1 := by
  calc
    _ = ∑ p ∈ P, ((p:ℝ)^2)⁻¹ := by simp only [inv_pow]
    _ ≤ ∑ p ∈ Finset.Ioc 1 U, ((p:ℝ)^2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_Ioc.mpr ⟨(hP p hp).1.one_lt,(hP p hp).2⟩)
        (fun _ _ _ => by positivity)
    _ ≤ (1:ℝ)⁻¹-(U:ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by decide) hU
    _ ≤ 1 := by rw [inv_one]; exact sub_le_self _ (by positivity)

private theorem log_one_add_minor (x : ℝ) (hx : 0 ≤ x) :
    x ≤ Real.log (1+x)+x^2 := by
  have h1 : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have he : 1-(1+x)⁻¹ = x/(1+x) := by field_simp; ring
  have h' : x ≤ x/(1+x)+x^2 := by
    rw [show x/(1+x)+x^2 = (x+x^2*(1+x))/(1+x) by field_simp, le_div_iff₀ h1]
    nlinarith [pow_nonneg hx 3]
  linarith

theorem reciprocal_sum_le {U : ℕ} (hU : 3 ≤ U) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ U) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ Real.log (96*Real.exp 48*(1+logB U))+1 := by
  have hp (p : ℕ) : 0 < 1+(p:ℝ)⁻¹ := by positivity
  have hprod : 0 < ∏ p ∈ P, (1+(p:ℝ)⁻¹) := Finset.prod_pos (fun p _ => hp p)
  calc
    _ ≤ ∑ p ∈ P, (Real.log (1+(p:ℝ)⁻¹)+((p:ℝ)⁻¹)^2) :=
      Finset.sum_le_sum fun p _ => log_one_add_minor _ (by positivity)
    _ ≤ Real.log (∏ p ∈ P, (1+(p:ℝ)⁻¹)) + 1 := by
      rw [Finset.sum_add_distrib, Real.log_prod (fun p _ => (hp p).ne')]
      exact add_le_add le_rfl (reciprocal_sq_sum (by omega) P hP)
    _ ≤ _ := add_le_add (Real.log_le_log hprod (prime_prod_one_add hU P hP)) le_rfl

private theorem max_tilt_sum (P : Finset ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ p ∈ P, p.Prime ∧ r*Real.log p ≤ 100) :
    r*(∑ p ∈ P, Real.log p/p) ≤ 200 := by
  classical
  by_cases h : P.Nonempty
  · let y := P.max' h
    have hy : y ∈ P := Finset.max'_mem P h
    have hP' : ∀ p ∈ P, p ≤ y := fun p hp => Finset.le_max' P p hp
    have h2 := (hP y hy).1.two_le
    by_cases h3 : 3 ≤ y
    · have ht := mul_le_mul_of_nonneg_left (prime_log_sum h3 P
          (fun p hp => ⟨(hP p hp).1,hP' p hp⟩)) hr
      unfold logB at ht
      linarith [ (hP y hy).2 ]
    · have he : y = 2 := by omega
      have hPe : P = {2} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => by have := (hP p hp).1.two_le; have := hP' p hp; omega,
          fun hp => by simpa [hp,he] using hy⟩
      rw [hPe,Finset.sum_singleton]
      have h' := (hP y hy).2
      rw [he] at h'
      norm_num at h' ⊢
      linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem exp_tilt_bound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 100) :
    Real.exp x-1 ≤ x*Real.exp 100 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  exact (by linarith : Real.exp x-1 ≤ x*Real.exp x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hx)

private theorem local_tilt {c r : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2) (hr : 0 ≤ r)
    {p : ℕ} (hp : p.Prime) (hx : r*Real.log p ≤ 100) :
    0 ≤ delta c r p / p ∧
    delta c r p/p ≤ (c-1)/p+4*((p:ℝ)⁻¹)^2+4*Real.exp 100*(r*Real.log p/p) := by
  have hp₁ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hpi : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hp₁
  have hpn : 0 ≤ (p:ℝ)⁻¹ := inv_nonneg.mpr hp₀.le
  have hden : 0 < 1-(p:ℝ)⁻¹ := by linarith
  have hfc : c ≤ factor c p := by
    unfold factor
    exact le_div_self (by linarith) hden (by linarith)
  have hfm : factor c p ≤ 4 := by
    unfold factor
    exact (div_le_iff₀ hden).mpr (by linarith)
  have hfn : 0 ≤ factor c p := by linarith
  have he₀ : 0 ≤ r*Real.log p := mul_nonneg hr (Real.log_nonneg (by linarith))
  have hex : 1 ≤ Real.exp (r*Real.log p) := Real.one_le_exp he₀
  constructor
  · apply div_nonneg _ hp₀.le
    unfold delta
    linarith [le_mul_of_one_le_right hfn hex]
  · have hd : factor c p-c = factor c p*(p:ℝ)⁻¹ := by
      have h := div_mul_cancel₀ c hden.ne'
      change factor c p*(1-(p:ℝ)⁻¹)=c at h
      linarith only [h]
    have h₁ : factor c p-c ≤ 4*(p:ℝ)⁻¹ := hd.trans_le (mul_le_mul_of_nonneg_right hfm hpn)
    have h₂ := mul_le_mul_of_nonneg_left (exp_tilt_bound _ he₀ hx) hfn
    have h₃ := mul_le_mul_of_nonneg_right hfm (mul_nonneg he₀ (Real.exp_pos 100).le)
    rw [div_le_iff₀ hp₀]
    have hpi' : (p:ℝ)⁻¹*p = 1 := inv_mul_cancel₀ hp₀.ne'
    have he : ((c-1)/(p:ℝ)+4*((p:ℝ)⁻¹)^2+4*Real.exp 100*(r*Real.log p/p))*p =
        (c-1)+4*(p:ℝ)⁻¹+4*(r*Real.log p*Real.exp 100) := by
      field_simp
    rw [he,delta]
    nlinarith only [h₁,h₂,h₃]

/-- Uniform short-divisor Euler product with the exact exponent c−1,
including c=1. No prime number theorem or Mertens estimate is assumed. -/
theorem tilted_euler :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℕ) (c r : ℝ) (P : Finset ℕ),
      4 ≤ U → 1 ≤ c → c ≤ 2 → 0 ≤ r →
      (∀ p ∈ P, p.Prime ∧ p ≤ U ∧ r*Real.log p ≤ 100) →
      (∏ p ∈ P, (1+delta c r p/p)) ≤ C*(1+logB U)^(c-1) := by
  let K := 96*Real.exp 48
  let C := Real.exp (Real.log K+5+800*Real.exp 100)
  refine ⟨C,Real.exp_pos _,?_⟩
  intro U c r P hU hc hc' hr hP
  have hp1 (p : ℕ) (hp : p ∈ P) := local_tilt hc hc' hr (hP p hp).1 (hP p hp).2.2
  have hU₁ : 1 ≤ (U:ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
  have hL : 0 < 1+logB U := by have := Real.log_nonneg hU₁; unfold logB; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hLK : 0 ≤ Real.log K := Real.log_nonneg (by
    dsimp [K]; linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 48)])
  have hsum := reciprocal_sum_le (by omega : 3 ≤ U) P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
  change (∑ p ∈ P, (p:ℝ)⁻¹) ≤ Real.log (K*(1+logB U))+1 at hsum
  rw [Real.log_mul hK.ne' hL.ne'] at hsum
  have hsq := reciprocal_sq_sum (by omega : 1 ≤ U) P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
  have ht := max_tilt_sum P hr (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩)
  have hd : ∑ p ∈ P, delta c r p/p ≤
      (c-1)*(Real.log K+Real.log (1+logB U)+1)+4+800*Real.exp 100 := by
    refine (Finset.sum_le_sum fun p hp => (hp1 p hp).2).trans ?_
    simp_rw [div_eq_mul_inv (c-1)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum' := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hc)
    have hsq' := mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 4)
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*Real.exp 100 by positivity)
    have his : (∑ p ∈ P, r*Real.log p/p) = r*∑ p ∈ P, Real.log p/p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [his]
    linarith only [hsum',hsq',ht']
  have hb : (∏ p ∈ P, (1+delta c r p/p)) ≤ Real.exp (∑ p ∈ P, delta c r p/p) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [(hp1 p hp).1])
      (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (delta c r p/p))
  refine hb.trans ?_
  rw [Real.rpow_def_of_pos hL, show C = Real.exp (Real.log K+5+800*Real.exp 100) from rfl,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsmall := mul_le_mul_of_nonneg_right (show c-1 ≤ 1 by linarith) (show 0 ≤ Real.log K+1 by linarith)
  linarith only [hd,hsmall]

/-- Uniform lower bound for the sieve product after deleting arbitrary
primes. The constant comes from an elementary square-reciprocal tail. -/
theorem sieve_product_lower {U : ℕ} (hU : 3 ≤ U) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ U) :
    (4*(96*Real.exp 48*(1+logB U)))⁻¹ ≤ ∏ p ∈ P, (1-(p:ℝ)⁻¹) := by
  classical
  have hsq : (∑ p ∈ P, ((p:ℝ)⁻¹)^2) ≤ 3/4 := by
    simp_rw [inv_pow]
    have htail : (∑ p ∈ P.erase 2, ((p:ℝ)^2)⁻¹) ≤ 1/2 := by
      calc
        _ ≤ ∑ p ∈ Finset.Ioc 2 U, ((p:ℝ)^2)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
            have h := hP q hq
            have hq2 := h.1.two_le
            exact Finset.mem_Ioc.mpr ⟨by omega,h.2⟩
          · intros; positivity
        _ ≤ (2:ℝ)⁻¹-(U:ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by decide) (by omega)
        _ ≤ 1/2 := by rw [inv_eq_one_div]; exact sub_le_self _ (by positivity)
    by_cases h2 : 2 ∈ P
    · rw [← Finset.sum_erase_add P (fun p => ((p:ℝ)^2)⁻¹) h2]
      norm_num
      linarith
    · rw [Finset.erase_eq_of_notMem h2] at htail
      linarith
  have hlocal (p : ℕ) (hp : p ∈ P) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1 := by
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.pos
    exact ⟨by positivity, inv_le_one_of_one_le₀ hp1⟩
  have hl : (1:ℝ)/4 ≤ ∏ p ∈ P, (1-((p:ℝ)⁻¹)^2) := by
    refine (show (1:ℝ)/4 ≤ 1 - (∑ p ∈ P, ((p:ℝ)⁻¹)^2) by linarith).trans ?_
    apply sub_sum_le_prod_sub
    intro p hp
    exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (hlocal p hp).1 (sub_nonneg.mpr (hlocal p hp).2)]⟩
  have hn : 0 ≤ ∏ p ∈ P, (1-(p:ℝ)⁻¹) := Finset.prod_nonneg fun p hp =>
    sub_nonneg.mpr (hlocal p hp).2
  have hu : 0 < 96*Real.exp 48*(1+logB U) := by
    have hh : 0 ≤ logB U := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
    positivity
  have he : (∏ p ∈ P, (1-((p:ℝ)⁻¹)^2)) =
      (∏ p ∈ P, (1-(p:ℝ)⁻¹))*(∏ p ∈ P, (1+(p:ℝ)⁻¹)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => by ring)
  rw [he] at hl
  have hmul := mul_le_mul_of_nonneg_left (prime_prod_one_add hU P hP) hn
  have hl' := hl.trans hmul
  rw [inv_eq_one_div,div_le_iff₀ (by positivity : 0 < 4*(96*Real.exp 48*(1+logB U)))]
  nlinarith only [hl']

#print axioms sieve_product_lower

#print axioms tilted_euler
#print axioms prime_prod_one_add
end
end QuarterBarrier.Manuscript.WaveEuler
