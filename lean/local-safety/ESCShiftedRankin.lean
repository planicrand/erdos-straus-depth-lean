import ESCDensityShifted
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.ArithMult
import Mathlib.Tactic

/-! Finite CRT/Rankin majorants for the elementary shifted mean proof.
    This is an unbuilt proof candidate. The sorted-prime cutoff and uniform
    Euler-product estimates in SHIFTED_RANKIN_PROOF.md are not yet formalized.
    The finite assembly below does not assume a shifted correlation theorem. -/
namespace ESCShiftedRankin
open scoped BigOperators
open ESCDensityShifted
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

theorem weightAt_product (c : ℝ) (n : ℕ) (hn : n ≠ 0) :
    weightAt c n = ∏ p ∈ n.primeFactors, c*(p:ℝ)/((p:ℝ)-1) := by
  classical
  have hφ : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp : ∀ p ∈ n.primeFactors, 0 < (p:ℝ)-1 := by
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hprod : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := Finset.prod_pos hp
  have hh := Nat.totient_mul_prod_primeFactors n
  have hhR : (n.totient:ℝ)*(∏ p ∈ n.primeFactors,(p:ℝ)) =
      (n:ℝ)*(∏ p ∈ n.primeFactors,((p:ℝ)-1)) := by
    have he : (∏ p ∈ n.primeFactors,((p-1:ℕ):ℝ)) = ∏ p ∈ n.primeFactors,((p:ℝ)-1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]
    have hc := congrArg (fun x : ℕ => (x:ℝ)) hh
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    rw [he] at hc
    exact hc
  unfold weightAt
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  apply (div_eq_div_iff hφ.ne' hprod.ne').mpr
  calc
    _ = c^n.primeFactors.card * ((n:ℝ)*(∏ p ∈ n.primeFactors, ((p:ℝ)-1))) := by ring
    _ = c^n.primeFactors.card * ((n.totient:ℝ)*(∏ p ∈ n.primeFactors,(p:ℝ))) := by rw [← hhR]
    _ = _ := by ring

theorem weightAt_prime_pow (c : ℝ) (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    weightAt c (p^k) = c*(p:ℝ)/((p:ℝ)-1) := by
  rw [weightAt_product c _ (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow _ hk,
    hp.primeFactors, Finset.prod_singleton]

theorem tau3_prime_pow_mono (p : ℕ) (hp : p.Prime) :
    Monotone (fun j : ℕ => (ESCDensityK7.tau 3 (p^j):ℝ)) := by
  intro a b hab
  change (ESCDensityK7.tau 3 (p^a):ℝ) ≤ (ESCDensityK7.tau 3 (p^b):ℝ)
  rw [show (3:ℕ)=2+1 by decide, ESCDensityK7.tau_prime_pow p hp,
    ESCDensityK7.tau_prime_pow p hp]
  exact_mod_cast Nat.choose_le_choose 2 (show a+2 ≤ b+2 by omega)

/-- Count the simultaneous divisibility conditions on the two linear forms. -/
def hits (T d e : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 T).filter (fun m => d ∣ 4*m-1 ∧ e ∣ m)

theorem affine_modEq_one {m d : ℕ} (hm : 0 < m) (hd : d ∣ 4*m-1) :
    4*m ≡ 1 [MOD d] := by
  have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  simpa only [show 4*m-1+1 = 4*m by omega, zero_add] using h

/-- If the system is nonempty, its two moduli are automatically coprime,
    and the coefficient four is invertible modulo the first modulus. -/
theorem compatible_moduli {m d e : ℕ} (hm : 0 < m)
    (hd : d ∣ 4*m-1) (he : e ∣ m) : d.Coprime e ∧ d.Coprime 4 := by
  have h := affine_modEq_one hm hd
  have h₁ : (4:ℕ).Coprime d := Nat.coprime_of_mul_modEq_one m h
  have h₂ : m.Coprime d := Nat.coprime_of_mul_modEq_one 4 (by simpa [Nat.mul_comm] using h)
  exact ⟨Nat.Coprime.coprime_dvd_right he h₂.symm, h₁.symm⟩

theorem hits_same_residue {T d e m n : ℕ} (hm : m ∈ hits T d e)
    (hn : n ∈ hits T d e) : m ≡ n [MOD d*e] := by
  have hm' := Finset.mem_filter.mp hm
  have hn' := Finset.mem_filter.mp hn
  have hp := (Finset.mem_Ioc.mp hm'.1).1
  have hq := (Finset.mem_Ioc.mp hn'.1).1
  have hc := compatible_moduli hp hm'.2.1 hm'.2.2
  have hd : m ≡ n [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime hc.2
      ((affine_modEq_one hp hm'.2.1).trans (affine_modEq_one hq hn'.2.1).symm)
  have he : m ≡ n [MOD e] :=
    (Nat.modEq_zero_iff_dvd.mpr hm'.2.2).trans (Nat.modEq_zero_iff_dvd.mpr hn'.2.2).symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc.1).mp ⟨hd,he⟩

/-- Injection into the set of quotients, avoiding a CRT counting oracle. -/
theorem hits_card_le (T d e : ℕ) : (hits T d e).card ≤ T/(d*e)+1 := by
  classical
  let q := d*e
  have hsub : (hits T d e).image (fun m => m/q) ⊆ Finset.range (T/q+1) := by
    intro a ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    have hmt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmt))
  have hinj : Set.InjOn (fun m : ℕ => m/q) ↑(hits T d e) := by
    intro m hm n hn hdiv
    exact Nat.ext_div_modEq hdiv (hits_same_residue hm hn)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

theorem hits_card_real (T d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hde : d*e ≤ T) : ((hits T d e).card:ℝ) ≤ 2*(T:ℝ)/((d:ℝ)*(e:ℝ)) := by
  have hq : 0 < ((d*e:ℕ):ℝ) := by positivity
  have h₁ : ((T/(d*e):ℕ):ℝ) ≤ (T:ℝ)/((d*e:ℕ):ℝ) := by
    apply (le_div_iff₀ hq).2
    exact_mod_cast Nat.div_mul_le_self T (d*e)
  have h₂ : (1:ℝ) ≤ (T:ℝ)/((d*e:ℕ):ℝ) := (le_div_iff₀ hq).2 (by simpa only [one_mul] using (show ((d*e:ℕ):ℝ) ≤ (T:ℝ) by exact_mod_cast hde))
  have h₃ : ((hits T d e).card:ℝ) ≤ ((T/(d*e):ℕ):ℝ)+1 := by
    exact_mod_cast hits_card_le T d e
  rw [Nat.cast_mul] at h₁ h₂
  rw [mul_div_assoc]
  linarith

/-- A single truncated positive divisor expansion. S will consist of
    smooth pairs with d*e ≤ T, but its definition is independent of smoothness. -/
def majorant (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ S, if a.1 ∣ 4*m-1 ∧ a.2 ∣ m then g a.1*h a.2 else 0

def harmonicMass (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ) : ℝ :=
  ∑ a ∈ S, g a.1*h a.2/((a.1:ℝ)*(a.2:ℝ))

theorem majorant_nonneg (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n) (m : ℕ) :
    0 ≤ majorant S g h m := by
  unfold majorant
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> first | exact mul_nonneg (hg _) (hh _) | exact le_rfl

/-- The analytic main term of a truncated positive divisor sum is its
    harmonic mass times 2T. No upper-bound sieve hypothesis. -/
theorem majorant_mean (T : ℕ) (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    (hS : ∀ a ∈ S, 0 < a.1 ∧ 0 < a.2 ∧ a.1*a.2 ≤ T) :
    (∑ m ∈ Finset.Ioc 0 T, majorant S g h m) ≤ 2*(T:ℝ)*harmonicMass S g h := by
  classical
  unfold majorant harmonicMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hs := hS a ha
  have he : (∑ m ∈ Finset.Ioc 0 T,
      if a.1 ∣ 4*m-1 ∧ a.2 ∣ m then g a.1*h a.2 else 0) =
      ((hits T a.1 a.2).card:ℝ)*(g a.1*h a.2) := by
    rw [← Finset.sum_filter]
    simp [hits,nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ (2*(T:ℝ)/((a.1:ℝ)*(a.2:ℝ)))*(g a.1*h a.2) :=
      mul_le_mul_of_nonneg_right (hits_card_real T a.1 a.2 hs.1 hs.2.1 hs.2.2)
        (mul_nonneg (hg _) (hh _))
    _ = _ := by ring

/-- A divisor rectangle contained in S gives a pointwise positive lower
    bound on the majorant, usable with tilted multiplicative functions. -/
theorem majorant_of_divisors (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ) (m a b : ℕ)
    (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    (ha : a ∣ 4*m-1) (hb : b ∣ m)
    (hS : a.divisors ×ˢ b.divisors ⊆ S) :
    (∑ d ∈ a.divisors,g d)*(∑ e ∈ b.divisors,h e) ≤ majorant S g h m := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product' a.divisors b.divisors (fun i j => g i * h j)]
  unfold majorant
  calc
    _ = ∑ x ∈ a.divisors ×ˢ b.divisors,
        if x.1 ∣ 4*m-1 ∧ x.2 ∣ m then g x.1*h x.2 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_product.mp hx
      rw [if_pos ⟨(Nat.dvd_of_mem_divisors hx'.1).trans ha,
        (Nat.dvd_of_mem_divisors hx'.2).trans hb⟩]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun x _ _ => by
      split_ifs <;> first | exact mul_nonneg (hg _) (hh _) | exact le_rfl)

/-- Telescoping coefficients at prime powers, for any nondecreasing local law. -/
def increment (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then f 0 else f j-f (j-1)

theorem increment_nonneg (f : ℕ → ℝ) (hf : Monotone f) (h₀ : 0 ≤ f 0) :
    ∀ j, 0 ≤ increment f j := by
  intro j
  unfold increment
  split_ifs with h
  · exact h₀
  · exact sub_nonneg.mpr (hf (by omega))

theorem sum_increment (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), increment f j) = f k := by
  induction k with
  | zero => simp [increment]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    simp [increment] <;> ring

/-- Global nonnegative divisor coefficients via Möbius inversion.
    The prime-power identity is derived by subtracting consecutive prefix sums. -/
def divisorIncrement (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f * (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ)

theorem divisorIncrement_sum (f : ArithmeticFunction ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, divisorIncrement f d) = f n := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  have h : divisorIncrement f * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) = f := by
    unfold divisorIncrement
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  rw [h]

theorem divisorIncrement_prime_pow (f : ArithmeticFunction ℝ) (p : ℕ)
    (hp : p.Prime) (j : ℕ) :
    divisorIncrement f (p^(j+1)) = f (p^(j+1))-f (p^j) := by
  have h (k : ℕ) : (∑ i ∈ Finset.range (k+1), divisorIncrement f (p^i)) = f (p^k) := by
    have hh := divisorIncrement_sum f (p^k)
    rw [Nat.divisors_prime_pow hp, Finset.sum_map] at hh
    exact hh
  have hh := h (j+1)
  rw [Finset.sum_range_succ, h j] at hh
  linarith

theorem divisorIncrement_nonneg (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative)
    (hmono : ∀ p : ℕ, p.Prime → Monotone (fun j : ℕ => f (p^j))) :
    ∀ n, 0 ≤ divisorIncrement f n := by
  classical
  have hmult : (divisorIncrement f).IsMultiplicative := by
    unfold divisorIncrement
    have hμ : (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ).IsMultiplicative := by
      arith_mult
    exact hf.mul hμ
  intro n
  by_cases hn : n=0
  · simp [hn]
  · rw [show divisorIncrement f n = ∏ p ∈ n.primeFactors,
        divisorIncrement f (p^(n.factorization p)) from by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (ArithmeticFunction.IsMultiplicative.multiplicative_factorization (divisorIncrement f) hmult hn)]
    apply Finset.prod_nonneg
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have he : n.factorization p ≠ 0 := by
      simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hj, divisorIncrement_prime_pow f p hpr]
    exact sub_nonneg.mpr (hmono p hpr (Nat.le_succ j))

/-- A Rankin tilt converts a prefix-size lower bound into a scalar saving. -/
theorem rankin_scalar (F V A C r : ℝ) (hF : 0 ≤ F) (hA : 0 < A)
    (hr : 0 ≤ r) (hCA : A ≤ C) (hV : C^r*F ≤ V) :
    F ≤ A^(-r)*V := by
  have hp := Real.rpow_le_rpow hA.le hCA hr
  have hmul : A^r*F ≤ V := (mul_le_mul_of_nonneg_right hp hF).trans hV
  have hpow : 0 < A^r := Real.rpow_pos_of_pos hA r
  rw [Real.rpow_neg hA.le]
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hmul)

/-- First crossing in an arbitrary list of factors, with a running product.
    The input list can be obtained by sorting the prime factorization. -/
theorem first_crossing (l : List ℕ) (v Y : ℝ) (hv : v ≤ Y) :
    v*(l.prod:ℝ) ≤ Y ∨
      ∃ (a : List ℕ) (p : ℕ) (b : List ℕ), l = a++p::b ∧
        v*(a.prod:ℝ) ≤ Y ∧ Y < v*(a.prod:ℝ)*(p:ℝ) := by
  induction l generalizing v with
  | nil => left; simpa using hv
  | cons p l ih =>
    by_cases h : v*(p:ℝ) ≤ Y
    · rcases ih (v*(p:ℝ)) h with hgood | ⟨a,q,b,he,ha,hcross⟩
      · left; simpa [List.prod_cons, Nat.cast_mul, mul_assoc] using hgood
      · right
        refine ⟨p::a,q,b,by simp [he],?_,?_⟩
        · simpa [List.prod_cons,Nat.cast_mul,mul_assoc] using ha
        · simpa [List.prod_cons,Nat.cast_mul,mul_assoc] using hcross
    · right
      exact ⟨[],p,l,rfl,by simpa using hv,by simpa using lt_of_not_ge h⟩

/-- Lower bound on the product of a list of rough factors. -/
theorem rough_product (l : List ℕ) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ p ∈ l,z ≤ (p:ℝ)) : z^l.length ≤ (l.prod:ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have htail := ih (fun q hq => h q (by simp [hq]))
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ]
    calc
      _ ≤ (l.prod:ℝ)*z := mul_le_mul_of_nonneg_right htail hz
      _ ≤ (l.prod:ℝ)*(p:ℝ) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := mul_comm _ _

/-- A quantitative bound on the number of rough factors. -/
theorem rough_log_count (l : List ℕ) (z X : ℝ) (hz : 1 < z) (hX : 1 ≤ X)
    (hrough : ∀ p ∈ l,z ≤ (p:ℝ)) (hprod : (l.prod:ℝ) ≤ X^3) :
    (l.length:ℝ)*Real.log z ≤ 3*Real.log X := by
  have hp := (rough_product l z (by linarith) hrough).trans hprod
  have hl := Real.log_le_log (pow_pos (by linarith : 0 < z) _) hp
  rw [Real.log_pow,Real.log_pow] at hl
  simpa using hl

/-- The saving from a dyadic Rankin tilt beats the factor 6^(6u).
    Use log 6 <= log 8 = 3 log 2 <= 3; no decimal approximations. -/
theorem bucket_decay (u : ℝ) (hu : 0 ≤ u) :
    Real.exp ((6*Real.log 6-25)*u) ≤ Real.exp (-u) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog : Real.log 6 ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ)≤8)
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith
  exact Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_right (show 6*Real.log 6-25 ≤ -1 by linarith) hu
    linarith)

/-- Geometric summation for a finite number of dyadic prime-size buckets. -/
theorem geometric_half (N : ℕ) : (∑ j ∈ Finset.range N,(1/2:ℝ)^j) ≤ 2 := by
  have h : (∑ j ∈ Finset.range N,(1/2:ℝ)^j) + 2*(1/2:ℝ)^N = 2 := by
    induction N with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  linarith [show 0 ≤ (1/2:ℝ)^N by positivity]

/-- Abstract assembly for the concrete nonnegative divisor majorants.
    Remaining mathematical inputs are their construction/pointwise cover
    and ordinary Euler-product bounds; neither is a shifted mean theorem. -/
structure RankinTerm (T : ℕ) where
  S : Finset (ℕ × ℕ)
  g : ℕ → ℝ
  h : ℕ → ℝ
  scale : ℝ
  hg : ∀ n, 0 ≤ g n
  hh : ∀ n, 0 ≤ h n
  hscale : 0 ≤ scale
  hS : ∀ a ∈ S, 0 < a.1 ∧ 0 < a.2 ∧ a.1*a.2 ≤ T

def RankinTerm.eval {T : ℕ} (r : RankinTerm T) (m : ℕ) : ℝ :=
  r.scale * majorant r.S r.g r.h m

def RankinTerm.mass {T : ℕ} (r : RankinTerm T) : ℝ :=
  r.scale * harmonicMass r.S r.g r.h

theorem RankinTerm.mean {T : ℕ} (r : RankinTerm T) :
    (∑ m ∈ Finset.Ioc 0 T,r.eval m) ≤ 2*(T:ℝ)*r.mass := by
  unfold RankinTerm.eval RankinTerm.mass
  rw [← Finset.mul_sum]
  calc
    _ ≤ r.scale*(2*(T:ℝ)*harmonicMass r.S r.g r.h) :=
      mul_le_mul_of_nonneg_left (majorant_mean T r.S r.g r.h r.hg r.hh r.hS) r.hscale
    _ = _ := by ring

theorem mean_of_rankin_terms {T N : ℕ} (f : ℕ → ℝ) (r : Fin N → RankinTerm T)
    (L : ℝ) (hL : 0 ≤ L)
    (hcover : ∀ m ∈ Finset.Ioc 0 T, f m ≤ ∑ j,(r j).eval m)
    (hmass : ∀ j : Fin N, (r j).mass ≤ L*(1/2:ℝ)^j.val) :
    (∑ m ∈ Finset.Ioc 0 T, f m) ≤ 4*(T:ℝ)*L := by
  classical
  have hgeo : (∑ j : Fin N,(1/2:ℝ)^j.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact geometric_half N
  calc
    _ ≤ ∑ m ∈ Finset.Ioc 0 T, ∑ j,(r j).eval m := Finset.sum_le_sum hcover
    _ = ∑ j,∑ m ∈ Finset.Ioc 0 T,(r j).eval m := Finset.sum_comm
    _ ≤ ∑ j,2*(T:ℝ)*(r j).mass := Finset.sum_le_sum (fun j _ => (r j).mean)
    _ ≤ ∑ j,2*(T:ℝ)*(L*(1/2:ℝ)^j.val) := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hmass j) (by positivity))
    _ = 2*(T:ℝ)*L*(∑ j : Fin N,(1/2:ℝ)^j.val) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ 4*(T:ℝ)*L := by
      have h := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ 2*(T:ℝ)*L by positivity)
      linarith

/-- The exact interface for completing the elementary route. Its hypotheses
    describe concrete finite positive divisor majorants rather than a shifted
    sieve estimate. The construction of these terms is in the paper proof,
    but has not yet been implemented in Lean. -/
def RankinCoverInput : Prop :=
  ∀ c : ℝ, 2 < c → c ≤ 3 → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℕ, 1 ≤ T → ∃ N : ℕ, ∃ r : Fin N → RankinTerm T,
      (∀ m ∈ Finset.Ioc 0 T, shifted c m ≤ ∑ j,(r j).eval m) ∧
      (∀ j : Fin N, (r j).mass ≤
        (A*(1+Real.log (T:ℝ))^(c+1))*(1/2:ℝ)^j.val)

theorem shifted_mean_from_rankin_cover (h : RankinCoverInput) : ShiftedMeanInput := by
  intro c hc hc3
  obtain ⟨A,hA,hcover⟩ := h c hc hc3
  refine ⟨4*A,by positivity,?_⟩
  intro T hT
  obtain ⟨N,r,hr,hmass⟩ := hcover T hT
  have hL : 0 ≤ 1+Real.log (T:ℝ) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ T by exact_mod_cast hT)]
  have hb := mean_of_rankin_terms (shifted c) r
    (A*(1+Real.log (T:ℝ))^(c+1)) (by positivity) hr hmass
  calc
    _ ≤ 4*(T:ℝ)*(A*(1+Real.log (T:ℝ))^(c+1)) := hb
    _ = _ := by ring

#print axioms weightAt_product
#print axioms weightAt_prime_pow
#print axioms tau3_prime_pow_mono
#print axioms shifted_mean_from_rankin_cover
#print axioms hits_card_real
#print axioms majorant_mean
#print axioms majorant_of_divisors
#print axioms sum_increment
#print axioms divisorIncrement_nonneg
#print axioms rankin_scalar
#print axioms first_crossing
#print axioms rough_log_count
#print axioms bucket_decay
#print axioms mean_of_rankin_terms
end
end ESCShiftedRankin
