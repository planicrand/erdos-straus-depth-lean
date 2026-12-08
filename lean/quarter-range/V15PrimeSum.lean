import V15Bounds

namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

/-- We intentionally lose one power of the cutoff to avoid an integral
comparison. Increasing the fixed moment order compensates for this. -/
def C2 : ℝ := 1+∑' n : ℕ,(n:ℝ)^(-2:ℝ)

theorem C2_pos : 0<C2 := by
  unfold C2
  have h : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-2:ℝ) := tsum_nonneg (fun n => by positivity)
  linarith

theorem inv_square_sum (I : Finset ℕ) : (∑ q∈I,(q:ℝ)^(-2:ℝ))≤C2 := by
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1)
  have h := hs.sum_le_tsum I (fun _ _ => by positivity)
  unfold C2; linarith

theorem sum_inv_powers (I : Finset ℕ) (m : ℕ) (z : ℝ) (hm : 2 ≤ m)
    (hz : 0<z) (hI : ∀ q∈I,z≤(q:ℝ)) :
    (∑ q∈I,1/(q:ℝ)^m)≤C2/z^(m-2) := by
  have hpoint (q : ℕ) (hq : q∈I) : 1/(q:ℝ)^m≤(q:ℝ)^(-2:ℝ)/z^(m-2) := by
    have hq0 : 0<(q:ℝ) := hz.trans_le (hI q hq)
    have hp := pow_le_pow_left₀ hz.le (hI q hq) (m-2)
    rw [Real.rpow_neg hq0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    have hzpow : 0<z^(m-2) := pow_pos hz _
    have hqpow : 0<(q:ℝ)^2 := pow_pos hq0 _
    apply (div_le_div_iff₀ (pow_pos hq0 _) hzpow).mpr
    have he : (q:ℝ)^m = (q:ℝ)^2*(q:ℝ)^(m-2) := by
      rw [← pow_add]; congr 1; omega
    rw [he]
    calc
      _ = z^(m-2) := by ring
      _ ≤ (q:ℝ)^(m-2) := hp
      _ = _ := by field_simp [hqpow.ne'] <;> ring
  calc
    _ ≤ ∑ q∈I,(q:ℝ)^(-2:ℝ)/z^(m-2) := Finset.sum_le_sum hpoint
    _ = (∑ q∈I,(q:ℝ)^(-2:ℝ))/z^(m-2) := (Finset.sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right (inv_square_sum I) (by positivity)

theorem freePrime_spec {B y q : ℕ} (hq : q∈freePrimes B y) : q.Prime ∧ y<q := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hq
  exact ⟨Nat.prime_of_mem_primeFactors h1,h2⟩

theorem freePrimes_all_fixed (B : ℕ) : freePrimes B B = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hp,hqB⟩ := freePrime_spec hq
  have hne : (Nat.lcmUpto B).factorization q ≠ 0 := by
    simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using (Finset.mem_filter.mp hq).1
  rw [Nat.factorization_lcmUpto B hp] at hne
  have hB0 : B≠0 := by intro he; subst B; simpa using hne
  have hh := Nat.pow_log_le_self q hB0
  have hqp : q≤q^Nat.log q B := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1≤Nat.log q B by omega)
  exact (not_lt_of_ge (hqp.trans hh)) hqB

/-- A bound on the exact total load moment with no sum over moduli or primes
left on the right. Large q uses the crude estimate; small q uses all three
regions. -/
theorem load_sum_bound (B y k T : ℕ) (c C S u Q : ℝ)
    (hB : 2≤B) (hy : 2≤y) (hk : 4≤k) (hT : 840≤T) (hc : 1<c) (hc3 : c≤3)
    (hC : 0<C) (hS : 0<S) (hu : 0≤u) (hu2 : u≤1/2) (hcost : u*Real.log (y:ℝ)≤1)
    (hQ : 0<Q) (hsize : 8*(S*Q)^2≤(T:ℝ))
    (hreg : ∀ (B y q s : ℕ) (I : Finset ℕ), 2≤B → (q=1 ∨ q.Prime) →
      I⊆Finset.Icc 2 B → (∀ R∈I,R≠840 ∧ q∣roughPart y R ∧ 8*(smallPart y R*q)*(smallPart y R*q)≤R) →
      (∑ R∈I,if smallPart y R=s then rawEnvelope W840 y c R else 0) ≤ C/(q:ℝ)*(L B)^(c+2)) :
    (∑ q∈freePrimes B y,deterministicMoment W840 B y c (loadModuli B y q) k) ≤
      C2*(crudeC y k B/Q^(k-3)+(4:ℝ)^k*((crudeC y k T+exceptionC B y k S u)/(y:ℝ)^(k-3)+regularC B y k c C/(y:ℝ)^(k-2))) := by
  classical
  let P := freePrimes B y
  let P₁ := P.filter (fun q : ℕ => Q<(q:ℝ))
  let P₂ := P.filter (fun q : ℕ => (q:ℝ)≤Q)
  let f (q : ℕ) := deterministicMoment W840 B y c (loadModuli B y q) k
  have hsub (q : ℕ) : loadModuli B y q⊆Finset.Icc 2 B := Finset.filter_subset _ _
  have hd (q R : ℕ) (hR : R∈loadModuli B y q) : q∣roughPart y R := (Finset.mem_filter.mp hR).2
  have hlarge (q : ℕ) (hq : q∈P₁) := crude_bound B y k B q c (loadModuli B y q) hy (by omega) hB hc hc3
    (Or.inr (freePrime_spec (Finset.mem_filter.mp hq).1).1) (hsub q) (hd q)
  have hsmall (q : ℕ) (hq : q∈P₂) := three_region_bound B y k T q c C S u Q (loadModuli B y q) hB hy (by omega) hT hc hc3 hC hS hu hu2 hcost
    (Or.inr (freePrime_spec (Finset.mem_filter.mp hq).1).1) (Finset.mem_filter.mp hq).2 hsize (hsub q) (hd q) hreg
  have hsplit : (∑ q∈P,f q)=(∑ q∈P₁,f q)+(∑ q∈P₂,f q) := by
    unfold P₁ P₂
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : Q<(q:ℝ)
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  have h1 := sum_inv_powers P₁ (k-1) Q (by omega) hQ (fun q hq => (Finset.mem_filter.mp hq).2.le)
  have h2 := sum_inv_powers P₂ (k-1) (y:ℝ) (by omega) (by positivity) (fun q hq => by exact_mod_cast (freePrime_spec (Finset.mem_filter.mp hq).1).2.le)
  have h3 := sum_inv_powers P₂ k (y:ℝ) (by omega) (by positivity) (fun q hq => by exact_mod_cast (freePrime_spec (Finset.mem_filter.mp hq).1).2.le)
  have hC1 : 0≤crudeC y k B := mul_nonneg (mul_nonneg (kernelBudget_nonneg _ _ hy) (pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) _)) (GB_nonneg _ _ _ (by omega))
  have hC2 : 0≤crudeC y k T := mul_nonneg (mul_nonneg (kernelBudget_nonneg _ _ hy) (pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) _)) (GB_nonneg _ _ _ (by omega))
  have hE : 0≤exceptionC B y k S u := mul_nonneg (mul_nonneg (kernelBudget_nonneg _ _ hy) (pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) _)) (Real.sqrt_nonneg _)
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hR : 0≤regularC B y k c C := by
    unfold regularC
    exact mul_nonneg (kernelBudget_nonneg _ _ hy) (pow_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by unfold L; linarith [Real.log_nonneg hB1]) _)) _)
  have hl : (∑ q∈P₁,f q)≤crudeC y k B*(C2/Q^(k-3)) := by
    calc
      _ ≤ ∑ q∈P₁,crudeC y k B/(q:ℝ)^(k-1) := Finset.sum_le_sum hlarge
      _ = crudeC y k B*∑ q∈P₁,1/(q:ℝ)^(k-1) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [show k-1-2=k-3 by omega] using h1) hC1
  have hs : (∑ q∈P₂,f q)≤(4:ℝ)^k*((crudeC y k T+exceptionC B y k S u)*(C2/(y:ℝ)^(k-3))+regularC B y k c C*(C2/(y:ℝ)^(k-2))) := by
    calc
      _ ≤ ∑ q∈P₂,(4:ℝ)^k*(crudeC y k T/(q:ℝ)^(k-1)+exceptionC B y k S u/(q:ℝ)^(k-1)+regularC B y k c C/(q:ℝ)^k) := Finset.sum_le_sum hsmall
      _ = (4:ℝ)^k*((crudeC y k T+exceptionC B y k S u)*(∑ q∈P₂,1/(q:ℝ)^(k-1))+regularC B y k c C*(∑ q∈P₂,1/(q:ℝ)^k)) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by simpa only [show k-1-2=k-3 by omega] using h2) (add_nonneg hC2 hE)) (mul_le_mul_of_nonneg_left h3 hR)) (by positivity)
  change (∑ q∈P,f q)≤_
  rw [hsplit]
  exact (add_le_add hl hs).trans_eq (by ring)

end
end PrimeAvoidanceV11
