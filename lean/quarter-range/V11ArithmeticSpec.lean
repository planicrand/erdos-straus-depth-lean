import V11SmallPrimeFixing
import V11Model

/-! Arithmetic parameters and interfaces for the fixed-residue moments
    and exact CRT realization. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 V10ExactModel
noncomputable section

def smallPart (y R : ℕ) : ℕ :=
  ∏ q ∈ R.primeFactors.filter (fun q => q ≤ y), q ^ R.factorization q

def roughPart (y R : ℕ) : ℕ :=
  ∏ q ∈ R.primeFactors.filter (fun q => y < q), q ^ R.factorization q

def fixedMod (B y : ℕ) : ℕ := smallPart y (Nat.lcmUpto B)

def freePrimes (B y : ℕ) : Finset ℕ :=
  (Nat.lcmUpto B).primeFactors.filter (fun q => y < q)

/-- Uniformly sample exactly the reduced square-fixed classes satisfying
    the base progression. At odd q, being a square unit mod q is equivalent
    to being a square unit mod every power of q (Hensel lifting). -/
def fixingResidues (B y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (fixedMod B y)).filter (fun z =>
    z.Coprime (fixedMod B y) ∧ z % 840 = 1 ∧
    ∀ q ∈ (fixedMod B y).primeFactors, q ≠ 2 →
      ∃ b : ℕ, (b*b) % q = z % q)

def compatible (W : Family) (y R z : ℕ) : Finset (ZMod R) :=
  (W R).filter (fun u => u.val % smallPart y R = z % smallPart y R)

def rawWeight (W : Family) (y : ℕ) (c : ℝ) (R z : ℕ) : ℝ :=
  c ^ (roughPart y R).primeFactors.card * ((compatible W y R z).card : ℝ) /
    ((roughPart y R).totient : ℝ)

def rawTotal (W : Family) (B y : ℕ) (c : ℝ) (z : ℕ) : ℝ :=
  ∑ R ∈ Finset.Icc 2 B, rawWeight W y c R z

def rawLoad (W : Family) (B y : ℕ) (c : ℝ) (z q : ℕ) : ℝ :=
  ∑ R ∈ (Finset.Icc 2 B).filter (fun R => q ∣ roughPart y R), rawWeight W y c R z

def rawMean (B y : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ z ∈ fixingResidues B y, f z) / ((fixingResidues B y).card : ℝ)

/-- Correlation kernel for a tuple of small parts (with repetitions). This
    is the arithmetic factor appearing in the joint moment bound, before
    conditioning on the 840 progression. -/
def tupleLCM {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  Finset.univ.lcm s

def correlationKernel {k : ℕ} (s : Fin k → ℕ) : ℝ :=
  let d := tupleLCM s
  (2:ℝ)^d.primeFactors.card / (d.totient : ℝ)

/-- Prime-factor formula for the product of all small prime powers. -/
theorem smallPart_factorization (y R p : ℕ) :
    (smallPart y R).factorization p =
      if p ∈ R.primeFactors ∧ p ≤ y then R.factorization p else 0 := by
  classical
  let S := R.primeFactors.filter (fun q => q ≤ y)
  have hprime (q : ℕ) (hq : q ∈ S) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  change (∏ q ∈ S, q ^ R.factorization q).factorization p = _
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hprime q hq).ne_zero)]
  have hf (q : ℕ) (hq : q ∈ S) : (q ^ R.factorization q).factorization p =
      if q=p then R.factorization q else 0 := by
    rw [(hprime q hq).factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  rw [Finset.sum_congr rfl hf]
  by_cases hp : p ∈ S
  · have hh := Finset.mem_filter.mp hp
    rw [if_pos hh, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [hqp]
    · exact fun h => (h hp).elim
  · have hh : ¬ (p ∈ R.primeFactors ∧ p ≤ y) :=
      fun h => hp (Finset.mem_filter.mpr h)
    rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro q hq
    simp [show q ≠ p from fun h => hp (h ▸ hq)]

theorem smallPart_pos (y R : ℕ) : 0 < smallPart y R := by
  unfold smallPart
  exact Finset.prod_pos (fun q hq => pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _)

theorem smallPart_dvd (y R : ℕ) (hR : R ≠ 0) : smallPart y R ∣ R := by
  apply (Nat.factorization_le_iff_dvd (smallPart_pos y R).ne' hR).mp
  intro p
  rw [smallPart_factorization]
  split_ifs <;> simp

theorem fixedMod_full (B y : ℕ) {p : ℕ} (hpM : p ∈ (fixedMod B y).primeFactors) :
    p ^ Nat.log p B ∣ fixedMod B y := by
  have hp := Nat.prime_of_mem_primeFactors hpM
  have hn : (fixedMod B y).factorization p ≠ 0 := by
    simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hpM
  have hh : p ∈ (Nat.lcmUpto B).primeFactors ∧ p ≤ y := by
    by_contra h
    apply hn
    rw [fixedMod,smallPart_factorization,if_neg h]
  have heq : (fixedMod B y).factorization p = Nat.log p B := by
    rw [fixedMod,smallPart_factorization,if_pos hh,Nat.factorization_lcmUpto B hp]
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
    (smallPart_pos y (Nat.lcmUpto B)).ne').mp
  intro q
  by_cases h : q=p
  · subst q
    rw [Nat.factorization_pow_self hp, ← fixedMod, heq]
  · rw [hp.factorization_pow]
    simp [Finsupp.single_apply,h,Ne.symm h]

/-- The fixed-modulus cost is at most y log B, without using the
    prime number theorem. This is the exponent 4+δ when y=L^(3+δ). -/
theorem log_fixedMod_le (B y : ℕ) (hB : 1 ≤ B) :
    Real.log (fixedMod B y : ℝ) ≤ (y:ℝ) * Real.log (B:ℝ) := by
  classical
  let S := (Nat.lcmUpto B).primeFactors.filter (fun q => q ≤ y)
  let d (q : ℕ) : ℕ := q ^ (Nat.lcmUpto B).factorization q
  have hprime (q : ℕ) (hq : q ∈ S) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hd0 (q : ℕ) (hq : q ∈ S) : 0 < d q := pow_pos (hprime q hq).pos _
  have hdB (q : ℕ) (hq : q ∈ S) : d q ≤ B := by
    dsimp [d]
    rw [Nat.factorization_lcmUpto B (hprime q hq)]
    exact Nat.pow_log_le_self _ (by omega)
  have hsub : S ⊆ Finset.Ioc 0 y := by
    intro q hq
    exact Finset.mem_Ioc.mpr ⟨(hprime q hq).pos, (Finset.mem_filter.mp hq).2⟩
  have hcard : S.card ≤ y := (Finset.card_le_card hsub).trans (by simp)
  have hcast : (fixedMod B y : ℝ) = ∏ q ∈ S, (d q : ℝ) := by
    simp only [fixedMod,smallPart,S,d,Nat.cast_prod]
  rw [hcast,Real.log_prod (fun q hq => by exact_mod_cast (hd0 q hq).ne')]
  calc
    (∑ q ∈ S, Real.log (d q : ℝ)) ≤ ∑ _q ∈ S, Real.log (B:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact Real.log_le_log (by exact_mod_cast hd0 q hq) (by exact_mod_cast hdB q hq)
    _ = (S.card:ℝ)*Real.log (B:ℝ) := by simp
    _ ≤ (y:ℝ)*Real.log (B:ℝ) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast hB))

theorem fixingResidues_nonempty (B y : ℕ) (hM : 1 < fixedMod B y) :
    (fixingResidues B y).Nonempty := by
  classical
  refine ⟨1,?_⟩
  unfold fixingResidues
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hM, by simp, by norm_num, ?_⟩
  intro q _ _
  exact ⟨1,by simp⟩

/-- The actual V10 model can be constructed for every raw fixing, before
    any local lemma or survival calculation. -/
theorem model_of_fixingResidue {B y z : ℕ} (hB : 840 ≤ B)
    (hz : z ∈ fixingResidues B y) :
    ∃ g : Model B, g.M = fixedMod B y ∧ g.r = z := by
  classical
  have h := Finset.mem_filter.mp (show z ∈ (Finset.range (fixedMod B y)).filter
    (fun a => a.Coprime (fixedMod B y) ∧ a % 840 = 1 ∧
      ∀ q ∈ (fixedMod B y).primeFactors, q ≠ 2 →
      ∃ b : ℕ, (b*b) % q = a % q) by simpa only [fixingResidues] using hz)
  exact model_of_full_fixed hB (smallPart_pos y (Nat.lcmUpto B))
    (smallPart_dvd y (Nat.lcmUpto B) (Nat.lcmUpto_ne_zero B))
    (Finset.mem_range.mp h.1) h.2.1 (fun p hp => fixedMod_full B y hp)

/-- Bounds on the moments and the fixed CRT modulus for a choice of cutoff
    y, moment order k, and weights. The determinant-one estimate in the
    arithmetic branch supplies these bounds for the Type II family. -/
def ArithmeticBounds (W : Family) (K : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B →
    ∃ (y k : ℕ) (c H lam : ℝ),
      7 ≤ y ∧ 0 < k ∧ 1 < c ∧ 1 ≤ H ∧ 0 < lam ∧ lam ≤ 1/4 ∧
      2*lam ≤ Real.log c ∧
      H ≤ A * (PrimeAvoidanceV10.logScale B)^K ∧
      Real.log (fixedMod B y : ℝ) ≤ A * (PrimeAvoidanceV10.logScale B)^(K+1) ∧
      (fixingResidues B y).Nonempty ∧
      rawMean B y (rawTotal W B y c) ≤ H/4 ∧
      (∑ q ∈ freePrimes B y,
        rawMean B y (fun z => (rawLoad W B y c z q / lam)^k)) ≤ 1/4

/-- Exact CRT realization of the fixing data. The identities express the
    total and load moments as finite averages over the fixed residues. -/
def CRTRealization (W : Family) : Prop :=
  ∀ (B y : ℕ) (c : ℝ), 840 ≤ B → 7 ≤ y → 1 < c →
    (fixingResidues B y).Nonempty →
    ∃ d : FixingData W B c,
      (∀ z, (d.model z).M = fixedMod B y) ∧
      avg d.total = rawMean B y (rawTotal W B y c) ∧
      ∀ (k : ℕ) (lam : ℝ),
        (∑ q, avg (fun z => (d.load z q / lam)^k)) =
          ∑ q ∈ freePrimes B y,
            rawMean B y (fun z => (rawLoad W B y c z q / lam)^k)

theorem moment_producer_of_arithmetic {W : Family} {K : ℝ}
    (ha : ArithmeticBounds W K) (hr : CRTRealization W) : MomentProducer W K := by
  obtain ⟨A,hA,h⟩ := ha
  refine ⟨A,hA,?_⟩
  intro B hB
  obtain ⟨y,k,c,H,lam,hy,_hk,hc,hH,hlam,hlam4,hlamc,hHK,hM,hne,ht,hm⟩ := h B hB
  obtain ⟨d,hdM,hdt,hdm⟩ := hr B y c hB hy hc hne
  refine ⟨c,H,lam,k,d,hc,hH,hlam,hlam4,hlamc,hHK,?_,?_,?_⟩
  · intro z
    rw [hdM z]
    exact hM
  · rw [hdt]
    exact ht
  · rw [hdm k lam]
    exact hm

end
end PrimeAvoidanceV11
