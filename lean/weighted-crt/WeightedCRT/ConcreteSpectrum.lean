import WeightedCRT.UniformBasis
import WeightedCRT.ArithmeticSpectralCounting
import WeightedCRT.GeometricCRTBlockEncoding

/-! Each block occupies disjoint digit positions of its prime. We use the
product of the endpoint prime powers (possibly larger than the least period)
as the conductor budget. This avoids choosing a largest used block. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure DigitLayout (ι : Type*) where
  q : ι → ℕ
  lo : ι → ℕ
  hi : ι → ℕ
  prime : ∀ i, (q i).Prime
  lt : ∀ i, lo i < hi i
  disjoint : ∀ i j, i ≠ j → q i=q j → Disjoint (Finset.Ico (lo i) (hi i)) (Finset.Ico (lo j) (hi j))

def DigitLayout.budget (D : DigitLayout ι) (S : Finset ι) : ℕ := ∏ i ∈ S, D.q i ^ D.hi i

def DigitLayout.weight (D : DigitLayout ι) (i : ι) : ℝ := (D.hi i:ℝ)*Real.log (D.q i)

def DigitLayout.prefix (D : DigitLayout ι) (m : ℕ) : Finset ι :=
  Finset.univ.filter (fun i => D.q i ^ D.hi i ∣ m)

theorem DigitLayout.budget_pos (D : DigitLayout ι) (S : Finset ι) : 0 < D.budget S :=
  Finset.prod_pos (fun i _ => pow_pos (D.prime i).pos _)

theorem DigitLayout.budget_log (D : DigitLayout ι) (S : Finset ι) :
    Real.log (D.budget S:ℝ) = ∑ i ∈ S, D.weight i :=
  log_conductor S D.q D.hi (fun i _ => (D.prime i).pos)

theorem DigitLayout.mem_prefix_of_mem (D : DigitLayout ι) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    i ∈ D.prefix (D.budget S) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.dvd_prod_of_mem (fun j => D.q j ^ D.hi j) hi⟩

/-- All permitted disjoint digit intervals for a prime lie inside the
factorization exponent of m, so their total length is bounded by it. -/
theorem DigitLayout.prefix_length_le (D : DigitLayout ι) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    (∑ i ∈ (D.prefix m).filter (fun i => D.q i=p), (D.hi i-D.lo i)) ≤ m.factorization p := by
  classical
  let s := (D.prefix m).filter (fun i => D.q i=p)
  have hhi (i : ι) (hi : i ∈ s) : D.hi i ≤ m.factorization p := by
    have hq := (Finset.mem_filter.mp hi).2
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (D.prime i).ne_zero) hm.ne').mpr hd (D.q i)
    rw [Nat.factorization_pow_self (D.prime i), hq] at h
    exact h
  have hsub : s.biUnion (fun i => Finset.Ico (D.lo i) (D.hi i)) ⊆ Finset.range (m.factorization p) := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (hhi i hi))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion, Finset.card_range] at hc
  · simpa only [s, Nat.card_Ico] using hc
  · intro i hi j hj hij
    exact D.disjoint i j hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

/-- The number of possible labels in the full permitted prefix is ≤ m.
The proof uses factorization and disjointness, not an assumed fiber count. -/
theorem DigitLayout.prefix_product_le (D : DigitLayout ι) {m : ℕ} (hm : 0 < m) :
    (∏ i ∈ D.prefix m, D.q i ^ (D.hi i-D.lo i)) ≤ m := by
  classical
  let P := D.prefix m
  have hpos : 0 < ∏ i ∈ P, D.q i ^ (D.hi i-D.lo i) :=
    Finset.prod_pos (fun i _ => pow_pos (D.prime i).pos _)
  apply Nat.le_of_dvd hm
  apply (Nat.factorization_le_iff_dvd hpos.ne' hm.ne').mp
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (D.prime i).ne_zero)]
  have he (i : ι) (hi : i ∈ P) : (D.q i ^ (D.hi i-D.lo i)).factorization p =
      if D.q i=p then D.hi i-D.lo i else 0 := by
    rw [(D.prime i).factorization_pow]
    simp only [Finsupp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl he, ← Finset.sum_filter]
  simpa only [P] using (D.prefix_length_le (m := m) hm p)

variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]

def DigitLayout.labelBudget (D : DigitLayout ι) (z k : ∀ i,A i) : ℕ :=
  D.budget (basisSupport z k)

theorem DigitLayout.fiber_card (D : DigitLayout ι) (z : ∀ i,A i)
    (ha : ∀ i, Fintype.card (A i) ≤ D.q i ^ (D.hi i-D.lo i))
    (I : Finset (∀ i,A i)) (m : ℕ) :
    (I.filter (fun k => D.labelBudget z k=m)).card ≤ m := by
  classical
  by_cases hm : m=0
  · subst m
    have he : I.filter (fun k => D.labelBudget z k=0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact (D.budget_pos (basisSupport z k)).ne' (Finset.mem_filter.mp hk).2
    simp [he]
  · have hp : 0 < m := Nat.pos_of_ne_zero hm
    apply (prefix_indices_card (I.filter (fun k => D.labelBudget z k=m)) (D.prefix m) z ?_).trans
    · calc
        _ ≤ ∏ i : (↑(D.prefix m) : Type _), D.q i.val ^ (D.hi i.val-D.lo i.val) := by
          exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => ha i.val)
        _ = ∏ i ∈ D.prefix m, D.q i ^ (D.hi i-D.lo i) := by
          exact Finset.prod_coe_sort (s := D.prefix m) (f := fun i => D.q i ^ (D.hi i-D.lo i))
        _ ≤ m := D.prefix_product_le hp
    · intro k hk i hi
      have hkm := (Finset.mem_filter.mp hk).2
      by_contra hn
      have hs : i ∈ basisSupport z k := by simp [basisSupport,hn]
      apply hi
      rw [← hkm]
      exact D.mem_prefix_of_mem hs

theorem DigitLayout.low_cost_count (D : DigitLayout ι) (z : ∀ i,A i)
    (ha : ∀ i, Fintype.card (A i) ≤ D.q i ^ (D.hi i-D.lo i))
    (I : Finset (∀ i,A i)) (d : ℝ)
    (hI : ∀ k ∈ I, (∑ i ∈ basisSupport z k,D.weight i) ≤ d) :
    (I.card:ℝ) ≤ Real.exp (2*d) := by
  apply spectral_count_exp I (D.labelBudget z) d
  · intro k hk
    exact ⟨D.budget_pos _, (D.budget_log _).trans_le (hI k hk)⟩
  · exact D.fiber_card z ha I

/-- Each active digit of a residue can be read modulo its endpoint power. -/
theorem DigitLayout.digit_agree (D : DigitLayout ι) (S : Finset ι) (x y : ℕ)
    (h : x % D.budget S = y % D.budget S) (i : ι) (hi : i ∈ S) :
    digitBlock (D.q i) (D.lo i) (D.hi i) x = digitBlock (D.q i) (D.lo i) (D.hi i) y := by
  have hd : D.q i ^ D.hi i ∣ D.budget S := Finset.dvd_prod_of_mem _ hi
  have hxy : x % D.q i ^ D.hi i = y % D.q i ^ D.hi i := by
    rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]
  unfold digitBlock
  have he : D.q i ^ D.hi i = D.q i ^ D.lo i * D.q i ^ (D.hi i-D.lo i) := by
    rw [← pow_add, show D.lo i+(D.hi i-D.lo i)=D.hi i by have := D.lt i; omega]
  -- Quotient-remainder identity for consecutive radix blocks.
  have aux (n : ℕ) : (n % (D.q i ^ D.hi i)) / D.q i ^ D.lo i = n / D.q i ^ D.lo i % D.q i ^ (D.hi i-D.lo i) := by
    rw [he, Nat.mod_mul_right_div_self]
  rw [← aux x, ← aux y, hxy]

/-- A real orthonormal product basis is bounded by the square root of the
budget. Inactive coordinates are exactly one. -/
theorem DigitLayout.basis_abs_le (D : DigitLayout ι) (b : ∀ i, UniformBasis (A i))
    (ha : ∀ i, Fintype.card (A i) ≤ D.q i ^ (D.hi i-D.lo i))
    (k x : ∀ i,A i) :
    |basisProd (fun i => (b i).funval) k x| ≤ Real.sqrt (D.labelBudget (fun i => (b i).zero) k : ℝ) := by
  classical
  let S := basisSupport (fun i => (b i).zero) k
  have h : basisProd (fun i => (b i).funval) k x = ∏ i ∈ S, (b i).funval (k i) (x i) := by
    unfold basisProd
    rw [show S = Finset.univ.filter (fun i => k i ≠ (b i).zero) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : k i=(b i).zero <;> simp [S,basisSupport,hi,UniformBasis.funval_zero]
  rw [h, Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ S, Real.sqrt ((D.q i:ℝ)^D.hi i) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) 
      intro i _
      apply ((b i).abs_le (k i) (x i)).trans
      apply Real.sqrt_le_sqrt
      exact_mod_cast (ha i).trans (Nat.pow_le_pow_right (D.prime i).pos (Nat.sub_le _ _))
    _ = _ := by
      unfold DigitLayout.labelBudget DigitLayout.budget
      rw [Nat.cast_prod]
      push_cast
      change (∏ i ∈ S,Real.sqrt ((D.q i:ℝ)^D.hi i)) = Real.sqrt (∏ i ∈ S,(D.q i:ℝ)^D.hi i)
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,Real.sqrt_mul (by positivity)]

/-- For a minorant P with mean absolute value ≤ 2, a bounded real product
basis incurs at most one further factor exp(d) in the transfer norm.
The bound controls coefficient times sup norm, not merely coefficient. -/
theorem DigitLayout.real_transfer_budget (D : DigitLayout ι) (b : ∀ i, UniformBasis (A i))
    (ha : ∀ i, Fintype.card (A i) ≤ D.q i ^ (D.hi i-D.lo i))
    (P : (∀ i,A i) → ℝ) (I : Finset (∀ i,A i)) (d : ℝ)
    (hI : ∀ k ∈ I, (∑ i ∈ basisSupport (fun i => (b i).zero) k,D.weight i) ≤ d)
    (hP : (∑ x, productMass x * |P x|) ≤ 2) :
    (∑ k ∈ I, |realCoeff b P k| * Real.sqrt (D.labelBudget (fun i => (b i).zero) k : ℝ)) ≤
      2 * Real.exp (3*d) := by
  classical
  let z := fun i => (b i).zero
  have hc (k : ∀ i,A i) : |realCoeff b P k| ≤ 2 * Real.sqrt (D.labelBudget z k:ℝ) := by
    unfold realCoeff
    calc
      _ ≤ ∑ x, |productMass x * P x * basisProd (fun i => (b i).funval) k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, productMass x * |P x| * Real.sqrt (D.labelBudget z k:ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul,abs_mul,abs_of_nonneg (productMass_nonneg x)]
        exact mul_le_mul_of_nonneg_left (D.basis_abs_le b ha k x) (mul_nonneg (productMass_nonneg x) (abs_nonneg _))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _)
  have hb (k : ∀ i,A i) (hk : k ∈ I) : (D.labelBudget z k:ℝ) ≤ Real.exp d := by
    have hp : 0 < (D.labelBudget z k:ℝ) := by
      exact_mod_cast D.budget_pos (basisSupport z k)
    calc
      _ = Real.exp (Real.log (D.labelBudget z k:ℝ)) := (Real.exp_log hp).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((D.budget_log _).trans_le (hI k hk))
  calc
    _ ≤ ∑ k ∈ I, 2 * Real.exp d := by
      apply Finset.sum_le_sum
      intro k hk
      have hs := Real.sq_sqrt (show 0 ≤ (D.labelBudget z k:ℝ) by positivity)
      calc
        _ ≤ (2 * Real.sqrt (D.labelBudget z k:ℝ))*Real.sqrt (D.labelBudget z k:ℝ) :=
          mul_le_mul_of_nonneg_right (hc k) (Real.sqrt_nonneg _)
        _ = 2 * (D.labelBudget z k:ℝ) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb k hk) (by norm_num)
    _ = (I.card:ℝ)*(2*Real.exp d) := by simp [nsmul_eq_mul]
    _ ≤ Real.exp (2*d)*(2*Real.exp d) := mul_le_mul_of_nonneg_right (D.low_cost_count z ha I d hI) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm (Real.exp (2*d)) 2, mul_assoc, ← Real.exp_add]; congr 2; ring

end
end WeightedCRT
