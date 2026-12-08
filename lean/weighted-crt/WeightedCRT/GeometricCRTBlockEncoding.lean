import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Finite dyadic-prefix cost bounds for exact CRT digit blocks. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

def endpoint (a j : ℕ) : ℕ := min a (2^j)

def prefixCost (a k : ℕ) : ℕ := ∑ j ∈ Finset.range (k+1), endpoint a j

theorem prefixCost_le (a k : ℕ) : prefixCost a k + 1 ≤ 2^(k+1) := by
  induction k with
  | zero => simp [prefixCost, endpoint] <;> omega
  | succ k ih =>
    have h : prefixCost a (k+1) = prefixCost a k + endpoint a (k+1) := by
      simp only [prefixCost, Finset.sum_range_succ]
    rw [h, pow_succ]
    have hh : endpoint a (k+1) ≤ 2^(k+1) := min_le_right _ _
    omega

/-- k is the first dyadic endpoint at least e; truncation at a cannot
increase the cost. This statement does not need logarithms of integers. -/
theorem prefixCost_four (a e k : ℕ) (he : 0 < e)
    (hk : k = 0 ∨ 2^(k-1) < e) : prefixCost a k ≤ 4*e := by
  have h := prefixCost_le a k
  rcases hk with rfl | hk
  · norm_num at h; omega
  · cases k with
    | zero => norm_num at h; omega
    | succ k =>
      have hh : 2^(k+1+1) = 4*2^k := by rw [pow_succ, pow_succ]; omega
      rw [hh] at h
      have hk' : 2^k < e := by simpa using hk
      omega

theorem prefixCost_exists (a e : ℕ) (he : 0 < e) (hea : e ≤ a) :
    ∃ k : ℕ, e ≤ endpoint a k ∧ prefixCost a k ≤ 4*e := by
  have hex : ∃ k : ℕ, e ≤ 2^k := by
    refine ⟨e, ?_⟩
    induction e with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^n := by positivity
      omega
  let k := Nat.find hex
  have hke : e ≤ 2^k := Nat.find_spec hex
  refine ⟨k, le_min hea hke, prefixCost_four a e k he ?_⟩
  by_cases hz : k = 0
  · exact Or.inl hz
  · right
    have hh : k-1 < k := by omega
    exact lt_of_not_ge (Nat.find_min hex hh)

/-- Digit blocks can be extracted exactly by division and reduction. -/
def digitBlock (q lo hi x : ℕ) : ℕ := (x / q^lo) % q^(hi-lo)

theorem digitBlock_lt (q lo hi x : ℕ) (hq : 0 < q) :
    digitBlock q lo hi x < q^(hi-lo) :=
  Nat.mod_lt _ (pow_pos hq _)

/-- Independent choice of a lower residue and the next block gives a unique
integer in the combined radix range. The first block can be restricted to units. -/
theorem join_lt (d r a b : ℕ) (ha : a < d) (hb : b < r) : a+d*b < d*r := by
  have h : d*(b+1) ≤ d*r := Nat.mul_le_mul_left d (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem join_injective (d a b a' b' : ℕ) (ha : a < d) (ha' : a' < d)
    (h : a+d*b = a'+d*b') : a=a' ∧ b=b' := by
  have hm := congrArg (fun z : ℕ => z % d) h
  have he : a = a' := by simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using hm
  subst a'
  have hd : 0 < d := by omega
  have hh : d*b = d*b' := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hd hh⟩

/-- The lower residue and the next digit block have an exact mixed-radix
bijection. This is the finite independence statement for uniform digits. -/
def radixEquiv (d r : ℕ) (hd : 0 < d) : Fin d × Fin r ≃ Fin (d*r) :=
  Equiv.ofBijective (fun v => ⟨v.1.val+d*v.2.val, join_lt d r _ _ v.1.isLt v.2.isLt⟩) (by
    constructor
    · intro a b h
      obtain ⟨ha,hb⟩ := join_injective d a.1.val a.2.val b.1.val b.2.val
        a.1.isLt b.1.isLt (congrArg Fin.val h)
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · intro x
      have hr : x.val/d < r := (Nat.div_lt_iff_lt_mul hd).2 (by simpa [Nat.mul_comm] using x.isLt)
      refine ⟨(⟨x.val%d,Nat.mod_lt _ hd⟩,⟨x.val/d,hr⟩), Fin.ext ?_⟩
      exact Nat.mod_add_div _ _)

/-- Congruence at a lower exponent follows from congruence at a higher
endpoint, regardless of how the endpoint was selected. -/
theorem prefix_congruence (q e E x y : ℕ) (h : e ≤ E)
    (hxy : x % q^E = y % q^E) : x % q^e = y % q^e := by
  have hd : q^e ∣ q^E := pow_dvd_pow q h
  calc
    _ = (x % q^E) % q^e := (Nat.mod_mod_of_dvd _ hd).symm
    _ = (y % q^E) % q^e := by rw [hxy]
    _ = _ := Nat.mod_mod_of_dvd _ hd

/-- Summing local prefix costs gives the total logarithmic cost bound. -/
theorem sum_prefix_log_le {ι : Type*} (s : Finset ι) (q a e k : ι → ℕ)
    (hq : ∀ i ∈ s, 1 ≤ q i)
    (h : ∀ i ∈ s, prefixCost (a i) (k i) ≤ 4*e i) :
    (∑ i ∈ s, (prefixCost (a i) (k i):ℝ)*Real.log (q i)) ≤
      4*(∑ i ∈ s, (e i:ℝ)*Real.log (q i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hc : (prefixCost (a i) (k i):ℝ) ≤ 4*(e i:ℝ) := by exact_mod_cast h i hi
  have hl : 0 ≤ Real.log (q i:ℝ) := Real.log_nonneg (by exact_mod_cast hq i hi)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hl

/-- Integer rounding of a positive arithmetic block cost loses only a constant
factor when all costs are at least log 2. -/
theorem rounded_cost_le (w : ℝ) (hw : Real.log 2 ≤ w) : (⌈w⌉₊:ℝ) ≤ 3*w := by
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have h0 : 0 ≤ w := by linarith
  have hc := Nat.ceil_lt_add_one h0
  linarith

end
end WeightedCRT
