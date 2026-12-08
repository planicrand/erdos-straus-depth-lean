import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nested interval encoding

The exponent parameters below are one less than the corresponding positive
prime-power exponents. Read the least significant digit first, omitting zero
in that first digit. This gives contiguous blocks of ranks for all reductions.
The second part gives an outer cover by consecutive dyadic cells. -/

namespace CRTNoncover
namespace NestedCRTIntervalEncoding

/-- The next digit above the first `n+1` base-`q` digits. -/
def digit (q n x : ℕ) : ℕ := (x % (q ^ (n + 1) * q)) / q ^ (n + 1)

/-- Rank of the lowest `n+1` digits, when the bottom digit is nonzero. -/
def rank (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % q - 1
  | n + 1, x => q * rank q n x + digit q n x

theorem digit_lt (q n x : ℕ) (hq : 0 < q) : digit q n x < q := by
  unfold digit
  rw [Nat.mod_mul_right_div_self]
  exact Nat.mod_lt _ hq

theorem rank_succ_div (q n x : ℕ) (hq : 0 < q) :
    rank q (n+1) x / q = rank q n x := by
  rw [rank, Nat.mul_add_div hq, Nat.div_eq_of_lt (digit_lt q n x hq), Nat.add_zero]

theorem rank_succ_mod (q n x : ℕ) (hq : 0 < q) :
    rank q (n+1) x % q = digit q n x := by
  rw [rank, Nat.mul_add_mod, Nat.mod_eq_of_lt (digit_lt q n x hq)]

theorem rank_lt (q n x : ℕ) (hq : 1 < q) : rank q n x < q^n * (q-1) := by
  induction n with
  | zero =>
      have hmod := Nat.mod_lt x (by omega : 0 < q)
      simp only [rank, pow_zero, one_mul]
      omega
  | succ n ih =>
      have hd := digit_lt q n x (by omega)
      have hstep := Nat.mul_le_mul_left q (show rank q n x + 1 ≤ q^n * (q-1) by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep
      rw [rank, pow_succ, mul_right_comm (q^n) q, mul_comm (q^n * (q-1)) q]
      omega

/-- Reduction to a lower prime power corresponds to deleting trailing rank digits. -/
theorem rank_div_pow_add (q n k x : ℕ) (hq : 0 < q) :
    rank q (n+k) x / q^k = rank q n x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, pow_succ, mul_comm (q^k) q, ← Nat.div_div_eq_div_mul,
        rank_succ_div q (n+k) x hq, ih]

/-- Equality of ranks is exactly equality of the reduced natural representatives. -/
theorem rank_eq_iff_mod_eq (q n x y : ℕ) (hq : 0 < q)
    (hx : x % q ≠ 0) (hy : y % q ≠ 0) :
    rank q n x = rank q n y ↔ x % q^(n+1) = y % q^(n+1) := by
  induction n with
  | zero =>
      simp only [rank, Nat.zero_add, pow_one]
      omega
  | succ n ih =>
      have hxsplit : x % (q ^ (n + 1) * q) = x % q^(n+1) + q^(n+1) * digit q n x := by
        simpa only [digit, Nat.mod_mul_right_mod] using
          (Nat.mod_add_div (x % (q^(n+1) * q)) (q^(n+1))).symm
      have hysplit : y % (q ^ (n + 1) * q) = y % q^(n+1) + q^(n+1) * digit q n y := by
        simpa only [digit, Nat.mod_mul_right_mod] using
          (Nat.mod_add_div (y % (q^(n+1) * q)) (q^(n+1))).symm
      rw [pow_succ q (n+1)]
      constructor
      · intro hr
        have hp := congrArg (fun k : ℕ => k / q) hr
        rw [rank_succ_div q n x hq, rank_succ_div q n y hq] at hp
        have hd := congrArg (fun k : ℕ => k % q) hr
        rw [rank_succ_mod q n x hq, rank_succ_mod q n y hq] at hd
        rw [hxsplit, hysplit, ih.mp hp, hd]
      · intro hr
        have hp := congrArg (fun k : ℕ => k % q^(n+1)) hr
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at hp
        have hd : digit q n x = digit q n y :=
          congrArg (fun k : ℕ => k / q^(n+1)) hr
        simp only [rank, ih.mpr hp, hd]

/-- The reduced units represented by natural numbers. The modulus is `q^(n+1)`. -/
abbrev UnitRep (q n : ℕ) :=
  {x : Fin (q^(n+1)) // (q^(n+1)).Coprime x.val}

theorem rank_unit_lt {q n : ℕ} (hq : q.Prime) (x : UnitRep q n) :
    rank q n x.val.val < Nat.totient (q^(n+1)) := by
  rw [Nat.totient_prime_pow_succ hq]
  exact rank_lt q n x.val.val hq.one_lt

def rankUnit {q n : ℕ} (hq : q.Prime) (x : UnitRep q n) :
    Fin (Nat.totient (q^(n+1))) := ⟨rank q n x.val.val, rank_unit_lt hq x⟩

private theorem unit_mod_ne_zero {q n : ℕ} (hq : q.Prime) (x : UnitRep q n) :
    x.val.val % q ≠ 0 := by
  intro hz
  have hc : q.Coprime x.val.val := (Nat.coprime_pow_left_iff (by omega : 0 < n+1) q _).mp x.prop
  exact (hq.coprime_iff_not_dvd.mp hc) (Nat.dvd_iff_mod_eq_zero.mpr hz)

private theorem rankUnit_injective {q n : ℕ} (hq : q.Prime) :
    Function.Injective (rankUnit (n := n) hq) := by
  intro x y h
  have hd : rank q n x.val.val = rank q n y.val.val := congrArg Fin.val h
  have hm := (rank_eq_iff_mod_eq q n x.val.val y.val.val hq.pos
    (unit_mod_ne_zero hq x) (unit_mod_ne_zero hq y)).mp hd
  rw [Nat.mod_eq_of_lt x.val.isLt, Nat.mod_eq_of_lt y.val.isLt] at hm
  exact Subtype.ext (Fin.ext hm)

/-- Low-digit-first order is a bijection between the reduced units and the totient-sized ranks. -/
noncomputable def rankEquiv {q n : ℕ} (hq : q.Prime) :
    UnitRep q n ≃ Fin (Nat.totient (q^(n+1))) := by
  classical
  let e : UnitRep q n ≃ {m : ℕ // m < q^(n+1) ∧ (q^(n+1)).Coprime m} :=
    { toFun := fun x => ⟨x.val.val, x.val.isLt, x.prop⟩
      invFun := fun x => ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Equiv.ofBijective (rankUnit hq)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨rankUnit_injective hq, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
    Nat.totient_eq_card_lt_and_coprime, Nat.card_congr e]
  rfl

@[simp] theorem rankEquiv_apply {q n : ℕ} (hq : q.Prime) (x : UnitRep q n) :
    rankEquiv hq x = rankUnit hq x := rfl

/-- Congruence classes modulo `q^(n+1)` form blocks of length `q^k`
among the ranks at modulus `q^(n+k+1)`. -/
theorem residue_iff_rank_block {q n k : ℕ} (hq : q.Prime)
    (r : UnitRep q n) (x : UnitRep q (n+k)) :
    x.val.val % q^(n+1) = r.val.val ↔
      rank q n r.val.val * q^k ≤ rank q (n+k) x.val.val ∧
      rank q (n+k) x.val.val < (rank q n r.val.val + 1) * q^k := by
  have h := (rank_eq_iff_mod_eq q n x.val.val r.val.val hq.pos
     (unit_mod_ne_zero hq x) (unit_mod_ne_zero hq r)).symm
  rw [Nat.mod_eq_of_lt r.val.isLt] at h
  rw [h, ← rank_div_pow_add q n k x.val.val hq.pos, ← Nat.le_div_iff_mul_le (pow_pos hq.pos _),
    ← Nat.div_lt_iff_lt_mul (pow_pos hq.pos _)]
  omega

/-- Normalizing the rank block by the number of all ranks gives the exact reciprocal totient. -/
theorem normalized_block_length {q n k : ℕ} (hq : q.Prime) :
    (q^k : ℝ) / (Nat.totient (q^(n+k+1)) : ℝ) = 1 / (Nat.totient (q^(n+1)) : ℝ) := by
  have hp : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hq' : (q-1 : ℕ) ≠ 0 := by have := hq.one_lt; omega
  have hm : ((q-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq'
  rw [Nat.totient_prime_pow_succ hq, Nat.totient_prime_pow_succ hq, pow_add]
  push_cast
  field_simp

/-- Left endpoint of the interval assigned to a reduced unit. -/
noncomputable def leftEndpoint {q n : ℕ} (r : UnitRep q n) : ℝ :=
  (rank q n r.val.val : ℝ) / Nat.totient (q^(n+1))

/-- Right endpoint, not included in its interval. -/
noncomputable def rightEndpoint {q n : ℕ} (r : UnitRep q n) : ℝ :=
  (rank q n r.val.val + 1 : ℝ) / Nat.totient (q^(n+1))

theorem interval_width {q n : ℕ} (r : UnitRep q n) :
    rightEndpoint r - leftEndpoint r = 1 / (Nat.totient (q^(n+1)) : ℝ) := by
  unfold rightEndpoint leftEndpoint
  rw [← sub_div, add_sub_cancel_left]

theorem interval_inside_unit {q n : ℕ} (hq : q.Prime) (r : UnitRep q n) :
    Set.Ico (leftEndpoint r) (rightEndpoint r) ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  have hden : 0 < (Nat.totient (q^(n+1)) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos _)
  have hr : rightEndpoint r ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt (rank_unit_lt hq r)
  exact ⟨(by unfold leftEndpoint; positivity : 0 ≤ leftEndpoint r).trans hx.1, hx.2.trans_le hr⟩

/-- The left points of exactly the lifts of `r` lie in its half-open interval. -/
theorem residue_iff_mem_interval {q n k : ℕ} (hq : q.Prime)
    (r : UnitRep q n) (x : UnitRep q (n+k)) :
    x.val.val % q^(n+1) = r.val.val ↔
      leftEndpoint x ∈ Set.Ico (leftEndpoint r) (rightEndpoint r) := by
  have hden : 0 < (Nat.totient (q^(n+k+1)) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos _)
  have hratio (z : ℝ) :
      z * (q : ℝ)^k / Nat.totient (q^(n+k+1)) = z / Nat.totient (q^(n+1)) := by
    rw [mul_div_assoc, normalized_block_length hq, mul_one_div]
  change _ ↔ _ / (Nat.totient (q^(n+k+1)):ℝ) ∈
    Set.Ico (_ / (Nat.totient (q^(n+1)):ℝ)) (_ / (Nat.totient (q^(n+1)):ℝ))
  rw [Set.mem_Ico, ← hratio (rank q n r.val.val), ← hratio ((rank q n r.val.val : ℝ)+1),
    div_le_div_iff_of_pos_right hden, div_lt_div_iff_of_pos_right hden,
    residue_iff_rank_block hq r x]
  norm_cast


/-- Every point of the unit interval lies in exactly one fine unit interval. -/
theorem exists_unique_unit_interval {q n : ℕ} (hq : q.Prime) {z : ℝ}
    (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    ∃! r : UnitRep q n, z ∈ Set.Ico (leftEndpoint r) (rightEndpoint r) := by
  let N := Nat.totient (q^(n+1))
  have hN : 0 < (N:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos (n+1))
  have hzn : 0 ≤ z*(N:ℝ) := mul_nonneg hz.1 hN.le
  have hlt : z*(N:ℝ) < N := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hz.2 hN
  let j : Fin N := ⟨⌊z*(N:ℝ)⌋₊,(Nat.floor_lt hzn).mpr hlt⟩
  let r := (rankEquiv (n := n) hq).symm j
  have hiff (u : UnitRep q n) : z ∈ Set.Ico (leftEndpoint u) (rightEndpoint u) ↔
      rankEquiv hq u = j := by
    rw [Set.mem_Ico, ← Fin.val_eq_val]
    change ((rank q n u.val.val:ℕ):ℝ) / N ≤ z ∧
      z < ((rank q n u.val.val:ℝ)+1) / N ↔ rank q n u.val.val = ⌊z*(N:ℝ)⌋₊
    rw [div_le_iff₀ hN, lt_div_iff₀ hN, eq_comm (a := rank q n u.val.val),
      Nat.floor_eq_iff hzn]
  refine ⟨r, (hiff r).mpr (Equiv.apply_symm_apply _ _), ?_⟩
  intro u hu
  apply (rankEquiv hq).injective
  exact ((hiff u).mp hu).trans (Equiv.apply_symm_apply _ _).symm

/-- Every point in a fine rank interval has the same coarse decoding:
membership in the coarse interval is equivalent to the residue condition. -/
theorem residue_iff_point_mem_interval {q n k : ℕ} (hq : q.Prime)
    (r : UnitRep q n) (x : UnitRep q (n+k)) {z : ℝ}
    (hz : z ∈ Set.Ico (leftEndpoint x) (rightEndpoint x)) :
    x.val.val % q^(n+1) = r.val.val ↔
      z ∈ Set.Ico (leftEndpoint r) (rightEndpoint r) := by
  let N := Nat.totient (q^(n+k+1))
  let R := rank q n r.val.val
  let A := rank q (n+k) x.val.val
  let Q := q^k
  have hden : 0 < (N:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos (n+k+1))
  have hratio (v : ℝ) :
      v * (Q:ℝ) / N = v / Nat.totient (q^(n+1)) := by
    rw [show (Q:ℝ) = (q:ℝ)^k by dsimp [Q]; norm_cast]
    rw [mul_div_assoc, normalized_block_length hq, mul_one_div]
  have hstep (s : ℕ) : ((s*Q:ℕ):ℝ) / N = (s:ℝ) / Nat.totient (q^(n+1)) := by
    push_cast
    exact hratio _
  change (A:ℝ)/N ≤ z ∧ z < ((A:ℝ)+1)/N at hz
  rw [residue_iff_rank_block hq r x]
  change R*Q ≤ A ∧ A < (R+1)*Q ↔ _
  rw [Set.mem_Ico]
  change _ ↔ (R:ℝ) / Nat.totient (q^(n+1)) ≤ z ∧
    z < ((R:ℝ)+1) / Nat.totient (q^(n+1))
  have hstep' : ((((R+1)*Q:ℕ):ℝ) / N) = ((R:ℝ)+1) / Nat.totient (q^(n+1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hstep (R+1)
  rw [← hstep R, ← hstep']
  constructor
  · intro h
    have hL : ((R*Q:ℕ):ℝ) / N ≤ (A:ℝ)/N :=
      div_le_div_of_nonneg_right (by exact_mod_cast h.1) hden.le
    have hU : ((A:ℝ)+1)/N ≤ (((R+1)*Q:ℕ):ℝ)/N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h.2) hden.le
    exact ⟨hL.trans hz.1,hz.2.trans_le hU⟩
  · intro h
    have hL := (div_lt_div_iff_of_pos_right hden).mp (h.1.trans_lt hz.2)
    have hU := (div_lt_div_iff_of_pos_right hden).mp (hz.1.trans_lt h.2)
    exact ⟨Nat.lt_succ_iff.mp (by exact_mod_cast hL),by exact_mod_cast hU⟩

/-- A coarse interval is exactly the disjoint union of its fine residue intervals;
the uniqueness follows from the rank bijection. -/
theorem interval_iff_existsUnique_lift {q n k : ℕ} (hq : q.Prime)
    (r : UnitRep q n) {z : ℝ} :
    z ∈ Set.Ico (leftEndpoint r) (rightEndpoint r) ↔
      ∃! x : UnitRep q (n+k), x.val.val % q^(n+1) = r.val.val ∧
        z ∈ Set.Ico (leftEndpoint x) (rightEndpoint x) := by
  constructor
  · intro hz
    obtain ⟨x,hx,hu⟩ := exists_unique_unit_interval hq (n := n+k)
      (interval_inside_unit hq r hz)
    exact ⟨x, ⟨(residue_iff_point_mem_interval hq r x hx).mpr hz,hx⟩,
      fun y hy => hu y hy.2⟩
  · rintro ⟨x,⟨hr,hx⟩,_⟩
    exact (residue_iff_point_mem_interval hq r x hx).mp hr

/-! ## Dyadic outer approximation -/

/-- At depth `d`, this is the index of the half-open dyadic cell containing `x`. -/
noncomputable def cellIndex (d : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^d * x⌋

/-- First cell included in the outer cover of `[a,b)`. -/
noncomputable def firstCell (d : ℕ) (a : ℝ) : ℤ := cellIndex d a

/-- First cell omitted on the right of the outer cover of `[a,b)`. -/
noncomputable def beyondCell (d : ℕ) (b : ℝ) : ℤ := ⌈(2:ℝ)^d * b⌉

theorem mem_cellIndex_iff (d : ℕ) (j : ℤ) (x : ℝ) :
    cellIndex d x = j ↔
      x ∈ Set.Ico ((j:ℝ) / (2:ℝ)^d) (((j:ℝ)+1) / (2:ℝ)^d) := by
  have h : 0 < (2:ℝ)^d := by positivity
  rw [cellIndex, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ h, lt_div_iff₀ h]
  simp only [mul_comm]

/-- Consecutive cell indices give exactly the enlarged half-open interval. -/
theorem mem_outerCover_iff (d : ℕ) (a b x : ℝ) :
    cellIndex d x ∈ Set.Ico (firstCell d a) (beyondCell d b) ↔
      x ∈ Set.Ico ((firstCell d a : ℝ) / (2:ℝ)^d) ((beyondCell d b : ℝ) / (2:ℝ)^d) := by
  have h : 0 < (2:ℝ)^d := by positivity
  simp only [cellIndex, Set.mem_Ico, Int.le_floor, Int.floor_lt, div_le_iff₀ h, lt_div_iff₀ h]
  simp only [mul_comm]

theorem mem_outerCover_of_mem_interval (d : ℕ) {a b x : ℝ} (hx : x ∈ Set.Ico a b) :
    cellIndex d x ∈ Set.Ico (firstCell d a) (beyondCell d b) := by
  have hp : 0 < (2:ℝ)^d := by positivity
  have hl := Int.floor_mono (mul_le_mul_of_nonneg_left hx.1 hp.le)
  have hr := (mul_lt_mul_of_pos_left hx.2 hp).trans_le (Int.le_ceil ((2:ℝ)^d*b))
  exact ⟨hl, Int.floor_lt.mpr hr⟩

/-- The outer cover's length is less than the original length plus two cells. -/
theorem outerCover_width_le (d : ℕ) (a b : ℝ) :
    ((beyondCell d b : ℝ) - (firstCell d a : ℝ)) / (2:ℝ)^d ≤
      (b-a) + 2 / (2:ℝ)^d := by
  have hp : 0 < (2:ℝ)^d := by positivity
  have ha := Int.lt_floor_add_one ((2:ℝ)^d*a)
  have hb := Int.ceil_lt_add_one ((2:ℝ)^d*b)
  -- Work before division by the positive number of cells.
  apply (div_le_iff₀ hp).mpr
  rw [add_mul, div_mul_cancel₀ _ hp.ne', sub_mul]
  unfold beyondCell firstCell cellIndex
  rw [mul_comm a, mul_comm b]
  linarith only [ha,hb]

/-- A concrete nonnegative depth, expressed by the integer ceiling logarithm. -/
noncomputable def coverDepth (N : ℕ) (β : ℝ) : ℕ :=
  Nat.clog 2 ⌈(2:ℝ) * N / (β-1)⌉₊

theorem threshold_le_pow_coverDepth (N : ℕ) (β : ℝ) :
    (2:ℝ) * N / (β-1) ≤ (2:ℝ) ^ coverDepth N β := by
  apply (Nat.le_ceil ((2:ℝ)*N/(β-1))).trans
  unfold coverDepth
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) ⌈(2:ℝ) * N / (β-1)⌉₊

/-- For fixed `β`, only a constant number of bits above the ceiling logarithm
of `N` is needed. This avoids the undefined logarithm of zero. -/
theorem coverDepth_le_clog_add {N : ℕ} {β : ℝ} (hβ : 1 < β) :
    coverDepth N β ≤ Nat.clog 2 N + coverDepth 1 β := by
  apply Nat.clog_le_of_le_pow
  apply (Nat.ceil_le).mpr
  push_cast
  rw [pow_add]
  have h1 : (N:ℝ) ≤ 2 ^ Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) N
  have h2 := threshold_le_pow_coverDepth 1 β
  push_cast at h2
  rw [mul_one] at h2
  calc
    _ = (N:ℝ) * (2 / (β-1)) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

theorem outerCover_width_le_factor {N : ℕ} {β a b : ℝ} (hN : 0 < N) (hβ : 1 < β)
    (hwidth : b-a = 1 / (N:ℝ)) :
    ((beyondCell (coverDepth N β) b : ℝ) - (firstCell (coverDepth N β) a : ℝ)) /
      (2:ℝ)^coverDepth N β ≤ β / (N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd : 0 < (2:ℝ)^coverDepth N β := by positivity
  have hgain : 0 < β-1 := sub_pos.mpr hβ
  have ht := (div_le_iff₀ hgain).mp (threshold_le_pow_coverDepth N β)
  have hl : 2 / (2:ℝ)^coverDepth N β ≤ (β-1)/(N:ℝ) := by
    apply (div_le_div_iff₀ hd hn).mpr
    simpa only [mul_comm] using ht
  calc
    _ ≤ (b-a) + 2 / (2:ℝ)^coverDepth N β := outerCover_width_le _ _ _
    _ ≤ 1/(N:ℝ) + (β-1)/(N:ℝ) := by rw [hwidth]; exact add_le_add_right hl _
    _ = β/(N:ℝ) := by rw [← add_div]; ring

/-- The dyadic approximation for an actual residue interval expands its
normalized length by at most the factor `β`. -/
theorem residue_outerCover_width_le {q n : ℕ} (hq : q.Prime) (r : UnitRep q n)
    {β : ℝ} (hβ : 1 < β) :
    let N := Nat.totient (q^(n+1))
    let d := coverDepth N β
    ((beyondCell d (rightEndpoint r) : ℝ) - (firstCell d (leftEndpoint r) : ℝ)) /
      (2:ℝ)^d ≤ β / (N:ℝ) :=
  outerCover_width_le_factor (Nat.totient_pos.mpr (pow_pos hq.pos _)) hβ (interval_width r)

/-- A coarse cell index reads only the first `d) bits of a finer `d+t`-bit
integer. This connects the real half-open cells to actual Boolean prefixes. -/
theorem cellIndex_bit_prefix (d t j : ℕ) :
    cellIndex d ((j:ℝ) / (2:ℝ)^(d+t)) = ((j / (2:ℕ)^t : ℕ) : ℤ) := by
  have he :
      (2:ℝ)^d * ((j:ℝ) / ((2:ℝ)^d * (2:ℝ)^t)) = (j:ℝ) / (2:ℝ)^t := by
    field_simp
  have ht : (((2:ℕ)^t:ℕ) : ℝ) = (2:ℝ)^t := by norm_cast
  rw [cellIndex, pow_add, he, ← ht, Int.floor_div_natCast, Int.floor_natCast]
  norm_cast

/-- Index bounds for an outer cover inside the unit interval. -/
theorem outerCover_index_bounds (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    0 ≤ firstCell d a ∧ beyondCell d b ≤ ((2:ℕ)^d : ℤ) := by
  have hp : 0 ≤ (2:ℝ)^d := by positivity
  constructor
  · change 0 ≤ ⌊(2:ℝ)^d*a⌋
    exact Int.floor_nonneg.mpr (mul_nonneg hp ha)
  · unfold beyondCell
    apply Int.ceil_le.mpr
    push_cast
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hp

/-- The width bound also holds as a bound on the number of accepted
depth-`d) prefixes divided by the total number `2^d`. -/
theorem outerCover_prefix_fraction_le {N : ℕ} {β a b : ℝ} (hN : 0 < N) (hβ : 1 < β)
    (hwidth : b-a = 1 / (N:ℝ)) :
    let d := coverDepth N β
    ((Finset.Ico (firstCell d a) (beyondCell d b)).card : ℝ) / (2:ℝ)^d ≤ β / (N:ℝ) := by
  let d := coverDepth N β
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hab : a ≤ b := by linarith [one_div_pos.mpr hn]
  have hcoord := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (2:ℝ)^d)
  have hp : firstCell d a ≤ beyondCell d b := by
    unfold firstCell cellIndex beyondCell
    exact Int.cast_le.mp ((Int.floor_le _).trans (hcoord.trans (Int.le_ceil _)))
  have hc := Int.card_Ico_of_le (firstCell d a) (beyondCell d b) hp
  have hc' := congrArg (fun z : ℤ => (z:ℝ)) hc
  push_cast at hc'
  change _ / (2:ℝ)^d ≤ _
  rw [hc']
  exact outerCover_width_le_factor hN hβ hwidth

/-- If an actual bit-grid point decodes to a forbidden residue, its high
bits are included in the coarse outer cover. There are no false acceptances. -/
theorem bit_prefix_mem_of_residue {q n k j t : ℕ} (hq : q.Prime)
    (r : UnitRep q n) (x : UnitRep q (n+k)) (β : ℝ)
    (hres : x.val.val % q^(n+1) = r.val.val)
    (hdecode :
      let d := coverDepth (Nat.totient (q^(n+1))) β
      (j:ℝ)/(2:ℝ)^(d+t) ∈ Set.Ico (leftEndpoint x) (rightEndpoint x)) :
    let d := coverDepth (Nat.totient (q^(n+1))) β
    ((j / (2:ℕ)^t : ℕ) : ℤ) ∈ Set.Ico
      (firstCell d (leftEndpoint r)) (beyondCell d (rightEndpoint r)) := by
  let d := coverDepth (Nat.totient (q^(n+1))) β
  have hz := (residue_iff_point_mem_interval hq r x hdecode).mp hres
  have hc := mem_outerCover_of_mem_interval d hz
  rwa [cellIndex_bit_prefix] at hc

end NestedCRTIntervalEncoding
end CRTNoncover
