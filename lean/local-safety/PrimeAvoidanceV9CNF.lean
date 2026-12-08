import PrimeAvoidanceV9Spec
import Mathlib.Logic.Equiv.Fin.Basic

/-! Compiler for a finite union of dyadic prefix boxes. Bit position zero is
the most significant bit, so prefix matching agrees with dyadic floor
division. The empty-depth block can be unconstrained by using its one
possible prefix. -/
namespace PrimeAvoidanceV9.PrefixCNF

open ESCDepthStretched
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def bitsVec {t : ℕ} (b : Fin t → Bool) : BitVec t :=
  (BitVec.ofBoolListBE (List.ofFn b)).cast (by simp)

private theorem getMsb_eq_getMsbD {t : ℕ} (v : BitVec t) (i : Fin t) :
    v.getMsb i = v.getMsbD i.val := by
  simp only [BitVec.getMsb, BitVec.getLsb, BitVec.getMsbD_eq_getLsbD,
    BitVec.getLsbD, i.isLt, decide_true, Bool.true_and]

@[simp] private theorem bitsVec_getMsb {t : ℕ} (b : Fin t → Bool) (i : Fin t) :
    (bitsVec b).getMsb i = b i := by
  rw [getMsb_eq_getMsbD, bitsVec, BitVec.getMsbD_cast, BitVec.getMsbD_ofBoolListBE,
    List.getD_eq_getElem?_getD]
  simp [i.isLt]

/-- Exact MSB-first indexing of the Boolean cube by fine-grid addresses. -/
def address (t : ℕ) : (Fin t → Bool) ≃ Fin ((2:ℕ)^t) where
  toFun b := (bitsVec b).toFin
  invFun j i := (BitVec.ofFin j).getMsb i
  left_inv b := by funext i; simp
  right_inv j := by
    change (bitsVec (fun i => (BitVec.ofFin j).getMsb i)).toFin = j
    apply Fin.ext
    change (bitsVec (fun i => (BitVec.ofFin j).getMsb i)).toNat =
      (BitVec.ofFin j).toNat
    congr 1
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    exact (getMsb_eq_getMsbD _ ⟨i, hi⟩).symm.trans
      ((bitsVec_getMsb (fun j' => (BitVec.ofFin j).getMsb j') ⟨i, hi⟩).trans
        (getMsb_eq_getMsbD _ ⟨i, hi⟩))

@[simp] theorem address_symm_apply {t : ℕ} (j : Fin ((2:ℕ)^t)) (i : Fin t) :
    (address t).symm j i = (BitVec.ofFin j).getMsb i := rfl

/-- Restricting to the first `d` bits amounts to forgetting the lower
`t-d` digits of the fine-grid address. -/
theorem address_prefix_val {d t : ℕ} (h : d ≤ t) (b : Fin t → Bool) :
    (address d (fun j : Fin d => b (Fin.castLE h j))).val =
      (address t b).val / (2:ℕ)^(t-d) := by
  let v := bitsVec b
  have hb : bitsVec (fun j : Fin d => b (Fin.castLE h j)) =
      v.extractLsb' (t-d) d := by
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    rw [BitVec.getMsbD_extractLsb']
    have ht : (t-d)+d = t := Nat.sub_add_cancel h
    have h' : t - ((t-d)+d-j) = j := by omega
    rw [h']
    have hc : t-j ≤ t := Nat.sub_le ..
    simp only [ht, hj, hc, decide_true, Bool.true_and]
    rw [← getMsb_eq_getMsbD _ (⟨j,hj⟩ : Fin d)]
    rw [bitsVec_getMsb]
    have hjt : j < t := lt_of_lt_of_le hj h
    rw [← getMsb_eq_getMsbD _ (⟨j,hjt⟩ : Fin t)]
    exact (bitsVec_getMsb b ⟨j,hjt⟩).symm
  change (bitsVec (fun j : Fin d => b (Fin.castLE h j))).toNat =
      v.toNat / (2:ℕ)^(t-d)
  rw [hb, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add, Nat.add_sub_of_le h]
  exact v.isLt

/-- A cylinder box specifies an arbitrary finite set of high prefixes
of length `depth i` for each coordinate. -/
structure PrefixBox (n t : ℕ) where
  depth : Fin n → ℕ
  hdepth : ∀ i, depth i ≤ t
  allowed : (i : Fin n) → Finset (Fin ((2:ℕ)^(depth i)))

namespace PrefixBox

variable {n t : ℕ}

def prefixIndex (P : PrefixBox n t) (b : Bits (Fin n × Fin t)) (i : Fin n) :
    Fin ((2:ℕ)^(P.depth i)) :=
  address _ (fun j => b (i, Fin.castLE (P.hdepth i) j))

theorem prefix_val (P : PrefixBox n t) (b : Bits (Fin n × Fin t)) (i : Fin n) :
    (P.prefixIndex b i).val =
      (address t (fun j => b (i,j))).val / (2:ℕ)^(t-P.depth i) :=
  address_prefix_val (P.hdepth i) (fun j => b (i,j))

def bad (P : PrefixBox n t) (b : Bits (Fin n × Fin t)) : Prop :=
  ∀ i, P.prefixIndex b i ∈ P.allowed i

/-- A particular choice of prefixes contributes one clause. Every literal
tests disagreement with the corresponding forbidden prefix. -/
def clause (P : PrefixBox n t) (a : (i : Fin n) → Fin ((2:ℕ)^(P.depth i))) :
    List (Literal (Fin n × Fin t)) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap fun i =>
    List.ofFn fun j : Fin (P.depth i) =>
      ((i, Fin.castLE (P.hdepth i) j), !(address _).symm (a i) j)

def prefixes (P : PrefixBox n t) : Finset ((i : Fin n) → Fin ((2:ℕ)^(P.depth i))) :=
  Fintype.piFinset P.allowed

def compileBox (P : PrefixBox n t) : CNF (Fin n × Fin t) :=
  P.prefixes.toList.map P.clause

def compile (L : List (PrefixBox n t)) : CNF (Fin n × Fin t) :=
  L.flatMap compileBox

private theorem bool_eq_not_iff_ne (x y : Bool) : x = !y ↔ x ≠ y := by
  cases x <;> cases y <;> decide

theorem satisfied_clause_iff (P : PrefixBox n t)
    (a : (i : Fin n) → Fin ((2:ℕ)^(P.depth i))) (b : Bits (Fin n × Fin t)) :
    (∃ l ∈ P.clause a, b l.1 = l.2) ↔ ¬ ∀ i, P.prefixIndex b i = a i := by
  classical
  have hp (i : Fin n) : P.prefixIndex b i = a i ↔
      ∀ j : Fin (P.depth i), b (i, Fin.castLE (P.hdepth i) j) = (address _).symm (a i) j := by
    rw [← (address (P.depth i)).symm.apply_eq_iff_eq]
    simp [prefixIndex, funext_iff]
  simp only [clause, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_ofFn]
  rw [not_forall]
  constructor
  · rintro ⟨l, ⟨i, j, rfl⟩, hl⟩
    exact ⟨i, fun he => (bool_eq_not_iff_ne _ _).mp hl ((hp i).mp he j)⟩
  · rintro ⟨i, hi⟩
    rw [hp, not_forall] at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨_, ⟨i, j, rfl⟩, (bool_eq_not_iff_ne _ _).mpr hj⟩

theorem satisfied_compileBox_iff (P : PrefixBox n t) (b : Bits (Fin n × Fin t)) :
    (∀ C ∈ P.compileBox, ∃ l ∈ C, b l.1 = l.2) ↔ ¬ P.bad b := by
  classical
  simp only [compileBox, List.mem_map, Finset.mem_toList, prefixes, Fintype.mem_piFinset]
  constructor
  · intro h hb
    have hh := h (P.clause (P.prefixIndex b)) ⟨P.prefixIndex b, hb, rfl⟩
    exact (P.satisfied_clause_iff _ _).mp hh (fun _ => rfl)
  · rintro h C ⟨a, ha, rfl⟩
    apply (P.satisfied_clause_iff _ _).mpr
    intro he
    apply h
    intro i
    rw [he i]
    exact ha i

theorem cnfValue_compile (L : List (PrefixBox n t)) (b : Bits (Fin n × Fin t)) :
    cnfValue (compile L) b = if ∀ P ∈ L, ¬ P.bad b then 1 else 0 := by
  classical
  unfold cnfValue
  congr 1
  apply propext
  constructor
  · intro h P hP
    apply (P.satisfied_compileBox_iff b).mp
    intro C hC
    exact h C (List.mem_flatMap.mpr ⟨P,hP,hC⟩)
  · intro h C hC
    obtain ⟨P,hP,hPC⟩ := List.mem_flatMap.mp hC
    exact ((P.satisfied_compileBox_iff b).mpr (h P hP)) C hPC

theorem clause_length (P : PrefixBox n t) (a : (i : Fin n) → Fin ((2:ℕ)^(P.depth i))) :
    (P.clause a).length = ∑ i, P.depth i := by
  simp [clause, List.length_flatMap]

theorem compile_width_le (L : List (PrefixBox n t)) (w : ℕ)
    (h : ∀ P ∈ L, (∑ i, P.depth i) ≤ w) :
    ∀ C ∈ compile L, C.length ≤ w := by
  intro C hc
  obtain ⟨P,hP,hPC⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hPC
  rw [P.clause_length]
  exact h P hP

theorem compileBox_length_le (P : PrefixBox n t) :
    P.compileBox.length ≤ (2:ℕ)^(∑ i, P.depth i) := by
  rw [compileBox, List.length_map, Finset.length_toList]
  apply (Finset.card_le_univ _).trans
  simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

theorem compile_length_le (L : List (PrefixBox n t)) (w : ℕ)
    (h : ∀ P ∈ L, (∑ i, P.depth i) ≤ w) :
    (compile L).length ≤ L.length*(2:ℕ)^w := by
  induction L with
  | nil => simp [compile]
  | cons P L ih =>
    have hP := h P (by simp)
    have hL := ih (fun Q hQ => h Q (by simp [hQ]))
    have hg := P.compileBox_length_le.trans (Nat.pow_le_pow_right (by decide) hP)
    rw [compile, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    change P.compileBox.length + (compile L).length ≤ _
    omega

/-- Splitting a binary word into its first `d` bits and the remaining suffix. -/
def splitAddress {d t : ℕ} (hd : d ≤ t) :
    (Fin t → Bool) ≃ Fin ((2:ℕ)^d) × Fin ((2:ℕ)^(t-d)) :=
  (address t).trans ((finCongr
    (by rw [← pow_add, Nat.add_sub_of_le hd])).trans finProdFinEquiv.symm)

theorem splitAddress_fst {d t : ℕ} (hd : d ≤ t) (b : Fin t → Bool) :
    (splitAddress hd b).1 = address d (fun i => b (Fin.castLE hd i)) := by
  apply Fin.ext
  exact (address_prefix_val hd b).symm

private def blockEquiv (P : PrefixBox n t) (i : Fin n) :
    { b : Fin t → Bool // address _ (fun j => b (Fin.castLE (P.hdepth i) j)) ∈ P.allowed i } ≃
      ↥(P.allowed i) × Fin ((2:ℕ)^(t - P.depth i)) :=
  ((splitAddress (P.hdepth i)).subtypeEquiv
    (q := fun a => a.1 ∈ P.allowed i)
    (fun b => by rw [splitAddress_fst])).trans
    { toFun := fun a => (⟨a.1.1, a.2⟩, a.1.2)
      invFun := fun a => ⟨(a.1.val, a.2), a.1.property⟩
      left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
      right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl }

/-- Uniform probability is the ratio of the accepted configurations to
the size of the Boolean cube. -/
theorem eventMass_eq_card {Ω : Type*} [Fintype Ω] (p : Ω → Prop) :
    eventMass p = (Fintype.card { b : Ω // p b }:ℝ)/(Fintype.card Ω:ℝ) := by
  classical
  unfold eventMass expect uniform
  simp only [mul_ite, mul_one, mul_zero, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Exact mass of a Cartesian prefix box. Each local density is just the
fraction of length-`depth i` prefixes permitted in that block. -/
theorem eventMass_bad (P : PrefixBox n t) :
    eventMass P.bad =
      ∏ i, ((P.allowed i).card:ℝ)/(2:ℝ)^(P.depth i) := by
  classical
  let cur : (Bits (Fin n × Fin t)) ≃ (Fin n → Fin t → Bool) :=
    { toFun := fun b i j => b (i,j)
      invFun := fun b ij => b ij.1 ij.2
      left_inv := fun b => funext (fun ⟨i,j⟩ => rfl)
      right_inv := fun b => rfl }
  let e : { b : Bits (Fin n × Fin t) // P.bad b } ≃
      ((i : Fin n) → ↥(P.allowed i) × Fin ((2:ℕ)^(t-P.depth i))) :=
    (cur.subtypeEquiv
      (fun b => show P.bad b ↔ ∀ i,
        address _ (fun j => cur b i (Fin.castLE (P.hdepth i) j)) ∈ P.allowed i from Iff.rfl)).trans
      (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight (blockEquiv P)))
  rw [eventMass_eq_card, Fintype.card_congr e]
  simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2:ℝ)^(n*t) = ∏ _i : Fin n, (2:ℝ)^t := by
    simp [← pow_mul, Nat.mul_comm]
  have hc : (∏ _ : Fin n × Fin t, (2:ℝ)) = (2:ℝ)^(n*t) := by simp
  rw [hc, hpow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have ht : t = P.depth i + (t-P.depth i) := (Nat.add_sub_of_le (P.hdepth i)).symm
  conv_lhs => rhs; rw [ht, pow_add]
  have hp : (2:ℝ)^(t-P.depth i) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hp

theorem eventMass_mono {Ω : Type*} [Fintype Ω] {p q : Ω → Prop}
    (h : ∀ b, p b → q b) : eventMass p ≤ eventMass q := by
  classical
  unfold eventMass expect
  apply Finset.sum_le_sum
  intro b _
  have hw : 0 ≤ uniform b := by unfold uniform; positivity
  apply mul_le_mul_of_nonneg_left _ hw
  by_cases hp : p b
  · simp [hp, h b hp]
  · simp [hp]
    split_ifs <;> norm_num

/-- Union bound for the exact uniform-event operation used by v9. -/
theorem eventMass_union_le {ι Ω : Type*} [Fintype Ω] (I : Finset ι)
    (p : ι → Ω → Prop) :
    eventMass (fun b => ∃ i ∈ I, p i b) ≤ ∑ i ∈ I, eventMass (p i) := by
  classical
  unfold eventMass expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  have hw : 0 ≤ uniform b := by unfold uniform; positivity
  have hnon (i : ι) (_ : i ∈ I) : 0 ≤ uniform b * (if p i b then 1 else 0) := by
    split_ifs <;> simp [hw]
  by_cases h : ∃ i ∈ I, p i b
  · obtain ⟨i, hi, hp⟩ := h
    calc
      _ = uniform b * (if p i b then 1 else 0) := by simp [hp, show ∃ i ∈ I, p i b from ⟨i,hi,hp⟩]
      _ ≤ _ := Finset.single_le_sum hnon hi
  · simp only [ite_eq_right h, mul_zero]
    exact Finset.sum_nonneg hnon

/-- Logarithmic size remains bounded after combining all prefix boxes. -/
theorem compile_log_length_le (L : List (PrefixBox n t)) (w : ℕ)
    (h : ∀ P ∈ L, (∑ i, P.depth i) ≤ w) :
    Real.log (((compile L).length:ℝ)+2) ≤
      Real.log ((L.length:ℝ)+2) + (w:ℝ)*Real.log 2 := by
  have hh : (((compile L).length:ℝ)+2) ≤ ((L.length:ℝ)+2)*(2:ℝ)^w := by
    have hb : ((compile L).length:ℝ) ≤ (L.length:ℝ)*(2:ℝ)^w := by
      exact_mod_cast compile_length_le L w h
    have hb' : 1 ≤ (2:ℝ)^w := one_le_pow₀ (by norm_num)
    linarith
  calc
    _ ≤ Real.log (((L.length:ℝ)+2)*(2:ℝ)^w) :=
      Real.log_le_log (by positivity) hh
    _ = _ := by
      rw [Real.log_mul (by positivity : ((L.length:ℝ)+2) ≠ 0)
        (by positivity : (2:ℝ)^w ≠ 0), Real.log_pow]

/-- The ceiling base-two logarithm costs at most one extra bit. -/
theorem cast_clog_two_mul_le (k : ℕ) (hk : 0 < k) :
    (Nat.clog 2 k:ℝ) * Real.log 2 ≤ Real.log (k:ℝ) + Real.log 2 := by
  by_cases h1 : k = 1
  · subst k
    simp [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · have hk' : 1 < k := by omega
    have hc : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) hk'
    have hpow : ((2:ℝ)^(Nat.clog 2 k - 1)) ≤ (k:ℝ) := by
      exact_mod_cast (Nat.pow_pred_clog_lt_self 2 hk').le
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Nat.cast_sub hc, Nat.cast_one] at hlog
    linarith

/-- If an active block costs at most the ceiling logarithm of its
modulus plus a fixed allowance, and their product is at most `R`,
then the total bit depth is linear in `log R`. -/
theorem sum_depth_mul_log_two_le {ι : Type*} (I : Finset ι)
    (dep modulus : ι → ℕ) (extra R : ℕ)
    (hm : ∀ i ∈ I, 2 ≤ modulus i)
    (hprod : (∏ i ∈ I, modulus i) ≤ R)
    (hdep : ∀ i ∈ I, dep i ≤ Nat.clog 2 (modulus i) + extra) :
    ((∑ i ∈ I, dep i):ℝ)*Real.log 2 ≤ ((extra:ℝ)+2)*Real.log (R:ℝ) := by
  classical
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpos (i : ι) (hi : i ∈ I) : 0 < (modulus i:ℝ) := by exact_mod_cast (show 0 < modulus i by have := hm i hi; omega)
  have hp : 0 < ∏ i ∈ I, (modulus i:ℝ) := Finset.prod_pos hpos
  have hPR : (∏ i ∈ I, (modulus i:ℝ)) ≤ (R:ℝ) := by exact_mod_cast hprod
  calc
    _ = ∑ i ∈ I, (dep i:ℝ)*Real.log 2 := by rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ I, ((extra:ℝ)+2)*Real.log (modulus i:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hdepth : (dep i:ℝ) ≤ (Nat.clog 2 (modulus i):ℝ)+(extra:ℝ) := by
        exact_mod_cast hdep i hi
      have h1 := mul_le_mul_of_nonneg_right hdepth hlog2
      have h2 := cast_clog_two_mul_le (modulus i) (by have := hm i hi; omega)
      have h3 : Real.log 2 ≤ Real.log (modulus i:ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm i hi)
      have h4 := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ (extra:ℝ)+1 by positivity)
      nlinarith only [h1,h2,h4]
    _ = ((extra:ℝ)+2)*Real.log (∏ i ∈ I, (modulus i:ℝ)) := by
      rw [Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hp hPR) (by positivity)

/-- One box per forbidden residue across all moduli through `B` uses
at most `B²` boxes. No arithmetic condition on the residue sets is needed. -/
theorem total_residue_count_le (W : Family) (B : ℕ) :
    (∑ R ∈ Finset.Icc 2 B, (W R).card) ≤ B^2 := by
  classical
  calc
    _ ≤ ∑ _R ∈ Finset.Icc 2 B, B := by
      apply Finset.sum_le_sum
      intro R hR
      have h := Finset.mem_Icc.mp hR
      let _ : NeZero R := ⟨by omega⟩
      have hc := Finset.card_le_univ (W R)
      rw [ZMod.card] at hc
      exact hc.trans h.2
    _ = (Finset.Icc 2 B).card*B := by simp
    _ ≤ B^2 := by
      rw [pow_two]
      apply Nat.mul_le_mul_right
      rw [Nat.card_Icc]
      omega

/-- For an arbitrary catalog with at most `R` items at each modulus
`2 ≤ R ≤ B`, the flattened catalog has at most `B²` items. -/
theorem catalog_length_le {α : Type*} (B : ℕ)
    (f : {R : ℕ // R ∈ Finset.Icc 2 B} → List α)
    (hf : ∀ R, (f R).length ≤ R.val) :
    ((Finset.Icc 2 B).attach.toList.flatMap f).length ≤ B^2 := by
  have hall (L : List {R : ℕ // R ∈ Finset.Icc 2 B}) :
      (L.flatMap f).length ≤ L.length*B := by
    induction L with
    | nil => simp
    | cons R L ih =>
      have hb := (hf R).trans (Finset.mem_Icc.mp R.prop).2
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
      omega
  have hc : (Finset.Icc 2 B).attach.toList.length ≤ B := by
    simp only [Finset.length_toList, Finset.card_attach, Nat.card_Icc]
    omega
  exact (hall _).trans (by rw [pow_two]; exact Nat.mul_le_mul_right B hc)

#print axioms catalog_length_le
#print axioms address_prefix_val
#print axioms cnfValue_compile
#print axioms compile_width_le
#print axioms compile_length_le
#print axioms eventMass_bad
#print axioms eventMass_union_le
#print axioms compile_log_length_le
#print axioms sum_depth_mul_log_two_le
#print axioms total_residue_count_le

end PrefixBox
end
end PrimeAvoidanceV9.PrefixCNF
