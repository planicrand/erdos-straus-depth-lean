import QuarterBarrier.Manuscript.Approximation
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Nat.Factorization.LCM

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The prime attached to a CRT digit block. -/
abbrev blockBase {B : ℕ} (i : Block B) : ℕ := i.val.1

/-- The ending exponent of a CRT digit block. -/
abbrev blockEnd {B : ℕ} (i : Block B) : ℕ := i.val.2

def blockModulus {B : ℕ} (i : Block B) : ℕ := blockBase i ^ blockEnd i

theorem blockBase_mem {B : ℕ} (i : Block B) : blockBase i ∈ (joint B).primeFactors :=
  (Finset.mem_product.mp (Finset.mem_filter.mp i.property).1).1

theorem blockBase_prime {B : ℕ} (i : Block B) : (blockBase i).Prime :=
  Nat.prime_of_mem_primeFactors (blockBase_mem i)

theorem blockEnd_pos {B : ℕ} (i : Block B) : 0 < blockEnd i :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp i.property).1).2).1

theorem blockEnd_le_factorization {B : ℕ} (i : Block B) :
    blockEnd i ≤ (joint B).factorization (blockBase i) := by
  rcases (Finset.mem_filter.mp i.property).2 with h | h
  · exact h.1
  · exact h.2.2.le

theorem blockModulus_dvd {B : ℕ} (i : Block B) : blockModulus i ∣ joint B :=
  ((blockBase_prime i).pow_dvd_iff_le_factorization (NeZero.ne (joint B))).2
    (blockEnd_le_factorization i)

theorem blockModulus_le {B : ℕ} (i : Block B) : blockModulus i ≤ B := by
  have h := blockEnd_le_factorization i
  unfold joint witnessLevel at h
  rw [Finset.factorization_lcm (fun n hn => Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)] at h
  have hx : ∃ n ∈ Finset.Icc 1 B, blockEnd i ≤ Nat.factorization n (blockBase i) := by
    have hp : 0 < ((Finset.Icc 1 B).sup fun n => n.factorization (blockBase i)) :=
      (blockEnd_pos i).trans_le h
    obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 B) (by
      by_contra! h0
      have hh : Finset.Icc 1 B = ∅ := h0
      simp [hh] at hp) (fun n => n.factorization (blockBase i))
    exact ⟨n, hn, he ▸ (show blockEnd i ≤ ((Finset.Icc 1 B).sup fun n => n.factorization (blockBase i)) from h)⟩
  obtain ⟨n, hn, he⟩ := hx
  have hn' := Finset.mem_Icc.mp hn
  exact (Nat.le_of_dvd hn'.1 (((blockBase_prime i).pow_dvd_iff_le_factorization (Nat.ne_of_gt hn'.1)).2 he)).trans hn'.2

theorem blockModulus_pos {B : ℕ} (i : Block B) : 0 < blockModulus i :=
  pow_pos (blockBase_prime i).pos _

theorem digitCost_eq_log_modulus {B : ℕ} (i : Block B) :
    digitCost i = Real.log (blockModulus i : ℝ) := by
  unfold digitCost blockModulus
  rw [Nat.cast_pow, Real.log_pow]

/-- Every block cost is nonnegative and bounded by the paper's log cutoff. -/
theorem digitCost_bounds {B : ℕ} (i : Block B) : 0 ≤ digitCost i ∧ digitCost i ≤ logB B := by
  rw [digitCost_eq_log_modulus]
  change 0 ≤ Real.log (blockModulus i : ℝ) ∧ Real.log (blockModulus i : ℝ) ≤ Real.log (B : ℝ)
  exact ⟨Real.log_nonneg (by exact_mod_cast (blockModulus_pos i)),
    Real.log_le_log (by exact_mod_cast (blockModulus_pos i))
      (by exact_mod_cast (blockModulus_le i))⟩

theorem loDigit_le {B : ℕ} (i : Block B) : loDigit i ≤ blockEnd i := by
  unfold loDigit
  split
  · omega
  · have h := Nat.pow_log_le_add_one 2 (i.val.2-1)
    change 2 ^ Nat.log 2 (i.val.2 - 1) ≤ i.val.2
    have := blockEnd_pos i
    change 0 < i.val.2 at this
    omega

theorem blockBase_dvd {B : ℕ} (i : Block B) : blockBase i ∣ joint B :=
  (Nat.mem_primeFactors.mp (blockBase_mem i)).2.1

theorem digitFirst_nonzero {B : ℕ} (i : Block B) (x : G B) :
    0 < x.val.val % blockBase i := by
  have hp := blockBase_prime i
  have hcop := (ZMod.val_coe_unit_coprime x).coprime_dvd_right (blockBase_dvd i)
  have hnd : ¬ blockBase i ∣ x.val.val := (hp.coprime_iff_not_dvd.mp hcop.symm)
  exact Nat.pos_of_ne_zero (fun he => hnd (Nat.dvd_of_mod_eq_zero he))

theorem digitValue_lt {B : ℕ} (i : Block B) (x : G B) :
    digitValue i x < (if i.val.2 = 1 then i.val.1-1 else i.val.1^(i.val.2-loDigit i)) := by
  unfold digitValue
  split
  · have hlt := Nat.mod_lt x.val.val (blockBase_prime i).pos
    have hpos := digitFirst_nonzero i x
    change x.val.val % i.val.1 < i.val.1 at hlt
    change 0 < x.val.val % i.val.1 at hpos
    omega
  · exact Nat.mod_lt _ (pow_pos (blockBase_prime i).pos _)

def encodeDigit {B : ℕ} (x : G B) (i : Block B) : digitAlphabet i :=
  ⟨digitValue i x, digitValue_lt i x⟩

theorem digitValue_eq_of_modEq {B : ℕ} (i : Block B) (x y : G B)
    (h : x.val.val ≡ y.val.val [MOD blockModulus i]) :
    digitValue i x = digitValue i y := by
  unfold digitValue
  split_ifs with he
  · have h' : blockModulus i = blockBase i := by simp [blockModulus, he]
    rw [h'] at h
    exact congrArg (fun n : ℕ => n - 1) h
  · have hlo := loDigit_le i
    have hm : blockModulus i =
        blockBase i ^ (loDigit i) * blockBase i ^ (blockEnd i - loDigit i) := by
      rw [← pow_add, Nat.add_sub_of_le hlo]
      rfl
    rw [hm] at h
    have hx := congrArg (fun n => n / (blockBase i ^ loDigit i)) h
    simpa only [Nat.mod_mul_right_div_self] using hx

def blocksModulus {B : ℕ} (S : Finset (Block B)) : ℕ := S.lcm blockModulus

theorem blocksModulus_dvd {B : ℕ} (S : Finset (Block B)) : blocksModulus S ∣ joint B :=
  Finset.lcm_dvd fun i _ => blockModulus_dvd i

theorem blocksModulus_pos {B : ℕ} (S : Finset (Block B)) : 0 < blocksModulus S :=
  Nat.pos_of_ne_zero fun h => NeZero.ne (joint B) (Nat.eq_zero_of_zero_dvd (h ▸ blocksModulus_dvd S))

theorem blockModulus_dvd_blocks {B : ℕ} {S : Finset (Block B)} {i : Block B}
    (hi : i ∈ S) : blockModulus i ∣ blocksModulus S :=
  Finset.dvd_lcm (f := blockModulus) hi

theorem blocksModulus_log_le {B : ℕ} (S : Finset (Block B)) :
    Real.log (blocksModulus S : ℝ) ≤ ∑ i ∈ S, digitCost i := by
  have hp : 0 < ∏ i ∈ S, blockModulus i :=
    Finset.prod_pos fun i _ => blockModulus_pos i
  have h := Nat.le_of_dvd hp (S.lcm_dvd_prod blockModulus)
  calc
    _ ≤ Real.log ((∏ i ∈ S, blockModulus i : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast blocksModulus_pos S) (by exact_mod_cast h)
    _ = _ := by
      push_cast
      rw [Real.log_prod]
      · simp_rw [digitCost_eq_log_modulus]
      · intro i _
        exact_mod_cast (blockModulus_pos i).ne'

theorem unit_modEq_of_reduce_eq {B m : ℕ} (hd : m ∣ joint B) (x y : G B)
    (he : ZMod.unitsMap hd x = ZMod.unitsMap hd y) :
    x.val.val ≡ y.val.val [MOD m] := by
  have hv := congrArg Units.val he
  simpa only [ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff] using hv

/-- A function constant on reduction fibers has no coefficient
at a character whose conductor exceeds the reduction modulus. -/
theorem coefficient_zero_of_large_conductor {B m : ℕ} (hd : m ∣ joint B)
    (f : G B → ℝ)
    (hf : ∀ x y, ZMod.unitsMap hd x = ZMod.unitsMap hd y → f x = f y)
    (χ : GChar B) (hm : m < χ.conductor) :
    coefficient B f χ = 0 := by
  classical
  have hfact : ¬ χ.FactorsThrough m := fun h =>
    (not_le_of_gt hm) (Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).2 h))
  have hker : ¬ (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker :=
    fun h => hfact ((χ.factorsThrough_iff_ker_unitsMap hd).2 h)
  change ¬ ∀ u, u ∈ (ZMod.unitsMap hd).ker → u ∈ χ.toUnitHom.ker at hker
  push Not at hker
  obtain ⟨u, hu, hχ⟩ := hker
  change ZMod.unitsMap hd u = 1 at hu
  change χ.toUnitHom u ≠ 1 at hχ
  have hχ' : χ (u.val : RingResidue B) ≠ 1 :=
    fun h => hχ (Units.ext (by simpa [MulChar.coe_toUnitHom] using h))
  let S : ℂ := ∑ x : G B, (f x : ℂ) * χ ((x⁻¹).val : RingResidue B)
  have he : S = S * χ ((u⁻¹).val : RingResidue B) := by
    calc
      S = ∑ x : G B, (f (u*x) : ℂ) * χ (((u*x)⁻¹).val : RingResidue B) := by
        exact ((Equiv.mulLeft u).bijective.sum_comp
          (fun x : G B => (f x : ℂ) * χ ((x⁻¹).val : RingResidue B))).symm
      _ = _ := by
        unfold S
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [hf (u*x) x (by simp [map_mul, hu]), mul_inv_rev, Units.val_mul, map_mul, mul_assoc]
  have hχinv : χ ((u⁻¹).val : RingResidue B) ≠ 1 := by
    intro hi
    apply hχ'
    have hm := χ.map_mul (u.val : RingResidue B) ((u⁻¹).val : RingResidue B)
    change χ (u.val * (u⁻¹).val) = χ u.val * χ (u⁻¹).val at hm
    simpa only [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, hi, mul_one] using hm.symm
  have hz : S = 0 := by
    exact (mul_eq_zero.mp (show S * (χ ((u⁻¹).val : RingResidue B) - 1) = 0 by
      rw [mul_sub, mul_one, ← he, sub_self])).resolve_right (sub_ne_zero.mpr hχinv)
  unfold coefficient unitFourier
  change _ * S = 0
  rw [hz, mul_zero]

/-- The actual weighted-block support implies the stated conductor support,
as soon as the coordinate map is a bijection. -/
theorem alphabetSupport_digit_implies_supportsCost {B : ℕ}
    (e : G B ≃ (∀ i : Block B, digitAlphabet i))
    (he : ∀ i x, (e x i).val = digitValue i x)
    {D : ℝ} (P : G B → ℝ)
    (hP : AlphabetSupport (fun i : Block B => digitAlphabet i) digitCost D (P ∘ e.symm)) :
    supportsCost B P D := by
  classical
  obtain ⟨a, hsum, hzero, hdep⟩ := hP
  intro χ hχ
  by_contra! hbig
  have hz (S : Finset (Block B)) : coefficient B (fun x => a S (e x)) χ = 0 := by
    by_cases hc : D < ∑ i ∈ S, digitCost i
    · have h0 : (fun x => a S (e x)) = fun _ => 0 := funext fun x => hzero S hc (e x)
      rw [h0]
      simp [coefficient, unitFourier]
    · have hlog := (blocksModulus_log_le S).trans_lt ((not_lt.mp hc).trans_lt hbig)
      have hm : blocksModulus S < χ.conductor := by
        have hd : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
        have hreal := (Real.log_lt_log_iff
          (by exact_mod_cast blocksModulus_pos S) (by exact_mod_cast hd)).1 hlog
        exact_mod_cast hreal
      refine coefficient_zero_of_large_conductor (blocksModulus_dvd S) _ (fun x y hy => ?_) χ hm
      apply hdep
      intro i hi
      apply Fin.ext
      rw [he, he]
      exact digitValue_eq_of_modEq _ _ _
        ((unit_modEq_of_reduce_eq (blocksModulus_dvd S) _ _ hy).of_dvd (blockModulus_dvd_blocks hi))
  apply hχ
  have hadd : P = fun x => ∑ S : Finset (Block B), a S (e x) := by
    funext x
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hsum (e x)
  calc
    coefficient B P χ = ∑ S : Finset (Block B), coefficient B (fun x => a S (e x)) χ := by
      rw [hadd]
      simp only [coefficient, unitFourier, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun S _ => hz S

/-- Right endpoints of the dyadic partition with the final segment truncated. -/
def DyadicEnd (E h : ℕ) : Prop := 0 < h ∧ h ≤ E ∧ ((∃ k : ℕ, h = 2^k) ∨ h = E)

def lowerEnd (h : ℕ) : ℕ := if h = 1 then 0 else 2^(Nat.log 2 (h-1))

theorem blockKeys_iff {B q h : ℕ} :
    (q,h) ∈ blockKeys B ↔ q ∈ (joint B).primeFactors ∧ DyadicEnd ((joint B).factorization q) h := by
  constructor
  · intro hm
    have hp := Finset.mem_product.mp (Finset.mem_filter.mp hm).1
    have hh := (Finset.mem_Icc.mp hp.2).1
    refine ⟨hp.1,hh,?_⟩
    rcases (Finset.mem_filter.mp hm).2 with ⟨hl,hk⟩ | ⟨_,_,he⟩
    · exact ⟨hl, Or.inl hk⟩
    · exact ⟨he.le, Or.inr he⟩
  · rintro ⟨hq,hh,hle,hpow | he⟩
    all_goals
      have hf : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hd := (hf.pow_dvd_iff_le_factorization (NeZero.ne (joint B))).2 hle
      have hqle : h ≤ q^h := by
        calc
          h ≤ 2^h := (Nat.lt_two_pow_self (n := h)).le
          _ ≤ q^h := Nat.pow_le_pow_left hf.two_le h
      have hB : h ≤ joint B := hqle.trans (Nat.le_of_dvd (NeZero.pos _) hd)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,Finset.mem_Icc.mpr ⟨hh,hB⟩⟩,?_⟩
    · exact Or.inl ⟨hle,hpow⟩
    · exact Or.inr ⟨hq,hh,he⟩

theorem lowerEnd_lt {h : ℕ} (hh : 0 < h) : lowerEnd h < h := by
  unfold lowerEnd
  split
  · omega
  · have hpos : h-1 ≠ 0 := by omega
    have := Nat.pow_log_le_self 2 hpos
    omega

theorem lowerEnd_mem {E h : ℕ} (hh : DyadicEnd E h) (hne : h ≠ 1) :
    DyadicEnd E (lowerEnd h) := by
  unfold lowerEnd
  rw [if_neg hne]
  have hn : h-1 ≠ 0 := by have := hh.1; omega
  exact ⟨pow_pos (by decide) _, (Nat.pow_log_le_self 2 hn).trans (Nat.sub_le ..) |>.trans hh.2.1,
    Or.inl ⟨_,rfl⟩⟩

theorem earlier_le_lowerEnd {E k h : ℕ} (hk : DyadicEnd E k) (hh : DyadicEnd E h)
    (hlt : k < h) : k ≤ lowerEnd h := by
  have hne : h ≠ 1 := by have := hk.1; omega
  unfold lowerEnd
  rw [if_neg hne]
  rcases hk.2.2 with ⟨v,hv⟩ | he
  · have hj : v ≤ Nat.log 2 (h-1) := Nat.le_log_of_pow_le (by decide)
      (by omega : 2^v ≤ h-1)
    rw [hv]
    exact Nat.pow_le_pow_right (by decide) hj
  · exact (hlt.not_ge (he.symm ▸ hh.2.1)).elim

def natDigit (q h x : ℕ) : ℕ :=
  if h = 1 then x % q - 1
  else x / q^(lowerEnd h) % q^(h - lowerEnd h)

theorem natDigit_modEq {q h x y : ℕ} (hh : 0 < h) (he : x ≡ y [MOD q^h]) :
    natDigit q h x = natDigit q h y := by
  unfold natDigit
  split_ifs with h1
  · subst h
    simpa using congrArg (fun n : ℕ => n-1) he
  · have hm : q^h = q^(lowerEnd h) * q^(h-lowerEnd h) := by
      rw [← pow_add, Nat.add_sub_of_le (lowerEnd_lt hh).le]
    rw [hm] at he
    exact by simpa only [Nat.mod_mul_right_div_self] using congrArg (· / q^lowerEnd h) he

theorem natDigit_eq_digitValue {B : ℕ} (i : Block B) (x : G B) :
    natDigit (blockBase i) (blockEnd i) x.val.val = digitValue i x := rfl

theorem nat_modEq_of_digit_and_lower {q h x y : ℕ} (hh : 0 < h)
    (hx : 0 < x % q) (hy : 0 < y % q)
    (h0 : x ≡ y [MOD q^lowerEnd h]) (h1 : natDigit q h x = natDigit q h y) :
    x ≡ y [MOD q^h] := by
  by_cases he : h = 1
  · subst h
    simp [natDigit] at h1
    rw [pow_one]
    change x % q = y % q
    omega
  · have heq : q^h = q^(lowerEnd h) * q^(h-lowerEnd h) := by
      rw [← pow_add, Nat.add_sub_of_le (lowerEnd_lt hh).le]
    rw [heq]
    simp only [natDigit, if_neg he] at h1
    change x % q^lowerEnd h = y % q^lowerEnd h at h0
    change x % (q^lowerEnd h * q^(h-lowerEnd h)) =
      y % (q^lowerEnd h * q^(h-lowerEnd h))
    have ha := Nat.mod_add_div (x % (q^lowerEnd h * q^(h-lowerEnd h))) (q^lowerEnd h)
    have hb := Nat.mod_add_div (y % (q^lowerEnd h * q^(h-lowerEnd h))) (q^lowerEnd h)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..), Nat.mod_mul_right_div_self] at ha hb
    rw [← ha, ← hb, h0, h1]

theorem nat_modEq_of_dyadic_digits {E q h x y : ℕ} (hh : DyadicEnd E h)
    (hx : 0 < x % q) (hy : 0 < y % q)
    (hD : ∀ j, DyadicEnd E j → j ≤ h → natDigit q j x = natDigit q j y) :
    x ≡ y [MOD q^h] := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    refine nat_modEq_of_digit_and_lower hh.1 hx hy ?_ (hD h hh le_rfl)
    by_cases he : h = 1
    · simp [he, lowerEnd, Nat.ModEq,Nat.mod_one]
    · have ht := lowerEnd_lt hh.1
      exact ih _ ht (lowerEnd_mem hh he) fun j hj hjle => hD j hj (hjle.trans ht.le)

theorem primePower_congruence_from_digits {B q : ℕ} (hq : q ∈ (joint B).primeFactors)
    {x y : G B} (hD : ∀ i : Block B, blockBase i = q → digitValue i x = digitValue i y) :
    x.val.val ≡ y.val.val [MOD q^(joint B).factorization q] := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := (Nat.mem_primeFactors.mp hq).2.1
  have he := hp.factorization_pos_of_dvd (NeZero.ne (joint B)) hd
  let e := (joint B).factorization q
  let top : Block B := ⟨(q,e), blockKeys_iff.2 ⟨hq,he,le_rfl,Or.inr rfl⟩⟩
  refine nat_modEq_of_dyadic_digits (E := e) (⟨he,le_rfl,Or.inr rfl⟩)
    (digitFirst_nonzero top x) (digitFirst_nonzero top y) ?_
  intro j hj _
  let i : Block B := ⟨(q,j),blockKeys_iff.2 ⟨hq,hj⟩⟩
  exact hD i rfl

/-- Build an integer representative with any prescribed admissible local digits. -/
theorem nat_of_dyadic_digits {E q h : ℕ} (hq : 1 < q) (hh : DyadicEnd E h)
    (d : ℕ → ℕ)
    (hd : ∀ j, DyadicEnd E j → d j < (if j = 1 then q-1 else q^(j-lowerEnd j))) :
    ∃ x < q^h, 0 < x % q ∧ ∀ j, DyadicEnd E j → j ≤ h → natDigit q j x = d j := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases h1 : h = 1
    · subst h
      have hs := hd 1 hh
      simp only [ite_true] at hs
      have hx : d 1 + 1 < q := by omega
      refine ⟨d 1 + 1, by simpa, by rw [Nat.mod_eq_of_lt hx]; omega, ?_⟩
      intro j hj hj'
      have hj1 : j = 1 := by have := hj.1; omega
      subst j
      simp [natDigit, Nat.mod_eq_of_lt hx]
    · let L := lowerEnd h
      have hL : DyadicEnd E L := lowerEnd_mem hh h1
      have hlt : L < h := lowerEnd_lt hh.1
      obtain ⟨y,hy,hyq,hD⟩ := ih L hlt hL
      let P := q^L
      let M := q^(h-L)
      have hP : 0 < P := pow_pos (by omega) _
      have hm : P*M = q^h := by simp only [P,M,← pow_add,Nat.add_sub_of_le hlt.le]
      have hhD : d h < M := by simpa only [if_neg h1] using hd h hh
      have hQM : q ∣ P := dvd_pow_self _ (by have := hL.1; omega)
      let x := y+P*d h
      have hEq : x ≡ y [MOD P] := Nat.modEq_add_modulus_mul_iff.mp (Nat.ModEq.refl x)
      have hxlt : x < q^h := by
        have he := Nat.mul_le_mul_left P (show d h + 1 ≤ M from hhD)
        rw [← hm]
        dsimp only [x]
        rw [mul_add, mul_one] at he
        have hy' : y < P := hy
        omega
      have hxq := hEq.of_dvd hQM
      change x % q = y % q at hxq
      refine ⟨x,hxlt,by rwa [hxq],?_⟩
      intro j hj hle
      rcases lt_or_eq_of_le hle with hj' | rfl
      · have hjL := earlier_le_lowerEnd hj hh hj'
        exact (natDigit_modEq hj.1 (hEq.of_dvd (pow_dvd_pow q hjL))).trans (hD j hj hjL)
      · have hxD : x / P = d j := by
          dsimp only [x]
          rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (show y < P from hy), zero_add]
        simp only [natDigit, if_neg h1]
        change x / P % M = d j
        rw [hxD, Nat.mod_eq_of_lt hhD]

abbrev DigitPrime (B : ℕ) := ↥(joint B).primeFactors

def digitPrimeModulus {B : ℕ} (p : DigitPrime B) : ℕ :=
  p.val ^ (joint B).factorization p.val

theorem digitPrimeModulus_dvd {B : ℕ} (p : DigitPrime B) : digitPrimeModulus p ∣ joint B :=
  (Nat.prime_of_mem_primeFactors p.property).pow_dvd_iff_le_factorization (NeZero.ne _)
    |>.mpr le_rfl

def digitRingCRT (B : ℕ) : RingResidue B ≃+* (∀ p : DigitPrime B, ZMod (digitPrimeModulus p)) :=
  ZMod.equivPi (joint B) (NeZero.ne (joint B))

def digitUnitCRT (B : ℕ) : G B ≃* (∀ p : DigitPrime B, (ZMod (digitPrimeModulus p))ˣ) :=
  (Units.mapEquiv (digitRingCRT B).toMulEquiv).trans MulEquiv.piUnits

theorem digitUnitCRT_apply {B : ℕ} (p : DigitPrime B) (x : G B) :
    (digitUnitCRT B x p).val = (x.val.val : ZMod (digitPrimeModulus p)) := by
  have he : ((Pi.evalRingHom (fun p : DigitPrime B => ZMod (digitPrimeModulus p)) p).comp
      (digitRingCRT B).toRingHom) = ZMod.castHom (digitPrimeModulus_dvd p) _ := Subsingleton.elim _ _
  change (digitRingCRT B x.val) p = _
  have hx := congrArg (fun F : RingResidue B →+* ZMod (digitPrimeModulus p) => F x.val) he
  exact hx.trans (ZMod.natCast_val x.val).symm

/-- The actual digit encoder is injective, with no additional assumptions on
the cutoff (in particular, with the empty lcm convention). -/
theorem encodeDigit_injective (B : ℕ) :
    Function.Injective (encodeDigit : G B → ∀ i : Block B, digitAlphabet i) := by
  intro x y he
  apply (digitUnitCRT B).injective
  funext p
  apply Units.ext
  rw [digitUnitCRT_apply p x, digitUnitCRT_apply p y, ZMod.natCast_eq_natCast_iff]
  exact primePower_congruence_from_digits p.property
    (fun i _ => congrArg (fun z : ∀ i : Block B, digitAlphabet i => (z i).val) he)

theorem encodeDigit_surjective (B : ℕ) :
    Function.Surjective (encodeDigit : G B → ∀ i : Block B, digitAlphabet i) := by
  classical
  intro z
  have hlocal (p : DigitPrime B) :
      ∃ v : ℕ, v < digitPrimeModulus p ∧ v.Coprime (digitPrimeModulus p) ∧
        ∀ i : Block B, blockBase i = p.val →
          natDigit (blockBase i) (blockEnd i) v = (z i).val := by
    let q := p.val
    let E := (joint B).factorization q
    have hq := Nat.prime_of_mem_primeFactors p.property
    have he : 0 < E := hq.factorization_pos_of_dvd (NeZero.ne _)
      (Nat.mem_primeFactors.mp p.property).2.1
    let mk (j : ℕ) (hj : DyadicEnd E j) : Block B :=
      ⟨(q,j),blockKeys_iff.mpr ⟨p.property,hj⟩⟩
    let d (j : ℕ) := if hj : DyadicEnd E j then (z (mk j hj)).val else 0
    have hd (j : ℕ) (hj : DyadicEnd E j) :
        d j < (if j = 1 then q-1 else q^(j-lowerEnd j)) := by
      simp only [d, dif_pos hj]
      exact (z (mk j hj)).isLt
    obtain ⟨v,hv,hvq,hD⟩ := nat_of_dyadic_digits hq.one_lt ⟨he,le_rfl,Or.inr rfl⟩ d hd
    refine ⟨v,hv,?_ ,?_⟩
    · have hcop : v.Coprime q :=
        (hq.coprime_iff_not_dvd.mpr fun h => (Nat.ne_of_gt hvq) (Nat.mod_eq_zero_of_dvd h)).symm
      exact hcop.pow_right E
    · intro i hi
      have hj : DyadicEnd E (blockEnd i) :=
        (show DyadicEnd ((joint B).factorization (blockBase i)) (blockEnd i) from (blockKeys_iff.mp i.property).2) |> fun h => by simpa only [E,q,hi] using h
      have hh : i = mk (blockEnd i) hj := by
        apply Subtype.ext
        exact Prod.ext hi rfl
      rw [hh]
      simpa only [d, dif_pos hj] using hD (blockEnd i) hj hj.2.1
  choose v hv hcop hval using hlocal
  let w (p : DigitPrime B) : (ZMod (digitPrimeModulus p))ˣ := ZMod.unitOfCoprime (v p) (hcop p)
  let x := (digitUnitCRT B).symm w
  refine ⟨x,?_⟩
  funext i
  apply Fin.ext
  let p : DigitPrime B := ⟨blockBase i,blockBase_mem i⟩
  have hcast : (x.val.val : ZMod (digitPrimeModulus p)) = (v p : ZMod (digitPrimeModulus p)) := by
    rw [← digitUnitCRT_apply p x]
    have he : digitUnitCRT B x = w := (digitUnitCRT B).apply_symm_apply w
    rw [he]
    exact ZMod.coe_unitOfCoprime _ _
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hd : blockModulus i ∣ digitPrimeModulus p := pow_dvd_pow _ (blockEnd_le_factorization i)
  exact (natDigit_modEq (blockEnd_pos i) (hc.of_dvd hd)).trans (hval p i rfl)

/-- The digit-coordinate equivalence of the manuscript on the actual unit group. -/
def digitEquiv (B : ℕ) : G B ≃ (∀ i : Block B, digitAlphabet i) :=
  Equiv.ofBijective encodeDigit ⟨encodeDigit_injective B,encodeDigit_surjective B⟩

theorem digitEquiv_value {B : ℕ} (x : G B) (i : Block B) :
    (digitEquiv B x i).val = digitValue i x := rfl

theorem digitEquiv_supportsCost {B : ℕ} {D : ℝ} (P : G B → ℝ)
    (hP : AlphabetSupport (fun i : Block B => digitAlphabet i) digitCost D (P ∘ (digitEquiv B).symm)) :
    supportsCost B P D :=
  alphabetSupport_digit_implies_supportsCost (digitEquiv B) (fun i x => digitEquiv_value x i) P hP

def coveringEnd (E e : ℕ) : ℕ := min E (2 ^ Nat.clog 2 e)

theorem coveringEnd_spec {E e : ℕ} (he : 0 < e) (hE : e ≤ E) :
    DyadicEnd E (coveringEnd E e) ∧ e ≤ coveringEnd E e ∧ lowerEnd (coveringEnd E e) < e ∧
      coveringEnd E e < 2*e := by
  let h := coveringEnd E e
  have hceil := Nat.le_pow_clog (by decide : 1 < 2) e
  have hge : e ≤ h := le_min hE hceil
  have hle : h ≤ 2^Nat.clog 2 e := min_le_right _ _
  have hmem : DyadicEnd E h := by
    refine ⟨he.trans_le hge,min_le_left _ _,?_⟩
    by_cases hcmp : E ≤ 2^Nat.clog 2 e
    · exact Or.inr (min_eq_left hcmp)
    · exact Or.inl ⟨_,min_eq_right (le_of_not_ge hcmp)⟩
  have hlo : lowerEnd h < e := by
    by_cases h1 : h = 1
    · simp [h1,lowerEnd,he]
    · by_contra! hn
      have hlog : Nat.clog 2 e ≤ Nat.log 2 (h-1) :=
        Nat.clog_le_of_le_pow (by rwa [lowerEnd, if_neg h1] at hn)
      have hh := hle.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)
      have hpos : h - 1 ≠ 0 := by have := hmem.1; omega
      have hlt := Nat.pow_log_le_self 2 hpos
      omega
  have hsmall : h < 2*e := by
    by_cases hh : e = 1
    · simp [h,coveringEnd,hh] at hle ⊢
    · have he' : 1 < e := by omega
      have hz := Nat.pow_pred_clog_lt_self 2 he'
      have hc : 0 < Nat.clog 2 e := Nat.clog_pos (by decide) he'
      have hh : 2 ^ Nat.clog 2 e = 2 ^ (Nat.clog 2 e - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hc]
      rw [hh] at hle
      change 2 ^ (Nat.clog 2 e - 1) < e at hz
      omega
  exact ⟨hmem,hge,hlo,hsmall⟩

theorem prefix_uses_iff {E e j : ℕ} (he : 0 < e) (hE : e ≤ E) (hj : DyadicEnd E j) :
    lowerEnd j < e ↔ j ≤ coveringEnd E e := by
  obtain ⟨hm,hge,hlo,_⟩ := coveringEnd_spec he hE
  constructor
  · intro hl
    by_contra! hfalse
    exact (not_lt_of_ge (hge.trans (earlier_le_lowerEnd hm hj hfalse))) hl
  · intro hp
    rcases lt_or_eq_of_le hp with hlt | rfl
    · exact ((lowerEnd_lt hj.1).trans_le (earlier_le_lowerEnd hj hm hlt)).trans hlo
    · exact hlo

/-- The recognizable part of a digit when a congruence cuts inside its block. -/
def prefixDigit (q e h d : ℕ) : ℕ :=
  if h = 1 then d else d % q^(e-lowerEnd h)

theorem prefixDigit_of_full {q e h x : ℕ} (hq : 0 < q) (he : h ≤ e) :
    prefixDigit q e h (natDigit q h x) = natDigit q h x := by
  by_cases h1 : h = 1
  · simp [prefixDigit,h1]
  · simp only [prefixDigit, natDigit, if_neg h1]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (pow_pos hq _)).trans_le
      (Nat.pow_le_pow_right hq (Nat.sub_le_sub_right he _)))

theorem prefixDigit_of_partial {q e h x : ℕ} (h1 : h ≠ 1) (he : e ≤ h) :
    prefixDigit q e h (natDigit q h x) = x / q^lowerEnd h % q^(e-lowerEnd h) := by
  simp only [prefixDigit,natDigit,if_neg h1]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow q (Nat.sub_le_sub_right he _))

theorem nat_modEq_iff_prefix_digits {q E e x y : ℕ} (hq : 0 < q) (he : 0 < e) (hE : e ≤ E)
    (hx : 0 < x % q) (hy : 0 < y % q) :
    x ≡ y [MOD q^e] ↔ ∀ j, DyadicEnd E j → lowerEnd j < e →
      prefixDigit q e j (natDigit q j x) = prefixDigit q e j (natDigit q j y) := by
  constructor
  · intro h j hj hj'
    by_cases hje : j ≤ e
    · rw [prefixDigit_of_full hq hje,prefixDigit_of_full hq hje]
      exact natDigit_modEq hj.1 (h.of_dvd (pow_dvd_pow q hje))
    · have hj1 : j ≠ 1 := by omega
      rw [prefixDigit_of_partial hj1 (le_of_not_ge hje),
          prefixDigit_of_partial hj1 (le_of_not_ge hje)]
      have hpow : q^e = q^lowerEnd j * q^(e-lowerEnd j) := by
        rw [← pow_add,Nat.add_sub_of_le hj'.le]
      rw [hpow] at h
      exact by simpa only [Nat.mod_mul_right_div_self] using congrArg (· / q^lowerEnd j) h
  · intro h
    let j := coveringEnd E e
    obtain ⟨hj,hej,hlo,_⟩ := coveringEnd_spec he hE
    have hp := h j hj hlo
    by_cases hj1 : j = 1
    · have he1 : e = 1 := by change e ≤ j at hej; omega
      rw [hj1] at hp
      simp only [prefixDigit,natDigit,ite_true] at hp
      rw [he1,pow_one]
      change x % q = y % q
      omega
    · have hjmem : DyadicEnd E (lowerEnd j) := lowerEnd_mem hj hj1
      have hbase : x ≡ y [MOD q^lowerEnd j] := by
        apply nat_modEq_of_dyadic_digits hjmem hx hy
        intro k hk hkle
        have hke := hkle.trans hlo.le
        have hklo := (lowerEnd_lt hk.1).trans_le hke
        have hm := h k hk hklo
        rwa [prefixDigit_of_full hq hke,prefixDigit_of_full hq hke] at hm
      rw [prefixDigit_of_partial hj1 hej,prefixDigit_of_partial hj1 hej] at hp
      have hpow : q^e = q^lowerEnd j * q^(e-lowerEnd j) := by
        rw [← pow_add,Nat.add_sub_of_le hlo.le]
      rw [hpow]
      change x % q^lowerEnd j = y % q^lowerEnd j at hbase
      change x % (q^lowerEnd j * q^(e-lowerEnd j)) =
        y % (q^lowerEnd j * q^(e-lowerEnd j))
      have ha := Nat.mod_add_div (x % (q^lowerEnd j * q^(e-lowerEnd j))) (q^lowerEnd j)
      have hb := Nat.mod_add_div (y % (q^lowerEnd j * q^(e-lowerEnd j))) (q^lowerEnd j)
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..), Nat.mod_mul_right_div_self] at ha hb
      rw [← ha, ← hb, hbase, hp]

def residueBlocks (B R : ℕ) : Finset (Block B) :=
  Finset.univ.filter fun i => loDigit i < R.factorization (blockBase i)

theorem sum_two_powers_le (n : ℕ) : (∑ k ∈ Finset.range n, 2^k) ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

theorem sum_blockEnds_le {B q R : ℕ} (hR : R ∣ joint B) (hq : q ∈ R.primeFactors) :
    (∑ i ∈ (residueBlocks B R).filter (fun i => blockBase i = q), blockEnd i) ≤ 4*R.factorization q := by
  classical
  have hR0 : R ≠ 0 := fun h => NeZero.ne (joint B) (Nat.eq_zero_of_zero_dvd (h ▸ hR))
  have hqb := Nat.primeFactors_mono hR (NeZero.ne (joint B)) hq
  let e := R.factorization q
  let E := (joint B).factorization q
  have he : 0 < e := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hR0
    (Nat.dvd_of_mem_primeFactors hq)
  have hE : e ≤ E := (Nat.factorization_le_iff_dvd hR0 (NeZero.ne _)).2 hR q
  let h := coveringEnd E e
  obtain ⟨hh, _, hlow, hsmall⟩ := coveringEnd_spec he hE
  let T := (residueBlocks B R).filter (fun i => blockBase i = q)
  let top : Block B := ⟨(q,h),blockKeys_iff.2 ⟨hqb,hh⟩⟩
  have ht : top ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlow⟩,rfl⟩
  have hparts (i : Block B) (hi : i ∈ T.erase top) :
      blockBase i = q ∧ DyadicEnd E (blockEnd i) ∧ blockEnd i < h := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi,hq'⟩ := Finset.mem_filter.mp hi
    have hEnd : DyadicEnd E (blockEnd i) := by
      have hBlock : DyadicEnd ((joint B).factorization (blockBase i)) (blockEnd i) :=
        (blockKeys_iff.mp i.property).2
      simpa only [hq',E] using hBlock
    have hUnder := (Finset.mem_filter.mp hi).2
    rw [hq'] at hUnder
    have hl := (prefix_uses_iff he hE hEnd).mp hUnder
    refine ⟨hq',hEnd,lt_of_le_of_ne hl ?_⟩
    intro heq
    exact hne (Subtype.ext (Prod.ext hq' heq))
  have hsum : (∑ i ∈ T.erase top, blockEnd i) ≤ 2*lowerEnd h := by
    by_cases h1 : h = 1
    · have hT : T.erase top = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi => by
        have h' := (hparts i hi).2.2
        have hp := blockEnd_pos i
        omega
      rw [hT, Finset.sum_empty]
      exact Nat.zero_le _
    · have hpow (i : Block B) (hi : i ∈ T.erase top) :
          2 ^ Nat.log 2 (blockEnd i) = blockEnd i := by
        obtain ⟨_,hiE,hij⟩ := hparts i hi
        rcases hiE.2.2 with ⟨k,hk⟩ | heq
        · rw [hk,Nat.log_pow (by decide)]
        · exact (hij.not_ge (heq.symm ▸ hh.2.1)).elim
      let g := fun i : Block B => Nat.log 2 (blockEnd i)
      have hle : (∑ i ∈ T.erase top, blockEnd i) ≤
          ∑ k ∈ Finset.range (Nat.log 2 (h-1)+1), 2^k := by
        refine Finset.sum_le_sum_of_injOn g ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
        · intro i hi j hj heq
          apply Subtype.ext
          apply Prod.ext
          · exact (hparts i hi).1.trans (hparts j hj).1.symm
          · exact (hpow i hi).symm.trans ((congrArg (2 ^ ·) heq).trans (hpow j hj))
        · intro k hk
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
          apply Finset.mem_range.mpr
          have ht := (hparts i hi).2.2
          change g i < Nat.log 2 (h-1)+1
          exact Nat.lt_succ_of_le (Nat.log_mono_right (by omega : blockEnd i ≤ h-1))
        · intro i hi
          exact (hpow i hi).symm.le
      refine hle.trans ((sum_two_powers_le _).trans ?_)
      simp [lowerEnd,h1,pow_succ,Nat.mul_comm]
  change (∑ i ∈ T, blockEnd i) ≤ 4*e
  rw [← Finset.sum_erase_add T blockEnd ht]
  change _ + h ≤ _
  change lowerEnd h < e at hlow
  change h < 2*e at hsmall
  omega

theorem residueBlocks_cost {B R : ℕ} (hR : R ∣ joint B) :
    (∑ i ∈ residueBlocks B R, digitCost i) ≤ 4 * logB R := by
  classical
  have hR0 : R ≠ 0 := fun h => NeZero.ne (joint B) (Nat.eq_zero_of_zero_dvd (h ▸ hR))
  have hm (i : Block B) (hi : i ∈ residueBlocks B R) : blockBase i ∈ R.primeFactors := by
    have hp : 0 < R.factorization (blockBase i) :=
      (Nat.zero_le _).trans_lt ((Finset.mem_filter.mp hi).2)
    have hh : blockBase i ∈ R.factorization.support := Finsupp.mem_support_iff.mpr hp.ne'
    simpa only [Nat.support_factorization] using hh
  rw [← Finset.sum_fiberwise_of_maps_to hm digitCost]
  have logR : logB R = ∑ q ∈ R.primeFactors, (R.factorization q : ℝ) * Real.log (q : ℝ) := by
    have hprod : R = ∏ q ∈ R.primeFactors, q ^ R.factorization q := by
      exact (Nat.prod_primeFactors_coe_pow_factorization hR0).trans
        (Finset.prod_coe_sort R.primeFactors (fun q => q ^ R.factorization q))
    unfold logB
    conv_lhs => rw [hprod]
    push_cast
    rw [Real.log_prod]
    · simp_rw [Real.log_pow]
    · intro q hq
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)
  rw [logR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hcost :
      (∑ i ∈ (residueBlocks B R).filter (fun i => blockBase i = q), digitCost i) =
        (∑ i ∈ (residueBlocks B R).filter (fun i => blockBase i = q), (blockEnd i : ℝ)) *
          Real.log (q : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hq' : blockBase i = q := (Finset.mem_filter.mp hi).2
    change (blockEnd i : ℝ) * Real.log (blockBase i : ℝ) =
      (blockEnd i : ℝ) * Real.log (q : ℝ)
    rw [hq']
  rw [hcost, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_blockEnds_le hR hq)
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos))

theorem modEq_iff_primePowers {R x y : ℕ} (hR : R ≠ 0) :
    x ≡ y [MOD R] ↔ ∀ q ∈ R.primeFactors, x ≡ y [MOD q ^ R.factorization q] := by
  constructor
  · intro h q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact h.of_dvd ((hq'.pow_dvd_iff_le_factorization hR).2 le_rfl)
  · intro h
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    apply (ZMod.equivPi R hR).injective
    funext q
    let φ : ZMod R →+* ZMod (q.val ^ R.factorization q.val) :=
      (Pi.evalRingHom (fun p : R.primeFactors => ZMod (p.val ^ R.factorization p.val)) q).comp
        (ZMod.equivPi R hR).toRingHom
    change φ (x : ZMod R) = φ (y : ZMod R)
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact h q.val q.property

def residueDigitSet {B : ℕ} (R r : ℕ) (i : Block B) : Set (digitAlphabet i) :=
  {u | prefixDigit (blockBase i) (R.factorization (blockBase i)) (blockEnd i) u.val =
    prefixDigit (blockBase i) (R.factorization (blockBase i)) (blockEnd i)
      (natDigit (blockBase i) (blockEnd i) r)}

theorem digitEquiv_test {B R r : ℕ} (hR : R ∣ joint B) (hr : r.Coprime R) (x : G B) :
    (x.val.val ≡ r [MOD R]) ↔
      (∀ i ∈ residueBlocks B R, digitEquiv B x i ∈ residueDigitSet R r i) := by
  have hR0 : R ≠ 0 := fun h => NeZero.ne (joint B) (Nat.eq_zero_of_zero_dvd (h ▸ hR))
  have hF := (Nat.factorization_le_iff_dvd hR0 (NeZero.ne (joint B))).2 hR
  have hprefix (q : ℕ) (hq : q ∈ R.primeFactors)
      (hx : 0 < x.val.val % q) :
      (x.val.val ≡ r [MOD q ^ R.factorization q]) ↔
        ∀ j, DyadicEnd ((joint B).factorization q) j →
          lowerEnd j < R.factorization q →
            prefixDigit q (R.factorization q) j (natDigit q j x.val.val) =
              prefixDigit q (R.factorization q) j (natDigit q j r) := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqR := Nat.dvd_of_mem_primeFactors hq
    have hnr := hp.coprime_iff_not_dvd.mp (hr.coprime_dvd_right hqR).symm
    apply nat_modEq_iff_prefix_digits hp.pos (hp.factorization_pos_of_dvd hR0 hqR) (hF q) hx
    exact Nat.pos_of_ne_zero fun h => hnr (Nat.dvd_of_mod_eq_zero h)
  constructor
  · intro h i hi
    have hiE : DyadicEnd ((joint B).factorization (blockBase i)) (blockEnd i) :=
      (blockKeys_iff.mp i.property).2
    have hiLo : lowerEnd (blockEnd i) < R.factorization (blockBase i) :=
      (Finset.mem_filter.mp hi).2
    have hq : blockBase i ∈ R.primeFactors := by
      have he : R.factorization (blockBase i) ≠ 0 := (Nat.zero_le _).trans_lt hiLo |>.ne'
      simpa only [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr he)
    exact (hprefix _ hq (digitFirst_nonzero i x)).mp
      ((modEq_iff_primePowers hR0).mp h _ hq) _ hiE hiLo
  · intro h
    apply (modEq_iff_primePowers hR0).mpr
    intro q hq
    have hqB := Nat.primeFactors_mono hR (NeZero.ne _) hq
    have he : 0 < (joint B).factorization q :=
      (Nat.prime_of_mem_primeFactors hqB).factorization_pos_of_dvd (NeZero.ne _)
        (Nat.dvd_of_mem_primeFactors hqB)
    let top : Block B := ⟨(q,(joint B).factorization q),blockKeys_iff.2 ⟨hqB,he,le_rfl,Or.inr rfl⟩⟩
    apply (hprefix q hq (digitFirst_nonzero top x)).mpr
    intro j hj hLo
    let i : Block B := ⟨(q,j),blockKeys_iff.mpr ⟨hqB,hj⟩⟩
    exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLo⟩)

/-- Exact dyadic CRT equivalence, reduced-class prefix cost, and conductor bound. -/
theorem crtDigitCosts_proved : CRTDigitCosts := by
  intro B
  refine ⟨digitEquiv B,fun i x => digitEquiv_value x i,digitCost_bounds, ?_, ?_⟩
  · intro R r hR hr
    exact ⟨residueBlocks B R,residueDigitSet R r,residueBlocks_cost hR,digitEquiv_test hR hr⟩
  · intro D P hP
    exact digitEquiv_supportsCost P hP

#print axioms crtDigitCosts_proved

end
end QuarterBarrier.Manuscript
