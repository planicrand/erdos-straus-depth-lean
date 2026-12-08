import WeightedCRT.CRTMinorantTransfer
import V10FixedCRT

/-! Forbidden residue -> one exact mixed-radix cylinder. No rounding of
alphabet measures and no enumeration of complete free unit tuples. -/
namespace V10DNF
open scoped BigOperators
open WeightedCRT WeightedCRT.DirectAlphabet PrimeCongruenceAvoidanceV8
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

-- Use the existing radix proof at a truncated last endpoint.
theorem radix_split (q l h x : ℕ) (hl : l≤h) :
    x % q^h = x % q^l + q^l*digitBlock q l h x := by
  have he : q^h = q^l*q^(h-l) := by rw [← pow_add,show l+(h-l)=h by omega]
  have hm : (x%q^h)%q^l=x%q^l := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hl)
  have hd : (x%q^h)/q^l=digitBlock q l h x := by
    simp only [he,Nat.mod_mul_right_div_self,digitBlock]
  have hh := Nat.mod_add_div (x%q^h) (q^l)
  rw [hm,hd] at hh
  exact hh.symm

theorem truncate_digit (q l h e x : ℕ) (hl : l≤e) (he : e≤h) :
    digitBlock q l h x % q^(e-l) = digitBlock q l e x := by
  unfold digitBlock
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.sub_le_sub_right he _))

theorem depth_mono {e a : ℕ} (h : e≤a) : dyadicDepth e≤dyadicDepth a := by
  by_contra! hh
  exact (not_lt_of_ge (h.trans (dyadicDepth_spec a))) (dyadicDepth_min e _ hh)

theorem lo_lt_iff (a e j : ℕ) (he : 0<e) (hea : e≤a) :
    blockLo a j < e ↔ j≤dyadicDepth e := by
  cases j with
  | zero => simp [blockLo,he]
  | succ j =>
    have h : min a (2^j) < e ↔ 2^j<e := by
      rw [min_lt_iff]; omega
    rw [show blockLo a (j+1)=min a (2^j) by simp [blockLo,endpoint],h]
    constructor
    · intro hh
      by_contra! hlt
      have hp := Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) (show dyadicDepth e≤j by omega)
      exact (not_lt_of_ge ((dyadicDepth_spec e).trans hp)) hh
    · intro hh; exact dyadicDepth_min e j (by omega)

theorem prefix_test_iff (q a e x r : ℕ) (he : 0<e) (hea : e≤a) :
    (∀ j≤dyadicDepth a, blockLo a j<e →
      digitBlock q (blockLo a j) (min e (endpoint a j)) x =
      digitBlock q (blockLo a j) (min e (endpoint a j)) r) ↔ x % q^e=r % q^e := by
  constructor
  · intro h
    have hp : ∀ j≤dyadicDepth e, x%q^(min e (endpoint a j))=r%q^(min e (endpoint a j)) := by
      intro j; induction j with
      | zero =>
        intro hj
        simpa [digitBlock,blockLo] using h 0 (by omega) (by simpa [blockLo] using he)
      | succ j ih =>
        intro hj
        have hja := (show j+1≤dyadicDepth e from hj).trans (depth_mono hea)
        have hlow := (lo_lt_iff a e (j+1) he hea).2 hj
        have hl : blockLo a (j+1) ≤ min e (endpoint a (j+1)) :=
          le_min hlow.le (blockLo_lt_endpoint a (j+1) (by omega) hja).le
        rw [radix_split q _ _ x hl,radix_split q _ _ r hl,h (j+1) hja hlow]
        have heq : blockLo a (j+1)=min e (endpoint a j) := by
          have hh : blockLo a (j+1)=endpoint a j := by simp [blockLo]
          rw [hh] at hlow ⊢; exact (min_eq_right hlow.le).symm
        rw [heq,ih (by omega)]
    have hlast : min e (endpoint a (dyadicDepth e))=e := min_eq_left (le_min hea (dyadicDepth_spec e))
    simpa only [hlast] using hp (dyadicDepth e) le_rfl
  · intro h j hj hj'
    exact digitBlock_eq_of_mod_eq q _ _ x r (le_min hj'.le
      (blockLo_lt_endpoint a j (by omega) hj).le)
      (prefix_congruence q _ e x r (min_le_left _ _) h)

/-- Cost of the truncated prefix, for a single prime. -/
theorem local_prefix_cost (a e : ℕ) (hea : e≤a) :
    (∑ j : Fin (dyadicDepth a+1), if blockLo a j.val<e then endpoint a j.val else 0) ≤ 4*e := by
  classical
  by_cases he : e=0
  · simp [he]
  have he' : 0<e := Nat.pos_of_ne_zero he
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if blockLo a j < e then endpoint a j else 0)]
  have hk := depth_mono hea
  have hsum : (∑ j ∈ Finset.range (dyadicDepth a+1), if blockLo a j<e then endpoint a j else 0) =
      prefixCost a (dyadicDepth e) := by
    rw [← Finset.sum_filter]
    unfold prefixCost
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,lo_lt_iff a e j he' hea]
    omega
  rw [hsum]
  apply prefixCost_four a e (dyadicDepth e) he'
  by_cases hz : dyadicDepth e=0
  · exact Or.inl hz
  · exact Or.inr (dyadicDepth_min e _ (by omega))

variable {n : ℕ} (q a : Fin n → ℕ) (hq : ∀ p,(q p).Prime)
  (ha : ∀ p,0<a p) (hi : Function.Injective q)

abbrev Layout := finDyadicLayout q a hq ha hi
abbrev Ix := Fin (Fintype.card (DyadicIndex a))

/-- The final block of a prefix may be tested only on its lower digits. -/
def residueTerm (e : Fin n→ℕ) (r : ℕ) : AlphabetTerm (Layout q a hq ha hi).Alphabet where
  support := Finset.univ.filter (fun i =>
    let z := (Fintype.equivFin (DyadicIndex a)).symm i
    (Layout q a hq ha hi).lo i < e z.1)
  test i v :=
    let z := (Fintype.equivFin (DyadicIndex a)).symm i
    let D := Layout q a hq ha hi
    let E := min (e z.1) (D.hi i)
    decide (v.val.val % (D.q i)^(E-D.lo i) = digitBlock (D.q i) (D.lo i) E r)

set_option backward.isDefEq.respectTransparency false in
 theorem residueTerm_holds [NeZero (dyadicModulus q a)] (e : Fin n→ℕ) (r : ℕ)
    (he : ∀ p,e p≤a p) (x : (ZMod (dyadicModulus q a))ˣ) :
    (residueTerm q a hq ha hi e r).holds ((Layout q a hq ha hi).decode (finDyadic_fits q a hq ha hi) x) ↔
      ∀ p, (x:ZMod (dyadicModulus q a)).val % q p^(e p)=r%q p^(e p) := by
  classical
  let E := Fintype.equivFin (DyadicIndex a)
  let v := (x:ZMod (dyadicModulus q a)).val
  have hmem_iff (i : Ix a) :
      i ∈ (residueTerm q a hq ha hi e r).support ↔
        blockLo (a (E.symm i).1) (E.symm i).2.val < e (E.symm i).1 := by
    unfold residueTerm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have htest (p : Fin n) (j : Fin (dyadicDepth (a p)+1)) (hj : blockLo (a p) j.val<e p) :
      (residueTerm q a hq ha hi e r).test (E ⟨p,j⟩)
        ((Layout q a hq ha hi).decode (finDyadic_fits q a hq ha hi) x (E ⟨p,j⟩))=true ↔
      digitBlock (q p) (blockLo (a p) j.val) (min (e p) (endpoint (a p) j.val)) v =
        digitBlock (q p) (blockLo (a p) j.val) (min (e p) (endpoint (a p) j.val)) r := by
    have hl := le_min hj.le (blockLo_lt_endpoint (a p) j.val (ha p) (by have := j.isLt; omega)).le
    simp only [residueTerm,Layout,finDyadicLayout,DigitLayout.reindex,Function.comp_apply,E,
      Equiv.symm_apply_apply,dyadicLayout,DigitLayout.decode,decide_eq_true_eq,v]
    have hJ : ((E.symm (E (⟨p,j⟩ : DyadicIndex a))).snd.val) = j.val :=
      congrArg (fun z : DyadicIndex a => z.snd.val) (E.symm_apply_apply _)
    rw [hJ, truncate_digit _ _ _ _ _ hl (min_le_right _ _)]
  constructor
  · intro h p
    by_cases hz : e p=0
    · simp [hz, Nat.mod_one]
    apply (prefix_test_iff (q p) (a p) (e p) v r (Nat.pos_of_ne_zero hz) (he p)).1
    intro j hj hj'
    let k : Fin (dyadicDepth (a p)+1) := ⟨j,by omega⟩
    apply (htest p k hj').1
    apply h
    rw [hmem_iff]
    have hz' : E.symm (E (⟨p,k⟩ : DyadicIndex a)) = ⟨p,k⟩ := E.symm_apply_apply _
    rw [hz']
    exact hj' 
  · intro h i hmem
    let z := E.symm i
    have hi' : E z=i := E.apply_symm_apply i
    have hj : blockLo (a z.1) z.2.val<e z.1 := by
      exact (hmem_iff i).mp hmem
    have hpos : 0<e z.1 := by omega
    rw [← hi']
    exact (htest z.1 z.2 hj).2 ((prefix_test_iff (q z.1) (a z.1) (e z.1) v r hpos (he z.1)).2
      (h z.1) z.2.val (by have := z.2.isLt; omega) hj)

set_option backward.isDefEq.respectTransparency false in
 theorem residueTerm_cost (e : Fin n→ℕ) (r : ℕ) (he : ∀ p,e p≤a p) :
    (∑ i ∈ (residueTerm q a hq ha hi e r).support,(Layout q a hq ha hi).weight i) ≤
      4*(∑ p,(e p:ℝ)*Real.log (q p)) := by
  classical
  let E := Fintype.equivFin (DyadicIndex a)
  let f (z : DyadicIndex a) := if blockLo (a z.1) z.2.val < e z.1 then
    (endpoint (a z.1) z.2.val:ℝ)*Real.log (q z.1) else 0
  change (∑ i ∈ Finset.univ.filter (fun i => (Layout q a hq ha hi).lo i < e (E.symm i).1),
    (Layout q a hq ha hi).weight i) ≤ _
  rw [Finset.sum_filter]
  have hsum : (∑ i : Ix a, if (Layout q a hq ha hi).lo i < e (E.symm i).1 then
      (Layout q a hq ha hi).weight i else 0) = ∑ z : DyadicIndex a,f z := by
    apply Fintype.sum_equiv E.symm
    intro i
    simp [residueTerm,Layout,finDyadicLayout,DigitLayout.reindex,DigitLayout.weight,Function.comp_apply,dyadicLayout,f,E]
  rw [hsum]
  change (∑ z : Σ p : Fin n, Fin (dyadicDepth (a p)+1), f z) ≤ _
  rw [Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hl : 0≤Real.log (q p:ℝ) := Real.log_nonneg (by exact_mod_cast (hq p).one_lt.le)
  have hc : (∑ j : Fin (dyadicDepth (a p)+1), (if blockLo (a p) j.val<e p then (endpoint (a p) j.val:ℝ) else 0)) ≤ 4*(e p:ℝ) := by
    exact_mod_cast local_prefix_cost (a p) (e p) (he p)
  calc
    _ = (∑ j : Fin (dyadicDepth (a p)+1), (if blockLo (a p) j.val<e p then (endpoint (a p) j.val:ℝ) else 0))*Real.log (q p) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; dsimp [f]; split_ifs <;> ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc hl]

end
end V10DNF
