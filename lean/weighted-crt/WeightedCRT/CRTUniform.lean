import WeightedCRT.DirichletSpectrum

/-! Exact dyadic CRT decoding, with no artificial independent copies of
prime-power coordinates. The local radix recursions use Nat arithmetic. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

private theorem radix_split (q l h x : ℕ) (hl : l ≤ h) :
    x % q^h = x % q^l + q^l * digitBlock q l h x := by
  have he : q^h = q^l * q^(h-l) := by rw [← pow_add, show l+(h-l)=h by omega]
  have hd : q^l ∣ q^h := pow_dvd_pow _ hl
  have h₁ : (x % q^h) % q^l = x % q^l := Nat.mod_mod_of_dvd _ hd
  have h₂ : (x % q^h) / q^l = digitBlock q l h x := by
    simp only [he, Nat.mod_mul_right_div_self, digitBlock]
  have hh := Nat.mod_add_div (x % q^h) (q^l)
  rw [h₁,h₂] at hh
  exact hh.symm

/-- Append one radix block; both the previous prefix and the new digit are exact. -/
private theorem radix_append (q l h u v : ℕ) (hq : 0<q) (hl : l≤h)
    (hu : u<q^l) (hv : v<q^(h-l)) :
    u+q^l*v < q^h ∧ (u+q^l*v)%q^l=u ∧ digitBlock q l h (u+q^l*v)=v := by
  have he : q^h = q^l*q^(h-l) := by rw [← pow_add, show l+(h-l)=h by omega]
  have hlt : u+q^l*v<q^h := by rw [he]; exact join_lt _ _ _ _ hu hv
  have hm : (u+q^l*v)%q^l=u := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hu]
  have hs := radix_split q l h (u+q^l*v) hl
  rw [Nat.mod_eq_of_lt hlt, hm] at hs
  have hz : 0<q^l := pow_pos hq _
  refine ⟨hlt,hm,?_⟩
  exact (join_injective _ _ _ _ _ hu hu hs).2.symm

/-- Combine pairwise coprime moduli using only the two-modulus CRT. -/
private theorem coprime_prod_of_each {ι : Type*} (s : Finset ι) (m : ι→ℕ) (a : ℕ)
    (h : ∀ i∈s, a.Coprime (m i)) : a.Coprime (∏ i∈s,m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Nat.coprime_mul_iff_right]
    exact ⟨h i (Finset.mem_insert_self _ _), ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))⟩

theorem crt_unique {ι : Type*} (s : Finset ι) (m : ι→ℕ) (x y : ℕ)
    (hc : ∀ i∈s, ∀ j∈s, i≠j → (m i).Coprime (m j))
    (h : ∀ i∈s, x ≡ y [MOD m i]) : x ≡ y [MOD ∏ i∈s,m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hp : (m i).Coprime (∏ j∈s,m j) := coprime_prod_of_each s m (m i) (fun j hj=>
      hc i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (by intro e; subst j; exact hi hj))
    apply (Nat.modEq_and_modEq_iff_modEq_mul hp).mp
    exact ⟨h i (Finset.mem_insert_self _ _), ih
      (fun j hj k hk hne=>hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)
      (fun j hj=>h j (Finset.mem_insert_of_mem hj))⟩

private theorem crt_exists {ι : Type*} (s : Finset ι) (m r : ι→ℕ)
    (hc : ∀ i∈s, ∀ j∈s, i≠j → (m i).Coprime (m j)) :
    ∃ x : ℕ, ∀ i∈s, x ≡ r i [MOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih (fun j hj k hk hne=>hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)
    have hp : (m i).Coprime (∏ j∈s,m j) := coprime_prod_of_each s m (m i) (fun j hj=>
      hc i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (by intro e; subst j; exact hi hj))
    let x := Nat.chineseRemainder hp (r i) y
    refine ⟨x.val,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact x.property.1
    · exact (x.property.2.of_dvd (Finset.dvd_prod_of_mem m hj)).trans (hy j hj)

section Dyadic
variable {P : Type*} [Fintype P] [DecidableEq P]
variable (q a : P→ℕ) (hq : ∀ p,(q p).Prime) (ha : ∀ p,0<a p) (hi : Function.Injective q)

def dyadicModulus : ℕ := ∏ p, q p ^ a p

include hq in
theorem dyadicModulus_pos : 0 < dyadicModulus q a := Finset.prod_pos (fun p _=>pow_pos (hq p).pos _)

theorem dyadic_fits : (dyadicLayout q a hq ha hi).Fits (dyadicModulus q a) := by
  intro i
  exact (pow_dvd_pow (q i.1) (min_le_left _ _)).trans (Finset.dvd_prod_of_mem (fun p=>q p^a p) (Finset.mem_univ i.1))

include hq hi in
private theorem dyadic_pairwise (p r : P) (hne : p≠r) :
    (q p^a p).Coprime (q r^a r) := Nat.coprime_pow_primes _ _ (hq p) (hq r) (fun h=>hne (hi h))

private theorem dyadic_final (p : P) : endpoint (a p) (dyadicDepth (a p))=a p :=
  min_eq_left (dyadicDepth_spec _)

/-- Equality of all decoded digits implies equality of every prime-power residue. -/
theorem dyadic_decode_injective [NeZero (dyadicModulus q a)] :
    Function.Injective ((dyadicLayout q a hq ha hi).decode (dyadic_fits q a hq ha hi)) := by
  intro x y hxy
  let N := dyadicModulus q a
  let u := (x : ZMod N).val
  let v := (y : ZMod N).val
  have hd (p : P) (j : ℕ) (hj : j≤dyadicDepth (a p)) :
      digitBlock (q p) (blockLo (a p) j) (endpoint (a p) j) u =
        digitBlock (q p) (blockLo (a p) j) (endpoint (a p) j) v := by
    let i : DyadicIndex a := ⟨p,⟨j,by omega⟩⟩
    exact congrArg (fun z : (dyadicLayout q a hq ha hi).Alphabet i => z.val.val) (congrFun hxy i)
  have hprefix (p : P) (j : ℕ) (hj : j≤dyadicDepth (a p)) :
      u % q p ^ endpoint (a p) j = v % q p ^ endpoint (a p) j := by
    induction j with
    | zero => simpa [digitBlock,blockLo] using hd p 0 hj
    | succ j ih =>
      have hl := (blockLo_lt_endpoint (a p) (j+1) (ha p) hj).le
      rw [radix_split (q p) _ _ u hl, radix_split (q p) _ _ v hl, hd p (j+1) hj]
      have hp := ih (by omega)
      have he : blockLo (a p) (j+1) = endpoint (a p) j := by simp [blockLo]
      rw [he,hp]
  have hmod : u ≡ v [MOD N] := crt_unique Finset.univ (fun p=>q p^a p) u v
    (fun p _ r _ hne=>dyadic_pairwise q a hq hi p r hne)
    (fun p _=>by simpa [Nat.ModEq,dyadic_final a p] using hprefix p (dyadicDepth (a p)) le_rfl)
  apply Units.ext
  apply ZMod.val_injective N
  change u = v
  change u % N = v % N at hmod
  exact (Nat.mod_eq_of_lt (ZMod.val_lt (x : ZMod N))).symm.trans (hmod.trans (Nat.mod_eq_of_lt (ZMod.val_lt (y : ZMod N))))

/-- Build an actual prime-power representative by appending the specified blocks. -/
private theorem dyadic_local_exists (p : P)
    (z : ∀ i, (dyadicLayout q a hq ha hi).Alphabet i) :
    ∀ j (hj : j≤dyadicDepth (a p)), ∃ r : ℕ, r<q p ^ endpoint (a p) j ∧
      (∀ k (hk : k≤j), digitBlock (q p) (blockLo (a p) k) (endpoint (a p) k) r =
        (z ⟨p,⟨k,by omega⟩⟩).val.val) := by
  intro j
  induction j with
  | zero =>
    intro hj
    let i : DyadicIndex a := ⟨p,⟨0,by omega⟩⟩
    let r := (z i).val.val
    have hr : r < q p ^ endpoint (a p) 0 := by simpa [r,i,dyadicLayout,blockLo] using (z i).val.isLt
    refine ⟨r,hr,?_⟩
    intro k hk
    have he : k=0 := by omega
    subst k
    simpa [digitBlock,blockLo,r,i] using Nat.mod_eq_of_lt hr
  | succ j ih =>
    intro hj
    obtain ⟨r,hr,hprev⟩ := ih (by omega)
    let i : DyadicIndex a := ⟨p,⟨j+1,by omega⟩⟩
    let l := blockLo (a p) (j+1)
    let h := endpoint (a p) (j+1)
    let d := (z i).val.val
    have hl : l=endpoint (a p) j := by simp [l,blockLo]
    have hd : d<q p^(h-l) := (z i).val.isLt
    obtain ⟨hr',hm,hd'⟩ := radix_append (q p) l h r d (hq p).pos
      (blockLo_lt_endpoint _ _ (ha p) hj).le (by rw [hl]; exact hr) hd
    refine ⟨r+q p^l*d,hr',?_⟩
    intro k hk
    by_cases he : k=j+1
    · subst k; exact hd'
    · have hk' : k≤j := by omega
      have hkl : endpoint (a p) k ≤ l := by
        rw [hl]; exact min_le_min le_rfl (Nat.pow_le_pow_right (by norm_num) hk')
      have hmod : (r+q p^l*d)%q p^endpoint (a p) k = r%q p^endpoint (a p) k := by
        have hmod' : (r+q p^l*d)%q p^l=r%q p^l := by rw [hm, Nat.mod_eq_of_lt (by rw [hl]; exact hr)]
        exact prefix_congruence _ _ _ _ _ hkl hmod'
      exact (digitBlock_eq_of_mod_eq _ _ _ _ _ (blockLo_lt_endpoint _ _ (ha p) (by omega)).le hmod).trans (hprev k hk')

/-- Every independent assignment of the admissible digits is realized by a unit. -/
theorem dyadic_decode_surjective [NeZero (dyadicModulus q a)] :
    Function.Surjective ((dyadicLayout q a hq ha hi).decode (dyadic_fits q a hq ha hi)) := by
  classical
  intro z
  let N := dyadicModulus q a
  let D := dyadicLayout q a hq ha hi
  let r (p : P) := Classical.choose (dyadic_local_exists q a hq ha hi p z (dyadicDepth (a p)) le_rfl)
  have hr (p : P) := Classical.choose_spec (dyadic_local_exists q a hq ha hi p z (dyadicDepth (a p)) le_rfl)
  obtain ⟨x,hx⟩ := crt_exists Finset.univ (fun p=>q p^a p) r (fun p _ s _ hne=>dyadic_pairwise q a hq hi p s hne)
  have hmod (p : P) : x%q p^a p = r p := by
    have hm := hx p (Finset.mem_univ p)
    change x % q p^a p = r p % q p^a p at hm
    exact hm.trans (Nat.mod_eq_of_lt (by simpa [r,dyadic_final a p] using (hr p).1))
  have hcop : x.Coprime N := by
    apply coprime_prod_of_each Finset.univ
    intro p _
    apply (hq p).coprime_pow_of_not_dvd
    intro hxq
    have he : x%q p=r p%q p := by
      have hd : q p ∣ q p^a p := by simpa using pow_dvd_pow (q p) (show 1≤a p from ha p)
      rw [← Nat.mod_mod_of_dvd x hd, hmod p]
    let i : DyadicIndex a := ⟨p,⟨0,by omega⟩⟩
    have hz := (z i).property (by simp [D,i,dyadicLayout,blockLo])
    have h₀ := (hr p).2 0 (Nat.zero_le _)
    have hfirst : endpoint (a p) 0=1 := by simp [endpoint,min_eq_right (show 1≤a p from ha p)]
    have h₁ : r p%q p=(z i).val.val := by simpa [r,i,digitBlock,blockLo,hfirst] using h₀
    rw [Nat.mod_eq_zero_of_dvd hxq,h₁] at he
    exact hz (by rw [← he]; simp)
  refine ⟨ZMod.unitOfCoprime x hcop,?_⟩
  funext i
  rcases i with ⟨p,j⟩
  apply Subtype.ext
  apply Fin.ext
  have he : (q p)^a p ∣ N := Finset.dvd_prod_of_mem (fun p=>q p^a p) (Finset.mem_univ p)
  have hfull : ((ZMod.unitOfCoprime x hcop : (ZMod N)ˣ) : ZMod N).val % q p^a p = r p % q p^a p := by
    change (x : ZMod N).val % q p^a p = _
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ he, hmod p]
    exact (Nat.mod_eq_of_lt (by simpa [r,dyadic_final a p] using (hr p).1)).symm
  have hj : j.val≤dyadicDepth (a p) := by have := j.isLt; omega
  have hsmall := prefix_congruence (q p) (endpoint (a p) j.val) (a p) _ _ (min_le_left _ _) hfull
  exact (digitBlock_eq_of_mod_eq _ _ _ _ _ (blockLo_lt_endpoint _ _ (ha p) hj).le hsmall).trans ((hr p).2 j.val hj)

/-- Full CRT decoding is a bijection onto the *product* alphabet. -/
def dyadicDecodeEquiv [NeZero (dyadicModulus q a)] :
    (ZMod (dyadicModulus q a))ˣ ≃ (∀ i,(dyadicLayout q a hq ha hi).Alphabet i) :=
  Equiv.ofBijective _ ⟨dyadic_decode_injective q a hq ha hi,dyadic_decode_surjective q a hq ha hi⟩

end Dyadic
end
end WeightedCRT
