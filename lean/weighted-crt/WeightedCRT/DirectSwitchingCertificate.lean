import WeightedCRT.DirectSwitchingCodes

/-! Every canonical decision-tree path has an adaptive decoding certificate.
We use whole blocks rather than truncating the last term. The final block
can overshoot t; the exponential marker pays for every queried variable. -/
namespace WeightedCRT.DirectSwitching
open scoped BigOperators
open SwitchingLemma
noncomputable section
set_option maxHeartbeats 2000000
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exactly the variables in U are changed from free to fixed. -/
def Filled {n : ℕ} (r s : R n) (U : S n) : Prop :=
  (∀ i ∈ U, r i = none ∧ s i ≠ none) ∧ (∀ i ∉ U, s i = r i)

theorem Filled.agree {n : ℕ} {r s : R n} {U : S n} (h : Filled r s U)
    (i : Fin n) (hi : r i ≠ none) : s i = r i :=
  h.2 i (fun hu => hi (h.1 i hu).1)

theorem Filled.clear_eq {n : ℕ} {r s : R n} {U : S n} (h : Filled r s U) :
    clear U s = r := by
  funext i
  by_cases hi : i ∈ U
  · simp [clear,hi,(h.1 i hi).1]
  · simp [clear,hi,h.2 i hi]

theorem filled_empty {n : ℕ} (r : R n) : Filled r r ∅ := by
  constructor
  · simp
  · intro i hi; rfl

theorem mem_termVars {n : ℕ} (C : Term n) (i : Fin n) :
    i ∈ termVars C ↔ ∃ l ∈ C, l.var = i := by
  simp [termVars, List.mem_map]

theorem mem_termVars_cons {n : ℕ} (l : Literal n) (C : Term n) (i : Fin n) :
    i ∈ termVars (l::C) ↔ i = l.var ∨ i ∈ termVars C := by
  simp [termVars, List.mem_map,eq_comm]

/-- One complete term-query block. This induction uses the actual canonical
termSubTree; repeated variables are queried at most once. -/
theorem term_query {n : ℕ} (C : Term n) (r : R n) (cont : R n → DecisionTree n) :
    ∃ r' : R n, ∃ U : S n, Filled r r' U ∧ U ⊆ termVars C ∧
      (∀ l ∈ C, r' l.var ≠ none) ∧
      (termSubTree C r cont).depth = U.card + (cont r').depth := by
  induction C generalizing r with
  | nil => exact ⟨r,∅,filled_empty r,by simp,by simp,by simp [termSubTree]⟩
  | cons l C ih =>
    by_cases hfree : r l.var = none
    · have hf : l.var ∈ r.freeVars := by simp [Restriction.freeVars,hfree]
      have hb : ∃ b : Bool, (termSubTree (l::C) r cont).depth =
          1 + (termSubTree C (Function.update r l.var (some b)) cont).depth := by
        rw [termSubTree_cons_free l C r cont hf]
        simp only [DecisionTree.depth]
        rcases le_total (termSubTree C (Function.update r l.var (some false)) cont).depth
          (termSubTree C (Function.update r l.var (some true)) cont).depth with h | h
        · exact ⟨true, by rw [max_eq_right h]⟩
        · exact ⟨false, by rw [max_eq_left h]⟩
      obtain ⟨b,hb⟩ := hb
      let r₁ := Function.update r l.var (some b)
      obtain ⟨r',T,hT,hsub,hfixed,hdepth⟩ := ih r₁
      have hv : r₁ l.var = some b := by simp [r₁]
      have hnot : l.var ∉ T := by
        intro h
        have := (hT.1 l.var h).1
        rw [hv] at this
        contradiction
      have hhead : r' l.var = some b := (hT.2 l.var hnot).trans hv
      refine ⟨r',insert l.var T,?_,?_,?_,?_⟩
      · constructor
        · intro i hi
          rcases Finset.mem_insert.mp hi with he | he
          · subst i; exact ⟨hfree,by simp [hhead]⟩
          · have hne : i ≠ l.var := fun h => hnot (h ▸ he)
            have hh := hT.1 i he
            exact ⟨by simpa [r₁,Function.update_of_ne hne] using hh.1,hh.2⟩
        · intro i hi
          have hne : i ≠ l.var := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
          have hnT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
          simpa [r₁,Function.update_of_ne hne] using hT.2 i hnT
      · intro i hi
        apply (mem_termVars_cons l C i).2
        rcases Finset.mem_insert.mp hi with h | h
        · exact Or.inl h
        · exact Or.inr (hsub h)
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · subst a; simp [hhead]
        · exact hfixed a h
      · rw [hb, hdepth, Finset.card_insert_of_notMem hnot] <;> omega
    · have hf : l.var ∉ r.freeVars := by simp [Restriction.freeVars,hfree]
      obtain ⟨r',U,hU,hsub,hfixed,hdepth⟩ := ih r
      refine ⟨r',U,hU,?_,?_,?_⟩
      · intro i hi; exact (mem_termVars_cons l C i).2 (Or.inr (hsub hi))
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · subst a; rw [hU.agree l.var hfree]; exact hfree
        · exact hfixed a h
      · rw [termSubTree_cons_nonfree l C r cont hf]; exact hdepth

/-- A satisfying direction at a coordinate of a consistent term. -/
def satValue {n : ℕ} (C : Term n) (i : Fin n) : Bool :=
  if h : ∃ l ∈ C, l.var = i then !(Classical.choose h).neg else false

theorem satValue_eq {n : ℕ} (C : Term n)
    (hnd : ∀ a ∈ C, ∀ b ∈ C, a.var = b.var → a=b)
    (l : Literal n) (hl : l ∈ C) : satValue C l.var = !l.neg := by
  have h : ∃ a ∈ C, a.var = l.var := ⟨l,hl,rfl⟩
  simp only [satValue, dif_pos h]
  have he := hnd (Classical.choose h) (Classical.choose_spec h).1 l hl (Classical.choose_spec h).2
  rw [he]

theorem nonkilled_fixed {n : ℕ} (C : Term n) (r : R n) (h : ¬ Term.killedBy C r)
    (hf : ∀ l ∈ C, r l.var ≠ none) : Term.fixedBy C r := by
  intro l hl
  have hn : r l.var ≠ some l.neg := fun he => h ⟨l,hl,he⟩
  unfold Literal.fixedBy
  cases hr : r l.var with
  | none => exact (hf l hl hr).elim
  | some b =>
    cases b <;> cases hn' : l.neg <;> simp_all

/-- The certificate invariant. The initial encoded restriction is s,
clearing its queried set U recovers r, and k is the number of blocks. -/
def Certificate {n : ℕ} (F : DNF n) (r : R n) (d : ℕ) : Prop :=
  ∃ s : R n, ∃ U : S n, ∃ k : ℕ,
    Filled r s U ∧ U ∈ codes F k s ∧ k ≤ U.card ∧ d ≤ U.card

theorem cert_zero {n : ℕ} (F : DNF n) (r : R n) : Certificate F r 0 :=
  ⟨r,∅,0,filled_empty r,by simp [codes],by simp,by simp⟩

/-- Extend a certificate backwards across a complete term block.
The first term is preserved under the hybrid encoded restriction, so no
term-number information or uniform probability assumption is needed. -/
theorem cert_prepend {n : ℕ} (F : DNF n) (r r' : R n) (C : Term n) (U : S n)
    (hfirst : firstTerm F r = some C) (hnd : ∀ a ∈ C, ∀ b ∈ C, a.var=b.var → a=b)
    (hnk : ¬Term.killedBy C r) (hU : Filled r r' U) (hsub : U ⊆ termVars C)
    (hne : U ≠ ∅) (hfixed : ∀ l ∈ C, r' l.var ≠ none)
    (d : ℕ) (hcert : Certificate F r' d) : Certificate F r (U.card+d) := by
  obtain ⟨s',T,k,hT,hcode,hk,hd⟩ := hcert
  let s := write U (satValue C) s'
  let V := U.filter (fun i => r' i = some true)
  have hdis : Disjoint U T := Finset.disjoint_left.mpr (fun i hi ht => (hU.1 i hi).2 (hT.1 i ht).1)
  have hs : Filled r s (U ∪ T) := by
    constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact ⟨(hU.1 i h).1,by simp [s,write,h]⟩
      · have hn : i ∉ U := fun hi => Finset.disjoint_left.mp hdis hi h
        exact ⟨(hU.2 i hn).symm.trans (hT.1 i h).1,by simpa [s,write,hn] using (hT.1 i h).2⟩
    · intro i hi
      have hnU : i ∉ U := fun h => hi (Finset.mem_union_left _ h)
      have hnT : i ∉ T := fun h => hi (Finset.mem_union_right _ h)
      simp [s,write,hnU,hT.2 i hnT,hU.2 i hnU]
  have hbranch : branch U V s = s' := by
    funext i
    by_cases hi : i ∈ U
    · have he : s' i = r' i := hT.agree i (hU.1 i hi).2
      have hn : r' i ≠ none := (hU.1 i hi).2
      cases hr : r' i with
      | none => exact (hn hr).elim
      | some b => cases b <;> simp [branch,write,V,hi,he,hr]
    · simp [branch,write,s,hi]
  have hnk' : ¬Term.killedBy C s := by
    rintro ⟨l,hl,hkill⟩
    change s l.var = some l.neg at hkill
    by_cases hi : l.var ∈ U
    · have he : s l.var = some (!l.neg) := by simp [s,write,hi,satValue_eq C hnd l hl]
      rw [he] at hkill
      cases l.neg <;> simp_all
    · have he : r' l.var = r l.var := hU.2 l.var hi
      have hsn : s l.var = r l.var := by
        simp [s,write,hi,hT.agree l.var (hfixed l hl),he]
      exact hnk ⟨l,hl,by change r l.var = some l.neg; rw [← hsn]; exact hkill⟩
  have hfirst' : firstTerm F s = some C :=
    first_clause_preserved F r s C hfirst (fun i hi => hs.agree i hi) hnk'
  have hvars : firstVars F s = termVars C := by simp [firstVars,hfirst']
  have hcode' : U ∪ T ∈ codes F (k+1) s := by
    apply mem_codes_succ F k s U V T
    · rw [hvars]; exact hsub
    · exact hne
    · exact Finset.filter_subset _ _
    · rw [hbranch]; exact hcode
    · exact hdis
  have hcard := Finset.card_union_of_disjoint hdis
  have hu : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  exact ⟨s,U∪T,k+1,hs,hcode',by omega,by omega⟩

/-- Certificate for every canonical tree, by induction on its actual fuel. -/
theorem canonical_certificate_go {n : ℕ} (F : DNF n)
    (hnd : ∀ C ∈ F.terms, ∀ a ∈ C, ∀ b ∈ C, a.var=b.var → a=b)
    (fuel : ℕ) (r : R n) : Certificate F r (canonicalDTree.go F fuel r).depth := by
  induction fuel generalizing r with
  | zero => simpa [canonicalDTree.go,DecisionTree.depth] using cert_zero F r
  | succ fuel ih =>
    by_cases hkill : ∀ C ∈ F.terms, Term.killedBy C r
    · simp only [canonicalDTree.go]
      rw [dif_pos hkill]
      exact cert_zero F r
    by_cases hfix : ∃ C ∈ F.terms, Term.fixedBy C r
    · simpa [canonicalDTree.go,hkill,hfix,DecisionTree.depth] using cert_zero F r
    cases hfind : firstTerm F r with
    | none =>
      have hf : F.terms.find? (fun C => decide (¬Term.killedBy C r)) = none := hfind
      exfalso
      apply hkill
      intro C hC
      by_contra hnk
      rw [List.find?_eq_none] at hf
      exact (hf C hC) (by simp [hnk])
    | some C =>
      have hf : F.terms.find? (fun C => decide (¬Term.killedBy C r)) = some C := hfind
      have hmem : C ∈ F.terms := List.mem_of_find?_eq_some hf
      have hnk : ¬Term.killedBy C r := by
        have h := (List.find?_eq_some_iff_append.mp hf).1
        simpa using h
      let cont : R n → DecisionTree n := fun r' => if decide (Term.fixedBy C r') then .leaf true else canonicalDTree.go F fuel r'
      have htree : canonicalDTree.go F (fuel+1) r = termSubTree C r cont :=
        canonicalDTree_alive_eq_termSubTree F r fuel hkill hfix C hf
      obtain ⟨r',U,hU,hsub,hfixed,hdepth⟩ := term_query C r cont
      have hne : U ≠ ∅ := by
        intro he
        apply hfix
        refine ⟨C,hmem,nonkilled_fixed C r hnk ?_⟩
        intro l hl
        have heq : r' l.var = r l.var := hU.2 _ (by simp [he])
        rw [← heq]; exact hfixed l hl
      have hcont : Certificate F r' (cont r').depth := by
        by_cases hh : Term.fixedBy C r'
        · simpa [cont,hh,DecisionTree.depth] using cert_zero F r'
        · simpa [cont,hh] using ih r'
      rw [htree,hdepth]
      exact cert_prepend F r r' C U hfind (hnd C hmem) hnk hU hsub hne hfixed _ hcont

theorem canonical_certificate {n : ℕ} (F : DNF n)
    (hnd : ∀ C ∈ F.terms, ∀ a ∈ C, ∀ b ∈ C, a.var=b.var → a=b)
    (r : R n) : Certificate F r (canonicalDTree F r).depth :=
  canonical_certificate_go F hnd (r.numFree+1) r

end
end WeightedCRT.DirectSwitching
