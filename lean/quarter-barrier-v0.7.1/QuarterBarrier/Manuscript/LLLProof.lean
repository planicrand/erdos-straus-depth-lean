import QuarterBarrier.Manuscript.Sieve
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

private def avoid (E : I → Set Ω) (T : Finset I) : Set Ω := {a | ∀ j ∈ T, a ∉ E j}
private def hit (E : I → Set Ω) (T : Finset I) : Set Ω := {a | ∀ j ∈ T, a ∈ E j}

private theorem prob_nonneg (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (S : Set Ω) :
    0 ≤ eventProb w S := by
  unfold eventProb
  exact Finset.sum_nonneg (fun a _ => by split <;> simp [hw])

private theorem prob_mono (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) {A B : Set Ω} (h : A ⊆ B) :
    eventProb w A ≤ eventProb w B := by
  unfold eventProb
  apply Finset.sum_le_sum
  intro a _
  by_cases hA : a ∈ A
  · simp [hA, h hA]
  · by_cases hB : a ∈ B <;> simp [hA, hB, hw]

private theorem prob_split (w : Ω → ℝ) (A E : Set Ω) :
    eventProb w (A ∩ Eᶜ) = eventProb w A - eventProb w (A ∩ E) := by
  unfold eventProb
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hA : a ∈ A <;> by_cases hE : a ∈ E <;> simp [hA,hE]

private theorem avoid_insert (E : I → Set Ω) (i : I) (S : Finset I) :
    avoid E (insert i S) = avoid E S ∩ (E i)ᶜ := by
  ext a
  simp [avoid,and_comm]

private theorem avoid_union (E : I → Set Ω) (S T : Finset I) :
    avoid E (S ∪ T) = avoid E S ∩ avoid E T := by
  ext a
  simp [avoid, or_imp, forall_and]

private theorem independence_complements
    (w : Ω → ℝ) (E : I → Set Ω) (N : I → Finset I)
    (hind : outsideIndependent w E N) (i : I) (T : Finset I)
    (hT : ∀ j ∈ T, j ≠ i ∧ j ∉ N i) :
    eventProb w (E i ∩ avoid E T) = eventProb w (E i)*eventProb w (avoid E T) := by
  have aux (T : Finset I) : ∀ U : Finset I,
      (∀ j ∈ T, j ≠ i ∧ j ∉ N i) → (∀ j ∈ U, j ≠ i ∧ j ∉ N i) →
      eventProb w (E i ∩ (hit E U ∩ avoid E T)) =
        eventProb w (E i)*eventProb w (hit E U ∩ avoid E T) := by
    induction T using Finset.induction_on with
    | empty =>
        intro U _ hU
        simpa [hit, avoid] using hind i U hU
    | @insert j T hj ih =>
        intro U hT hU
        have h0 : ∀ k ∈ T, k ≠ i ∧ k ∉ N i := fun k hk => hT k (Finset.mem_insert_of_mem hk)
        have h1 : ∀ k ∈ insert j U, k ≠ i ∧ k ∉ N i := by
          intro k hk
          rcases Finset.mem_insert.mp hk with he | hk
          · rw [he]
            exact hT j (Finset.mem_insert_self _ _)
          · exact hU k hk
        have he : hit E (insert j U) ∩ avoid E T = (hit E U ∩ avoid E T) ∩ E j := by
          ext a
          simp only [hit, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.forall_mem_insert]
          tauto
        have hc : hit E U ∩ avoid E (insert j T) = (hit E U ∩ avoid E T) ∩ (E j)ᶜ := by
          rw [avoid_insert, Set.inter_assoc]
        have hpos := ih (insert j U) h0 h1
        rw [he] at hpos
        rw [hc, ← Set.inter_assoc, prob_split, prob_split, mul_sub, ih U h0 hU,
          Set.inter_assoc, hpos]
  simpa [hit] using aux T ∅ hT (by simp)

private theorem avoid_chain {X₀ : I → ℝ} (w : Ω → ℝ) (E : I → Set Ω)
    (A T : Finset I) (hAT : Disjoint A T)
    (hx : ∀ i, 0 ≤ X₀ i ∧ X₀ i < 1)
    (hb : ∀ i ∈ T, ∀ U ⊆ T.erase i,
       eventProb w (E i ∩ avoid E (A ∪ U)) ≤ X₀ i * eventProb w (avoid E (A ∪ U))) :
    (∏ j ∈ T, (1-X₀ j))*eventProb w (avoid E A) ≤ eventProb w (avoid E (A ∪ T)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hAT' : Disjoint A T := hAT.mono_right (Finset.subset_insert _ _)
    have hsub : ∀ j ∈ T, ∀ U ⊆ T.erase j,
        eventProb w (E j ∩ avoid E (A ∪ U)) ≤ X₀ j*eventProb w (avoid E (A ∪ U)) := by
      intro j hj U hU
      exact hb j (Finset.mem_insert_of_mem hj) U (hU.trans (Finset.erase_subset_erase j (Finset.subset_insert _ _)))
    have hstep : (1-X₀ i)*eventProb w (avoid E (A∪T)) ≤ eventProb w (avoid E (A ∪ insert i T)) := by
      have hbi := hb i (Finset.mem_insert_self _ _) T (by simp [hi])
      rw [Finset.union_insert, avoid_insert, prob_split, Set.inter_comm _ (E i)]
      linarith
    rw [Finset.prod_insert hi, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hAT' hsub) (sub_nonneg.mpr (hx i).2.le)).trans hstep

theorem asymmetric_lll_proved : AsymmetricLLL := by
  intro I Ω _ _ _ w E N x hw hN _ hind hx hlocal
  have conditional (S : Finset I) : ∀ i ∉ S,
      eventProb w (E i ∩ avoid E S) ≤ x i*eventProb w (avoid E S) := by
    refine Finset.strongInductionOn S ?_
    intro S ih i hi
    let A := S \ N i
    let T := S ∩ N i
    have hsplit : A ∪ T = S := by
      ext j
      simp [A,T]
    have hAT : Disjoint A T := by
      apply Finset.disjoint_left.mpr
      intro j hj ht
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp ht).2
    have hI : eventProb w (E i ∩ avoid E A) = eventProb w (E i)*eventProb w (avoid E A) :=
      independence_complements w E N hind i A (by
        intro j hj
        obtain ⟨hS,hN'⟩ := Finset.mem_sdiff.mp hj
        exact ⟨fun h => hi (h ▸ hS), hN'⟩)
    have hchain := avoid_chain w E A T hAT hx (by
      intro j hj U hU
      have hj0 : j ∉ A := fun hjA => (Finset.disjoint_left.mp hAT) hjA hj
      have hjU : j ∉ U := fun h => (Finset.notMem_erase _ _) (hU h)
      have hsub : A ∪ U ⊂ S := by
        rw [← hsplit]
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.union_subset_union_right ?_, ?_⟩
        · exact hU.trans (Finset.erase_subset _ _)
        · intro he
          have hmem : j ∈ A ∪ U := he.symm ▸ Finset.mem_union_right _ hj
          exact (Finset.mem_union.mp hmem).elim hj0 hjU
      exact ih (A∪U) hsub j (by simp [hj0,hjU]))
    rw [hsplit] at hchain
    have hprod : (∏ j ∈ N i, (1-x j)) ≤ ∏ j ∈ T, (1-x j) := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ Finset.inter_subset_right
      · exact fun j _ => sub_nonneg.mpr (hx j).2.le
      · intro j _ _
        linarith [(hx j).1]
    calc
      _ ≤ eventProb w (E i ∩ avoid E A) :=
        prob_mono w hw.1 (by
          intro a ha
          exact ⟨ha.1, fun j hj => ha.2 j (Finset.mem_sdiff.mp hj).1⟩)
      _ = _ := hI
      _ ≤ (x i * (∏ j ∈ T, (1 - x j)))*eventProb w (avoid E A) :=
        mul_le_mul_of_nonneg_right ((hlocal i).trans
          (mul_le_mul_of_nonneg_left hprod (hx i).1)) (prob_nonneg w hw.1 _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hchain (hx i).1
  have h := avoid_chain w E ∅ Finset.univ (by simp) hx (by
    intro i _ U hU
    simpa using conditional U i (fun h => Finset.notMem_erase _ _ (hU h)))
  have hSet : avoid E Finset.univ = {a | ∀ i, a ∉ E i} := by
    ext a
    simp [avoid]
  have hEmpty : eventProb w (avoid E ∅) = 1 := by
    simpa [eventProb, avoid] using hw.2
  rw [Finset.empty_union, hSet, hEmpty, mul_one] at h
  exact h

#print axioms asymmetric_lll_proved
end
end QuarterBarrier.Manuscript
