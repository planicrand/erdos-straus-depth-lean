import QuarterBarrier.Manuscript.Finite
import Mathlib.Data.Finset.Max

/-! # v0.6: greedy blocks in the lower bound of Theorem `thm:factor`

The construction does not require a tie-breaking order on the index type.
Remove a largest-cost coordinate until its removal would bring the mass
below Λ. This gives a sorted initial block, even in the presence of ties.
The induction on the complement carries the preceding maximum as a floor,
so that the bound on the total spread telescopes. -/

open Finset
namespace QuarterBarrier.PaperV06.GreedyBlocks
noncomputable section
variable {I : Type*} {w c : I → ℝ} {Λ h L a : ℝ}

def low (c : I → ℝ) (s : Finset I) : ℝ :=
  if hs : s.Nonempty then (s.image c).min' (hs.image c) else 0

def high (c : I → ℝ) (s : Finset I) : ℝ :=
  if hs : s.Nonempty then (s.image c).max' (hs.image c) else 0

variable {s b : Finset I} {B : Finset (Finset I)}

lemma low_mem (c : I → ℝ) (hs : s.Nonempty) : ∃ i ∈ s, c i = low c s := by
  rw [low, dite_eq_left hs]
  exact mem_image.mp (min'_mem _ _)

lemma high_mem (c : I → ℝ) (hs : s.Nonempty) : ∃ i ∈ s, c i = high c s := by
  rw [high, dite_eq_left hs]
  exact mem_image.mp (max'_mem _ _)

lemma low_le (c : I → ℝ) {i : I} (hi : i ∈ s) : low c s ≤ c i := by
  rw [low, dite_eq_left (show s.Nonempty from ⟨i, hi⟩)]
  exact min'_le _ _ (mem_image_of_mem _ hi)

lemma le_high (c : I → ℝ) {i : I} (hi : i ∈ s) : c i ≤ high c s := by
  rw [high, dite_eq_left (show s.Nonempty from ⟨i, hi⟩)]
  exact le_max' _ _ (mem_image_of_mem _ hi)

variable [DecidableEq I]

/-- The last coordinate may be chosen among the maximum-cost coordinates.
The remaining mass before this final addition is strictly below target. -/
def Complete (w c : I → ℝ) (Λ h : ℝ) (b : Finset I) : Prop :=
  Λ ≤ ∑ i ∈ b, w i ∧ (∑ i ∈ b, w i) ≤ Λ + h ∧
  ∃ i ∈ b, c i = high c b ∧ (∑ j ∈ b.erase i, w j) < Λ

lemma Complete.nonempty (hb : Complete w c Λ h b) : b.Nonempty := by
  obtain ⟨i, hi, _⟩ := hb.2.2
  exact ⟨i, hi⟩

theorem first_block (c : I → ℝ) (hΛ : 0 < Λ) (hw : ∀ i, w i ≤ h)
    (hs : Λ ≤ ∑ i ∈ s, w i) :
    ∃ b ⊆ s, Complete w c Λ h b ∧ ∀ i ∈ s \ b, high c b ≤ c i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hne : s.Nonempty := by
      by_contra! hem
      simp [hem, hΛ.not_ge] at hs
    obtain ⟨i, hi, hei⟩ := high_mem c hne
    by_cases hr : Λ ≤ ∑ j ∈ s.erase i, w j
    · obtain ⟨b, hb, hcomp, hsep⟩ := ih _ (erase_ssubset hi) hr
      refine ⟨b, hb.trans (erase_subset _ _), hcomp, ?_⟩
      intro j hj
      obtain ⟨hjs, hjb⟩ := mem_sdiff.mp hj
      by_cases he : j = i
      · obtain ⟨k, hk, hek⟩ := high_mem c hcomp.nonempty
        rw [he, hei, ← hek]
        exact le_high c (mem_erase.mp (hb hk)).2
      · exact hsep _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he, hjs⟩, hjb⟩)
    · refine ⟨s, Subset.rfl, ⟨hs, ?_, i, hi, hei, lt_of_not_ge hr⟩, by simp⟩
      rw [← sum_erase_add s w hi]
      exact add_le_add (lt_of_not_ge hr).le (hw i)

/-- Complete blocks and the (possibly empty) leftover partition the input.
The parameter `a` records the cost floor used in the spread estimate. -/
structure Packing (w c : I → ℝ) (Λ h L a : ℝ) (s : Finset I)
    (B : Finset (Finset I)) : Prop where
  disjoint : (↑B : Set (Finset I)).PairwiseDisjoint id
  sub : ∀ b ∈ B, b ⊆ s
  complete : ∀ b ∈ B, Complete w c Λ h b
  sorted : ∀ b ∈ B, ∀ t ∈ B, b ≠ t → high c b ≤ low c t ∨ high c t ≤ low c b
  last : ∀ b ∈ B, ∀ i ∈ s \ B.biUnion id, high c b ≤ c i
  residual : (∑ i ∈ s \ B.biUnion id, w i) < Λ
  spread : (∑ b ∈ B, (high c b - low c b)) ≤ L - a

theorem pack (s : Finset I) (hΛ : 0 < Λ) (hw : ∀ i, w i ≤ h)
    (hc : ∀ i, c i ≤ L) (ha : a ≤ L) (hf : ∀ i ∈ s, a ≤ c i) :
    ∃ B, Packing w c Λ h L a s B := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hm : Λ ≤ ∑ i ∈ s, w i
    · obtain ⟨b, hbs, hcomp, hsep⟩ := first_block c hΛ hw hm
      obtain ⟨i, hi, hei⟩ := high_mem c hcomp.nonempty
      obtain ⟨j, hj, hej⟩ := low_mem c hcomp.nonempty
      have hu : high c b ≤ L := hei ▸ hc i
      have hl : a ≤ low c b := hej ▸ hf j (hbs hj)
      obtain ⟨B, hB⟩ := ih _ (sdiff_ssubset hbs hcomp.nonempty) hu hsep
      have hnot : b ∉ B := fun hb => (mem_sdiff.mp (hB.sub b hb hi)).2 hi
      have heq : s \ (insert b B).biUnion id = (s \ b) \ B.biUnion id := by
        rw [biUnion_insert]
        ext k
        simp only [mem_sdiff, mem_union, id_eq]
        tauto
      have horder : ∀ t ∈ B, high c b ≤ low c t := by
        intro t ht
        obtain ⟨k, hk, hek⟩ := low_mem c (hB.complete t ht).nonempty
        rw [← hek]
        exact hsep _ (hB.sub t ht hk)
      refine ⟨insert b B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hB.disjoint, fun t ht _ => Finset.disjoint_left.mpr ?_⟩
        exact fun k hk hkt => (mem_sdiff.mp (hB.sub t ht hkt)).2 hk
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact hbs
        · exact (hB.sub t ht).trans sdiff_subset
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact hcomp
        · exact hB.complete t ht
      · intro t ht u hu htu
        rcases mem_insert.mp ht with rfl | htB <;> rcases mem_insert.mp hu with rfl | huB
        · exact False.elim (htu rfl)
        · exact Or.inl (horder _ huB)
        · exact Or.inr (horder _ htB)
        · exact hB.sorted _ htB _ huB htu
      · intro t ht k hk
        rw [heq] at hk
        rcases mem_insert.mp ht with rfl | ht
        · exact hsep _ (mem_sdiff.mp hk).1
        · exact hB.last _ ht _ hk
      · rw [heq]
        exact hB.residual
      · rw [sum_insert hnot]
        linarith [hB.spread]
    · refine ⟨∅, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
      · simpa using lt_of_not_ge hm
      · simpa using sub_nonneg.mpr ha

lemma Packing.nonempty (H : Packing w c Λ h L a s B)
    (hm : Λ ≤ ∑ i ∈ s, w i) : B.Nonempty := by
  by_contra! hem
  have hr := H.residual
  rw [hem] at hr
  exact hm.not_gt (by simpa using hr)

lemma Packing.cover_sub (H : Packing w c Λ h L a s B) : B.biUnion id ⊆ s := by
  intro i hi
  obtain ⟨b, hb, hib⟩ := mem_biUnion.mp hi
  exact H.sub b hb hib

omit [DecidableEq I] in
private lemma sum_cost_le (hw : ∀ i, 0 ≤ w i) (hc : ∀ i ∈ s, c i ≤ L)
    (hL : 0 ≤ L) (hs : (∑ i ∈ s, w i) ≤ Λ) :
    (∑ i ∈ s, w i * c i) ≤ Λ * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hL)
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc _ hi) (hw _)

/-- The finite weighted-cost inequality, with no asymptotic error terms. -/
theorem Packing.weighted (H : Packing w c Λ h L 0 s B) (hΛh : 0 ≤ Λ + h)
    (hw : ∀ i, 0 ≤ w i) (hc₀ : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ L) (hL : 0 ≤ L) :
    (∑ i ∈ s, w i * c i) ≤ (Λ + h) * (∑ b ∈ B, low c b) + (2*Λ + h) * L := by
  have hrem := sum_cost_le hw (fun i _ => hc i) hL H.residual.le
  have hblocks : (∑ b ∈ B, ∑ i ∈ b, w i * c i) ≤ (Λ+h) * ∑ b ∈ B, high c b := by
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨i, hi⟩ := (H.complete b hb).nonempty
    exact sum_cost_le hw (fun _ hj => le_high _ hj) ((hc₀ _).trans (le_high c hi))
      (H.complete b hb).2.1
  have hspr := H.spread
  rw [sum_sub_distrib, sub_zero] at hspr
  rw [← sum_sdiff (f := fun i => w i * c i) H.cover_sub, sum_biUnion H.disjoint]
  exact (add_le_add hrem hblocks).trans (by
    linarith [mul_le_mul_of_nonneg_left hspr hΛh])

/-- Direct specialization to the forbidden probabilities of `thm:factor`. -/
theorem greedy_odds (p c : I → ℝ) (s : Finset I) (hΛ : 0 < Λ) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i < 1)
    (hw : ∀ i, p i / (1 - p i) ≤ h)
    (hc₀ : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ L) :
    ∃ B, Packing (fun i => p i / (1 - p i)) c Λ h L 0 s B ∧
    (∑ i ∈ s, p i * c i) ≤ ∑ i ∈ s, p i / (1 - p i) * c i ∧
    (∑ i ∈ s, p i / (1 - p i) * c i) ≤
      (Λ + h) * (∑ b ∈ B, low c b) + (2 * Λ + h) * L := by
  obtain ⟨B, H⟩ := pack s hΛ hw hc hL (fun i _ => hc₀ i)
  have hle (i : I) : p i ≤ p i / (1 - p i) := by
    rw [le_div_iff₀ (sub_pos.mpr (hp₁ i))]
    nlinarith [sq_nonneg (p i)]
  refine ⟨B, H, sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (hc₀ i)), ?_⟩
  exact H.weighted (add_nonneg hΛ.le hh) (fun i => (hp i).trans (hle i)) hc₀ hc hL

/-- A support below the weighted threshold misses the degree cutoff in a
complete block. No restriction is imposed on the leftover coordinates. -/
theorem Packing.short_block (H : Packing w c Λ h L a s B)
    (hc : ∀ i, 0 ≤ c i) {J : Finset I} {d : ℕ}
    (hJ : (∑ i ∈ J, c i) < (d : ℝ) * ∑ b ∈ B, low c b) :
    ∃ b ∈ B, (J ∩ b).card < d := by
  by_contra! hd
  have hdis : (↑B : Set (Finset I)).PairwiseDisjoint (fun b => J ∩ b) := by
    intro b hb t ht hne
    exact Disjoint.mono inter_subset_right inter_subset_right (H.disjoint hb ht hne)
  have hsub : B.biUnion (fun b => J ∩ b) ⊆ J := by
    intro i hi
    obtain ⟨b, _, hib⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hib).1
  apply hJ.not_ge
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := c) hsub (fun i _ _ => hc i))
  rw [mul_sum, sum_biUnion hdis]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨j, _, hej⟩ := low_mem c (H.complete b hb).nonempty
  have hlow : 0 ≤ low c b := hej ▸ hc j
  calc
    _ ≤ ((J ∩ b).card : ℝ) * low c b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd b hb) hlow
    _ = ∑ _i ∈ J ∩ b, low c b := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun _ hi => low_le c (mem_inter.mp hi).2

end
end QuarterBarrier.PaperV06.GreedyBlocks
#print axioms QuarterBarrier.PaperV06.GreedyBlocks.greedy_odds
#print axioms QuarterBarrier.PaperV06.GreedyBlocks.Packing.short_block
