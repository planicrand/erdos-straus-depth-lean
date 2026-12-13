import QuarterBarrier.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators
namespace QuarterBarrier.Selector
open Finset

variable {I : Type*} [DecidableEq I]
set_option linter.unusedSectionVars false

def esum (s : Finset I) (w : I → ℝ) (d : ℕ) : ℝ :=
  ∑ J ∈ s.powersetCard d, ∏ i ∈ J, w i

theorem esum_nonneg (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    0 ≤ esum s w d := by
  unfold esum
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hw i

@[simp] theorem esum_zero (s : Finset I) (w : I → ℝ) : esum s w 0 = 1 := by
  simp [esum]

theorem esum_mono_ground {s t : Finset I} (hst : s ⊆ t)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    esum s w d ≤ esum t w d := by
  unfold esum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro J hJ
    exact Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hJ).1.trans hst, (Finset.mem_powersetCard.mp hJ).2⟩
  · exact fun J _ _ => Finset.prod_nonneg fun i _ => hw i

/-- Supersets of a fixed set are in bijection with subsets of the complement.
Removing the required coordinates lowers the size by their cardinality. -/
theorem extension_sum (s K : Finset I) (hKs : K ⊆ s) (d : ℕ)
    (hK : K.card ≤ d) (w : I → ℝ) :
    ∑ J ∈ (s.powersetCard d).filter (fun J => K ⊆ J), (∏ i ∈ J \ K, w i) =
      esum (s \ K) w (d - K.card) := by
  unfold esum
  refine Finset.sum_nbij' (fun J => J \ K) (fun T => T ∪ K) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJ, hKJ⟩
    obtain ⟨hJs, hc⟩ := Finset.mem_powersetCard.mp hJ
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left K hJs, by
      rw [Finset.card_sdiff_of_subset hKJ, hc]⟩
  · intro T hT
    obtain ⟨hTsub, hc⟩ := Finset.mem_powersetCard.mp hT
    have hd : Disjoint T K := Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp (hTsub hi)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩
    · exact Finset.union_subset (hTsub.trans Finset.sdiff_subset) hKs
    · rw [Finset.card_union_of_disjoint hd, hc, Nat.sub_add_cancel hK]
  · intro J hJ
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hJ).2
  · intro T hT
    have hd : Disjoint T K := Finset.disjoint_left.mpr fun _ hi =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT).1 hi)).2
    exact Finset.union_sdiff_cancel_right hd
  · intro J _
    rfl


theorem esum_recurrence (s : Finset I) (w : I → ℝ) (n : ℕ) :
    (n + 1 : ℕ) * esum s w (n+1) =
    ∑ K ∈ s.powersetCard n, (∏ i ∈ K, w i) * ∑ i ∈ s \ K, w i := by
  unfold esum
  have he : ((n + 1 : ℕ) : ℝ) * (∑ J ∈ s.powersetCard (n+1), ∏ i ∈ J, w i) =
      ∑ J ∈ s.powersetCard (n+1), ∑ i ∈ J, ∏ j ∈ J, w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    simp [(Finset.mem_powersetCard.mp hJ).2, nsmul_eq_mul]
  rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma' (s.powersetCard (n+1)) (fun J => J) (fun J _ => ∏ j ∈ J, w j),
    Finset.sum_sigma' (s.powersetCard n) (fun K => s \ K) (fun K i => (∏ j ∈ K, w j) * w i)]
  refine Finset.sum_nbij' (fun J : Σ _ : Finset I, I => ⟨J.1.erase J.2, J.2⟩)
    (fun K : Σ _ : Finset I, I => ⟨insert K.2 K.1, K.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJ, hi⟩ := Finset.mem_sigma.mp hJ
    obtain ⟨hJs, hc⟩ := Finset.mem_powersetCard.mp hJ
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hJs, by
        rw [Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel]⟩,
        Finset.mem_sdiff.mpr ⟨hJs hi, Finset.notMem_erase _ _⟩⟩
  · intro K hK
    obtain ⟨hK, hi⟩ := Finset.mem_sigma.mp hK
    obtain ⟨hKs, hc⟩ := Finset.mem_powersetCard.mp hK
    obtain ⟨his, hiK⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset his hKs, by
        rw [Finset.card_insert_of_notMem hiK, hc]⟩, Finset.mem_insert_self _ _⟩
  · intro J hJ
    have hi := (Finset.mem_sigma.mp hJ).2
    simp [Finset.insert_erase hi]
  · intro K hK
    have hi := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hK).2).2
    simp [Finset.erase_insert hi]
  · intro J hJ
    have hi := (Finset.mem_sigma.mp hJ).2
    change (∏ j ∈ J.1, w j) = (∏ j ∈ J.1.erase J.2, w j) * w J.2
    rw [mul_comm, Finset.mul_prod_erase _ _ hi]

/-- Under the paper's mass condition the elementary symmetric sums are
increasing from degree zero through degree d. -/
theorem esum_step (s : Finset I) (w : I → ℝ) (n : ℕ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1)
    (hm : (2 : ℝ) * (n + 1) ≤ ∑ i ∈ s, w i) :
    esum s w n ≤ esum s w (n + 1) := by
  apply le_of_mul_le_mul_left (a := ((n : ℝ) + 1)) _ (by positivity)
  have h := esum_recurrence s w n
  push_cast at h
  rw [h]
  unfold esum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K hK
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hK
  rw [mul_comm ((n : ℝ) + 1)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => h0 i)
  have hKsum : ∑ i ∈ K, w i ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ K, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
      _ = n := by simp [hc]
  have hs := Finset.sum_sdiff (f := w) hsub
  linarith

theorem esum_mono_degree (s : Finset I) (w : I → ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) {d r : ℕ} (hr : r ≤ d)
    (hm : (2 : ℝ) * d ≤ ∑ i ∈ s, w i) :
    esum s w r ≤ esum s w d := by
  induction d with
  | zero => simp_all
  | succ d ih =>
    by_cases h : r = d + 1
    · simp [h]
    have hrd : r ≤ d := by omega
    have hcast : (d : ℝ) ≤ (↑d : ℝ) + 1 := by linarith
    push_cast at hm
    exact (ih hrd (by linarith)).trans (esum_step s w d h0 h1 hm)

end QuarterBarrier.Selector
