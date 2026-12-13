import QuarterBarrier.Selector

open scoped BigOperators
namespace QuarterBarrier.Construction
open Finset QuarterBarrier.Product QuarterBarrier.Selector

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

def badPattern (bad : ∀ i, X i → Bool) (x : ∀ i, X i) : Finset I :=
  univ.filter fun i => bad i (x i) = true

def factor (J K : Finset I) (w : I → ℝ) (i : I) : ℝ :=
  if i ∈ K then (if i ∈ J then -1 else 0) else (if i ∈ J then w i else 1)

theorem prod_factor (J K : Finset I) (w : I → ℝ) :
    ∏ i, factor J K w i =
      if K ⊆ J then (-1 : ℝ)^K.card * ∏ i ∈ J \ K, w i else 0 := by
  by_cases h : K ⊆ J
  · have he : ∀ i, factor J K w i =
        (if i ∈ K then (-1 : ℝ) else 1) * (if i ∈ J \ K then w i else 1) := by
      intro i
      by_cases hK : i ∈ K
      · simp [factor, hK, h hK]
      · simp [factor, hK]
    simp only [he, Finset.prod_mul_distrib, if_pos h]
    rw [← Finset.prod_filter, ← Finset.prod_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  · rw [if_neg h]
    have he : ∃ i ∈ K, i ∉ J := by
      by_contra! he
      exact h (by intro i hi; exact he i hi)
    obtain ⟨i, hi, hi'⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [factor, hi, hi']

def allGood (bad : ∀ i, X i → Bool) (x : ∀ i, X i) : ℝ :=
  if badPattern bad x = ∅ then 1 else 0

/-- Uses unconditional point masses and odds; no division by an individual
forbidden probability is needed, including at coordinates with probability zero. -/
def localData (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hmass : ∀ i, ∑ x, u i x = 1)
    (hbalance : ∀ i, ∑ x, u i x * (if bad i x then -1 else w i) = 0) :
    Local (X := X) where
  u := u
  good := fun i x => u i x * (if bad i x then 0 else 1)
  contrast := fun i x => u i x * (if bad i x then -1 else w i)
  mass := hmass
  contrast_zero := hbalance

theorem tensor_eq (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hmass : ∀ i, ∑ x, u i x = 1)
    (hbalance : ∀ i, ∑ x, u i x * (if bad i x then -1 else w i) = 0)
    (J : Finset I) (x : ∀ i, X i) (i : I) :
    (localData u bad w hmass hbalance).tensor J i (x i) =
      u i (x i) * factor J (badPattern bad x) w i := by
  by_cases hi : i ∈ J <;> cases hb : bad i (x i) <;>
    simp [localData, Local.tensor, factor, badPattern, hi, hb]

theorem density_eq (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hmass : ∀ i, ∑ x, u i x = 1)
    (hbalance : ∀ i, ∑ x, u i x * (if bad i x then -1 else w i) = 0)
    (d : ℕ) (x : ∀ i, X i) :
    let L := localData u bad w hmass hbalance
    let K := badPattern bad x
    L.signed (univ.powersetCard d) (fun _ => (esum univ w d)⁻¹) x =
      L.baseline x * (esum univ w d)⁻¹ *
        (if K.card ≤ d then (-1 : ℝ)^K.card * esum (univ \ K) w (d - K.card) else 0) := by
  dsimp only
  unfold Local.signed Local.baseline
  let K := badPattern bad x
  let A := (∏ i, u i (x i)) * (esum univ w d)⁻¹
  change (∑ J ∈ (univ : Finset I).powersetCard d, (esum univ w d)⁻¹ *
    ∏ i, (localData u bad w hmass hbalance).tensor J i (x i)) = A * _
  have hfactor : ∀ J : Finset I, (esum univ w d)⁻¹ *
      (∏ i, (localData u bad w hmass hbalance).tensor J i (x i)) =
      A * (∏ i, factor J K w i) := by
    intro J
    simp_rw [tensor_eq]
    rw [Finset.prod_mul_distrib]
    unfold A K
    ring
  simp only [hfactor, ← Finset.mul_sum]
  congr 1
  simp only [prod_factor]
  rw [← Finset.sum_filter]
  by_cases hK : K.card ≤ d
  · rw [if_pos hK, ← Finset.mul_sum, extension_sum univ K (Finset.subset_univ _) d hK w]
  · rw [if_neg hK]
    apply Finset.sum_eq_zero
    intro J hJ
    have hf := Finset.mem_filter.mp hJ
    exact False.elim (hK ((Finset.card_le_card hf.2).trans_eq (Finset.mem_powersetCard.mp hf.1).2))

theorem odds_balance (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool)
    (hmass : ∀ i, ∑ x, u i x = 1) (w : I → ℝ)
    (h : ∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p) :
    ∀ i, ∑ x, u i x * (if bad i x then -1 else w i) = 0 := by
  intro i
  have he : ∀ x : X i, u i x * (if bad i x then -1 else w i) =
      w i * (u i x - if bad i x then u i x else 0) - (if bad i x then u i x else 0) := by
    intro x
    cases hb : bad i x <;> simp [hb] <;> ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
  exact sub_eq_zero.mpr (h i)


/-- The bounded signed measure of the product-space lemma, for one fixed
outside coordinate. The mass assumption uses the larger odds, not probabilities. -/
noncomputable def construct (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (hbalance : ∀ i, ∑ x, u i x * (if bad i x then -1 else w i) = 0)
    (d : ℕ) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hM : (2 : ℝ) * d ≤ ∑ i, w i) :
    Dual (localData u bad w hmass hbalance).baseline (allGood bad) := by
  let L := localData u bad w hmass hbalance
  let D := esum (univ : Finset I) w d
  have hD : 1 ≤ D := by
    simpa [D] using esum_mono_degree univ w hw hw' (Nat.zero_le d) hM
  refine ⟨L.signed (univ.powersetCard d) (fun _ => D⁻¹), ?_, ?_, ?_⟩
  · intro x
    change |L.signed _ _ x| ≤ L.baseline x
    rw [density_eq u bad w hmass hbalance d x]
    let K := badPattern bad x
    have hu' : 0 ≤ L.baseline x := Finset.prod_nonneg fun i _ => hu i (x i)
    split_ifs with hK
    · have h0 := esum_nonneg (univ \ K) w hw (d - K.card)
      have hle : esum (univ \ K) w (d - K.card) ≤ D :=
        (esum_mono_ground (Finset.subset_univ _) w hw _).trans
          (esum_mono_degree univ w hw hw' (Nat.sub_le _ _) hM)
      have hp : 0 < D := by linarith
      have he : D⁻¹ * esum (univ \ K) w (d - K.card) ≤ 1 := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_one hp).mpr hle
      change |L.baseline x * D⁻¹ * ((-1 : ℝ)^K.card *
          esum (univ \ K) w (d - K.card))| ≤ L.baseline x
      simp only [abs_mul, abs_of_nonneg hu', abs_of_nonneg (inv_nonneg.mpr hp.le),
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left he hu'
    · change |L.baseline x * D⁻¹ * (0 : ℝ)| ≤ L.baseline x
      simpa using hu'
  · apply L.signed_mass_zero
    intro J hJ
    exact Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hJ).2]; exact hd)
  · intro x hx
    have hg : badPattern bad x = ∅ := by
      by_contra hn
      exact hx (by simp [allGood, hn])
    change L.signed _ _ x = L.baseline x
    rw [density_eq u bad w hmass hbalance d x, hg]
    have hDn : esum (univ : Finset I) w d ≠ 0 := by change D ≠ 0; linarith
    simp [hDn, L]

theorem construct_vanishing (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (hbalance : ∀ i, ∑ x, u i x * (if bad i x then -1 else w i) = 0)
    (d : ℕ) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hM : (2 : ℝ) * d ≤ ∑ i, w i)
    (χ : ∀ i, X i → ℂ) (S : Finset I) (hS : S.card < d)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1) :
    moment (construct u bad w hu hmass hbalance d hd hw hw' hM).sigma
        (fun x => ∏ i, χ i (x i)) = 0 :=
  (localData u bad w hmass hbalance).moment_vanish_of_card _ _ χ S d
    (fun _ hJ => (Finset.mem_powersetCard.mp hJ).2) hS hsupp

#print axioms construct
#print axioms construct_vanishing
end QuarterBarrier.Construction
