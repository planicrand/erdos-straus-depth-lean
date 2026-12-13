import QuarterBarrier.Construction
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
namespace QuarterBarrier.Bias
open Finset QuarterBarrier.Product QuarterBarrier.Selector QuarterBarrier.Construction

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]
set_option linter.unusedSectionVars false

theorem product_bound (J S : Finset I) (h : J ⊆ S) (w : ℝ) :
    (∏ i, (if i ∈ J then 2*w else if i ∈ S then w else 1 : ℝ)) =
      2^J.card * w^S.card := by
  have hsplit : ∀ i, (if i ∈ J then 2*w else if i ∈ S then w else 1 : ℝ) =
    (if i ∈ J then 2 else 1) * (if i ∈ S then w else 1) := by
    intro i
    by_cases hi : i ∈ J
    · simp [hi, h hi]
    · simp [hi]
  simp only [hsplit, Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp

theorem geometric_bound (d t : ℕ) (ht : d ≤ t) (w : ℝ) (hw : 0 ≤ w) (hw' : w < 1) :
    2^d * w^t * (t.choose d : ℝ) ≤ (2*w)^d / (1-w)^(d+1) := by
  have hh : ‖w‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hw] using hw'
  let f : ℕ → ℝ := fun n => ((n+d).choose d : ℝ) * w^n
  have hs : HasSum f (1 / (1-w)^(d+1)) := hasSum_choose_mul_geometric_of_norm_lt_one d hh
  have hz : f (t-d) ≤ 1 / (1-w)^(d+1) := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum (t-d) (fun _ _ => by dsimp [f]; positivity)
  have hz' := mul_le_mul_of_nonneg_left hz (show 0 ≤ (2*w)^d by positivity)
  rw [show t = d + (t-d) by omega, pow_add]
  convert hz' using 1
  · dsimp [f]
    rw [show t - d + d = t by omega,
      show d + (t - d) = t by omega, mul_pow]
    ring
  · ring

theorem local_bounds (Y : Type*) [Fintype Y]
    (u : Y → ℝ) (bad : Y → Bool) (w M : ℝ) (χ : Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) (hmass : ∑ x, u x = 1)
    (hχ : ∀ x, ‖χ x‖ ≤ 1) (hw : 0 ≤ w) (hwM : w ≤ M)
    (hbalance : w * (1 - ∑ x, if bad x then u x else 0) =
      ∑ x, if bad x then u x else 0) :
    let g := ∑ x, ((u x * (if bad x then 0 else 1) : ℝ) : ℂ) * χ x
    let c := ∑ x, ((u x * (if bad x then -1 else w) : ℝ) : ℂ) * χ x
    ‖g‖ ≤ 1 ∧
      ((∑ x, (u x : ℂ) * χ x = 0) → ‖g‖ ≤ M) ∧ ‖c‖ ≤ 2 * M := by
  let a : Y → ℝ := fun x => if bad x then u x else 0
  let b : Y → ℝ := fun x => if bad x then 0 else u x
  let p : ℝ := ∑ x, a x
  have hb0 : ∀ x, 0 ≤ b x := by intro x; unfold b; split <;> simp [hu]
  have ha0 : ∀ x, 0 ≤ a x := by intro x; unfold a; split <;> simp [hu]
  have hab : ∀ x, a x + b x = u x := by
    intro x; cases h : bad x <;> simp [a,b,h]
  have hp : 0 ≤ p := Finset.sum_nonneg fun x _ => ha0 x
  have hpb : ∑ x, b x = 1 - p := by
    have hh : p + ∑ x, b x = 1 := by dsimp [p]; rw [← Finset.sum_add_distrib]; simp [hab, hmass]
    linarith
  have hpw : p ≤ w := by
    change w * (1-p) = p at hbalance
    nlinarith [mul_nonneg hw hp]
  have bound (k : Y → ℝ) (hk : ∀ x, 0 ≤ k x) :
      ‖∑ x, (k x : ℂ) * χ x‖ ≤ ∑ x, k x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk x)]
    simpa using mul_le_mul_of_nonneg_left (hχ x) (hk x)
  have hg : ∀ x, u x * (if bad x then (0:ℝ) else 1) = b x := by
    intro x; cases h : bad x <;> simp [b,h]
  have hc : ∀ x, u x * (if bad x then (-1:ℝ) else w) = w*b x - a x := by
    intro x; cases h : bad x <;> simp [a,b,h,mul_comm]
  simp only [hg, hc]
  refine ⟨(bound b hb0).trans (by rw [hpb]; linarith), ?_, ?_⟩
  · intro hχ0
    have ht : (∑ x, (a x : ℂ) * χ x) + (∑ x, (b x : ℂ) * χ x) = 0 := by
      rw [← Finset.sum_add_distrib]
      simpa only [← add_mul, ← Complex.ofReal_add, hab] using hχ0
    have he : (∑ x, (b x : ℂ) * χ x) = -(∑ x, (a x : ℂ) * χ x) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using ht)
    rw [he, norm_neg]
    exact (bound a ha0).trans (hpw.trans hwM)
  · simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    calc
      _ ≤ w * (∑ x, b x) + p :=
        add_le_add (mul_le_mul_of_nonneg_left (bound b hb0) hw) (bound a ha0)
      _ = 2*p := by
        rw [hpb]; change w * (1-p) = p at hbalance; linarith
      _ ≤ 2*M := by linarith [hpw.trans hwM]


/-- Fourier bias of the explicitly constructed signed measure.
The nontrivial local characters are specified by their zero uniform mean. -/
theorem construct_bias_by_support (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (ho : ∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p)
    (d : ℕ) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (W : ℝ)
    (hW : 0 ≤ W) (hW' : W < 1) (hwW : ∀ i, w i ≤ W)
    (hM : (2 : ℝ) * d ≤ ∑ i, w i)
    (χ : ∀ i, X i → ℂ) (S : Finset I)
    (hχ : ∀ i x, ‖χ i x‖ ≤ 1)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1)
    (hnontriv : ∀ i ∈ S, ∑ x, (u i x : ℂ) * χ i x = 0) :
    ‖moment (construct u bad w hu hmass (odds_balance u bad hmass w ho) d hd hw
      (fun i => (hwW i).trans hW'.le) hM).sigma (fun x => ∏ i, χ i (x i))‖ ≤
        if S.card < d then 0 else 2^d * (S.card.choose d : ℝ) * W^S.card := by
  let hb := odds_balance u bad hmass w ho
  have hw1 : ∀ i, w i ≤ 1 := fun i => (hwW i).trans hW'.le
  have hD : 1 ≤ esum (univ : Finset I) w d := by
    simpa using esum_mono_degree univ w hw hw1 (Nat.zero_le d) hM
  have hD' : 0 < esum (univ : Finset I) w d := by linarith
  let D := esum (univ : Finset I) w d
  let L := localData u bad w hmass hb
  let a : Finset I → ℝ := fun _ => D⁻¹
  change ‖moment (L.signed (univ.powersetCard d) a) (fun x => ∏ i, χ i (x i))‖ ≤ _
  by_cases hs : S.card < d
  · have hz := L.moment_vanish_of_card (univ.powersetCard d) a χ S d
      (fun _ hJ => (Finset.mem_powersetCard.mp hJ).2) hs hsupp
    simp [hz, hs]
  · have hle := L.moment_le_weighted (univ.powersetCard d) a χ S W
      (by
        intro J _ hJS
        have he : ∃ i ∈ J, i ∉ S := by
          by_contra! he
          exact hJS (by intro i hi; exact he i hi)
        obtain ⟨i, hi, hiS⟩ := he
        refine ⟨i, ?_⟩
        simp [Local.coordMoment, Local.tensor, hi, hsupp i hiS, ← Complex.ofReal_sum,
          L.contrast_zero])
      (by
        intro J _ _ i
        obtain ⟨hg1, hgM, hc⟩ := local_bounds (X i) (u i) (bad i) (w i) W (χ i)
          (hu i) (hmass i) (hχ i) (hw i) (hwW i) (ho i)
        by_cases hi : i ∈ J
        · simpa [Local.coordMoment, Local.tensor, hi, L, localData] using hc
        · by_cases hiS : i ∈ S
          · simpa [Local.coordMoment, Local.tensor, hi, hiS, L, localData] using hgM (hnontriv i hiS)
          · simpa [Local.coordMoment, Local.tensor, hi, hiS, L, localData] using hg1)
      hW
    simp only [if_neg hs]
    refine hle.trans ?_
    rw [← Finset.sum_filter]
    have he : (univ.powersetCard d).filter (fun J => J ⊆ S) = S.powersetCard d := by
      ext J
      simp [and_comm]
    rw [he]
    have habs : |D⁻¹| ≤ 1 := by
      change |(esum (univ : Finset I) w d)⁻¹| ≤ 1
      rw [abs_of_nonneg (inv_nonneg.mpr hD'.le)]
      exact inv_le_one_of_one_le₀ hD
    calc
      _ ≤ ∑ _J ∈ S.powersetCard d, 2^d * W^S.card := by
        apply Finset.sum_le_sum
        intro J hJ
        obtain ⟨hJS,hJd⟩ := Finset.mem_powersetCard.mp hJ
        rw [product_bound J S hJS, hJd]
        simpa [a] using mul_le_mul_of_nonneg_right habs
          (show 0 ≤ (2 : ℝ)^d * W^S.card by positivity)
      _ = 2^d * W^S.card * (S.card.choose d : ℝ) := by
        simp [Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
      _ = _ := by ring

theorem construct_bias (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (ho : ∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p)
    (d : ℕ) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (W : ℝ)
    (hW : 0 ≤ W) (hW' : W < 1) (hwW : ∀ i, w i ≤ W)
    (hM : (2 : ℝ) * d ≤ ∑ i, w i)
    (χ : ∀ i, X i → ℂ) (S : Finset I)
    (hχ : ∀ i x, ‖χ i x‖ ≤ 1)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1)
    (hnontriv : ∀ i ∈ S, ∑ x, (u i x : ℂ) * χ i x = 0) :
    ‖moment (construct u bad w hu hmass (odds_balance u bad hmass w ho) d hd hw
      (fun i => (hwW i).trans hW'.le) hM).sigma (fun x => ∏ i, χ i (x i))‖ ≤
        (2*W)^d / (1-W)^(d+1) := by
  refine (construct_bias_by_support u bad w hu hmass ho d hd hw W hW hW' hwW hM
    χ S hχ hsupp hnontriv).trans ?_
  split_ifs with hs
  · positivity
  · convert geometric_bound d S.card (Nat.le_of_not_gt hs) W hW hW' using 1
    ring

#print axioms construct_bias_by_support
#print axioms construct_bias
end QuarterBarrier.Bias
