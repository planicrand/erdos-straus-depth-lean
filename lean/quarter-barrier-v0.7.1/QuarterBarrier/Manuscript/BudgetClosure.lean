import QuarterBarrier.Manuscript.ObstructionProof
import QuarterBarrier.Manuscript.Approximation
import Mathlib.GroupTheory.Index
import QuarterBarrier.Manuscript.Sieve
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem log_budget_bounds {B : ℕ} {prog : Bool} {T D A : ℝ} {P : G B → ℝ}
    (hP : minorant B prog P) (hS : supportsCost B P D) (hA : fourierNorm B P / avg P ≤ Real.exp A)
    (hB : ∀ Q : G B → ℝ, minorant B prog Q →
      (∃ χ, coefficient B Q χ ≠ 0 ∧ T ≤ logConductor B χ) ∧
      Real.exp T * avg Q ≤ fourierNorm B Q) :
    T ≤ conductorBudget B prog ∧ conductorBudget B prog ≤ D ∧
      T ≤ Real.log (normBudget B prog) ∧ Real.log (normBudget B prog) ≤ A := by
  let S := {s : ℝ | ∃ Q, minorant B prog Q ∧ supportsCost B Q s}
  let R := {r : ℝ | ∃ Q, minorant B prog Q ∧ fourierNorm B Q / avg Q = r}
  have hsD : D ∈ S := ⟨P,hP,hS⟩
  have hrA : fourierNorm B P / avg P ∈ R := ⟨P,hP,rfl⟩
  have hs (s : ℝ) (hs : s ∈ S) : T ≤ s := by
    obtain ⟨Q,hQ,hC⟩ := hs
    obtain ⟨χ,hχ₁,hχ₂⟩ := (hB Q hQ).1
    exact hχ₂.trans (hC χ hχ₁)
  have hr (r : ℝ) (hr : r ∈ R) : Real.exp T ≤ r := by
    obtain ⟨Q,hQ,rfl⟩ := hr
    exact (le_div_iff₀ hQ.2).mpr (hB Q hQ).2
  have hl := le_csInf ⟨_,hrA⟩ hr
  have hu := (csInf_le ⟨_,hr⟩ hrA).trans hA
  have hpos : 0 < sInf R := (Real.exp_pos T).trans_le hl
  refine ⟨le_csInf ⟨_,hsD⟩ hs,csInf_le ⟨_,hs⟩ hsD,?_,?_⟩
  · change T ≤ Real.log (sInf R)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos T) hl
  · change Real.log (sInf R) ≤ A
    simpa only [Real.log_exp] using Real.log_le_log hpos hu

/-- A two-sided absolute approximation gives an actual positive-mean
minorant when the gap is smaller than the CRT density. -/
theorem minorant_from_gap {B : ℕ} {prog : Bool} {lower upper : G B → ℝ} {ξ : ℝ}
    (hLU : ∀ x, lower x ≤ F B prog x ∧ F B prog x ≤ upper x)
    (hgap : avg (fun x => upper x-lower x) ≤ ξ) (hξ : ξ < avg (F B prog)) :
    minorant B prog lower ∧ avg (F B prog) - ξ ≤ avg lower := by
  have h (x : G B) : F B prog x-lower x ≤ upper x-lower x :=
    sub_le_sub_right (hLU x).2 _
  have hm : avg (fun x => F B prog x-lower x) ≤ avg (fun x => upper x-lower x) :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonneg x))
  have he : avg (fun x => F B prog x-lower x) = avg (F B prog)-avg lower := by
    simp only [avg,integral,mul_sub,Finset.sum_sub_distrib]
  rw [he] at hm
  exact ⟨⟨fun x => (hLU x).1,by linarith⟩,by linarith⟩

/-- Explicit finite cost and norm bounds, including strict positivity of the
minorant mean, at the accuracy used by the paper. -/
theorem budgets_from_finite_sandwich {B : ℕ} {prog : Bool} {K C T : ℝ} {D : ℝ}
    {lower upper : G B → ℝ} (hK : 0 < K) (hC : 0 < C) (hL : 1 ≤ logB B)
    (hmass : Real.exp (-C*(logB B)^3) ≤ avg (F B prog))
    (hD : D ≤ K*logB B*(logB B+Real.log (1/(Real.exp (-C*(logB B)^3)/2))))
    (hLU : ∀ x, lower x ≤ F B prog x ∧ F B prog x ≤ upper x)
    (hgap : avg (fun x => upper x-lower x) ≤ Real.exp (-C*(logB B)^3)/2)
    (hS : supportsCost B lower D)
    (hnorm : fourierNorm B lower ≤ K*Real.exp (2*D))
    (hB : ∀ Q : G B → ℝ, minorant B prog Q →
      (∃ χ, coefficient B Q χ ≠ 0 ∧ T ≤ logConductor B χ) ∧
      Real.exp T * avg Q ≤ fourierNorm B Q) :
    T ≤ conductorBudget B prog ∧
      conductorBudget B prog ≤ (K*(2+C))*(logB B)^4 ∧
      T ≤ Real.log (normBudget B prog) ∧
      Real.log (normBudget B prog) ≤ (2*K*(2+C)+C+|Real.log (2*K)|)*(logB B)^4 := by
  let L := logB B
  have hpos : 0 < Real.exp (-C*L^3) := Real.exp_pos _
  obtain ⟨hP,hμ⟩ := minorant_from_gap hLU hgap (by linarith only [hmass,hpos])
  have hμ' : Real.exp (-C*L^3)/2 ≤ avg lower := by linarith only [hμ,hmass]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog : Real.log (1/(Real.exp (-C*L^3)/2)) = Real.log 2+C*L^3 := by
    rw [one_div,Real.log_inv,Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
    ring
  change D ≤ K*L*(L+Real.log (1/(Real.exp (-C*L^3)/2))) at hD
  rw [hlog] at hD
  have hl₀ : 0 ≤ L := by linarith
  have hl₁ : 1 ≤ L^3 := one_le_pow₀ hL
  have hl₃ : L ≤ L^3 := by
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hL) hl₀
    convert hh using 1 <;> ring
  have hD' : D ≤ K*(2+C)*L^4 :=
    hD.trans (by
      have h := mul_le_mul_of_nonneg_left (show L+(Real.log 2+C*L^3) ≤ (2+C)*L^3 by linarith)
        (mul_nonneg hK.le hl₀)
      convert h using 1 <;> ring)
  let A := (2*K*(2+C)+C+|Real.log (2*K)|)*L^4
  have hA : fourierNorm B lower / avg lower ≤ Real.exp A := by
    have hx : fourierNorm B lower / avg lower ≤ (K*Real.exp (2*D)) / (Real.exp (-C*L^3)/2) := by
      exact (div_le_div_of_nonneg_right hnorm hP.2.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hμ')
    refine hx.trans ?_
    rw [div_div_eq_mul_div,show K*Real.exp (2*D)*2 = (2*K)*Real.exp (2*D) by ring,
      ← Real.exp_log (show 0 < 2*K by positivity),← Real.exp_add,← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hp : L^3 ≤ L^4 := by
      have := mul_le_mul_of_nonneg_right hL (pow_nonneg hl₀ 3)
      simpa [pow_succ,mul_comm] using this
    have hp' : 1 ≤ L^4 := hl₁.trans hp
    have hlA := mul_le_mul_of_nonneg_left hp hC.le
    have hlB := le_mul_of_one_le_right (abs_nonneg (Real.log (2*K))) hp'
    unfold A
    nlinarith only [hD',hlA,hlB,le_abs_self (Real.log (2*K))]
  obtain ⟨hb1,hb2,hb3,hb4⟩ := log_budget_bounds hP hS hA hB
  exact ⟨hb1,hb2.trans hD',hb3,hb4⟩


theorem F_progress_eq {B : ℕ} (h : 840 ≤ B) (x : G B) :
    F B true x = if x ∈ H B h then F B false x else 0 := by
  have he : x ∈ H B h ↔ x.val.val % 840 = 1 := by
    let hd : 840 ∣ witnessLevel B := witness_dvd_level (by decide : 1 ≤ 840) h
    change ZMod.unitsMap hd x = 1 ↔ _
    have hc : (ZMod.unitsMap hd x).val = (x.val.val : ZMod 840) := by
      change ZMod.castHom hd (ZMod 840) x.val = _
      nth_rw 1 [← ZMod.natCast_zmod_val x.val]
      exact map_natCast _ _
    rw [← Units.val_inj, hc,Units.val_one]
    simpa using (ZMod.natCast_eq_natCast_iff' x.val.val 1 840)
  unfold F
  by_cases hx : x ∈ H B h
  · have hz := he.mp hx
    simp [hx,hz]
  · have hz : x.val.val % 840 ≠ 1 := fun hz => hx (he.mpr hz)
    simp [hx,hz]

theorem progression_mean_scaled {B : ℕ} (h : 840 ≤ B) :
    avg (F B true) = condMass B h / ((H B h).index : ℝ) := by
  classical
  have hc := (H B h).index_mul_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  have hx : (Fintype.card (H B h) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold condMass avg integral
  simp only [F_progress_eq h,mul_ite, mul_zero,← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun x : G B => x ∈ H B h) _ (by simp) _]
  simp only [weight, ← Finset.mul_sum]
  rw [← hc,Nat.cast_mul]
  field_simp

theorem progression_index_bound {B : ℕ} (h : 840 ≤ B) : (H B h).index ≤ 840 := by
  let f := ZMod.unitsMap (witness_dvd_level (by decide : 1 ≤ 840) h)
  change f.ker.index ≤ _
  rw [Subgroup.index_ker]
  have h₁ : Nat.card f.range ≤ Nat.card ((ZMod 840)ˣ) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h₂ : Nat.card ((ZMod 840)ˣ) ≤ Nat.card (ZMod 840) :=
    Nat.card_le_card_of_injective Units.val (fun _ _ => Units.ext)
  simpa [Nat.card_eq_fintype_card] using h₁.trans h₂

theorem progress_lower_from_sharp (hs : SharpCRTExponent) :
    ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ prog : Bool,
      Real.exp (-C*(logB B)^3) ≤ avg (F B prog) := by
  obtain ⟨⟨C,hC,B₀,hB₀,hlo⟩,_⟩ := hs
  refine ⟨C+Real.log 840,by positivity,B₀,hB₀,?_⟩
  intro B hB prog
  have hB' := hB₀.trans hB
  have hL : 1 ≤ logB B := (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < B))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ B)))
  have ht : Real.exp (-(C+Real.log 840)*(logB B)^3) ≤ Real.exp (-C*(logB B)^3)/840 := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < 840), ← Real.exp_sub, Real.exp_log (by positivity : (0:ℝ) < 840)]
    apply Real.exp_le_exp.mpr
    have hl := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hL)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 840))
    linarith
  cases prog
  · exact ht.trans ((div_le_self (by positivity) (by norm_num)).trans (hlo B hB).1)
  · rw [progression_mean_scaled hB']
    have hi : 0 < ((H B hB').index : ℝ) := by
      have hh := (H B hB').index_mul_card
      have ha : Nat.card (G B) ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩
      exact_mod_cast (Nat.pos_of_ne_zero (fun hz => ha (by simpa [hz] using hh.symm)))
    have he : ((H B hB').index : ℝ) ≤ 840 := by exact_mod_cast progression_index_bound hB'
    exact ht.trans ((div_le_div_of_nonneg_left (by positivity) hi he).trans
      (div_le_div_of_nonneg_right ((hlo B hB).2 hB') hi.le))

theorem sharp_budgets_from_sandwich (hf : FourierObstruction) (hs : SharpCRTExponent)
    (ha : TwoSidedApproximation) : SharpFourierBudgets := by
  obtain ⟨c,hc,B₁,hB₁,hf⟩ := hf
  obtain ⟨C,hC,B₂,hB₂,hs⟩ := progress_lower_from_sharp hs
  obtain ⟨K,hK,ha⟩ := ha
  let M := K*(2+C)
  let M' := 2*K*(2+C)+C+|Real.log (2*K)|
  refine ⟨c,max M M',hc,lt_of_lt_of_le (by dsimp [M]; positivity) (le_max_left _ _),
    max B₁ B₂,hB₁.trans (le_max_left _ _),?_⟩
  intro B hB prog
  have h₁ := (le_max_left B₁ B₂).trans hB
  have h₂ := (le_max_right B₁ B₂).trans hB
  have h840 := hB₁.trans h₁
  have hL : 1 ≤ logB B := (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < B))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ B)))
  let ξ := Real.exp (-C*(logB B)^3)/2
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξ' : ξ < 1 := by
    have hx : Real.exp (-C*(logB B)^3) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ logB B := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) (by positivity))
    dsimp [ξ]
    linarith
  obtain ⟨D,lo,hi,_,hD,hpt,hgap,hlo,_,hN,_⟩ := ha B h840 prog ξ hξ hξ'
  obtain ⟨h₁',h₂',h₃',h₄'⟩ := budgets_from_finite_sandwich hK hC hL (hs B h₂ prog)
    hD hpt hgap hlo hN ((hf B h₁).2.2 prog)
  exact ⟨h₁',h₂'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h₃',h₄'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

#print axioms sharp_budgets_from_sandwich
#print axioms log_budget_bounds
#print axioms minorant_from_gap
#print axioms budgets_from_finite_sandwich
end
end QuarterBarrier.Manuscript
