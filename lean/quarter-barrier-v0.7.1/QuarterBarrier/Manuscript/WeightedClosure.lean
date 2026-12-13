import QuarterBarrier.Manuscript.Approximation
import QuarterBarrier.Manuscript.ProductProof
import QuarterBarrier.Correction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  {m : I → ℝ} {D E : ℝ} {f g : (∀ i, X i) → ℝ}

theorem alphabetSupport_mono (h : AlphabetSupport X m D f) (hDE : D ≤ E) :
    AlphabetSupport X m E f := by
  obtain ⟨a,ha,hz,hd⟩ := h
  exact ⟨a,ha,fun S hS => hz S (hDE.trans_lt hS),hd⟩

theorem alphabetSupport_of_depends {S : Finset I} (hS : ∑ i ∈ S, m i ≤ D)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    AlphabetSupport X m D f := by
  refine ⟨fun T x => if T = S then f x else 0, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro T hT x
    have hn : T ≠ S := fun h => (not_le_of_gt (h ▸ hT)) hS
    simp [hn]
  · intro T x y hxy
    by_cases h : T = S
    · subst T
      simpa only [ite_true] using hf x y hxy
    · simp [h]

theorem alphabetSupport_const (k : ℝ) (hD : 0 ≤ D) :
    AlphabetSupport X m D (fun _ => k) :=
  alphabetSupport_of_depends (S := ∅) (by simpa using hD) (fun _ _ _ => rfl)

theorem alphabetSupport_smul (c : ℝ) (hf : AlphabetSupport X m D f) :
    AlphabetSupport X m D (fun x => c*f x) := by
  obtain ⟨a,ha,hz,hd⟩ := hf
  refine ⟨fun S x => c*a S x, fun x => ?_, ?_, ?_⟩
  · change c*f x = ∑ S, c*a S x
    rw [ha,Finset.mul_sum]
  · intro S hS x
    simp [hz S hS x]
  · intro S x y hxy
    change c*a S x = c*a S y
    rw [hd S x y hxy]

theorem alphabetSupport_add (hf : AlphabetSupport X m D f)
    (hg : AlphabetSupport X m D g) :
    AlphabetSupport X m D (fun x => f x+g x) := by
  obtain ⟨a,ha,hza,hda⟩ := hf
  obtain ⟨b,hb,hzb,hdb⟩ := hg
  refine ⟨fun S x => a S x+b S x, fun x => ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← ha, ← hb]
  · intro S hS x
    simp [hza S hS x,hzb S hS x]
  · intro S x y hxy
    change a S x+b S x = a S y+b S y
    rw [hda S x y hxy,hdb S x y hxy]

theorem alphabetSupport_sub (hf : AlphabetSupport X m D f)
    (hg : AlphabetSupport X m D g) :
    AlphabetSupport X m D (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg,neg_mul,one_mul] using
    alphabetSupport_add hf (alphabetSupport_smul (-1) hg)

theorem alphabetSupport_finset_sum {J : Type*} (S : Finset J) (fs : J → (∀ i, X i) → ℝ)
    (hD : 0 ≤ D) (hfs : ∀ j ∈ S, AlphabetSupport X m D (fs j)) :
    AlphabetSupport X m D (fun x => ∑ j ∈ S,fs j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (alphabetSupport_const (X := X) (m := m) 0 hD)
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact alphabetSupport_add (hfs a (Finset.mem_insert_self a S))
        (ih (fun i hi => hfs i (Finset.mem_insert_of_mem hi)))

theorem alphabetSupport_mul (hm : ∀ i, 0 ≤ m i) (hf : AlphabetSupport X m D f)
    (hg : AlphabetSupport X m E g) :
    AlphabetSupport X m (D+E) (fun x => f x*g x) := by
  obtain ⟨a,ha,hza,hda⟩ := hf
  obtain ⟨b,hb,hzb,hdb⟩ := hg
  let c : Finset I → (∀ i, X i) → ℝ :=
    fun S x => ∑ (U : Finset I), ∑ (V : Finset I), if U ∪ V = S then a U x*b V x else 0
  refine ⟨c,?_,?_,?_⟩
  · intro x
    change f x * g x = ∑ S, c S x
    rw [ha x,hb x,Finset.sum_mul]
    simp only [Finset.mul_sum]
    unfold c
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · intro S hS x
    unfold c
    apply Finset.sum_eq_zero
    intro U _
    apply Finset.sum_eq_zero
    intro V _
    split_ifs with hUV
    swap
    · rfl
    have hsum : (∑ i ∈ U ∪ V, m i) ≤ (∑ i ∈ U, m i)+(∑ i ∈ V, m i) := by
      have h := Finset.sum_union_inter (f := m) (s₁ := U) (s₂ := V)
      linarith [Finset.sum_nonneg (s := U∩V) fun i _ => hm i]
    by_cases hU : D < ∑ i ∈ U, m i
    · rw [hza U hU x,zero_mul]
    · have hV : E < ∑ i ∈ V, m i := by rw [hUV] at hsum; linarith [le_of_not_gt hU]
      rw [hzb V hV x,mul_zero]
  · intro S x y hxy
    unfold c
    apply Finset.sum_congr rfl
    intro U _
    apply Finset.sum_congr rfl
    intro V _
    split_ifs with hUV
    swap
    · rfl
    rw [hda U x y (fun i hi => hxy i (hUV ▸ Finset.mem_union_left _ hi)),
      hdb V x y (fun i hi => hxy i (hUV ▸ Finset.mem_union_right _ hi))]

def termTest (X : I → Type*) {s : ℕ} (C : Fin s → Finset I) (A : Fin s → ∀ i, Set (X i))
    (j : Fin s) (x : ∀ i, X i) : ℝ := if ∀ i ∈ C j, x i ∈ A j i then 1 else 0

theorem termTest_support {s : ℕ} {C : Fin s → Finset I} {A : Fin s → ∀ i, Set (X i)}
    {j : Fin s} (hC : ∑ i ∈ C j, m i ≤ D) :
    AlphabetSupport X m D (termTest X C A j) := by
  apply alphabetSupport_of_depends hC
  intro x y he
  have hiff : (∀ i ∈ C j, x i ∈ A j i) ↔ (∀ i ∈ C j, y i ∈ A j i) := by
    constructor
    · intro h i hi; exact he i hi ▸ h i hi
    · intro h i hi; exact (he i hi).symm ▸ h i hi
  simp only [termTest,hiff]

/-- From an actual low-cost square-error projection one gets the one-sided
correction, including the exact factor-two cost for squaring and the extra
cost of one input conjunction. -/
theorem alphabet_corrected_minorant [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {s : ℕ} {C : Fin s → Finset I} {A : Fin s → ∀ i, Set (X i)}
    (m : I → ℝ) (W ξ D : ℝ) (hm : ∀ i, 0 ≤ m i) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hC : ∀ j, ∑ i ∈ C j, m i ≤ W)
    (P₀ : (∀ i, X i) → ℝ) (hP₀ : AlphabetSupport X m D P₀)
    (herr : avg (fun x => (P₀ x-unionOfTests X C A x)^2) ≤ ξ^2/(100*((s:ℝ)+2))) :
    ∃ P : (∀ i, X i) → ℝ,
      (∀ x, P x ≤ 1-unionOfTests X C A x) ∧
      avg (fun x => (1-unionOfTests X C A x)-P x) ≤ ξ ∧
      AlphabetSupport X m (D+D+W) P := by
  let z := ξ/4
  let M := fun x => ∑ j : Fin s, termTest X C A j x
  let F := unionOfTests X C A
  let P := fun x => 1-correction z (P₀ x) (M x)
  have hF (x : ∀ i,X i) : F x = 0 ∨ F x = 1 := by
    simp only [F,unionOfTests]
    split_ifs <;> simp
  have hM (x : ∀ i,X i) : 0 ≤ M x :=
    Finset.sum_nonneg fun j _ => by unfold termTest; split_ifs <;> norm_num
  have hFM (x : ∀ i,X i) : F x ≤ M x := by
    unfold F unionOfTests
    split_ifs with hx
    · obtain ⟨j,hj⟩ := hx
      have hh := Finset.single_le_sum (f := fun j => termTest X C A j x)
        (fun k _ => by simp only [termTest]; split_ifs <;> norm_num) (Finset.mem_univ j)
      change termTest X C A j x ≤ M x at hh
      simpa only [termTest,if_pos hj] using hh
    · exact hM x
  have hMF (x : ∀ i,X i) : M x ≤ (s:ℝ)*F x := by
    calc
      _ ≤ ∑ _ : Fin s,F x := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : ∀ i ∈ C j, x i ∈ A j i
        · have he : ∃ j, ∀ i ∈ C j, x i ∈ A j i := ⟨j,hj⟩
          unfold F unionOfTests
          rw [if_pos he]
          unfold termTest
          rw [if_pos hj]
        · simp only [termTest,if_neg hj]
          rcases hF x with h | h <;> rw [h] <;> norm_num
      _ = _ := by simp [nsmul_eq_mul]
  have hcorrect := corrected_minorant weight P₀ M F weight_nonneg weight_total (s:ℝ) ξ
    (by positivity) hξ hξ1 hF hM hFM hMF herr
  refine ⟨P,hcorrect.1,hcorrect.2,?_⟩
  have hMcost : AlphabetSupport X m W M :=
    alphabetSupport_finset_sum Finset.univ (termTest X C A) hW
      (fun j _ => termTest_support (hC j))
  have h₁ : AlphabetSupport X m D (fun x => 1-P₀ x) :=
    alphabetSupport_sub (alphabetSupport_const 1 hD) hP₀
  have hP₀2 : AlphabetSupport X m (D+D) (fun x => P₀ x^2) := by
    simpa only [pow_two] using alphabetSupport_mul hm hP₀ hP₀
  have h₁2 : AlphabetSupport X m (D+D) (fun x => (1-P₀ x)^2) := by
    simpa only [pow_two] using alphabetSupport_mul hm h₁ h₁
  have hq1 := alphabetSupport_mono (alphabetSupport_smul (1+z) hP₀2)
    (show D+D ≤ D+D+W by linarith)
  have hq2 : AlphabetSupport X m (D+D+W) (fun x => (1+z⁻¹)*M x*(1-P₀ x)^2) := by
    simpa only [add_comm W] using alphabetSupport_mul hm
      (alphabetSupport_smul (1+z⁻¹) hMcost) h₁2
  exact alphabetSupport_sub (alphabetSupport_const 1 (by positivity)) (alphabetSupport_add hq1 hq2)

#print axioms alphabetSupport_mul
#print axioms alphabet_corrected_minorant

/-- Precise output needed from the manuscript's switching lemma followed by the
weighted Fourier tail and finite-alphabet lifting steps. It is a hypothesis
type, not an axiom. The exponential is exactly the paper's (2^{-t}). -/
def WeightedAlphabetProjection : Prop :=
  ∃ K : ℝ, 0 < K ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X : I → Type) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (m : I → ℝ) (W : ℝ) (s : ℕ)
    (C : Fin s → Finset I) (A : Fin s → ∀ i, Set (X i)),
    (∀ i, 0 ≤ m i) → 0 < W → (∀ j, ∑ i ∈ C j, m i ≤ W) →
    ∀ t : ℕ, ∃ P₀ : (∀ i, X i) → ℝ,
      AlphabetSupport X m (K*W*(1+(t:ℝ))) P₀ ∧
      avg (fun x => (P₀ x-unionOfTests X C A x)^2) ≤ Real.exp (-(t:ℝ)*Real.log 2)

def weightedThreshold (s : ℕ) (ξ : ℝ) : ℕ :=
  ⌈Real.log (100*((s:ℝ)+2)/ξ^2)/Real.log 2⌉₊

def weightedLogFactor (s : ℕ) (ξ : ℝ) : ℝ :=
  1+Real.log ((s:ℝ)+2)+Real.log (1/ξ)

def weightedThresholdConstant : ℝ :=
  2+(Real.log 100+2)/Real.log 2

theorem weightedThreshold_bounds {s : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    Real.exp (-(weightedThreshold s ξ : ℝ)*Real.log 2) ≤ ξ^2/(100*((s:ℝ)+2)) ∧
      1 + (weightedThreshold s ξ : ℝ) ≤ weightedThresholdConstant * weightedLogFactor s ξ := by
  let a := Real.log ((s:ℝ)+2)
  let b := Real.log (1/ξ)
  let L := weightedLogFactor s ξ
  let H := weightedThresholdConstant
  let Z := 100*((s:ℝ)+2)/ξ^2
  let t := weightedThreshold s ξ
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hZ : 0 < Z := by unfold Z; positivity
  have hL : 1 ≤ L := by
    have ha : 0 ≤ a := Real.log_nonneg (by
      have hs : (0:ℝ) ≤ s := by positivity
      linarith)
    have hb : 0 ≤ b := Real.log_nonneg (one_le_div hξ |>.mpr (by simpa using hξ1))
    change 1 ≤ 1+a+b
    linarith
  have hlog : Real.log Z = Real.log 100+a+2*b := by
    unfold Z a b
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_div (by norm_num) hξ.ne', Real.log_one]
    ring
  have hLZ : 0 ≤ Real.log Z := by
    have ha : 0 ≤ a := Real.log_nonneg (by
      have hs : (0:ℝ) ≤ s := by positivity
      linarith)
    have hb : 0 ≤ b := Real.log_nonneg (one_le_div hξ |>.mpr (by simpa using hξ1))
    rw [hlog]
    have hc : 0 ≤ Real.log (100:ℝ) := Real.log_nonneg (by norm_num)
    linarith
  constructor
  · have ht : Real.log Z / Real.log 2 ≤ (t:ℝ) := Nat.le_ceil _
    have hTl : Real.log Z ≤ (t:ℝ)*Real.log 2 := (div_le_iff₀ h2).mp ht
    calc
      _ ≤ Real.exp (-Real.log Z) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log hZ]; unfold Z; field_simp
  · have ht : (t:ℝ) < Real.log Z / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hLZ h2.le)
    have hsum : a+2*b ≤ 2*L := by
      have ha : 0 ≤ a := Real.log_nonneg (by
      have hs : (0:ℝ) ≤ s := by positivity
      linarith)
      change a+2*b ≤ 2*(1+a+b)
      linarith
    have hc : Real.log 100 ≤ Real.log 100*L := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hL (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 100))
    have he : Real.log Z ≤ (Real.log 100+2)*L := by rw [hlog]; linarith
    calc
      _ ≤ 2+Real.log Z/Real.log 2 := by linarith
      _ ≤ 2+(Real.log 100+2)*L/Real.log 2 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right he h2.le)
      _ ≤ _ := by
        change _ ≤ H*L
        unfold H weightedThresholdConstant
        rw [show (2+(Real.log 100+2)/Real.log 2)*L =
          2*L+(Real.log 100+2)*L/Real.log 2 by ring]
        linarith

/-- Complete passage from the paper's square-error tail to the named
minorant item. In particular neither the correction nor the requested
logarithmic support-cost scale is left embedded in the premise. -/
theorem weightedAlphabetMinorant_from_projection
    (hproj : WeightedAlphabetProjection) : WeightedAlphabetMinorant := by
  obtain ⟨K,hK,hp⟩ := hproj
  let H := weightedThresholdConstant
  have hH : 0 < H := by
    dsimp [H,weightedThresholdConstant]
    have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have h100 : 0 ≤ Real.log (100:ℝ) := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨2*K*H+1,by positivity,?_⟩
  intro I _ _ X _ _ m W ξ s C A hm hW hξ hξ1 hC
  let t := weightedThreshold s ξ
  let D := K*W*(1+(t:ℝ))
  let L := weightedLogFactor s ξ
  obtain ⟨hthreshold,hlog⟩ := weightedThreshold_bounds (s := s) hξ hξ1
  obtain ⟨P₀,hP₀,herr⟩ := hp I X m W s C A hm hW hC t
  obtain ⟨P,hP,hdef,hcost⟩ := alphabet_corrected_minorant m W ξ D hm hW.le
    (by dsimp [D]; positivity) hξ hξ1 hC P₀ hP₀ (herr.trans hthreshold)
  refine ⟨P,hP,hdef,alphabetSupport_mono hcost ?_⟩
  have hL : 1 ≤ L := by
    have hs : (0:ℝ) ≤ s := by positivity
    have h₁ := Real.log_nonneg (by linarith : (1:ℝ) ≤ (s:ℝ)+2)
    have h₂ := Real.log_nonneg ((one_le_div hξ).2 (by simpa using hξ1))
    dsimp [L,weightedLogFactor]
    linarith
  have hhi : D ≤ K*W*(H*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hwL : W ≤ W*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hW.le
  change D+D+W ≤ (2*K*H+1)*W*L
  rw [show (2*K*H+1)*W*L = K*W*(H*L)+K*W*(H*L)+W*L by ring]
  exact add_le_add (add_le_add hhi hhi) hwL

#print axioms weightedAlphabetMinorant_from_projection

/-- A small-total-mass finite product can be bounded without a transcendental
estimate. This suffices for the paper's marked switching row. -/
theorem one_sub_sum_mul_prod_one_add_le_one {J : Type*} (S : Finset J) (u : J → ℝ)
    (hu : ∀ j ∈ S, 0 ≤ u j) :
    (1-∑ j ∈ S,u j)*(∏ j ∈ S,(1+u j)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have hu' : ∀ j ∈ S, 0 ≤ u j := fun j hj => hu j (Finset.mem_insert_of_mem hj)
      have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self _ _)
      have hs0 : 0 ≤ ∑ j ∈ S,u j := Finset.sum_nonneg hu'
      have hp0 : 0 ≤ ∏ j ∈ S,(1+u j) := Finset.prod_nonneg fun j hj => by linarith [hu' j hj]
      rw [Finset.sum_insert ha,Finset.prod_insert ha, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right _ hp0).trans (ih hu')
      nlinarith [mul_nonneg ha0 (by linarith : 0 ≤ u a+∑ j ∈ S,u j)]

/-- The local marked sum over nonempty query sets used by the unequal-retention
switching proof. The factor eight includes the branches and depth marking. -/
theorem switching_marked_row {J : Type*} (C : Finset J) (p : J → ℝ)
    (hp : ∀ i ∈ C, 0 ≤ p i) (hs : ∑ i ∈ C,p i ≤ 1/100) :
    (∑ S ∈ C.powerset.erase ∅, ∏ i ∈ S, 8*(p i/(1-p i))) ≤ 1/2 := by
  classical
  let u := fun i => 8*(p i/(1-p i))
  have hm (i : J) (hi : i ∈ C) : p i ≤ 1/100 :=
    (Finset.single_le_sum hp hi).trans hs
  have hu (i : J) (hi : i ∈ C) : 0 ≤ u i := by
    apply mul_nonneg (by norm_num)
    exact div_nonneg (hp i hi) (by linarith [hm i hi])
  have hu' (i : J) (hi : i ∈ C) : u i ≤ (800/99)*p i := by
    have h₁ : p i/(1-p i) ≤ p i/(99/100) :=
      div_le_div_of_nonneg_left (hp i hi) (by norm_num) (by linarith [hm i hi])
    change 8*(p i/(1-p i)) ≤ _
    calc
      _ ≤ 8*(p i/(99/100)) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = _ := by ring
  have huS : (∑ i ∈ C,u i) ≤ 8/99 := by
    calc
      _ ≤ ∑ i ∈ C,(800/99)*p i := Finset.sum_le_sum hu'
      _ = (800/99)*(∑ i ∈ C,p i) := by rw [Finset.mul_sum]
      _ ≤ _ := by linarith
  have hprod : (∏ i ∈ C,(1+u i)) ≤ (99/91 : ℝ) := by
    have hb : (91/99 : ℝ) ≤ 1-∑ i ∈ C,u i := by linarith
    have hp0 : 0 ≤ ∏ i ∈ C,(1+u i) := Finset.prod_nonneg fun i hi => by linarith [hu i hi]
    have h₁ := (mul_le_mul_of_nonneg_right hb hp0).trans
      (one_sub_sum_mul_prod_one_add_le_one C u hu)
    linarith
  rw [Finset.prod_one_add C,
    ← Finset.sum_erase_add _ (fun S => ∏ i ∈ S,u i) (Finset.empty_mem_powerset C),
    Finset.prod_empty] at hprod
  linarith

/-- Recursive marked mass of continuations of a prescribed length. The finite
state may contain a partial restriction and all already decoded blocks. -/
def markedContinuationMass {Z : Type*} [Fintype Z] (step : Z → Z → ℝ) : ℕ → Z → ℝ
  | 0, _ => 1
  | n+1, z => ∑ w, step z w * markedContinuationMass step n w

theorem markedContinuationMass_le {Z : Type*} [Fintype Z] (step : Z → Z → ℝ)
    (hstep : ∀ z w, 0 ≤ step z w) (hrow : ∀ z, ∑ w, step z w ≤ 1/2)
    (k : ℕ) (z : Z) : markedContinuationMass step k z ≤ (1/2:ℝ)^k := by
  induction k generalizing z with
  | zero => simp [markedContinuationMass]
  | succ k ih =>
      calc
        _ ≤ ∑ w, step z w * (1/2:ℝ)^k :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (hstep z w)
        _ = (∑ w, step z w) * (1/2:ℝ)^k := by rw [Finset.sum_mul]
        _ ≤ _ := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (hrow z) (by positivity)

theorem markedContinuationMass_total {Z : Type*} [Fintype Z] (step : Z → Z → ℝ)
    (hstep : ∀ z w, 0 ≤ step z w) (hrow : ∀ z, ∑ w, step z w ≤ 1/2)
    (n : ℕ) (z : Z) :
    (∑ k ∈ Finset.range n, markedContinuationMass step (k+1) z) ≤ 1 := by
  have hgeom : (∑ k ∈ Finset.range n, (1/2:ℝ)^(k+1)) ≤ 1-(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        nlinarith [show (1/2:ℝ)^(n+1) = (1/2)^n*(1/2) by rw [pow_succ]]
  refine (Finset.sum_le_sum (fun k _ => markedContinuationMass_le step hstep hrow (k+1) z)).trans
    (hgeom.trans ?_)
  have h : 0 ≤ (1/2:ℝ)^n := by positivity
  linarith

#print axioms switching_marked_row
#print axioms markedContinuationMass_total

/-- When the original tensor support costs more than twice the Boolean
threshold, at least half its sub-supports exceed the Boolean threshold.
No sign restriction on the costs is needed for this complement argument. -/
theorem half_powerset_above_cost {J : Type*} (S : Finset J) (m : J → ℝ) (D : ℝ)
    (hS : 2*D < ∑ i ∈ S,m i) :
    2^S.card ≤ 2*(S.powerset.filter fun T => D < ∑ i ∈ T,m i).card := by
  classical
  let A := S.powerset.filter fun T => D < ∑ i ∈ T,m i
  let B := S.powerset.filter fun T => ¬ D < ∑ i ∈ T,m i
  have hc : B.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun T => S \ T)
    · intro T hT
      obtain ⟨hTS,ht⟩ := Finset.mem_filter.mp hT
      have hTsub := Finset.mem_powerset.mp hTS
      have hsum : (∑ i ∈ S\T,m i)+(∑ i ∈ T,m i) = ∑ i ∈ S,m i :=
        Finset.sum_sdiff hTsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
        by linarith [le_of_not_gt ht]⟩
    · intro T hT U hU hTU
      have ht := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      change S \ T = S \ U at hTU
      rw [← Finset.sdiff_sdiff_eq_self ht,← Finset.sdiff_sdiff_eq_self hu,hTU]
  have htotal : A.card+B.card = S.powerset.card := Finset.card_filter_add_card_filter_not (s := S.powerset) _
  rw [Finset.card_powerset] at htotal
  change 2^S.card ≤ 2*A.card
  omega

/-- After the sampled Boolean Parseval identity, this is the actual averaged
Boolean-to-tensor energy implication, with explicit factor two. Here a
nonnegative tensor energy has already been grouped by coordinate support. -/
theorem tensor_tail_from_sampled_boolean_tail {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → ℝ) (D : ℝ) (energy : Finset J → ℝ)
    (hE : ∀ S, 0 ≤ energy S) :
    (∑ S : Finset J, if 2*D < ∑ i ∈ S,m i then energy S else 0) ≤
      2*(∑ S : Finset J, energy S*
        ((S.powerset.filter fun T => D < ∑ i ∈ T,m i).card : ℝ) / (2:ℝ)^S.card) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  split_ifs with hS
  · have hb : (2:ℝ)^S.card ≤ 2*((S.powerset.filter fun T => D < ∑ i ∈ T,m i).card : ℝ) := by
      exact_mod_cast half_powerset_above_cost S m D hS
    have hd : 0 < (2:ℝ)^S.card := by positivity
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ energy S * (2*((S.powerset.filter fun T => D < ∑ i ∈ T,m i).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (hE S)
      _ = _ := by ring
  · have hc : 0 ≤ ((S.powerset.filter fun T => D < ∑ i ∈ T,m i).card : ℝ) := by positivity
    positivity [hE S]

#print axioms half_powerset_above_cost
#print axioms tensor_tail_from_sampled_boolean_tail

/-- The finite mass comparison in the switching argument, after an injective
encoder and per-encoding continuation weights have been supplied. -/
theorem switching_mass_from_injective_encoding {R C : Type*} [Fintype R] [Fintype C]
    (bad : Finset R) (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (hp1 : ∑ r,p r = 1)
    (e : R → R × C) (he : Set.InjOn e ↑bad) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hrow : ∀ r, ∑ c, w r c ≤ 1)
    (t : ℕ) (henc : ∀ r ∈ bad, p r ≤ (1/2:ℝ)^t*p (e r).1*w (e r).1 (e r).2) :
    ∑ r ∈ bad,p r ≤ (1/2:ℝ)^t := by
  classical
  calc
    _ ≤ ∑ a : R × C, (1/2:ℝ)^t*p a.1*w a.1 a.2 :=
      Finset.sum_le_sum_of_injOn e he (fun _ _ => Finset.mem_univ _) henc
        (fun a _ _ => by positivity [hp a.1,hw a.1 a.2])
    _ = ∑ r : R, ((1/2:ℝ)^t*p r)*(∑ c,w r c) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
    _ ≤ ∑ r : R, (1/2:ℝ)^t*p r := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrow r)
        (show 0 ≤ (1/2:ℝ)^t*p r by positivity [hp r])
    _ = _ := by rw [← Finset.mul_sum,hp1,mul_one]

#print axioms switching_mass_from_injective_encoding

/-- A partial Boolean assignment extends another if its previously fixed bits
are unchanged. -/
def RestrictionExtends {J : Type*} (ρ σ : J → Option Bool) : Prop :=
  ∀ i b, ρ i = some b → σ i = some b

/-- Term literals and the currently fixed bits have no conflicting pair. -/
def RestrictionCompatible {J : Type*} (term ρ : J → Option Bool) : Prop :=
  ∀ i b c, term i = some b → ρ i = some c → b = c

def FirstSurvivingTerm {J : Type*} {s : ℕ}
    (terms : Fin s → J → Option Bool) (ρ : J → Option Bool) (j : Fin s) : Prop :=
  RestrictionCompatible (terms j) ρ ∧
    ∀ k < j, ¬ RestrictionCompatible (terms k) ρ

theorem RestrictionCompatible.of_extends {J : Type*} {term ρ σ : J → Option Bool}
    (h : RestrictionCompatible term σ) (he : RestrictionExtends ρ σ) :
    RestrictionCompatible term ρ :=
  fun i b c hb hc => h i b c hb (he i c hc)

theorem FirstSurvivingTerm.unique {J : Type*} {s : ℕ}
    {terms : Fin s → J → Option Bool} {ρ : J → Option Bool} {j k : Fin s}
    (hj : FirstSurvivingTerm terms ρ j) (hk : FirstSurvivingTerm terms ρ k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hk.2 j h hj.1).elim
  · exact h
  · exact (hj.2 k h hk.1).elim

/-- Decoding step: earlier dead terms stay dead on extension; encoding the
one chosen term's free literals to their satisfying values identifies the
same first surviving term. This is independent of what a later block does
on coordinates not in that term. -/
theorem firstSurviving_preserved_by_satisfying_free_bits {J : Type*} {s : ℕ}
    {terms : Fin s → J → Option Bool} {ρ σ : J → Option Bool} {j : Fin s}
    (hj : FirstSurvivingTerm terms ρ j) (he : RestrictionExtends ρ σ)
    (hnew : ∀ i b, terms j i = some b → ρ i = none → σ i = some b) :
    FirstSurvivingTerm terms σ j := by
  constructor
  · intro i b c hb hc
    cases hρ : ρ i with
    | none => exact Option.some.inj ((hnew i b hb hρ).symm.trans hc)
    | some d =>
        have hbd := hj.1 i b d hb hρ
        have hdc := Option.some.inj ((he i d hρ).symm.trans hc)
        exact hbd.trans hdc
  · intro k hk h
    exact hj.2 k hk (h.of_extends he)

def markBlock {J : Type*} [DecidableEq J] (R : Finset J)
    (path : J → Bool) (ρ : J → Option Bool) : J → Option Bool :=
  fun i => if i ∈ R then some (path i) else ρ i

def freeBlock {J : Type*} [DecidableEq J] (R : Finset J)
    (ρ : J → Option Bool) : J → Option Bool :=
  fun i => if i ∈ R then none else ρ i

/-- Unmarking the newly queried coordinates restores the original
restriction, provided those coordinates were free in it. -/
theorem freeBlock_markBlock {J : Type*} [DecidableEq J] (R : Finset J)
    (path : J → Bool) (ρ : J → Option Bool) (hr : ∀ i ∈ R, ρ i = none) :
    freeBlock R (markBlock R path ρ) = ρ := by
  funext i
  by_cases hi : i ∈ R
  · simp [freeBlock,hi,hr i hi]
  · simp [freeBlock,markBlock,hi]

#print axioms firstSurviving_preserved_by_satisfying_free_bits
#print axioms freeBlock_markBlock

end
end QuarterBarrier.Manuscript
