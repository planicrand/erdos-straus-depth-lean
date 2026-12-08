import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace ESCMoment

variable {T R : Type*} [Fintype T] [Fintype R] [DecidableEq R]

def fiber (g : T → R) (r : R) : Finset T := Finset.univ.filter (fun b => g b = r)

def fiberProb (g : T → R) (r : R) (b : T) : ℝ :=
  if g b = r then ((fiber g r).card:ℝ)⁻¹ else 0

def fiberAvg (g : T → R) (v : T → ℝ) (r : R) : ℝ :=
  ∑ b, fiberProb g r b * v b

omit [Fintype R] in
theorem fiberAvg_eq (g : T → R) (v : T → ℝ) (r : R) :
    fiberAvg g v r = ((fiber g r).card:ℝ)⁻¹ * ∑ b ∈ fiber g r, v b := by
  simp only [fiberAvg, fiberProb, fiber, Finset.mul_sum, Finset.sum_filter, ite_mul, mul_ite, zero_mul, mul_zero]

omit [Fintype R] in
theorem fiberAvg_const_one (g : T → R) (hg : Function.Surjective g) (r : R) :
    fiberAvg g (fun _ => 1) r = 1 := by
  have hn : (fiber g r).Nonempty := by obtain ⟨b,rfl⟩ := hg r; exact ⟨b,by simp [fiber]⟩
  have hc : ((fiber g r).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hn).ne'
  rw [fiberAvg_eq]
  simp [hc]

omit [Fintype R] in
theorem abs_fiberAvg_le_one (g : T → R) (v : T → ℝ) (hv : ∀ b, |v b| ≤ 1) (r : R) :
    |fiberAvg g v r| ≤ 1 := by
  classical
  rw [fiberAvg_eq]
  by_cases hn : (fiber g r).Nonempty
  · have hc : 0 < ((fiber g r).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    calc
      _ ≤ ((fiber g r).card:ℝ)⁻¹ * ∑ _b ∈ fiber g r, (1:ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => hv b)) (by positivity)
      _ = 1 := by simp [hc.ne']
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem model_block_sum (g : T → R) (v : T → ℝ) :
    (∑ b, ((Fintype.card R:ℝ)⁻¹ * ((fiber g (g b)).card:ℝ)⁻¹) * v b) =
      (Fintype.card R:ℝ)⁻¹ * ∑ r, fiberAvg g v r := by
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  simp_rw [fiberAvg_eq, Finset.mul_sum, fiber]
  rw [← Finset.sum_fiberwise Finset.univ g]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b hb
  rw [(Finset.mem_filter.mp hb).2]

theorem model_block_sum_one (g : T → R) [Nonempty R] (hg : Function.Surjective g) :
    (∑ b, (Fintype.card R:ℝ)⁻¹ * ((fiber g (g b)).card:ℝ)⁻¹) = 1 := by
  have hc : (Fintype.card R:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [fiberAvg_const_one g hg, hc] using model_block_sum g (fun _ => 1)

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

def bitSign (b : Bool) : ℝ := if b then -1 else 1

def blockSign (S : Finset (ι × τ)) (i : ι) (x : τ → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j => (i,j) ∈ S), bitSign (x j)

def blocks (S : Finset (ι × τ)) : Finset ι := S.image Prod.fst

omit [Fintype ι] [Fintype τ] [DecidableEq τ] in
theorem blocks_card_le (S : Finset (ι × τ)) : (blocks S).card ≤ S.card :=
  Finset.card_image_le

omit [Fintype ι] in
theorem blockSign_unused (S : Finset (ι × τ)) {i : ι} (hi : i ∉ blocks S) (x : τ → Bool) :
    blockSign S i x = 1 := by
  have h (j : τ) : (i,j) ∉ S := fun hj => hi (Finset.mem_image_of_mem _ hj)
  simp [blockSign,h]

omit [Fintype ι] in
theorem abs_blockSign (S : Finset (ι × τ)) (i : ι) (x : τ → Bool) :
    |blockSign S i x| = 1 := by
  unfold blockSign
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro j _
  cases x j <;> norm_num [bitSign]

theorem char_tensor (S : Finset (ι × τ)) (b : ι × τ → Bool) :
    (∏ u ∈ S, bitSign (b u)) = ∏ i, blockSign S i (fun j => b (i,j)) := by
  rw [← Finset.prod_fiberwise S Prod.fst (fun u => bitSign (b u))]
  apply Finset.prod_congr rfl
  intro i _
  unfold blockSign
  refine Finset.prod_bij (fun u _ => u.2) ?_ ?_ ?_ ?_
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    simpa [← h] using (Finset.mem_filter.mp hu).1
  · intro u hu v hv h
    exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) h
  · intro j hj
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,rfl⟩, rfl⟩
  · intro u hu
    rw [← (Finset.mem_filter.mp hu).2]

theorem expect_tensor (S : Finset (ι × τ)) (w : ι → (τ → Bool) → ℝ) :
    (∑ b : ι × τ → Bool, (∏ i, w i (fun j => b (i,j))) * (∏ u ∈ S, bitSign (b u))) =
      ∏ i, ∑ x : τ → Bool, w i x * blockSign S i x := by
  simp_rw [char_tensor, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact ((Equiv.curry ι τ Bool).sum_comp
    (fun x => ∏ i, w i (x i) * blockSign S i (x i)))

omit [Fintype τ] [DecidableEq τ] in
/-- Removing unused coordinates of a tensor product of normalized factors. -/
theorem product_only_blocks (S : Finset (ι × τ)) (f : ι → ℝ)
    (h : ∀ i, i ∉ blocks S → f i = 1) :
    (∏ i, f i) = ∏ i : {i // i ∈ blocks S}, f i := by
  calc
    _ = ∏ i ∈ blocks S, f i :=
      (Finset.prod_subset (Finset.subset_univ (blocks S)) (fun i _ hi => h i hi)).symm
    _ = _ := Finset.prod_subtype (blocks S) (fun _ => Iff.rfl) f

#print axioms abs_fiberAvg_le_one
#print axioms model_block_sum
#print axioms expect_tensor
end ESCMoment
