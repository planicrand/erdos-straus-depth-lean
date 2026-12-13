import QuarterBarrier.V06Wave7NarrowSupport

/-!
# Exact interface for the weighted Bombieri–Vinogradov estimate

The input below unfolds definitionally to the type of
`BombieriVinogradov.WeightedBombieriVinogradov.weighted_bombieri_vinogradov`
in kimihiro64/bombieri-vinogradov (assembly, not Challenge.lean).
This module does not assume the theorem as an axiom. It converts that
interface to the natural-endpoint estimate used in the narrow argument.
-/

namespace QuarterBarrier.Manuscript.Averaged
open Filter Finset
noncomputable section

def weightedGlobal (x : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 x, ArithmeticFunction.vonMangoldt n

def weightedProgression (x q : ℕ) (a : ZMod q) : ℝ :=
  ∑ n ∈ Icc 1 x, if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0

def weightedMax (T : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊T⌋₊ + 1),
    |weightedProgression y.val q a - weightedGlobal y.val / (q.totient : ℝ)|

def KimWeightedBV : Prop :=
  ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 1 ≤ A →
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 3 ≤ X →
      (∑ q ∈ Icc 1 ⌊X^θ⌋₊, weightedMax X q) ≤ C * (X / (Real.log X)^A)

theorem weightedMax_nonneg (T : ℝ) (m : ℕ) : 0 ≤ weightedMax T m := by
  unfold weightedMax
  refine le_ciSup_of_le (Set.finite_range _).bddAbove (1 : (ZMod m)ˣ) ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove (Fin.last ⌊T⌋₊) (abs_nonneg _)

theorem weightedMax_bounds {T m r X : ℕ} (hr : r.Coprime m) (hx : X ≤ T) :
    |apPsi X m r - Chebyshev.psi X / (m.totient:ℝ)| ≤ weightedMax T m := by
  have heq : weightedProgression X m (r:ZMod m) = apPsi X m r := by
    unfold weightedProgression apPsi
    rw [show Icc 1 X = Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _,sum_filter]
    apply sum_congr rfl
    intro n _
    have h : ((r:ZMod m) = (n:ZMod m)) ↔ n ≡ r [MOD m] :=
      eq_comm.trans (ZMod.natCast_eq_natCast_iff n r m)
    simp only [h]
  have hg : weightedGlobal X = Chebyshev.psi X := by
    simp only [weightedGlobal,Chebyshev.psi,Nat.floor_natCast,show Icc 1 X = Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _]
  rw [←heq,←hg]
  unfold weightedMax
  let a := ZMod.unitOfCoprime r hr
  let y : Fin (⌊(T:ℝ)⌋₊+1) := ⟨X,by rw [Nat.floor_natCast]; omega⟩
  refine le_ciSup_of_le (Set.finite_range _).bddAbove a ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove y le_rfl

theorem maximalPsiBV_of_Kim (h : KimWeightedBV) : MaximalPsiBV := by
  obtain ⟨C,hC,hh⟩ := h (1/4) (by norm_num) 19 (by norm_num)
  have hlog : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop C,eventually_ge_atTop (3:ℕ)]
    with T hT hT3
  refine ⟨weightedMax T,weightedMax_nonneg T,?_,fun _ _ _ _ hr _ _ hx => weightedMax_bounds hr hx⟩
  have hmain := hh (X:=(T:ℝ)) (by exact_mod_cast hT3)
  have hl : 0 < Real.log T := hC.trans_le hT
  apply (mul_le_mul_of_nonneg_left hmain (show 0 ≤ (logB T)^18 by positivity)).trans
  unfold logB
  rw [show (19:ℝ) = ((19:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT
    (show 0 ≤ (T:ℝ)/(Real.log T)^19 by positivity)) (by positivity)).trans_eq
  field_simp

#print axioms maximalPsiBV_of_Kim
end
end QuarterBarrier.Manuscript.Averaged
