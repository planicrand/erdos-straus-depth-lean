import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open scoped BigOperators Topology
open Finset Filter Polynomial
noncomputable section
namespace QuarterBarrier.PaperV06

def StrictPoissonCertificate (Λ : ℝ) (d N : ℕ) (g : ℕ → ℝ) : Prop :=
  d ≤ N ∧ g 0 = 1 ∧ (∀ n, 1 ≤ n → n ≤ N → |g n| < 1) ∧
  ∀ P : Polynomial ℝ, P.natDegree < d →
    ∑ n ∈ Finset.range (N+1), Λ^n/(n.factorial : ℝ) * g n * P.eval (n : ℝ) = 0

namespace PoissonDual

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite sums, allowing any cutoff, with coefficients bounded by one. -/
def boxes (u : ℕ → E) : Set E :=
  {x | ∃ (N : ℕ) (c : ℕ → ℝ), (∀ i, |c i| ≤ 1) ∧
    (∀ i, N ≤ i → c i = 0) ∧ (∑ i ∈ range N, c i • u i) = x}

lemma boxes_mem (u : ℕ → E) (N : ℕ) (c : ℕ → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    (∑ i ∈ range N, c i • u i) ∈ boxes u := by
  refine ⟨N, fun i => if i < N then c i else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < N <;> simp [hi, hc]
  · intro i hi
    simp [not_lt.mpr hi]
  · exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]

lemma pad (u : ℕ → E) {N M : ℕ} (c : ℕ → ℝ) (h : ∀ i, N ≤ i → c i = 0) (hNM : N ≤ M) :
    (∑ i ∈ range N, c i • u i) = ∑ i ∈ range M, c i • u i :=
  sum_subset (range_mono hNM) fun i _ hi => by rw [h i (not_lt.mp (mt mem_range.mpr hi)), zero_smul]

lemma boxes_convex (u : ℕ → E) : Convex ℝ (boxes u) := by
  rintro x ⟨N, c, hc, hc', rfl⟩ y ⟨M, e, he, he', rfl⟩ a b ha hb hab
  rw [pad u c hc' (le_max_left N M), pad u e he' (le_max_right N M), smul_sum, smul_sum,
    ← sum_add_distrib]
  simp_rw [smul_smul, ← add_smul]
  apply boxes_mem
  intro i
  calc
    _ ≤ |a * c i| + |b * e i| := abs_add_le _ _
    _ = a * |c i| + b * |e i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hc i; exact he i]
    _ = 1 := by simpa

/-- A single separating functional would obstruct every truncation.
Thus strict separation in *each* dual direction gives one common finite cutoff. -/
theorem strict_boxes [FiniteDimensional ℝ E] (u : ℕ → E) (x : E)
    (h : ∀ f : Module.Dual ℝ E, f ≠ 0 → ∃ N : ℕ, |f x| < ∑ i ∈ range N, |f (u i)|)
    (d : ℕ) :
    ∃ (N : ℕ) (c : ℕ → ℝ), d ≤ N ∧ (∀ i, |c i| < 1) ∧ (∑ i ∈ range N, c i • u i) = x := by
  have hsep (f : Module.Dual ℝ E) (hf : f ≠ 0) : ∃ a ∈ boxes u, |f x| < f a := by
    obtain ⟨N, hN⟩ := h f hf
    let c : ℕ → ℝ := fun i => if 0 ≤ f (u i) then 1 else -1
    refine ⟨_, boxes_mem u N c (by intro i; unfold c; split <;> simp), ?_⟩
    rw [map_sum]
    refine hN.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul]
    unfold c
    split
    · rename_i hi; rw [abs_of_nonneg hi, one_mul]
    · rename_i hi; rw [abs_of_neg (not_le.mp hi), neg_one_mul]
  have hspan : Submodule.span ℝ (boxes u) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    by_contra hf'
    obtain ⟨a, ha, ha'⟩ := hsep f hf'
    rw [(Submodule.mem_dualAnnihilator f).mp hf a (Submodule.subset_span ha)] at ha'
    exact (abs_nonneg _).not_gt ha'
  have hcv := boxes_convex u
  have hi : (interior (boxes u)).Nonempty := by
    rw [← hcv.convexHull_eq, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    have h0 : (0 : E) ∈ boxes u := ⟨0, 0, by simp, by simp, by simp⟩
    rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ h0), hspan]
    rfl
  have hx : x ∈ interior (boxes u) := by
    by_contra hnot
    obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hcv hnot hi
    obtain ⟨a, ha, ha'⟩ := hsep f.toLinearMap (fun h0 => hf (by ext z; exact DFunLike.congr_fun h0 z))
    exact (hle a ha).not_gt ((le_abs_self _).trans_lt ha')
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ boxes u := by
    have ht : Continuous (fun t : ℝ => t • x) := by fun_prop
    exact (ht.continuousAt.continuousWithinAt (s := Set.Ioi 1)) (mem_interior_iff_mem_nhds.mp
      (by simpa using hx))
  obtain ⟨t, ⟨N, c, hc, hc', hsum⟩, ht⟩ := (hn.and self_mem_nhdsWithin).exists
  change 1 < t at ht
  have ht0 : 0 < t := by linarith
  refine ⟨max N d, fun i => t⁻¹ * c i, le_max_right _ _, ?_, ?_⟩
  · intro i
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht0), inv_mul_lt_iff₀ ht0, mul_one]
    exact (hc i).trans_lt ht
  · simp_rw [← smul_smul, ← smul_sum, ← pad u c hc' (le_max_left N d), hsum,
      inv_smul_smul₀ ht0.ne']

variable {d : ℕ}

def moment (d : ℕ) (x : ℝ) : Fin d → ℝ := fun i => x ^ (i : ℕ)

lemma sum_basis (x : Fin d → ℝ) : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
  ext j
  simp [Pi.single_apply, smul_eq_mul]

/-- Dual directions identify with nonzero polynomials of degree below d. -/
lemma dual_poly (f : Module.Dual ℝ (Fin d → ℝ)) (hf : f ≠ 0) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree < d ∧ ∀ x, f (moment d x) = P.eval x := by
  let a : Fin d → ℝ := fun i => f (Pi.single i (1 : ℝ))
  have hne : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext; intro x
    calc
      f x = f (∑ i, x i • Pi.single i (1 : ℝ)) := by rw [sum_basis]
      _ = 0 := by
        rw [map_sum]
        exact sum_eq_zero fun i _ => by rw [map_smul, show f (Pi.single i (1 : ℝ)) = 0 from h i, smul_zero]
  obtain ⟨i, hi⟩ := hne
  let P : ℝ[X] := ∑ j : Fin d, C (a j) * X^(j : ℕ)
  refine ⟨P, ?_, ?_, ?_⟩
  · have he : P.coeff i = a i := by
      unfold P
      rw [finsetSum_coeff]
      simp [Fin.val_inj]
    intro h
    rw [h, coeff_zero] at he
    exact hi he.symm
  · have hu : P.natDegree ≤ d-1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    exact lt_of_le_of_lt hu (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos)
  · intro x
    calc
      f (moment d x) = f (∑ j : Fin d, moment d x j • Pi.single j (1 : ℝ)) :=
        congrArg f (sum_basis _).symm
      _ = P.eval x := by
        rw [map_sum]
        unfold P
        rw [eval_finsetSum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
        rfl

lemma eval_as_moment (P : ℝ[X]) (hP : P.natDegree < d) (x : ℝ) :
    P.eval x = ∑ i : Fin d, P.coeff i * moment d x i := by
  have h := congrArg (Polynomial.eval x) (as_sum_range_C_mul_X_pow' P hP)
  rw [h]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, moment]
  exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x ^ i) d).symm

lemma eval_positive_nat (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ i : ℕ, P.eval ((i+1 : ℕ) : ℝ) ≠ 0 := by
  by_contra! h
  apply hP
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun i : ℕ => ((i+1 : ℕ) : ℝ)) := by
    intro i j hij
    exact Nat.succ.inj (Nat.cast_injective hij)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  simpa using h i

end PoissonDual

open PoissonDual

/-- Fixed-parameter form of the preceding weighted evaluation lemma. -/
def PoissonEvaluationAt (Λ : ℝ) (d : ℕ) : Prop :=
  ∀ P : Polynomial ℝ, P.eval 0 ≠ 0 →
    (∀ N : ℕ, ∑ i ∈ Finset.range N, Λ^(i+1)/((i+1).factorial : ℝ) *
        |P.eval ((i+1 : ℕ) : ℝ)| ≤ |P.eval 0|) → d ≤ P.natDegree

/-- Lemma 'Finite strict Poisson certificate' from the preceding lemma, including
the existence of one common cutoff and a strict coefficient bound. -/
theorem finite_strict_poisson_certificate {Λ : ℝ} {d : ℕ} (hΛ : 0 < Λ)
    (hEval : PoissonEvaluationAt Λ d) : ∃ N g, StrictPoissonCertificate Λ d N g := by
  let w : ℕ → ℝ := fun i => Λ^(i+1)/((i+1).factorial : ℝ)
  have hw (i : ℕ) : 0 < w i := by unfold w; positivity
  let u : ℕ → Fin d → ℝ := fun i => w i • moment d ((i+1 : ℕ) : ℝ)
  have hsep (f : Module.Dual ℝ (Fin d → ℝ)) (hf : f ≠ 0) :
      ∃ N : ℕ, |f (-moment d 0)| < ∑ i ∈ range N, |f (u i)| := by
    obtain ⟨P, hP, hPd, hp⟩ := dual_poly f hf
    have hu (i : ℕ) : |f (u i)| = w i * |P.eval ((i+1 : ℕ) : ℝ)| := by
      unfold u
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (hw i), hp]
    simp_rw [map_neg, abs_neg, hp, hu]
    by_cases h0 : P.eval 0 = 0
    · obtain ⟨i, hi⟩ := eval_positive_nat P hP
      refine ⟨i+1, ?_⟩
      rw [h0, abs_zero]
      exact sum_pos' (fun j _ => mul_nonneg (hw j).le (abs_nonneg _))
        ⟨i, mem_range.mpr (Nat.lt_succ_self i), mul_pos (hw i) (abs_pos.mpr hi)⟩
    · by_contra! h
      exact hPd.not_ge (hEval P h0 h)
  obtain ⟨N, c, hN, hc, hsum⟩ := strict_boxes u (-moment d 0) hsep d
  let g : ℕ → ℝ := fun n => Nat.casesOn (motive := fun _ => ℝ) n 1 c
  refine ⟨N, g, hN, rfl, ?_, ?_⟩
  · rintro (_|i) hi _
    · omega
    · exact hc i
  intro P hP
  rw [sum_range_succ']
  have he (j : Fin d) : (∑ i ∈ range N, w i * c i * moment d ((i+1 : ℕ) : ℝ) j) =
      -moment d 0 j := by
    have h := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, u] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hg : g 0 = 1 := rfl
  have hs (i : ℕ) : g (i+1) = c i := rfl
  simp only [hg, hs, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Nat.cast_zero, eval_as_moment P hP]
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  have hh := congrArg (fun z : ℝ => P.coeff j * z) (he j)
  rw [mul_sum, mul_neg] at hh
  apply eq_neg_iff_add_eq_zero.mp
  refine Eq.trans ?_ hh
  exact sum_congr rfl fun i _ => by unfold w; ring

/-- Pass from any absolute constant in the weighted evaluation estimate to
the exact floor in the manuscript. -/
theorem poisson_floor_eventually {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (C : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, (⌊(2-ε)*Λ⌋₊ : ℝ) ≤ 2*Λ - C * Λ^(2/3 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).eventually (eventually_ge_atTop (C/ε))]
    with Λ hΛ h
  refine (Nat.floor_le (mul_nonneg (by linarith) hΛ.le)).trans ?_
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h)
    (Real.rpow_nonneg hΛ.le (2/3 : ℝ))
  change C * Λ^(2/3 : ℝ) ≤ Λ^(1/3 : ℝ) * ε * Λ^(2/3 : ℝ) at hb
  rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add hΛ, show (1/3 : ℝ)+2/3=1 by norm_num, Real.rpow_one] at hb
  linarith

/-- Full asymptotic statement of the dual lemma, relative only to the
paper's preceding weighted evaluation estimate (in partial-sum form). -/
theorem poissondual_of_weighted_evaluation {C ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (h : ∀ᶠ Λ : ℝ in atTop, ∀ d : ℕ, (d : ℝ) ≤ 2*Λ - C*Λ^(2/3 : ℝ) →
      PoissonEvaluationAt Λ d) :
    ∀ᶠ Λ : ℝ in atTop, ∃ N g, StrictPoissonCertificate Λ ⌊(2-ε)*Λ⌋₊ N g := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), poisson_floor_eventually hε hε' C, h]
    with Λ hΛ hfloor he
  exact finite_strict_poisson_certificate hΛ (he _ hfloor)

/-- The paper's infinite-tail formulation also suffices. -/
theorem poissondual_of_tsum {C ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (h : ∀ᶠ Λ : ℝ in atTop, ∀ P : Polynomial ℝ, P.eval 0 ≠ 0 →
      (∑' i : ℕ, Λ^(i+1)/((i+1).factorial : ℝ) * |P.eval ((i+1 : ℕ) : ℝ)|) ≤ |P.eval 0| →
      2*Λ - C*Λ^(2/3 : ℝ) ≤ (P.natDegree : ℝ)) :
    ∀ᶠ Λ : ℝ in atTop, ∃ N g, StrictPoissonCertificate Λ ⌊(2-ε)*Λ⌋₊ N g := by
  apply poissondual_of_weighted_evaluation (C := C) hε hε'
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with Λ hΛ he
  intro d hd P hP hp
  exact_mod_cast hd.trans (he P hP (Real.tsum_le_of_sum_range_le (fun i => by positivity) hp))

end QuarterBarrier.PaperV06
