import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # v0.6, Lemma `lem:poisson`: weighted evaluation

An algebraic Fejér argument on the closed unit disk. The unnormalised
kernel dominates the squared norm of the geometric sum, so no boundary
limit or harmonic minimum principle is required.
-/

open Finset Complex
open scoped BigOperators
namespace QuarterBarrier.PaperV06.Poisson
noncomputable section

/-- Unnormalised Fejér kernel, with frequencies indexed from zero. -/
def kernel (M : ℕ) (z : ℂ) : ℝ :=
  (M : ℝ) + 1 + 2 * ∑ i ∈ range M, ((M : ℝ) - i) * (z ^ (i+1)).re

lemma kernel_succ (M : ℕ) (z : ℂ) :
    kernel (M+1) z = kernel M z + 1 + 2 * (z * ∑ i ∈ range (M+1), z^i).re := by
  rw [mul_sum, re_sum]
  simp_rw [← pow_succ']
  unfold kernel
  rw [sum_range_succ, sum_range_succ (fun i => (z ^ (i + 1)).re)]
  push_cast
  have h : ∑ i ∈ range M, ((M : ℝ) + 1 - i) * (z ^ (i+1)).re =
      (∑ i ∈ range M, ((M : ℝ) - i) * (z ^ (i+1)).re) +
       ∑ i ∈ range M, (z ^ (i+1)).re := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  ring

theorem geom_sq_le_kernel (M : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    normSq (∑ i ∈ range (M+1), z^i) ≤ kernel M z := by
  induction M with
  | zero => simp [kernel]
  | succ M ih =>
    rw [kernel_succ, geom_sum_succ, normSq_add, normSq_mul]
    simp only [map_one, mul_one]
    have h : normSq z ≤ 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    gcongr
    exact (mul_le_of_le_one_left (normSq_nonneg _) h).trans ih

theorem kernel_nonneg (M : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ kernel M z :=
  (normSq_nonneg _).trans (geom_sq_le_kernel M hz)

/-- The resulting linear lower bound at an arbitrary cutoff. The signed
moment at frequency one is shifted by Λ. Only one-sided control is needed. -/
theorem fejer_cutoff {s : ℕ} (a : Fin s → ℂ) (Λ C : ℝ)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ i : ℕ, (∑ j, ((-a j)^(i+1)).re) + (if i = 0 then Λ else 0)
       ≤ C * (i+1 : ℝ)) (M : ℕ) (hM : 1 ≤ M) :
    2 * M * Λ ≤ (M + 1 : ℝ) * s + 2 * C * (M : ℝ)^3 := by
  have hsum := sum_nonneg (s := univ) (f := fun j => kernel M (-a j))
    fun j _ => kernel_nonneg M (by simpa using ha j)
  unfold kernel at hsum
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, sum_comm] at hsum
  simp_rw [← mul_sum] at hsum
  have hbound :
      ∑ i ∈ range M, (((M : ℝ) - i) * (∑ j, ((-a j)^(i+1)).re) +
          (if i = 0 then (M : ℝ)*Λ else 0)) ≤
        ∑ _i ∈ range M, (M : ℝ) * (C * M) := by
    refine sum_le_sum fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hi
    have hw : 0 ≤ (M : ℝ) - i := by linarith
    have hw' : (M : ℝ) - i ≤ M := sub_le_self _ (Nat.cast_nonneg i)
    have h := mul_le_mul_of_nonneg_left (hA i) hw
    have h' := mul_le_mul hw' (mul_le_mul_of_nonneg_left hi' hC)
      (show 0 ≤ C * ((i : ℝ)+1) by positivity) (Nat.cast_nonneg M)
    refine le_trans ?_ (h.trans h')
    by_cases hi0 : i = 0 <;> simp [hi0]; linarith
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hM),
    sum_const, card_range, nsmul_eq_mul] at hbound
  linarith

/-- Quantitative Fejér conclusion with explicit constant, allowing leading
zeros in the list of inverse roots. -/
theorem degree_bound_of_moments {s k : ℕ} (a : Fin s → ℂ) (Λ C : ℝ)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hs : s ≤ k) (hΛ : 1 ≤ Λ) (hC : 0 ≤ C)
    (hA : ∀ i : ℕ, (∑ j, ((-a j)^(i+1)).re) + (if i = 0 then Λ else 0)
       ≤ C * (i+1 : ℝ)) :
    2 * Λ - (2+2*C) * Λ ^ (2/3 : ℝ) ≤ k := by
  let M := ⌊Λ ^ (1/3 : ℝ)⌋₊
  have hΛ0 : 0 ≤ Λ := by linarith
  have hM : 1 ≤ M := Nat.le_floor <| by simpa using Real.one_le_rpow hΛ (by norm_num : (0 : ℝ) ≤ 1/3)
  have hcube : (M : ℝ)^3 ≤ Λ := by
    calc
      (M : ℝ)^3 ≤ (Λ ^ (1/3 : ℝ)) ^ 3 := by
        gcongr; exact Nat.floor_le (by positivity)
      _ = Λ := by rw [← Real.rpow_mul_natCast hΛ0]; norm_num
  have hdiff : Λ ≤ ((M : ℝ)+1) * Λ ^ (2/3 : ℝ) := by
    calc
      Λ = Λ ^ (1/3 : ℝ) * Λ ^ (2/3 : ℝ) := by
        rw [← Real.rpow_add (show 0 < Λ by linarith)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
  have h := fejer_cutoff a Λ C ha hC hA M hM
  have hk : (s : ℝ) ≤ k := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (M : ℝ) + 1 by positivity)
  linarith [mul_le_mul_of_nonneg_left hcube hC,
    mul_le_mul_of_nonneg_left hdiff hC, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg M)]

/-- A direct estimate on the coefficients of H'/H. The convolution relation
is just H' = H B for a power series with constant term 1. No choice of a
branch of the logarithm is needed. -/
theorem logderiv_bound (h B : ℕ → ℂ)
    (htail : ∀ n : ℕ, ∑ i ∈ range n, ‖h (i+1)‖ ≤ 1)
    (hconv : ∀ n : ℕ, B n = (n+1 : ℂ) * h (n+1) -
      ∑ i ∈ range n, h (i+1) * B (n-1-i)) (n : ℕ) :
    ‖B n‖ ≤ (n : ℝ) + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hconv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n+1)]
    have hsum : ‖∑ i ∈ range n, h (i+1) * B (n-1-i)‖ ≤
        ((n : ℝ)+1) * ∑ i ∈ range n, ‖h (i+1)‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      rw [norm_mul, mul_comm]
      have hi' := mem_range.mp hi
      exact mul_le_mul_of_nonneg_right ((ih (n-1-i) (by omega)).trans
        (by gcongr; omega)) (norm_nonneg _)
    have ht := htail (n+1)
    rw [sum_range_succ] at ht
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ n+1)]


/-- Coefficients of the logarithmic derivative of
`exp (Λz) ∏ j, (1 - a j * z)`. -/
def logderiv {s : ℕ} (a : Fin s → ℂ) (Λ : ℝ) (n : ℕ) : ℂ :=
  (if n = 0 then (Λ : ℂ) else 0) - ∑ j, a j ^ (n+1)

theorem signed_moment {s : ℕ} (a : Fin s → ℂ) (Λ : ℝ) (n : ℕ) :
    (∑ j, ((-a j)^(n+1)).re) + (if n = 0 then Λ else 0) ≤ ‖logderiv a Λ n‖ := by
  have heq : ((-1 : ℂ) ^ n * logderiv a Λ n).re =
      (∑ j, ((-a j)^(n+1)).re) + (if n = 0 then Λ else 0) := by
    by_cases hn : n = 0
    · simp [hn, logderiv, re_sum]; ring
    simp only [logderiv, hn, ↓reduceIte, zero_sub, mul_neg, mul_sum, neg_re, re_sum,
      add_zero, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [neg_pow (a j), pow_succ (-1 : ℂ), mul_neg_one, neg_mul, neg_re]
  rw [← heq]
  simpa using re_le_norm ((-1 : ℂ) ^ n * logderiv a Λ n)

theorem degree_bound_of_convolution {s k : ℕ} (a : Fin s → ℂ) (Λ : ℝ)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hs : s ≤ k) (hΛ : 1 ≤ Λ)
    (h : ℕ → ℂ) (htail : ∀ n : ℕ, ∑ i ∈ range n, ‖h (i+1)‖ ≤ 1)
    (hconv : ∀ n : ℕ, logderiv a Λ n = (n+1 : ℂ) * h (n+1) -
      ∑ i ∈ range n, h (i+1) * logderiv a Λ (n-1-i)) :
    2 * Λ - 4 * Λ ^ (2/3 : ℝ) ≤ k := by
  have hA (n : ℕ) := (signed_moment a Λ n).trans
    (logderiv_bound h (logderiv a Λ) htail hconv n)
  simpa [show (2:ℝ)+2 = 4 by norm_num] using degree_bound_of_moments a Λ 1 ha hs hΛ zero_le_one (by simpa using hA)


/-- Zero-free disk estimate from all finite partial sums. -/
theorem egf_disk {h : ℕ → ℂ} (h0 : h 0 = 1)
    (htail : ∀ n : ℕ, ∑ i ∈ range n, ‖h (i+1)‖ ≤ 1)
    {z H : ℂ} (hz : ‖z‖ ≤ 1) (hH : HasSum (fun n : ℕ => h n * z^n) H) :
    ‖H - 1‖ ≤ ‖z‖ := by
  have hsum := ((hasSum_nat_add_iff' 1).mpr hH).tendsto_sum_nat
  simp only [range_one, sum_singleton, h0, pow_zero, mul_one] at hsum
  refine le_of_tendsto hsum.norm (Filter.Eventually.of_forall fun n => ?_)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, ‖h (i+1)‖ * ‖z‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
        (norm_nonneg _)
    _ ≤ ‖z‖ := by rw [← sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (htail n)

/-- No bound on the inverse roots is assumed: it follows from the
generating-function equality and the original weighted majorisation. -/
theorem inverse_roots_le_one {s : ℕ} (a : Fin s → ℂ) (Λ : ℝ) (h : ℕ → ℂ)
    (h0 : h 0 = 1) (htail : ∀ n : ℕ, ∑ i ∈ range n, ‖h (i+1)‖ ≤ 1)
    (hH : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => h n * z^n)
      (Complex.exp (Λ*z) * ∏ j, (1 - a j * z))) (j : Fin s) : ‖a j‖ ≤ 1 := by
  by_contra! hj
  have hn : a j ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz : ‖(a j)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hj
  have he := egf_disk h0 htail hz.le (hH _ hz)
  have hz' : ∏ i, (1 - a i * (a j)⁻¹) = 0 :=
    prod_eq_zero (mem_univ j) (by simp [hn])
  rw [hz'] at he
  simpa using he.trans_lt hz

def egfCoeff (P : Polynomial ℝ) (Λ : ℝ) (n : ℕ) : ℂ :=
  ((Λ^n / (n.factorial : ℝ) * P.eval (n : ℝ) / P.eval 0 : ℝ) : ℂ)

theorem coeff_zero (P : Polynomial ℝ) (Λ : ℝ) (hP : P.eval 0 ≠ 0) :
    egfCoeff P Λ 0 = 1 := by simp [egfCoeff, hP]

theorem coeff_tail (P : Polynomial ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hP : P.eval 0 ≠ 0)
    (h : ∀ N : ℕ, ∑ i ∈ range N, Λ^(i+1)/((i+1).factorial : ℝ) *
          |P.eval ((i+1 : ℕ) : ℝ)| ≤ |P.eval 0|) (N : ℕ) :
    ∑ i ∈ range N, ‖egfCoeff P Λ (i+1)‖ ≤ 1 := by
  simp only [egfCoeff, norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hΛ, abs_pow, Nat.abs_cast]
  rw [← sum_div, div_le_iff₀ (abs_pos.mpr hP), one_mul]
  simpa only [abs_of_nonneg hΛ] using h N

/-- The remaining algebraic generating-function input, separated from the
analytic estimate. It neither assumes bounds on any root or moment nor
assumes any lower bound on the degree. -/
def EGFRepresentation (P : Polynomial ℝ) (Λ : ℝ) : Prop :=
  ∃ (s : ℕ) (a : Fin s → ℂ), s ≤ P.natDegree ∧
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => egfCoeff P Λ n * z^n)
      (Complex.exp (Λ*z) * ∏ j, (1 - a j * z))) ∧
    (∀ n : ℕ, logderiv a Λ n = (n+1 : ℂ) * egfCoeff P Λ (n+1) -
      ∑ i ∈ range n, egfCoeff P Λ (i+1) * logderiv a Λ (n-1-i))

theorem poisson_of_egf {Λ : ℝ} (hΛ : 1 ≤ Λ) (P : Polynomial ℝ) (hP : P.eval 0 ≠ 0)
    (hrep : EGFRepresentation P Λ)
    (h : ∀ N : ℕ, ∑ i ∈ range N, Λ^(i+1)/((i+1).factorial : ℝ) *
          |P.eval ((i+1 : ℕ) : ℝ)| ≤ |P.eval 0|) :
    2 * Λ - 4 * Λ ^ (2/3 : ℝ) ≤ P.natDegree := by
  obtain ⟨s, a, hs, hH, hconv⟩ := hrep
  have ht := coeff_tail P Λ (by linarith) hP h
  exact degree_bound_of_convolution a Λ
    (inverse_roots_le_one a Λ _ (coeff_zero P Λ hP) ht hH) hs hΛ _ ht hconv

theorem poisson_strict_of_egf {Λ : ℝ} {d : ℕ} (hΛ : 1 ≤ Λ)
    (hd : (d : ℝ) ≤ 2 * Λ - 4 * Λ ^ (2/3 : ℝ))
    (hrep : ∀ P : Polynomial ℝ, P.eval 0 ≠ 0 → EGFRepresentation P Λ) :
    ∀ P : Polynomial ℝ, P.eval 0 ≠ 0 →
      (∀ N : ℕ, ∑ i ∈ range N, Λ^(i+1)/((i+1).factorial : ℝ) *
        |P.eval ((i+1 : ℕ) : ℝ)| ≤ |P.eval 0|) → d ≤ P.natDegree := by
  intro P hP h
  exact_mod_cast hd.trans (poisson_of_egf hΛ P hP (hrep P hP) h)

end
end QuarterBarrier.PaperV06.Poisson

