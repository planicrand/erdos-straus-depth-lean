import Mathlib

/-! Finite high-moment selection and correlation-kernel summation.
    No analytic number theory or prime-counting input in this module. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
noncomputable section

def avg {Z : Type*} [Fintype Z] (f : Z → ℝ) : ℝ :=
  (∑ z, f z) / (Fintype.card Z : ℝ)

theorem avg_mono {Z : Type*} [Fintype Z] {f g : Z → ℝ}
    (h : ∀ z, f z ≤ g z) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun z _ => h z)) (by positivity)

theorem avg_const {Z : Type*} [Fintype Z] [Nonempty Z] (a : ℝ) :
    avg (fun _ : Z => a) = a := by
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card Z : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card Z))
  field_simp [hc] <;> ring

theorem avg_add {Z : Type*} [Fintype Z] (f g : Z → ℝ) :
    avg (fun z => f z + g z) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_div {Z : Type*} [Fintype Z] (f : Z → ℝ) (a : ℝ) :
    avg (fun z => f z / a) = avg f / a := by
  unfold avg
  rw [← Finset.sum_div]
  simp only [div_div, mul_comm]

theorem avg_sum {Z S : Type*} [Fintype Z] [Fintype S] (f : Z → S → ℝ) :
    avg (fun z => ∑ s, f z s) = ∑ s, avg (fun z => f z s) := by
  classical
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Exact finite expansion of a high moment; repeated indices are allowed. -/
theorem moment_expansion {Z S : Type*} [Fintype Z] [Fintype S]
    (k : ℕ) (x : Z → S → ℝ) :
    avg (fun z => (∑ s, x z s)^k) =
      ∑ t : Fin k → S, avg (fun z => ∏ j, x z (t j)) := by
  classical
  rw [← avg_sum]
  congr 1
  funext z
  exact Fintype.sum_pow (x z) k

/-- A joint moment bound (for example via the lcm kernel) and a uniform
    per-smooth-part bound imply the desired kth-moment estimate. -/
theorem moment_of_kernel {Z S : Type*} [Fintype Z] [Fintype S]
    (k : ℕ) (x : Z → S → ℝ) (K : (Fin k → S) → ℝ)
    (b : S → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hK : ∀ t, 0 ≤ K t) (hb : ∀ s, 0 ≤ b s ∧ b s ≤ U)
    (hjoint : ∀ t, avg (fun z => ∏ j, x z (t j)) ≤
      K t * ∏ j, b (t j)) :
    avg (fun z => (∑ s, x z s)^k) ≤ (∑ t, K t) * U^k := by
  classical
  rw [moment_expansion]
  calc
    _ ≤ ∑ t : Fin k → S, K t * ∏ j, b (t j) :=
      Finset.sum_le_sum (fun t _ => hjoint t)
    _ ≤ ∑ t : Fin k → S, K t * U^k := by
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (hK t)
      calc
        (∏ j : Fin k, b (t j)) ≤ ∏ _j : Fin k, U :=
          Finset.prod_le_prod₀ (fun j _ => (hb (t j)).1)
            (fun j _ => (hb (t j)).2)
        _ = U^k := by simp
    _ = _ := by rw [Finset.sum_mul]

/-- The same moment estimate can be summed over any finite collection of q.
    The bounds may depend on q, with a common lcm-kernel mass bound C. -/
theorem sum_moments_of_kernel {Z S Q : Type*}
    [Fintype Z] [Fintype S] [Fintype Q]
    (k : ℕ) (x : Q → Z → S → ℝ) (K : (Fin k → S) → ℝ)
    (b : Q → S → ℝ) (U : Q → ℝ) (C : ℝ)
    (hU : ∀ q, 0 ≤ U q) (hK : ∀ t, 0 ≤ K t)
    (hC : (∑ t, K t) ≤ C)
    (hb : ∀ q s, 0 ≤ b q s ∧ b q s ≤ U q)
    (hjoint : ∀ q t, avg (fun z => ∏ j, x q z (t j)) ≤
      K t * ∏ j, b q (t j)) :
    (∑ q, avg (fun z => (∑ s, x q z s)^k)) ≤ C * ∑ q, U q ^ k := by
  classical
  calc
    _ ≤ ∑ q, (∑ t, K t) * U q ^ k :=
      Finset.sum_le_sum (fun q _ =>
        moment_of_kernel k (x q) K (b q) (U q) (hU q) hK (hb q) (hjoint q))
    _ ≤ ∑ q, C * U q ^ k :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right hC (pow_nonneg (hU q) _))
    _ = _ := by rw [Finset.mul_sum]

/-- One fixing simultaneously has small total weight and small load at
    every coordinate. This is a finite, exact Markov/union argument. -/
theorem choose_fixing {Z Q : Type*} [Fintype Z] [Nonempty Z] [Fintype Q]
    (total : Z → ℝ) (load : Z → Q → ℝ) (H lam : ℝ) (k : ℕ)
    (hH : 0 < H) (hlam : 0 < lam)
    (ht0 : ∀ z, 0 ≤ total z) (hl0 : ∀ z q, 0 ≤ load z q)
    (ht : avg total ≤ H / 4)
    (hm : (∑ q, avg (fun z => (load z q / lam)^k)) ≤ 1/4) :
    ∃ z, total z ≤ H ∧ ∀ q, load z q ≤ lam := by
  classical
  let score (z : Z) : ℝ := total z / H + ∑ q, (load z q / lam)^k
  have hscore : avg score ≤ 1/2 := by
    have ht' : avg total / H ≤ 1/4 := by
      apply (div_le_iff₀ hH).2
      linarith
    dsimp [score]
    rw [avg_add, avg_div, avg_sum]
    linarith
  have hex : ∃ z, score z < 1 := by
    by_contra! h
    have hge : (1:ℝ) ≤ avg score := by
      rw [← avg_const (Z := Z) (1:ℝ)]
      exact avg_mono h
    linarith
  obtain ⟨z,hz⟩ := hex
  have hnonneg (q : Q) : 0 ≤ (load z q / lam)^k :=
    pow_nonneg (div_nonneg (hl0 z q) hlam.le) _
  have hsum : 0 ≤ ∑ q, (load z q / lam)^k :=
    Finset.sum_nonneg (fun q _ => hnonneg q)
  have ht' : total z / H ≤ 1 := by
    dsimp [score] at hz
    linarith
  refine ⟨z, by simpa using (div_le_iff₀ hH).1 ht', ?_⟩
  intro q
  by_contra! hq
  have hq1 : (1:ℝ) ≤ load z q / lam := by
    apply (le_div_iff₀ hlam).2
    linarith
  have hp : (1:ℝ) ≤ (load z q / lam)^k := one_le_pow₀ hq1
  have hsingle : (load z q / lam)^k ≤ ∑ j, (load z j / lam)^k :=
    Finset.single_le_sum (f := fun j : Q => (load z j / lam)^k)
      (fun j _ => hnonneg j) (Finset.mem_univ q)
  have htpos := div_nonneg (ht0 z) hH.le
  dsimp [score] at hz
  linarith

end
end PrimeAvoidanceV11
