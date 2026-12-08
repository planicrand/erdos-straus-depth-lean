import V11LoadMoments

/-! Finite lcm-cover reduction. The cover need not be disjoint: nonnegative
    coefficients make the overcount harmless. No shifted-sum premise is
    used by the algebra in this file. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I D Z Q : Type*} [Fintype I] [Fintype D] [Fintype Z] [Fintype Q]

def masked (C : D → I → Prop) (b : I → ℝ) (d : D) (i : I) : ℝ := by
  classical
  exact if C d i then b i else 0

theorem masked_nonneg (C : D → I → Prop) (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (d : D) (i : I) : 0 ≤ masked C b d i := by
  classical
  unfold masked
  split_ifs <;> simp [hb]

theorem prod_masked (k : ℕ) (C : D → I → Prop) (b : I → ℝ)
    (d : D) (t : Fin k → I) :
    (∏ j, masked C b d (t j)) =
      if ∀ j, C d (t j) then ∏ j, b (t j) else 0 := by
  classical
  by_cases h : ∀ j, C d (t j)
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro j _
    simp [masked,h j]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [masked,hj])

/-- Group the tuples by a common cover. In arithmetic, D consists of smooth
    divisors of the fixed modulus and C d i means smallPart(R_i) ∣ d. -/
theorem moment_of_cover (k : ℕ) (x : Z → I → ℝ)
    (C : D → I → Prop) (b : I → ℝ) (κ : D → ℝ)
    (hjoint : ∀ t : Fin k → I,
      avg (fun z => ∏ j, x z (t j)) ≤
        ∑ d, κ d * ∏ j, masked C b d (t j)) :
    avg (fun z => (∑ i, x z i)^k) ≤
      ∑ d, κ d * (∑ i, masked C b d i)^k := by
  classical
  rw [moment_expansion]
  calc
    _ ≤ ∑ t : Fin k → I, ∑ d, κ d * ∏ j, masked C b d (t j) :=
      Finset.sum_le_sum (fun t _ => hjoint t)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.mul_sum, ← Fintype.sum_pow]

/-- A joint bound using just one common multiple implies the cover bound.
    This is where repeated moduli and shared small primes are absorbed. -/
theorem moment_of_selected_cover (k : ℕ) (x : Z → I → ℝ)
    (C : D → I → Prop) (b : I → ℝ) (κ : D → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hκ : ∀ d, 0 ≤ κ d)
    (pick : (Fin k → I) → D) (hcover : ∀ t j, C (pick t) (t j))
    (hjoint : ∀ t : Fin k → I,
      avg (fun z => ∏ j, x z (t j)) ≤ κ (pick t) * ∏ j, b (t j)) :
    avg (fun z => (∑ i, x z i)^k) ≤
      ∑ d, κ d * (∑ i, masked C b d i)^k := by
  classical
  apply moment_of_cover k x C b κ
  intro t
  calc
    _ ≤ κ (pick t) * ∏ j, b (t j) := hjoint t
    _ = κ (pick t) * ∏ j, masked C b (pick t) (t j) := by
      rw [prod_masked, if_pos (hcover t)]
    _ ≤ _ := Finset.single_le_sum
      (f := fun d : D => κ d * ∏ j, masked C b d (t j))
      (fun d _ => mul_nonneg (hκ d)
        (Finset.prod_nonneg (fun j _ => masked_nonneg C b hb d (t j))))
      (Finset.mem_univ (pick t))

/-- Uniform per-smooth-part shifted-sum estimates can be replaced by a
    bound per cover. The factor v(d) is the number of admissible divisors
    of d (or any upper bound thereof). -/
theorem regular_cover_bound (k : ℕ) (x : Z → I → ℝ)
    (C : D → I → Prop) (b : I → ℝ) (κ v : D → ℝ) (U : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hκ : ∀ d, 0 ≤ κ d)
    (hv : ∀ d, 0 ≤ v d) (hU : 0 ≤ U)
    (hcover : ∀ d, (∑ i, masked C b d i) ≤ v d * U)
    (hjoint : ∀ t : Fin k → I,
      avg (fun z => ∏ j, x z (t j)) ≤
        ∑ d, κ d * ∏ j, masked C b d (t j)) :
    avg (fun z => (∑ i, x z i)^k) ≤
      (∑ d, κ d * (v d)^k) * U^k := by
  classical
  calc
    _ ≤ ∑ d, κ d * (∑ i, masked C b d i)^k :=
      moment_of_cover k x C b κ hjoint
    _ ≤ ∑ d, κ d * (v d * U)^k := by
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (hκ d)
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => masked_nonneg C b hb d i))
        (hcover d) _
    _ = _ := by simp only [mul_pow, mul_assoc, Finset.sum_mul]

/-- Weighted power inequality (finite Jensen). This replaces the marginal
    lcm-kernel calculation in the crude regions by a one-dimensional sum. -/
theorem weighted_power_bound (k : ℕ) (hk : 0 < k) (a f : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, a i * f i)^k ≤ (∑ i, a i)^(k-1) * ∑ i, a i * (f i)^k := by
  classical
  let A : ℝ := ∑ i, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => ha i)
  by_cases hAz : A = 0
  · have hz (i : I) : a i = 0 := by
      have hi : a i ≤ A := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
      linarith [ha i]
    simp [hz, Nat.ne_of_gt hk]
  · have hp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hw : (∑ i, a i / A) = 1 := by
      rw [← Finset.sum_div]
      change A / A = 1
      exact div_self hAz
    have hconv : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => x^k) := convexOn_pow k
    have hj := hconv.map_sum_le (t := Finset.univ) (w := fun i => a i / A)
      (p := f) (fun i _ => div_nonneg (ha i) hA) hw (fun i _ => hf i)
    simp only [smul_eq_mul] at hj
    have hsum (g : I → ℝ) : (∑ i, (a i / A) * g i) = (∑ i, a i * g i) / A := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum f, hsum (fun i => (f i)^k), div_pow] at hj
    have hmul := (div_le_iff₀ (pow_pos hp k)).mp hj
    have hAk : A^k = A^(k-1) * A := by
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    rw [hAk] at hmul
    calc
      _ ≤ ((∑ i, a i * (f i)^k) / A) * (A^(k-1)*A) := hmul
      _ = _ := by change _ = A^(k-1) * _; field_simp [hAz] <;> ring

/-- The crude moment estimate after covering: a harmonic sum bound A_d and
    a divisor-function moment are sufficient; no independence is assumed. -/
theorem crude_cover_bound (k : ℕ) (hk : 0 < k) (x : Z → I → ℝ)
    (C : D → I → Prop) (a f : I → ℝ) (κ V : D → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i)
    (hκ : ∀ d, 0 ≤ κ d)
    (hV : ∀ d, (∑ i, masked C a d i) ≤ V d)
    (hjoint : ∀ t : Fin k → I,
      avg (fun z => ∏ j, x z (t j)) ≤
        ∑ d, κ d * ∏ j, masked C (fun i => a i * f i) d (t j)) :
    avg (fun z => (∑ i, x z i)^k) ≤
      ∑ d, κ d * (V d)^(k-1) * ∑ i, masked C a d i * (f i)^k := by
  classical
  calc
    _ ≤ ∑ d, κ d * (∑ i, masked C (fun i => a i*f i) d i)^k :=
      moment_of_cover k x C (fun i => a i*f i) κ hjoint
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      have he (i : I) : masked C (fun i => a i*f i) d i = masked C a d i * f i := by
        by_cases hi : C d i <;> simp [masked,hi]
      simp_rw [he]
      have hh := weighted_power_bound k hk (masked C a d) f (masked_nonneg C a ha d) hf
      have hp := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => masked_nonneg C a ha d i)) (hV d) (k-1)
      have hs : 0 ≤ ∑ i, masked C a d i * (f i)^k :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (masked_nonneg C a ha d i) (pow_nonneg (hf i) _))
      calc
        _ ≤ κ d * ((∑ i, masked C a d i)^(k-1) * ∑ i, masked C a d i * (f i)^k) :=
          mul_le_mul_of_nonneg_left hh (hκ d)
        _ ≤ κ d * ((V d)^(k-1) * ∑ i, masked C a d i * (f i)^k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hs) (hκ d)
        _ = _ := by ring

/-- Uniform finite distribution: four-region decomposition with the factor
    4^k, not a probabilistic independence claim. -/
theorem split_four_power (a b c d : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a+b+c+d)^k ≤ (4:ℝ)^k * (a^k+b^k+c^k+d^k) := by
  let m := max (max a b) (max c d)
  have ham : a ≤ m := (le_max_left a b).trans (le_max_left _ _)
  have hbm : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
  have hcm : c ≤ m := (le_max_left c d).trans (le_max_right _ _)
  have hdm : d ≤ m := (le_max_right c d).trans (le_max_right _ _)
  have hm : 0 ≤ m := ha.trans ham
  have hap := pow_nonneg ha k
  have hbp := pow_nonneg hb k
  have hcp := pow_nonneg hc k
  have hdp := pow_nonneg hd k
  have hmp : m^k ≤ a^k+b^k+c^k+d^k := by
    dsimp [m]
    rcases le_total a b with h₁ | h₁ <;> rcases le_total c d with h₂ | h₂
    · rw [max_eq_right h₁, max_eq_right h₂]
      rcases le_total b d with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · rw [max_eq_right h₁, max_eq_left h₂]
      rcases le_total b c with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · rw [max_eq_left h₁, max_eq_right h₂]
      rcases le_total a d with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · rw [max_eq_left h₁, max_eq_left h₂]
      rcases le_total a c with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
  calc
    _ ≤ (4*m)^k := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = 4^k*m^k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmp (by positivity)

end
end PrimeAvoidanceV11
