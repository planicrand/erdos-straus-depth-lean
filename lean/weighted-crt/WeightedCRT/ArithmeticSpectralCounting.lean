import WeightedCRT.PairSampling

/-! Conductor and Fourier-index bounds. The finite encoding hypotheses are
explicit. The counting lemma is useful for any arithmetic product basis. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

/-- The modulus is formed with the largest used endpoint at each prime. -/
def conductor {ι : Type*} (s : Finset ι) (q e : ι → ℕ) : ℕ := ∏ i ∈ s, q i ^ e i

theorem log_conductor {ι : Type*} (s : Finset ι) (q e : ι → ℕ)
    (hq : ∀ i ∈ s, 0 < q i) :
    Real.log (conductor s q e:ℝ) = ∑ i ∈ s, (e i:ℝ)*Real.log (q i) := by
  unfold conductor
  rw [Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    simp [Real.log_pow]
  · intro i hi
    exact_mod_cast (pow_pos (hq i hi) (e i)).ne'

theorem log_conductor_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q e : ι → ℕ) (w : ι → ℝ) (D : ℝ) (hq : ∀ i ∈ s, 0 < q i)
    (hw : ∀ i ∈ s, (e i:ℝ)*Real.log (q i) ≤ w i)
    (hD : (∑ i ∈ s, w i) ≤ D) : Real.log (conductor s q e:ℝ) ≤ D := by
  rw [log_conductor s q e hq]
  exact (Finset.sum_le_sum hw).trans hD

/-- A concrete injection behind the fixed-conductor cardinality bound.
Outside the permitted prefix every index is the constant basis label. -/
theorem prefix_indices_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (I : Finset (∀ i,J i)) (P : Finset ι) (z : ∀ i,J i)
    (hs : ∀ k ∈ I, ∀ i ∉ P, k i=z i) :
    I.card ≤ ∏ i : (↑P : Type _), Fintype.card (J i.val) := by
  classical
  let f (k : ∀ i,J i) : ∀ i : (↑P : Type _), J i.val := fun i => k i.val
  have hc : I.card ≤ (Finset.univ : Finset (∀ i : (↑P : Type _), J i.val)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk; exact Finset.mem_univ _
    · intro k hk l hl he
      funext i
      by_cases hi : i∈P
      · exact congrFun he ⟨i,hi⟩
      · rw [hs k hk i hi,hs l hl i hi]
  simpa [Fintype.card_pi] using hc

/-- The fixed-conductor estimate now needs only a prefix containing every
active basis label, with alphabet-product cardinality at most its modulus. -/
theorem conductor_fiber_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (I : Finset (∀ i,J i)) (m : (∀ i,J i) → ℕ) (P : ℕ → Finset ι) (z : ∀ i,J i)
    (hs : ∀ k ∈ I, ∀ i ∉ P (m k), k i=z i)
    (hpos : ∀ j ∈ I, 0 < m j)
    (hp : ∀ k, 0 < k → (∏ i : (↑(P k) : Type _), Fintype.card (J i.val)) ≤ k)
    (k : ℕ) : (I.filter (fun j => m j=k)).card ≤ k := by
  classical
  by_cases hk : k=0
  · subst k
    have he : I.filter (fun j => m j=0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hI,hm⟩ := Finset.mem_filter.mp hj
      exact (hpos j hI).ne' hm
    simp [he]
  · apply le_trans (prefix_indices_card (I.filter (fun j => m j=k)) (P k) z ?_) (hp k (Nat.pos_of_ne_zero hk))
    intro j hj i hi
    obtain ⟨hj',he⟩ := Finset.mem_filter.mp hj
    exact hs j hj' i (by simpa [he] using hi)

/-- General conductor count, using an injection of every fixed-conductor fiber
into `Fin m`. A basis with a unit-group alphabet can use the sharper totient
bound, but this weaker inequality already gives the v10 exponent. -/
theorem spectral_count {J : Type*} [DecidableEq J] (I : Finset J)
    (m : J → ℕ) (N : ℕ) (hm : ∀ j ∈ I, 1 ≤ m j ∧ m j ≤ N)
    (hf : ∀ k : ℕ, (I.filter (fun j => m j = k)).card ≤ k) : I.card ≤ N*N := by
  classical
  have hcard : I.card = ∑ k ∈ Finset.Icc 1 N, (I.filter (fun j => m j = k)).card := by
    have h := Finset.sum_fiberwise_eq_sum_filter I (Finset.Icc 1 N) m (fun _ => (1:ℕ))
    have he : I.filter (fun j => m j ∈ Finset.Icc 1 N) = I := by
      apply Finset.filter_eq_self.mpr
      intro j hj
      exact Finset.mem_Icc.mpr (hm j hj)
    rw [he] at h
    simpa using h.symm
  rw [hcard]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 N, k := Finset.sum_le_sum fun k _ => hf k
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, N := Finset.sum_le_sum fun k hk => (Finset.mem_Icc.mp hk).2
    _ = _ := by simp

/-- Turn the finite count into the analytic e^(2D) estimate. -/
theorem spectral_count_exp {J : Type*} [DecidableEq J] (I : Finset J)
    (m : J → ℕ) (D : ℝ) (hm : ∀ j ∈ I, 1 ≤ m j ∧ Real.log (m j:ℝ) ≤ D)
    (hf : ∀ k : ℕ, (I.filter (fun j => m j = k)).card ≤ k) :
    (I.card:ℝ) ≤ Real.exp (2*D) := by
  let N := ⌊Real.exp D⌋₊
  have hN : (N:ℝ) ≤ Real.exp D := Nat.floor_le (Real.exp_pos _).le
  have hbound : ∀ j ∈ I, 1 ≤ m j ∧ m j ≤ N := by
    intro j hj
    obtain ⟨hp,hl⟩ := hm j hj
    refine ⟨hp, Nat.le_floor ?_⟩
    have hpos : 0 < (m j:ℝ) := by exact_mod_cast (show 0 < m j by omega)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hl
  have hc : (I.card:ℝ) ≤ (N:ℝ)*(N:ℝ) := by exact_mod_cast spectral_count I m N hbound hf
  calc
    _ ≤ (N:ℝ)*(N:ℝ) := hc
    _ ≤ Real.exp D * Real.exp D := mul_le_mul hN hN (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A coefficient estimate for any modulus-one complex basis. -/
theorem coeff_norm_le {Ω : Type*} (s : Finset Ω) (μ f : Ω → ℝ) (χ : Ω → ℂ)
    (hμ : ∀ x ∈ s, 0 ≤ μ x) (hχ : ∀ x ∈ s, ‖χ x‖ ≤ 1) :
    ‖∑ x ∈ s, (μ x:ℂ)*(f x:ℂ)*star (χ x)‖ ≤ ∑ x ∈ s, μ x * |f x| := by
  calc
    _ ≤ ∑ x ∈ s, ‖(μ x:ℂ)*(f x:ℂ)*star (χ x)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_star]
      rw [abs_of_nonneg (hμ x hx)]
      exact mul_le_of_le_one_right (mul_nonneg (hμ x hx) (abs_nonneg _)) (hχ x hx)

/-- If P≤F≤1 and the mean gap is at most ε, the mean absolute value of P is
at most 1+ε. This supplies the uniform coefficient bound of the arithmetic
Fourier transfer, without an L² assumption on the one-sided polynomial. -/
theorem mean_abs_minorant {Ω : Type*} (s : Finset Ω) (μ F P : Ω → ℝ) (ε : ℝ)
    (hμ : ∀ x ∈ s, 0 ≤ μ x) (hn : (∑ x ∈ s, μ x)=1)
    (hF : ∀ x ∈ s, 0 ≤ F x ∧ F x ≤ 1)
    (hP : ∀ x ∈ s, P x ≤ F x)
    (herr : (∑ x ∈ s, μ x*(F x-P x)) ≤ ε) :
    (∑ x ∈ s, μ x*|P x|) ≤ 1+ε := by
  calc
    _ ≤ ∑ x ∈ s, μ x*(F x+(F x-P x)) := by
      apply Finset.sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hμ x hx)
      rcases le_total 0 (P x) with h | h
      · rw [abs_of_nonneg h]; linarith [hP x hx]
      · rw [abs_of_nonpos h]; linarith [(hF x hx).1]
    _ = (∑ x ∈ s, μ x*F x)+(∑ x ∈ s, μ x*(F x-P x)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 1+ε := by
      apply add_le_add _ herr
      rw [← hn]
      exact Finset.sum_le_sum fun x hx => mul_le_of_le_one_right (hμ x hx) (hF x hx).2

theorem spectral_l1_exp {J : Type*} [DecidableEq J] (I : Finset J) (m : J → ℕ)
    (D : ℝ) (c : J → ℂ)
    (hm : ∀ j ∈ I, 1 ≤ m j ∧ Real.log (m j:ℝ) ≤ D)
    (hf : ∀ k : ℕ, (I.filter (fun j => m j = k)).card ≤ k)
    (hc : ∀ j ∈ I, ‖c j‖ ≤ 2) :
    (∑ j ∈ I, ‖c j‖) ≤ 2*Real.exp (2*D) := by
  calc
    _ ≤ ∑ _j ∈ I, (2:ℝ) := Finset.sum_le_sum hc
    _ = 2*(I.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (spectral_count_exp I m D hm hf) (by norm_num)

end
end WeightedCRT
