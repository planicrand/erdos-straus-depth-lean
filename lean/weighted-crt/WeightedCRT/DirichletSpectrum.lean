import WeightedCRT.CRTDecoder
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Count characters by their *primitive* conductor, not by a change of
basis preserving digit supports. Use actual Dirichlet orthogonality. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
variable {N : ℕ} [NeZero N]

/-- Every fixed-conductor fiber is the image of a subset of level-m
characters under changeLevel. In particular its size is at most phi(m). -/
theorem dirichlet_fiber_card (I : Finset (DirichletCharacter ℂ N)) (m : ℕ) :
    (I.filter (fun χ => χ.conductor = m)).card ≤ m.totient := by
  classical
  by_cases hm : m ∣ N
  · have hm0 : m ≠ 0 := by
      intro h; subst m
      exact NeZero.ne N (Nat.eq_zero_of_zero_dvd hm)
    letI : NeZero m := ⟨hm0⟩
    let J := (Finset.univ : Finset (DirichletCharacter ℂ m)).image (DirichletCharacter.changeLevel hm)
    have hsub : I.filter (fun χ => χ.conductor = m) ⊆ J := by
      intro χ hχ
      have hc := (Finset.mem_filter.mp hχ).2
      have hfac : χ.FactorsThrough m := hc ▸ χ.factorsThrough_conductor
      obtain ⟨hd, ψ, hψ⟩ := hfac
      exact Finset.mem_image.mpr ⟨ψ, Finset.mem_univ _, hψ.symm⟩
    calc
      _ ≤ J.card := Finset.card_le_card hsub
      _ ≤ Fintype.card (DirichletCharacter ℂ m) := by
        simpa [J] using (Finset.card_image_le (s := (Finset.univ : Finset (DirichletCharacter ℂ m))) (f := DirichletCharacter.changeLevel hm))
      _ = m.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  · have hz : I.filter (fun χ => χ.conductor = m) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro χ hχ
      exact hm ((Finset.mem_filter.mp hχ).2 ▸ χ.conductor_dvd_level)
    simp [hz]

/-- All actual conductors are positive, including the principal one. -/
def conductorBall (N : ℕ) (d : ℝ) : Finset (DirichletCharacter ℂ N) :=
  by
    classical
    exact Finset.univ.filter (fun χ => Real.log (χ.conductor : ℝ) ≤ d)

theorem conductorBall_card (d : ℝ) : ((conductorBall N d).card : ℝ) ≤ Real.exp (2*d) := by
  classical
  apply spectral_count_exp (conductorBall N d) (fun χ => χ.conductor) d
  · intro χ hχ
    exact ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, (Finset.mem_filter.mp hχ).2⟩
  · intro m
    exact (dirichlet_fiber_card (conductorBall N d) m).trans (Nat.totient_le m)

@[simp] theorem unitCharacter_apply (χ : DirichletCharacter ℂ N) (x : (ZMod N)ˣ) :
    unitCharacter χ x = χ (x : ZMod N) := MulChar.coe_toUnitHom χ x

theorem unitCharacter_norm (χ : DirichletCharacter ℂ N) (x : (ZMod N)ˣ) :
    ‖unitCharacter χ x‖ = 1 := by
  let k := Fintype.card ((ZMod N)ˣ)
  have hk : k ≠ 0 := Fintype.card_ne_zero
  have hp : (unitCharacter χ x)^k = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hn := congrArg norm hp
  simp only [norm_pow, norm_one] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).mp hn

theorem unitCharacter_star (χ : DirichletCharacter ℂ N) (x : (ZMod N)ˣ) :
    star (unitCharacter χ x) = unitCharacter χ x⁻¹ := by
  have h0 : unitCharacter χ x ≠ 0 := by
    intro h; simpa [h] using unitCharacter_norm χ x
  have hmul : unitCharacter χ x * unitCharacter χ x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc
    _ = (unitCharacter χ x)⁻¹ := (Complex.inv_eq_conj (unitCharacter_norm χ x)).symm
    _ = (unitCharacter χ x)⁻¹ * 1 := by simp
    _ = _ := by rw [← hmul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- Normalized coefficients on the uniform unit group. -/
def dirichletCoeff (f : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) : ℂ :=
  charSum f (unitCharacter χ) / (N.totient : ℂ)

theorem dirichlet_inversion (f : (ZMod N)ˣ → ℂ) (x : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, dirichletCoeff f χ * unitCharacter χ x) = f x := by
  classical
  have ht : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  have horth (y : (ZMod N)ˣ) :
      (∑ χ : DirichletCharacter ℂ N, star (unitCharacter χ y) * unitCharacter χ x) =
        if y=x then (N.totient:ℂ) else 0 := by
    simp_rw [unitCharacter_star, ← map_mul, unitCharacter_apply]
    rw [DirichletCharacter.sum_characters_eq]
    have he : ((↑(y⁻¹*x) : ZMod N) = 1) ↔ y=x := by
      constructor
      · intro h
        have h' : y⁻¹*x = 1 := Units.ext (by simpa using h)
        calc
          y = y*1 := by simp
          _ = y*(y⁻¹*x) := by rw [h']
          _ = x := by simp [← mul_assoc]
      · rintro rfl; simp
    by_cases h : y=x
    · rw [if_pos (he.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (he.mp h')), if_neg h]
  calc
    _ = (∑ χ : DirichletCharacter ℂ N, ∑ y : (ZMod N)ˣ,
        f y * (star (unitCharacter χ y) * unitCharacter χ x)) / (N.totient : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro χ _
      rw [dirichletCoeff, charSum, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ y : (ZMod N)ˣ, f y * (∑ χ : DirichletCharacter ℂ N,
        star (unitCharacter χ y) * unitCharacter χ x)) / (N.totient:ℂ) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = f x := by
      simp_rw [horth, mul_ite, mul_zero]
      simp [ht]

/-- On a decoded low-cost function all characters outside the conductor ball vanish. -/
theorem DigitLayout.dirichlet_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : DigitLayout ι) (hfit : D.Fits N) (d : ℝ) (f : (∀ i, D.Alphabet i) → ℝ)
    (hf : f ∈ supportSpace D.weight d) (x : (ZMod N)ˣ) :
    (∑ χ ∈ conductorBall N d,
       dirichletCoeff (fun y => (f (D.decode hfit y):ℂ)) χ * unitCharacter χ x) =
        (f (D.decode hfit x):ℂ) := by
  classical
  rw [← dirichlet_inversion (fun y => (f (D.decode hfit y):ℂ)) x]
  unfold conductorBall
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro χ _ hχ
  have hlarge : d < Real.log (χ.conductor:ℝ) := by
    simpa [Finset.mem_filter] using hχ
  rw [dirichletCoeff, D.decoded_dirichlet_support hfit d f hf χ hlarge, zero_div, zero_mul]

/-- Mean absolute value is with respect to the actual unit-group measure. -/
def unitMeanAbs (f : (ZMod N)ˣ → ℝ) : ℝ :=
  (∑ x, |f x|) / (N.totient : ℝ)

theorem dirichletCoeff_norm_le (f : (ZMod N)ˣ → ℝ) (χ : DirichletCharacter ℂ N) :
    ‖dirichletCoeff (fun x => (f x : ℂ)) χ‖ ≤ unitMeanAbs f := by
  have ht : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold dirichletCoeff unitMeanAbs charSum
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ ht.le
  calc
    _ ≤ ∑ x, ‖(f x : ℂ) * star (unitCharacter χ x)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, unitCharacter_norm, mul_one]

/-- The sharper complex-character l1 bound, no digit-basis sup-norm penalty. -/
theorem dirichlet_l1_budget (f : (ZMod N)ˣ → ℝ) (d : ℝ) (hf : unitMeanAbs f ≤ 2) :
    (∑ χ ∈ conductorBall N d, ‖dirichletCoeff (fun x => (f x : ℂ)) χ‖) ≤ 2*Real.exp (2*d) := by
  calc
    _ ≤ ∑ _χ ∈ conductorBall N d, (2:ℝ) := Finset.sum_le_sum (fun χ _ => (dirichletCoeff_norm_le f χ).trans hf)
    _ = 2*((conductorBall N d).card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (conductorBall_card (N := N) d) (by norm_num)

/-- Complete algebraic transfer statement for a decoded minorant. The
only measure hypothesis is its mean absolute value on the unit group. -/
theorem DigitLayout.dirichlet_transfer_ready {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : DigitLayout ι) (hfit : D.Fits N) (d : ℝ) (f : (∀ i,D.Alphabet i) → ℝ)
    (hf : f ∈ supportSpace D.weight d) (habs : unitMeanAbs (fun x => f (D.decode hfit x)) ≤ 2) :
    (∀ x : (ZMod N)ˣ, (∑ χ ∈ conductorBall N d,
        dirichletCoeff (fun y => (f (D.decode hfit y):ℂ)) χ * unitCharacter χ x) =
        (f (D.decode hfit x):ℂ)) ∧
    ((conductorBall N d).card:ℝ) ≤ Real.exp (2*d) ∧
    (∑ χ ∈ conductorBall N d,
        ‖dirichletCoeff (fun y => (f (D.decode hfit y):ℂ)) χ‖) ≤ 2*Real.exp (2*d) :=
  ⟨D.dirichlet_expansion hfit d f hf, conductorBall_card d, dirichlet_l1_budget _ d habs⟩

end
end WeightedCRT
