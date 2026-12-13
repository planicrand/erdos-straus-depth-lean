import QuarterBarrier.Manuscript.SpectralProof
import QuarterBarrier.Manuscript.CRTProof

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem star_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem cast_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private theorem unit_sum_orth {n : ℕ} [NeZero n] (χ ψ : DirichletCharacter ℂ n) :
    (∑ x : (ZMod n)ˣ, χ x.val * star (ψ x.val)) =
      if χ = ψ then (Fintype.card (ZMod n)ˣ : ℂ) else 0 := by
  classical
  have he (x : (ZMod n)ˣ) :
      χ x.val * star (ψ x.val) = (χ * ψ⁻¹) x.val := by
    rw [MulChar.star_apply', MulChar.mul_apply]
  simp_rw [he]
  by_cases h : χ = ψ
  · subst ψ
    simp only [mul_inv_cancel, MulChar.one_apply_coe, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, if_true]
  · rw [if_neg h]
    let η := χ * ψ⁻¹
    have hη : η ≠ 1 := fun he => h (mul_inv_eq_one.mp he)
    obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hη
    apply eq_zero_of_mul_eq_self_left hu
    change η u.val * (∑ x : (ZMod n)ˣ, η x.val) = _
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun x _ => ?_)).trans
      (Equiv.sum_comp (Equiv.mulLeft u) (fun x : (ZMod n)ˣ => η x.val))
    change η u.val * η x.val = η ((u*x).val)
    rw [Units.val_mul, map_mul]

private theorem units_kernel {n : ℕ} [NeZero n] (x y : (ZMod n)ˣ) :
    (∑ χ : DirichletCharacter ℂ n, χ x.val * star (χ y.val)) =
      if x = y then (Fintype.card (ZMod n)ˣ : ℂ) else 0 := by
  classical
  rw [ZMod.card_units_eq_totient n]
  have he (χ : DirichletCharacter ℂ n) :
      χ x.val * star (χ y.val) = χ (y.val⁻¹) * χ x.val := by
    rw [← unit_char_inverse_conj, ← ZMod.inv_coe_unit, mul_comm]
  simp_rw [he]
  simpa [Units.val_inj, eq_comm] using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit x.val)

private def fiberPhase {B : ℕ} (χ : FiberChar B) (x : FiberPoint B) : ℂ :=
  ∏ q : Pick B, χ q (x q).val

private def fiberTransform {B : ℕ} (f : FiberPoint B → ℂ) (χ : FiberChar B) : ℂ :=
  ∑ x, (weight x : ℂ) * f x * star (fiberPhase χ x)

private theorem product_weight {B : ℕ} (x : FiberPoint B) :
    weight x = ∏ q : Pick B, weight (x q) := by
  simp [weight,Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

private theorem phase_kernel {B : ℕ} (x y : FiberPoint B) :
    (∑ χ : FiberChar B, fiberPhase χ x * star (fiberPhase χ y)) =
      if x = y then (Fintype.card (FiberPoint B) : ℂ) else 0 := by
  classical
  unfold fiberPhase
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q (χ : DirichletCharacter ℂ q.val) =>
    χ (x q).val * star (χ (y q).val))]
  simp_rw [units_kernel]
  by_cases h : x = y
  · subst y
    simp [Fintype.card_pi, Nat.cast_prod]
  · obtain ⟨q,hq⟩ : ∃ q, x q ≠ y q := by
      by_contra! h'
      exact h (funext h')
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq), if_neg h]

private theorem phase_orth {B : ℕ} (χ ψ : FiberChar B) :
    (∑ x : FiberPoint B, (weight x : ℂ) * fiberPhase χ x * star (fiberPhase ψ x)) =
      if χ = ψ then 1 else 0 := by
  classical
  have he (x : FiberPoint B) : (weight x : ℂ) * fiberPhase χ x * star (fiberPhase ψ x) =
      ∏ q : Pick B, (weight (x q) : ℂ) * χ q (x q).val * star (ψ q (x q).val) := by
    rw [product_weight,Complex.ofReal_prod]
    simp [fiberPhase,star_prod,Finset.prod_mul_distrib]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun q (x : FiberUnit q) =>
    (weight x : ℂ) * χ q x.val * star (ψ q x.val))]
  have hh (q : Pick B) :
      (∑ x : FiberUnit q, (weight x : ℂ) * χ q x.val * star (ψ q x.val)) = if χ q = ψ q then 1 else 0 := by
    calc
      _ = (Fintype.card (FiberUnit q) : ℂ)⁻¹ * (∑ x : FiberUnit q, χ q x.val * star (ψ q x.val)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by
          rw [weight, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc])
      _ = _ := by
        rw [unit_sum_orth]
        split_ifs
        · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        · rw [mul_zero]
  simp_rw [hh]
  by_cases h : χ = ψ
  · subst ψ
    simp
  · obtain ⟨q,hq⟩ : ∃ q, χ q ≠ ψ q := by
      by_contra! h'
      exact h (funext h')
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq]), if_neg h]

private theorem transform_synthesis {B : ℕ} (a : FiberChar B → ℂ) (ψ : FiberChar B) :
    fiberTransform (fun x => ∑ χ : FiberChar B, a χ * fiberPhase χ x) ψ = a ψ := by
  unfold fiberTransform
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (χ : FiberChar B) (x : FiberPoint B) :
      (weight x : ℂ) * (a χ * fiberPhase χ x) * star (fiberPhase ψ x) =
      a χ * ((weight x : ℂ) * fiberPhase χ x * star (fiberPhase ψ x)) := by ring
  simp_rw [he, ← Finset.mul_sum, phase_orth]
  rw [Finset.sum_eq_single ψ]
  · simp
  · intro χ _ hχ
    simp [hχ]
  · simp

private theorem finite_parseval {X J : Type*} [Fintype X] [Nonempty X] [Fintype J]
    (phase : J → X → ℂ) (hk : ∀ x y, (∑ χ, phase χ x * star (phase χ y)) =
      if x = y then (Fintype.card X : ℂ) else 0) (f : X → ℂ) :
    ∑ χ, ‖∑ x, (weight x : ℂ) * f x * star (phase χ x)‖^2 =
      avg (fun x => ‖f x‖^2) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, cast_norm_sq]
  unfold avg integral
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, cast_norm_sq, star_sum, star_mul', star_star,
    star_real]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  have he (χ : J) (y : X) :
      ((weight x : ℂ) * f x * star (phase χ x)) *
          ((weight y : ℂ) * star (f y) * phase χ y) =
        ((weight x : ℂ) * f x * ((weight y : ℂ) * star (f y))) *
          (phase χ y * star (phase χ x)) := by ring
  simp_rw [he, ← Finset.mul_sum, hk]
  rw [Finset.sum_eq_single x]
  · have hW : (weight x : ℂ) * (Fintype.card (X) : ℂ) = 1 := by
      rw [weight, Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simp only [if_true]
    calc
      _ = (weight x : ℂ) * (f x * star (f x)) *
        ((weight x : ℂ) * (Fintype.card (X) : ℂ)) := by ring
      _ = _ := by rw [hW,mul_one]
  · intro y _ hy
    simp [hy]
  · simp

private theorem phase_parseval {B : ℕ} (f : FiberPoint B → ℂ) :
    ∑ χ, ‖fiberTransform f χ‖^2 = avg (fun x => ‖f x‖^2) :=
  finite_parseval fiberPhase (by intro x y; by_cases h : x = y <;> simpa [h] using phase_kernel x y) f

private theorem fiberCoefficient_eq {B : ℕ} (f : FiberPoint B → ℝ) (χ : FiberChar B) :
    fiberCoefficient f χ = fiberTransform (fun x => (f x : ℂ)) χ := rfl

private theorem phase_inv {B : ℕ} (χ : FiberChar B) (x : FiberPoint B) :
    fiberPhase χ⁻¹ x = star (fiberPhase χ x) := by
  simp only [fiberPhase, star_prod, Pi.inv_apply, MulChar.star_apply']

private theorem cost_inv {B : ℕ} (χ : FiberChar B) : fiberCost χ⁻¹ = fiberCost χ := by
  simp [fiberCost]

private theorem coefficient_inv {B : ℕ} (f : FiberPoint B → ℝ) (χ : FiberChar B) :
    fiberCoefficient f χ⁻¹ = star (fiberCoefficient f χ) := by
  simp only [fiberCoefficient_eq, fiberTransform, phase_inv, star_star, star_sum, star_mul',
    star_real]

private theorem coefficient_error {B : ℕ} (P f : FiberPoint B → ℝ) :
    avg (fun x => (P x - f x)^2) = ∑ χ, ‖fiberCoefficient P χ - fiberCoefficient f χ‖^2 := by
  have he (χ : FiberChar B) : fiberTransform (fun x => ((P x - f x : ℝ) : ℂ)) χ =
      fiberCoefficient P χ - fiberCoefficient f χ := by
    simp_rw [fiberCoefficient_eq, fiberTransform, Complex.ofReal_sub, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
  have hs := phase_parseval (fun x => ((P x - f x : ℝ) : ℂ))
  simpa only [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hs.symm

/-- Finite Fourier truncation with the genuine fiber coefficients and conductor;
the minimizer is real because the budget is invariant under inversion. -/
theorem fiber_truncation {B : ℕ} (f : FiberPoint B → ℝ) (D : ℝ) :
    IsLeast {e : ℝ | ∃ P : FiberPoint B → ℝ,
      (∀ χ, fiberCoefficient P χ ≠ 0 → fiberCost χ ≤ D) ∧
      e = avg (fun x => (P x-f x)^2)}
      (∑ χ : FiberChar B, if D < fiberCost χ then ‖fiberCoefficient f χ‖^2 else 0) := by
  classical
  let a (χ : FiberChar B) := if fiberCost χ ≤ D then fiberCoefficient f χ else 0
  have ha (χ : FiberChar B) : a χ⁻¹ = star (a χ) := by
    by_cases hc : fiberCost χ ≤ D <;> simp [a,cost_inv,coefficient_inv,hc]
  let F (x : FiberPoint B) : ℂ := ∑ χ : FiberChar B, a χ * fiberPhase χ x
  have hF (x : FiberPoint B) : star (F x) = F x := by
    unfold F
    simp only [star_sum, star_mul', ← ha, ← phase_inv]
    exact Equiv.sum_comp (Equiv.inv (FiberChar B)) (fun χ => a χ * fiberPhase χ x)
  let P (x : FiberPoint B) := (F x).re
  have hP (x : FiberPoint B) : (P x : ℂ) = F x := Complex.conj_eq_iff_re.mp (hF x)
  have hp (χ : FiberChar B) : fiberCoefficient P χ = a χ := by
    rw [fiberCoefficient_eq, show (fun x => (P x : ℂ)) = F from funext hP]
    exact transform_synthesis a χ
  constructor
  · refine ⟨P, fun χ h => ?_, ?_⟩
    · by_contra! hD
      exact h (by simp [hp,a,not_le_of_gt hD])
    · rw [coefficient_error]
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hD : D < fiberCost χ
      · simp [hp,a,hD,not_le_of_gt hD,norm_neg]
      · simp [hp,a,hD,le_of_not_gt hD]
  · rintro e ⟨Q,hQ,rfl⟩
    rw [coefficient_error]
    apply Finset.sum_le_sum
    intro χ _
    by_cases hD : D < fiberCost χ
    · have hq : fiberCoefficient Q χ = 0 := by
        by_contra h
        exact (not_le_of_gt hD) (hQ χ h)
      simp [hD,hq,norm_neg]
    · simpa [hD] using sq_nonneg ‖fiberCoefficient Q χ - fiberCoefficient f χ‖

private def localGood (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B) (x : FiberUnit q) : ℝ :=
  if actualBad δ B z q x then 0 else 1

private def localGoodCoeff (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B)
    (χ : DirichletCharacter ℂ q.val) : ℂ :=
  ∑ x : FiberUnit q, (weight x : ℂ) * (localGood δ z q x : ℂ) * star (χ x.val)

private theorem good_mean (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B) :
    avg (localGood δ z q) = 1 - fiberP δ B z q := by
  change _ = 1 - narrowProb δ B q.val z
  rw [← local_probability_eq_narrow]
  unfold avg integral localProb localGood
  rw [← weight_total (A := FiberUnit q), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp [weight_total])

private theorem localGood_sq (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B) (x : FiberUnit q) :
    (localGood δ z q x)^2 = localGood δ z q x := by
  unfold localGood
  split_ifs <;> norm_num

private theorem local_energy (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B) :
    (∑ χ : DirichletCharacter ℂ q.val, ‖localGoodCoeff δ z q χ‖^2) = 1 - fiberP δ B z q := by
  rw [← good_mean]
  simpa only [localGoodCoeff,Complex.norm_real,Real.norm_eq_abs,sq_abs,localGood_sq] using
    finite_parseval (J := DirichletCharacter ℂ q.val) (fun χ (x : FiberUnit q) => χ x.val)
      (by intro x y; by_cases h : x = y <;> simpa [h] using units_kernel x y)
      (fun x => (localGood δ z q x : ℂ))

private theorem local_principal (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B) :
    localGoodCoeff δ z q 1 = ((1 - fiberP δ B z q : ℝ) : ℂ) := by
  rw [← good_mean]
  simp [localGoodCoeff, avg, integral, Complex.ofReal_sum, Complex.ofReal_mul,
    MulChar.one_apply_coe]

private def localNormalizedEnergy (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B)
    (χ : DirichletCharacter ℂ q.val) : ℝ :=
  ‖localGoodCoeff δ z q χ‖^2 / (1 - fiberP δ B z q)

private theorem local_normalized_law (δ : ℝ) {B : ℕ} (z : ℕ) (q : Pick B)
    (hq : fiberP δ B z q < 1) (b : Bool) :
    (∑ χ : DirichletCharacter ℂ q.val, if decide (χ ≠ 1) = b then
      localNormalizedEnergy δ z q χ else 0) = if b then fiberP δ B z q else 1 - fiberP δ B z q := by
  classical
  let p := fiberP δ B z q
  let V := localNormalizedEnergy δ z q
  have hq' : 1-p ≠ 0 := by dsimp [p]; linarith
  have htotal : ∑ χ, V χ = 1 := by
    unfold V localNormalizedEnergy
    rw [← Finset.sum_div, local_energy, div_self hq']
  have hprinc : V 1 = 1-p := by
    unfold V localNormalizedEnergy
    rw [local_principal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact pow_two (1-p) ▸ mul_div_cancel_right₀ (1-p) hq'
  have hs : (∑ χ, if χ = (1 : DirichletCharacter ℂ q.val) then V χ else 0) = 1-p := by
    simpa using hprinc
  cases b
  · simpa [decide_eq_false_iff_not,V,p] using hs
  · have hc := Finset.sum_add_distrib (s := (Finset.univ : Finset (DirichletCharacter ℂ q.val)))
        (f := fun χ => if χ = 1 then V χ else 0) (g := fun χ => if χ ≠ 1 then V χ else 0)
    have hh : (∑ χ, ((if χ = 1 then V χ else 0) + (if χ ≠ 1 then V χ else 0))) = 1 := by
      rw [← htotal]
      exact Finset.sum_congr rfl (fun χ _ => by by_cases h : χ = 1 <;> simp [h])
    rw [hc,hs] at hh
    simp only [decide_eq_true_eq, ite_true]
    change (∑ χ, if χ ≠ 1 then V χ else 0) = p
    linarith

private theorem tensor_good (δ : ℝ) (B z : ℕ) (x : FiberPoint B) :
    fiberF δ B z x = ∏ q : Pick B, localGood δ z q (x q) := by
  simp [fiberF,localGood,actualBad]

private theorem tensor_coeff (δ : ℝ) (B z : ℕ) (χ : FiberChar B) :
    fiberCoefficient (fiberF δ B z) χ = ∏ q : Pick B, localGoodCoeff δ z q (χ q) := by
  unfold fiberCoefficient localGoodCoeff
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [tensor_good,product_weight,Complex.ofReal_prod,Complex.ofReal_prod,star_prod]
  simp only [Finset.prod_mul_distrib]

private theorem tensor_energy (δ : ℝ) (B z : ℕ) :
    avg (fun x => (fiberF δ B z x)^2) = ∏ q : Pick B, (1 - fiberP δ B z q) := by
  unfold avg integral
  conv_rhs => enter [2,q]; rw [← good_mean]
  simp only [avg,integral]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [tensor_good, product_weight, ← Finset.prod_pow]
  simp [localGood_sq, Finset.prod_mul_distrib]

private theorem fiber_error_eq_tail_power (δ : ℝ) (B z : ℕ) (D : ℝ)
    (hq : ∀ q : Pick B, fiberP δ B z q < 1) :
    bestFiberError δ B z D =
      (∑ χ : FiberChar B, if D < fiberCost χ then ‖fiberCoefficient (fiberF δ B z) χ‖^2 else 0) /
        avg (fun x => (fiberF δ B z x)^2) := by
  let W := avg (fun x => (fiberF δ B z x)^2)
  have hW : 0 < W := by
    dsimp [W]
    rw [tensor_energy]
    exact Finset.prod_pos (fun q _ => sub_pos.mpr (hq q))
  let T := ∑ χ : FiberChar B, if D < fiberCost χ then ‖fiberCoefficient (fiberF δ B z) χ‖^2 else 0
  have hT := fiber_truncation (fiberF δ B z) D
  change IsLeast _ T at hT
  unfold bestFiberError
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨P,hP,he⟩ := hT.1
    exact ⟨P,hP,congrArg (fun x => x/W) he⟩
  · rintro e ⟨P,hP,rfl⟩
    apply div_le_div_of_nonneg_right _ hW.le
    exact hT.2 ⟨P,hP,rfl⟩

/-- The exact Bernoulli Fourier-tail law for every actual fiber of positive
mass, with its full character system, not an abstract tensor proxy. -/
theorem exact_fiber_spectral_law (δ : ℝ) (B z : ℕ) (D : ℝ)
    (hq : ∀ q : Pick B, fiberP δ B z q < 1) :
    bestFiberError δ B z D = bernoulliTail (fiberP δ B z) (fiberLog B) D := by
  classical
  rw [fiber_error_eq_tail_power δ B z D hq, tensor_energy, Finset.sum_div]
  let c (q : Pick B) (χ : DirichletCharacter ℂ q.val) := decide (χ ≠ 1)
  let v := @localNormalizedEnergy δ B z
  have h := normalized_energy_tail c v (fiberP δ B z) (fiberLog B) D
    (fun q b => local_normalized_law δ z q (hq q) b)
  rw [← h]
  apply Finset.sum_congr rfl
  intro χ _
  have hc : fiberCost χ = ∑ q : Pick B, if c q (χ q) then fiberLog B q else 0 := by
    unfold fiberCost
    apply Finset.sum_congr rfl
    intro q _
    by_cases he : χ q = 1 <;> simp [c,he,fiberLog]
  rw [← hc]
  by_cases hD : D < fiberCost χ
  · simp only [hD,ite_true,tensor_coeff, norm_prod, ← Finset.prod_pow]
    rw [← Finset.prod_div_distrib]
    rfl
  · simp [hD]

private theorem negative_bernoulli_tail {I : Type*} [Fintype I]
    (p ℓ : I → ℝ) (D : ℝ) (hD : D < 0) (hℓ : ∀ i, 0 ≤ ℓ i) :
    bernoulliTail p ℓ D = 1 := by
  have hsum (y : I → Bool) : 0 ≤ ∑ i, (if y i then ℓ i else 0) := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact hℓ i
    · exact le_rfl
  unfold bernoulliTail
  simp_rw [if_pos (hD.trans_le (hsum _))]
  exact bernoulli_total p

/-- Budgets below zero have relative squared error one on every
positive-mass fiber. -/
theorem negative_fiber_budget (δ : ℝ) (B z : ℕ) (D : ℝ) (hD : D < 0)
    (hq : ∀ q : Pick B, fiberP δ B z q < 1) :
    bestFiberError δ B z D = 1 := by
  rw [exact_fiber_spectral_law δ B z D hq]
  apply negative_bernoulli_tail _ _ _ hD
  intro q
  unfold fiberLog logB
  have h := (selected_prime q.property).one_lt.le
  exact Real.log_nonneg (by exact_mod_cast h)

private theorem selected_log_window {B : ℕ} (hB : 2 ≤ B) (q : Pick B) :
    (3/4)*logB B ≤ fiberLog B q ∧ fiberLog B q ≤ logB B := by
  have hpos : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hqpos : (0:ℝ) < q.val := by exact_mod_cast (selected_prime q.property).pos
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hpos (3/4))
    (Finset.mem_filter.mp q.property).2.2.1
  rw [Real.log_rpow hpos] at hlo
  exact ⟨by simpa [fiberLog,logB,mul_comm] using hlo,
    Real.log_le_log hqpos (by exact_mod_cast selected_le q.property)⟩

private theorem fiberP_nonneg (δ : ℝ) (B z : ℕ) (q : Pick B) :
    0 ≤ fiberP δ B z q := by
  unfold fiberP narrowProb
  positivity

/-- The cubic hypothesis gives both spectral moment scales, with explicit
constants and no central-limit assumption. -/
theorem fiber_moment_scales (δ : ℝ) (B z : ℕ) (m M : ℝ)
    (hB : 2 ≤ B) (hp : ∀ q, fiberP δ B z q ≤ 1/2)
    (hm : m*(logB B)^3 ≤ ∑ q, fiberP δ B z q)
    (hM : (∑ q, fiberP δ B z q) ≤ M*(logB B)^3) :
    (m/2)*(logB B)^4 ≤ bernoulliMean (fiberP δ B z) (fiberLog B) ∧
    bernoulliMean (fiberP δ B z) (fiberLog B) ≤ M*(logB B)^4 ∧
    (m/8)*(logB B)^5 ≤ bernoulliVar (fiberP δ B z) (fiberLog B) ∧
    bernoulliVar (fiberP δ B z) (fiberLog B) ≤ M*(logB B)^5 := by
  let L := logB B
  let p := fiberP δ B z
  let ℓ := fiberLog B
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have hℓ (q : Pick B) : L/2 ≤ ℓ q ∧ ℓ q ≤ L := by
    have h := selected_log_window hB q
    change (3/4)*L ≤ ℓ q ∧ ℓ q ≤ L at h
    exact ⟨by linarith [h.1],h.2⟩
  have hpm (q : Pick B) : 0 ≤ p q := fiberP_nonneg δ B z q
  have hp1 (q : Pick B) : 1/2 ≤ 1-p q := by linarith [hp q]
  have hp2 (q : Pick B) : 1-p q ≤ 1 := by linarith [hpm q]
  have hl0 (q : Pick B) : 0 ≤ ℓ q := by linarith [(hℓ q).1]
  change m*L^3 ≤ ∑ q, p q at hm
  change (∑ q, p q) ≤ M*L^3 at hM
  refine ⟨?_,?_,?_,?_⟩
  · change (m/2)*L^4 ≤ ∑ q, ℓ q*p q
    calc
      _ = (L/2)*(m*L^3) := by ring
      _ ≤ (L/2)*(∑ q, p q) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hℓ q).1 (hpm q))
  · change (∑ q, ℓ q*p q) ≤ M*L^4
    calc
      _ ≤ ∑ q, L*p q :=
        Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hℓ q).2 (hpm q))
      _ = L*(∑ q, p q) := by rw [Finset.mul_sum]
      _ ≤ L*(M*L^3) := mul_le_mul_of_nonneg_left hM hL
      _ = _ := by ring
  · change (m/8)*L^5 ≤ ∑ q, (ℓ q)^2*p q*(1-p q)
    calc
      _ = ((L/2)^2/2)*(m*L^3) := by ring
      _ ≤ ((L/2)^2/2)*(∑ q, p q) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q _
        have hpow := pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) (hℓ q).1 2
        calc
          _ = (L/2)^2 * p q * (1/2) := by ring
          _ ≤ (ℓ q)^2 * p q * (1/2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hpm q)) (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hp1 q) (mul_nonneg (sq_nonneg _) (hpm q))
  · change (∑ q, (ℓ q)^2*p q*(1-p q)) ≤ M*L^5
    calc
      _ ≤ ∑ q, L^2*p q := by
        apply Finset.sum_le_sum
        intro q _
        have hpow := pow_le_pow_left₀ (hl0 q) (hℓ q).2 2
        calc
          _ ≤ (ℓ q)^2 * p q * 1 := mul_le_mul_of_nonneg_left (hp2 q) (mul_nonneg (sq_nonneg _) (hpm q))
          _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hpow (hpm q)
      _ = L^2*(∑ q, p q) := by rw [Finset.mul_sum]
      _ ≤ L^2*(M*L^3) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring

/-- First six conclusions of the spectral theorem for actual fibers. Only the
uniform Gaussian approximation is not asserted here. -/
theorem narrow_exact_spectral (δ : ℝ) (hN : NarrowParameters δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ,
      z.Coprime (outsideLevel B) →
      let p := fiberP δ B z
      let ℓ := fiberLog B
      let m := bernoulliMean p ℓ
      let v := bernoulliVar p ℓ
      (∀ D : ℝ, 0 ≤ D → bestFiberError δ B z D = bernoulliTail p ℓ D) ∧
      (∀ D : ℝ, D < 0 → bestFiberError δ B z D = 1) ∧
      c*(logB B)^4 ≤ m ∧ m ≤ C*(logB B)^4 ∧
      c*(logB B)^5 ≤ v ∧ v ≤ C*(logB B)^5 := by
  obtain ⟨hδ₀,hδ₁,a,M,ha,hM,B₀,hB₀⟩ := hN
  have hγ : 0 < 3/4-2*δ := by linarith
  have hlim : Tendsto (fun x : ℕ => M*(x:ℝ)^(2*δ-3/4)) atTop (nhds 0) := by
    rw [show 2*δ-3/4 = -(3/4-2*δ) by ring]
    simpa using ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul M
  have ht := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.mp ht
  refine ⟨a/8,M,by positivity,hM,max B₀ (max 2 K),?_⟩
  intro B hB z hz
  obtain ⟨hlo,hhi,hp⟩ := hB₀ B ((le_max_left _ _).trans hB) z hz
  have hB₂ : 2 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hK' : K ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hp₀ (q : Pick B) : fiberP δ B z q ≤ 1/2 :=
    (hp q.val q.property).trans (hK B hK').le
  have hp₁ (q : Pick B) : fiberP δ B z q < 1 :=
    (hp₀ q).trans_lt (by norm_num)
  have hlo' : a*(logB B)^3 ≤ ∑ q : Pick B, fiberP δ B z q := by
    unfold fiberP
    rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z)]
    exact hlo
  have hhi' : (∑ q : Pick B, fiberP δ B z q) ≤ M*(logB B)^3 := by
    unfold fiberP
    rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z)]
    exact hhi
  obtain ⟨hmL,hmU,hvL,hvU⟩ := fiber_moment_scales δ B z a M hB₂ hp₀ hlo' hhi'
  refine ⟨fun D _ => exact_fiber_spectral_law δ B z D hp₁,
    fun D hD => negative_fiber_budget δ B z D hD hp₁,?_,hmU,hvL,hvU⟩
  exact (mul_le_mul_of_nonneg_right (show a/8 ≤ a/2 by linarith)
    (by positivity : 0 ≤ (logB B)^4)).trans hmL

/-- Monotonicity of the actual optimal squared error, valid also when
the cutoff is negative. -/
theorem best_fiber_error_antitone (δ : ℝ) (B z : ℕ)
    (hq : ∀ q : Pick B, fiberP δ B z q < 1) :
    Antitone (bestFiberError δ B z) := by
  intro D E hDE
  rw [exact_fiber_spectral_law δ B z D hq, exact_fiber_spectral_law δ B z E hq]
  unfold bernoulliTail
  apply Finset.sum_le_sum
  intro y _
  have hW : 0 ≤ bernoulliWeight (fiberP δ B z) y := by
    unfold bernoulliWeight
    apply Finset.prod_nonneg
    intro q _
    split_ifs
    · exact fiberP_nonneg δ B z q
    · exact sub_nonneg.mpr (hq q).le
  split_ifs with he hd hd
  · rfl
  · exact False.elim (hd (hDE.trans_lt he))
  · exact hW
  · rfl

/-- Quantile bracketing does not require continuity or attainment of the
discrete optimal-error function. A lower slope for the comparison CDF and
a uniform error suffice. -/
theorem error_quantile_bracket (err cdf : ℝ → ℝ) (m s q ε η a : ℝ)
    (hanti : Antitone err) (hs : 0 < s) (hη : 0 < η) (ha : 0 < a)
    (hq : cdf q = 1-ε)
    (hbox : ∀ t, 0 ≤ t → t ≤ 1 →
      a*t ≤ cdf (q+t)-cdf q ∧ a*t ≤ cdf q - cdf (q-t))
    (hnear : 2*η/a ≤ 1)
    (herr : ∀ t, |err (m+s*t)-(1-cdf t)| ≤ η) :
    |sInf {D : ℝ | err D ≤ ε} - (m+s*q)| ≤ s*(2*η/a) := by
  let τ := 2*η/a
  let D₁ := m+s*(q-τ)
  let D₂ := m+s*(q+τ)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hE : a*τ = 2*η := by dsimp [τ]; rw [mul_comm a, div_mul_cancel₀ _ ha.ne']
  obtain ⟨h₁,h₂⟩ := hbox τ hτ.le hnear
  rw [hE,hq] at h₁ h₂
  have hD₁ : ε < err D₁ := by
    have h := (abs_le.mp (herr (q-τ))).1
    change -η ≤ err D₁ - (1-cdf (q-τ)) at h
    linarith
  have hD₂ : err D₂ ≤ ε := by
    have h := (abs_le.mp (herr (q+τ))).2
    change err D₂ - (1-cdf (q+τ)) ≤ η at h
    linarith
  let U : Set ℝ := {D | err D ≤ ε}
  have hbound (D : ℝ) (hD : D ∈ U) : D₁ ≤ D := by
    by_contra! he
    exact not_lt_of_ge ((hanti he.le).trans hD) hD₁
  have hL : D₁ ≤ sInf U := le_csInf ⟨D₂,hD₂⟩ hbound
  have hU : sInf U ≤ D₂ := csInf_le ⟨D₁,hbound⟩ hD₂
  change |sInf U - (m+s*q)| ≤ s*τ
  apply abs_le.mpr
  dsimp [D₁,D₂] at hL hU
  constructor <;> linarith

#print axioms best_fiber_error_antitone
#print axioms error_quantile_bracket
#print axioms fiber_moment_scales
#print axioms narrow_exact_spectral
#print axioms exact_fiber_spectral_law
#print axioms negative_fiber_budget
#print axioms fiber_truncation
#print axioms phase_parseval
#print axioms transform_synthesis
end
end QuarterBarrier.Manuscript
