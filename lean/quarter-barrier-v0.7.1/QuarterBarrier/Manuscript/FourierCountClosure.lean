import QuarterBarrier.Manuscript.ConductorProof

open scoped BigOperators

namespace QuarterBarrier.Manuscript

noncomputable section

/-- For a fixed conductor, the primitive antecedent embeds the fiber into the
characters of that conductor modulus. -/
theorem conductor_fiber_card_le (n : ℕ) [NeZero n] (f : ℕ) :
    ((Finset.univ : Finset (DirichletCharacter ℂ n)).filter
      (fun χ => χ.conductor = f)).card ≤ f := by
  classical
  let S := (Finset.univ : Finset (DirichletCharacter ℂ n)).filter
    (fun χ => χ.conductor = f)
  change S.card ≤ f
  by_cases hs : S.Nonempty
  · have hcond (x : S) : x.val.conductor = f :=
      (Finset.mem_filter.mp x.property).2
    obtain ⟨χ, hχ⟩ := hs
    let x : S := ⟨χ, hχ⟩
    have hd : f ∣ n := (hcond x) ▸ x.val.conductor_dvd_level
    letI : NeZero f := ⟨fun h => x.val.conductor_ne_zero ((hcond x).trans h)⟩
    let g (y : S) : DirichletCharacter ℂ f := (hcond y) ▸ y.val.primitiveCharacter
    have hg (y : S) : DirichletCharacter.changeLevel hd (g y) = y.val := by
      have transfer {m j : ℕ} (he : m = j) (hm : m ∣ n)
          (ψ : DirichletCharacter ℂ m) :
          DirichletCharacter.changeLevel (he ▸ hm) (he ▸ ψ) =
            DirichletCharacter.changeLevel hm ψ := by
        subst j
        rfl
      exact (transfer (hcond y) y.val.conductor_dvd_level y.val.primitiveCharacter).trans
        y.val.changeLevel_primitiveCharacter
    have inj : Function.Injective g := by
      intro y z he
      apply Subtype.ext
      rw [← hg y, ← hg z, he]
    have hc := Fintype.card_le_of_injective g inj
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hc
    exact hc.trans (Nat.totient_le f)
  · exact (Finset.not_nonempty_iff_eq_empty.mp hs).symm ▸ Nat.zero_le _

/-- Counting every positive level at most K with gross bound K per level
suffices for the quadratic packet-size estimate. -/
theorem conductor_packet_card_le (n : ℕ) [NeZero n] (K : ℕ) :
    ((Finset.univ : Finset (DirichletCharacter ℂ n)).filter
      (fun χ => χ.conductor ≤ K)).card ≤ K^2 := by
  classical
  let t := Finset.Icc (1 : ℕ) K
  let S := (Finset.univ : Finset (DirichletCharacter ℂ n)).filter
    (fun χ => χ.conductor ≤ K)
  change S.card ≤ K^2
  have hm : (S : Set (DirichletCharacter ℂ n)).MapsTo DirichletCharacter.conductor t := by
    intro χ hχ
    refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_filter.mp hχ).2⟩
    exact Nat.pos_of_ne_zero χ.conductor_ne_zero
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ j ∈ t, K := by
      apply Finset.sum_le_sum
      intro j hj
      apply le_trans (Finset.card_le_card ?_) ((conductor_fiber_card_le n j).trans
        (Finset.mem_Icc.mp hj).2)
      exact fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    _ = K^2 := by simp [t, Nat.card_Icc, pow_two]

/-- The normalized Fourier coefficient is dominated by the uniform mean absolute
value. No boundedness assumption on P is needed. -/
theorem coefficient_norm_le_avg_abs (B : ℕ) (P : G B → ℝ) (χ : GChar B) :
    ‖coefficient B P χ‖ ≤ avg (fun x => |P x|) := by
  have hunit (x : G B) : ‖χ (↑(x⁻¹) : RingResidue B)‖ = 1 := by
    rw [← MulChar.coe_toUnitHom]
    exact finite_unit_hom_norm χ.toUnitHom x⁻¹
  unfold coefficient unitFourier avg integral weight
  rw [norm_mul, norm_inv, Complex.norm_natCast, ZMod.card_units_eq_totient,
    ← Finset.mul_sum]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The full L¹ norm is at most the packet size times the average absolute value
of the original function. In particular, the sharp exponential exponent is 2D. -/
theorem fourier_norm_le_exp_two_mul_avg_abs {B : ℕ} {D : ℝ} {P : G B → ℝ}
    (hs : supportsCost B P D) :
    fourierNorm B P ≤ Real.exp (2*D) * avg (fun x => |P x|) := by
  classical
  let K := ⌊Real.exp D⌋₊
  let S := (Finset.univ : Finset (GChar B)).filter (fun χ => χ.conductor ≤ K)
  have hK : (K : ℝ) ≤ Real.exp D := Nat.floor_le (Real.exp_pos D).le
  have hz (χ : GChar B) (hχ : χ ∉ S) : coefficient B P χ = 0 := by
    by_contra h
    apply hχ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    have hc : 0 < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    simpa only [logConductor, Real.exp_log hc] using Real.exp_le_exp.mpr (hs χ h)
  have havg : 0 ≤ avg (fun x : G B => |P x|) := by
    unfold avg integral weight
    positivity
  have hcard : (S.card : ℝ) ≤ Real.exp (2*D) := by
    have hc : (S.card : ℝ) ≤ (K : ℝ)^2 := by exact_mod_cast conductor_packet_card_le (witnessLevel B) K
    rw [two_mul, Real.exp_add]
    exact hc.trans (by
      rw [pow_two]
      exact mul_le_mul hK hK (Nat.cast_nonneg _) (Real.exp_pos _).le)
  unfold fourierNorm
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun χ _ hχ => by rw [hz χ hχ, norm_zero])]
  calc
    _ ≤ ∑ _ ∈ S, avg (fun x : G B => |P x|) := by
      exact Finset.sum_le_sum fun χ _ => coefficient_norm_le_avg_abs B P χ
    _ = (S.card : ℝ) * avg (fun x : G B => |P x|) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard havg


/-- A bounded target and an average sandwich gap bound control both Fourier
norms, even though the lower approximant can take arbitrary negative values. -/
theorem sandwich_fourier_norm {B : ℕ} {D ξ : ℝ} {T lower upper : G B → ℝ}
    (hT : ∀ x, 0 ≤ T x ∧ T x ≤ 1)
    (hpt : ∀ x, lower x ≤ T x ∧ T x ≤ upper x)
    (hgap : avg (fun x => upper x - lower x) ≤ ξ)
    (hξ : ξ ≤ 1) (hlo : supportsCost B lower D) (hhi : supportsCost B upper D) :
    fourierNorm B lower ≤ 2 * Real.exp (2*D) ∧
      fourierNorm B upper ≤ 2 * Real.exp (2*D) := by
  have hbound (P : G B → ℝ) (hp : ∀ x, |P x| ≤ 1+(upper x-lower x)) :
      avg (fun x => |P x|) ≤ 2 := by
    have hmon : avg (fun x => |P x|) ≤ avg (fun x => 1+(upper x-lower x)) := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x) (weight_nonneg _)
    have heq : avg (fun x => 1+(upper x-lower x)) = 1 + avg (fun x => upper x-lower x) := by
      unfold avg integral
      simp only [mul_add,mul_one,Finset.sum_add_distrib,weight_total]
    rw [heq] at hmon
    linarith only [hmon,hgap,hξ]
  have hlow (x : G B) : |lower x| ≤ 1+(upper x-lower x) := by
    apply abs_le.mpr
    have h1 := hT x
    have h2 := hpt x
    constructor <;> linarith
  have hupp (x : G B) : |upper x| ≤ 1+(upper x-lower x) := by
    apply abs_le.mpr
    have h1 := hT x
    have h2 := hpt x
    constructor <;> linarith
  constructor
  · refine (fourier_norm_le_exp_two_mul_avg_abs hlo).trans ?_
    simpa only [mul_comm 2 (Real.exp (2*D))] using
      mul_le_mul_of_nonneg_left (hbound lower hlow) (Real.exp_pos _).le
  · refine (fourier_norm_le_exp_two_mul_avg_abs hhi).trans ?_
    simpa only [mul_comm 2 (Real.exp (2*D))] using
      mul_le_mul_of_nonneg_left (hbound upper hupp) (Real.exp_pos _).le

/-- Transfer a bounded-conductor Fourier expansion through an arbitrary finite
sample of residue units. Only the nonprincipal character means up to cost D
are required; the principal term cancels exactly. -/
theorem finite_residue_mean_fourier_gap {B : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → G B) (P : G B → ℝ) {D ε : ℝ} (hε : 0 ≤ ε)
    (hS : supportsCost B P D)
    (hmean : ∀ χ : GChar B, χ ≠ 1 → logConductor B χ ≤ D →
      ‖moment (weight : Ω → ℝ) (fun x => χ (f x).val)‖ ≤ ε) :
    |avg (P ∘ f) - avg P| ≤ fourierNorm B P * ε := by
  classical
  let a := coefficient B P
  let ψ (χ : GChar B) (x : G B) := χ x.val
  let U (χ : GChar B) := moment (weight : G B → ℝ) (ψ χ)
  let V (χ : GChar B) := moment (weight : Ω → ℝ) (ψ χ ∘ f)
  have hUv (χ : GChar B) : U χ = if χ = 1 then 1 else 0 := by
    by_cases hχ : χ = 1
    · subst χ
      have hopen (x : G B) : ψ 1 x = 1 := by
        simp [ψ, MulChar.one_apply, x.isUnit]
      simp only [U, moment, hopen, mul_one, eq_self, if_true]
      rw [← Complex.ofReal_sum, weight_total, Complex.ofReal_one]
    · rw [if_neg hχ]
      have he : χ.toUnitHom ≠ 1 := by
        intro he
        apply hχ
        apply MulChar.equivToUnitHom.injective
        rw [← MulChar.toUnitHom_eq, ← MulChar.toUnitHom_eq, he]
        ext x
        simp [MulChar.coe_toUnitHom, MulChar.one_apply, x.isUnit]
      simpa [U, moment, ψ, MulChar.coe_toUnitHom] using char_weight_zero χ.toUnitHom he
  have hV : V 1 = 1 := by
    have hopen (x : Ω) : ψ 1 (f x) = 1 := by
      simp [ψ, MulChar.one_apply, (f x).isUnit]
    simp only [V, moment, Function.comp_apply, hopen, mul_one]
    rw [← Complex.ofReal_sum, weight_total, Complex.ofReal_one]
  have hcast :
      ((avg (P ∘ f) - avg P : ℝ) : ℂ) = ∑ χ, a χ * (V χ - U χ) := by
    unfold avg
    have hExp : Expands (P ∘ f) (fun χ => ψ χ ∘ f) a :=
      fun x => unit_fourier_inversion P (f x)
    have hExp' : Expands P ψ a := unit_fourier_inversion P
    rw [Complex.ofReal_sub, expansion_integral _ hExp,
      expansion_integral _ hExp', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_sub]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  refine (norm_sum_le _ _).trans ?_
  unfold fourierNorm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro χ _
  change ‖a χ * (V χ - U χ)‖ ≤ ‖a χ‖ * ε
  by_cases ha : a χ = 0
  · simp [ha]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases he : χ = 1
    · simpa only [he,hV,hUv,eq_self,if_true,sub_self,norm_zero] using hε
    · rw [hUv, if_neg he, sub_zero]
      exact hmean χ he (hS χ ha)

#print axioms conductor_fiber_card_le
#print axioms fourier_norm_le_exp_two_mul_avg_abs
#print axioms sandwich_fourier_norm
#print axioms finite_residue_mean_fourier_gap

end
end QuarterBarrier.Manuscript
