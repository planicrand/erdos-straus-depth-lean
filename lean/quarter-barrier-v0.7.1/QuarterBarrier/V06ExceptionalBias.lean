import QuarterBarrier.Manuscript.ClassicalAPConsequences
open Filter Finset
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable
open DirichletCharacter
namespace Bias

private theorem quad_unit {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : χ ^ 2 = 1) (u : (ZMod m)ˣ) :
    χ u = 1 ∨ χ u = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, ← MulChar.mul_apply, ← sq, hχ, MulChar.one_apply u.isUnit]

private theorem quad_zero {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) : ∑ u : (ZMod m)ˣ, (χ u).re = 0 := by
  have h : ∑ u : (ZMod m)ˣ, χ u = ∑ a, χ a := by
    apply Fintype.sum_of_injective Units.val Units.val_injective _ _ _ (fun _ => rfl)
    exact fun i hi => MulChar.map_nonunit χ (fun h => hi ⟨h.unit, h.unit_spec⟩)
  rw [← Complex.re_sum, h, MulChar.sum_eq_zero_of_ne_one hχ, Complex.zero_re]

def weight {m : ℕ} (χ : DirichletCharacter ℂ m) (u : (ZMod m)ˣ) := 1 + (χ u).re

theorem weight_nonneg {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (u : (ZMod m)ˣ) :
    0 ≤ weight χ u := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (χ.norm_le_one u))).1
  unfold weight
  linarith

private theorem weight_sum {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) : ∑ u : (ZMod m)ˣ, weight χ u = (m.totient:ℝ) := by
  simp [weight, sum_add_distrib, quad_zero hχ, ZMod.card_units_eq_totient]

private theorem weight_orth {m : ℕ} [NeZero m] {χ ψ : DirichletCharacter ℂ m}
    (hχ : χ^2 = 1) (hψ : ψ ≠ 1) (hne : χ ≠ ψ) :
    ∑ u : (ZMod m)ˣ, weight χ u * (ψ u).re = 0 := by
  have hne' : χ * ψ ≠ 1 := by
    intro h
    apply hne
    calc
      χ = χ * (χ * ψ) := by rw [h, mul_one]
      _ = ψ := by rw [← mul_assoc, ← sq, hχ, one_mul]
  calc
    _ = ∑ u : (ZMod m)ˣ, ((ψ u).re + ((χ*ψ) u).re) := by
      refine sum_congr rfl fun u _ => ?_
      rcases quad_unit hχ u with h | h <;> simp [weight, MulChar.mul_apply, h]; ring
    _ = 0 := by rw [sum_add_distrib, quad_zero hψ, quad_zero hne', add_zero]

def theta {m : ℕ} [NeZero m] (X : ℕ) (χ : DirichletCharacter ℂ m) :=
  ∑ u : (ZMod m)ˣ, weight χ u * globalAPTheta X m (u:ZMod m).val

private theorem theta_eq {m : ℕ} [NeZero m] (X : ℕ) (χ : DirichletCharacter ℂ m) :
    theta X χ = ∑ q ∈ Icc 1 X, if q.Prime ∧ q.Coprime m
      then (1 + (χ (q:ZMod m)).re) * Real.log q else 0 := by
  unfold theta globalAPTheta
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q.Prime ∧ q.Coprime m
  · rw [ite_eq_left hq, sum_eq_single (ZMod.unitOfCoprime q hq.2)]
    · have he : q ≡ (↑(ZMod.unitOfCoprime q hq.2):ZMod m).val [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
        rfl
      rw [ite_eq_left ⟨hq.1, he⟩]
      rfl
    · intro u _ hu
      have hn : ¬(q.Prime ∧ q ≡ (u:ZMod m).val [MOD m]) := by
        intro h
        apply hu
        apply Units.ext
        have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h.2
        rw [ZMod.natCast_zmod_val] at hh
        exact hh.symm
      rw [ite_eq_right hn, mul_zero]
    · simp
  · rw [ite_eq_right hq]
    refine sum_eq_zero fun u _ => ?_
    have hn : ¬(q.Prime ∧ q ≡ (u:ZMod m).val [MOD m]) := by
      intro h
      apply hq
      refine ⟨h.1, (ZMod.isUnit_iff_coprime _ _).mp ?_⟩
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h.2, ZMod.natCast_zmod_val]
      exact u.isUnit
    rw [ite_eq_right hn, mul_zero]

theorem theta_mono {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) (X : ℕ)
    (χ : DirichletCharacter ℂ m) : theta X (changeLevel hmn χ) ≤ theta X χ := by
  rw [theta_eq, theta_eq]
  refine sum_le_sum fun q hq => ?_
  by_cases h : q.Prime ∧ q.Coprime n
  · have he : (changeLevel hmn χ) (q:ZMod n) = χ (q:ZMod m) := by
      have hlev := χ.changeLevel_eq_cast_of_dvd hmn (ZMod.unitOfCoprime q h.2)
      change (changeLevel hmn χ) (q:ZMod n) = χ (ZMod.cast (q:ZMod n)) at hlev
      rwa [ZMod.cast_natCast hmn] at hlev
    rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.of_dvd_right hmn⟩, he]
  · rw [ite_eq_right h]
    split
    · rename_i hv
      exact mul_nonneg (weight_nonneg χ (ZMod.unitOfCoprime _ hv.2))
        (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hq).1))
    · exact le_rfl

#print axioms theta_mono

def Fits (X m : ℕ) (d : Option (ModulusExceptionalZero m)) : Prop :=
  ∀ r : ℕ, r.Coprime m →
    |globalAPTheta X m r - globalModulusMultiplier X m r d * ((X:ℝ)/(m.totient:ℝ))| ≤
      (1/8:ℝ)*((X:ℝ)/(m.totient:ℝ))

theorem upper {X m : ℕ} [NeZero m] (e : ModulusExceptionalZero m)
    (h : Fits X m (some e)) (hX : 0 < X) (hl : (1-e.beta)*Real.log X ≤ 1/8) :
    theta X e.char ≤ (X:ℝ)/4 := by
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have hxr : 0 < (X:ℝ) := by positivity
  have hp : (7/8:ℝ) ≤ (X:ℝ)^(e.beta-1) / e.beta := by
    rw [Real.rpow_def_of_pos hxr]
    apply (le_div_iff₀ (show 0 < e.beta by linarith [e.half_le])).mpr
    linarith only [hl, Real.add_one_le_exp (Real.log X * (e.beta-1)), e.lt_one]
  let t := (X:ℝ)/(m.totient:ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  calc
    _ ≤ ∑ u : (ZMod m)ˣ, weight e.char u * (t/4) := by
      refine sum_le_sum fun u _ => ?_
      rcases quad_unit e.quadratic u with hu | hu
      · apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
        have he := (abs_le.mp (h _ (ZMod.val_coe_unit_coprime u))).2
        simp only [globalModulusMultiplier, ZMod.natCast_zmod_val, hu, Complex.one_re, one_mul] at he
        have hh := mul_le_mul_of_nonneg_right hp ht
        dsimp [t] at *
        linarith only [he,hh]
      · simp [weight,hu]
    _ = _ := by rw [← sum_mul,weight_sum e.not_principal]; dsimp [t]; field_simp

theorem lower {X m : ℕ} [NeZero m] (d : Option (ModulusExceptionalZero m))
    (h : Fits X m d) (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1) (hq : χ^2 = 1)
    (hd : ∀ e ∈ d, χ ≠ e.char) : (7/8:ℝ)*X ≤ theta X χ := by
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  let t := (X:ℝ)/(m.totient:ℝ)
  let M := fun u : (ZMod m)ˣ => globalModulusMultiplier X m (u:ZMod m).val d
  have hsum : ∑ u : (ZMod m)ˣ, weight χ u * M u = (m.totient:ℝ) := by
    cases d with
    | none => simpa [M,globalModulusMultiplier] using weight_sum hne
    | some e =>
      have ho := weight_orth hq e.not_principal (hd e (by simp))
      calc
        _ = ∑ u : (ZMod m)ˣ, (weight χ u -
            weight χ u * (e.char u).re * ((X:ℝ)^(e.beta-1)/e.beta)) := by
          refine sum_congr rfl fun u _ => ?_
          simp only [M,globalModulusMultiplier,ZMod.natCast_zmod_val]
          ring
        _ = _ := by rw [sum_sub_distrib,← sum_mul,ho,zero_mul,sub_zero,weight_sum hne]
  calc
    _ = ∑ u : (ZMod m)ˣ, (weight χ u * M u * t - weight χ u * (1/8*t)) := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hsum, weight_sum hne]
      dsimp [t]
      field_simp
      ring
    _ ≤ _ := by
      refine sum_le_sum fun u _ => ?_
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      have hh := (abs_le.mp (h _ (ZMod.val_coe_unit_coprime u))).1
      dsimp [M,t]
      linarith only [hh]

/-- A large exceptional bias at level m forces that very same character at
every multiple n for which the two AP estimates hold at the same X. -/
theorem lift {X m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) (hX : 0 < X)
    (e : ModulusExceptionalZero m) (d : Option (ModulusExceptionalZero n))
    (hm : Fits X m (some e)) (hn : Fits X n d) (hl : (1-e.beta)*Real.log X ≤ 1/8) :
    ∃ f ∈ d, changeLevel hmn e.char = f.char := by
  by_contra! h
  have hne := (changeLevel_eq_one_iff hmn).not.mpr e.not_principal
  have hq : (changeLevel hmn e.char)^2 = 1 := by rw [← map_pow,e.quadratic,map_one]
  have ha := (lower d hn _ hne hq h).trans ((theta_mono hmn X e.char).trans (upper e hm hX hl))
  linarith only [ha, show 0 < (X:ℝ) by positivity]

#print axioms lift

end Bias
end
end QuarterBarrier.Manuscript
