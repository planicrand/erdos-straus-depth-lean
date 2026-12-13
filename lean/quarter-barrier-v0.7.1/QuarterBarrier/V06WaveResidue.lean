import QuarterBarrier.V06ResidueSampling
import QuarterBarrier.Manuscript.ProductProof
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace QuarterBarrier.Manuscript.ResidueSample
noncomputable section

private theorem sum_shifted_reciprocal (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+2)) =
      1 - 1 / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Budget for simultaneous character discrepancy, with a separate coordinate
for testing the actual avoidance indicator. -/
theorem spectral_testing_budget (n : ℕ) [NeZero n] {X : ℝ} (hX : 1 ≤ X) :
    2 * (2 * (∑ χ : DirichletCharacter ℂ n,
      Real.exp (-(4*Real.log (2*X*χ.conductor)))) + Real.exp (-4)) ≤ 1 := by
  classical
  let S := Finset.range n
  have hm : ((Finset.univ : Finset (DirichletCharacter ℂ n)) : Set (DirichletCharacter ℂ n)).MapsTo
      (fun χ => χ.conductor - 1) S := by
    intro χ _
    exact Finset.mem_range.mpr (by
      change χ.conductor - 1 < n
      have hp := χ.conductor_ne_zero
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) χ.conductor_dvd_level
      omega)
  have aux (k : ℕ) : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).filter
      (fun χ => χ.conductor - 1 = k), Real.exp (-(4*Real.log (2*X*χ.conductor)))) ≤
       (1/8:ℝ) * (1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+2)) := by
    have hsucc (χ : DirichletCharacter ℂ n) : χ.conductor - 1 = k ↔ χ.conductor = k+1 := by
      have h := χ.conductor_ne_zero
      omega
    simp only [hsucc]
    let T := (Finset.univ : Finset (DirichletCharacter ℂ n)).filter (fun χ => χ.conductor = k+1)
    change (∑ χ ∈ T, Real.exp (-(4*Real.log (2*X*χ.conductor)))) ≤ _
    have hsum : (∑ χ ∈ T, Real.exp (-(4*Real.log (2*X*χ.conductor)))) =
        (T.card : ℝ) * Real.exp (-(4*Real.log (2*X*((k:ℝ)+1)))) := by
      calc
        _ = ∑ _χ ∈ T, Real.exp (-(4*Real.log (2*X*((k:ℝ)+1)))) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [(Finset.mem_filter.mp hχ).2, Nat.cast_add, Nat.cast_one]
        _ = _ := by simp
    have hc : (T.card : ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast conductor_fiber_card_le n (k+1)
    have ha : (1:ℝ) ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < (k:ℝ)+1 := zero_lt_one.trans_le ha
    have hmul : 0 < 2*X*((k:ℝ)+1) := by positivity
    have hex := Real.exp_nat_mul (Real.log (2*X*((k:ℝ)+1))) 4
    norm_num only [Nat.cast_ofNat] at hex
    rw [hsum, Real.exp_neg, hex, Real.exp_log hmul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    have hpow : (2*((k:ℝ)+1))^4 ≤ (2*X*((k:ℝ)+1))^4 := by
      gcongr
      nlinarith
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) hpos.le).trans ?_
    set a : ℝ := (k:ℝ)+1 with he
    have he' : (k:ℝ)+2 = a+1 := by rw [he]; ring
    rw [he']
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+1 by positivity)]
  have hbound : (∑ χ : DirichletCharacter ℂ n, Real.exp (-(4*Real.log (2*X*χ.conductor)))) ≤
      1/8 := by
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine (Finset.sum_le_sum fun k _ => aux k).trans ?_
    rw [← Finset.mul_sum, sum_shifted_reciprocal]
    have : 0 ≤ 1 / ((n:ℝ)+1) := by positivity
    linarith
  have he : Real.exp (-4) ≤ (1/4:ℝ) := by
    rw [Real.exp_neg]
    have h : 4 ≤ Real.exp (4:ℝ) := by linarith [Real.add_one_le_exp (4:ℝ)]
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<4) h
  linarith

#print axioms spectral_testing_budget

private theorem avoid_values (B : ℕ) (x : G B) : F B false x = 0 ∨ F B false x = 1 := by
  unfold F avoidance
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  split <;> simp

/-- From pointwise mass and moment bounds, construct a genuine set (no repeats)
satisfying the character and avoidance discrepancy bounds together. -/
theorem sample_avoidance_and_characters (B : ℕ) {X : ℝ} (hX : 2 ≤ X)
    {n : ℕ} (hn : 0 < n) (w : G B → ℝ) (hw : probability w)
    (hm : ∀ χ : GChar B, χ ≠ 1 → (n:ℝ)*‖moment w (fun x => χ x.val)‖ ≤ 1)
    (hs : ∀ x, w x * (2*(n:ℝ)^2) ≤ 1) :
    ∃ P : Finset (G B), P.card = n ∧ (∀ x ∈ P, 0 < w x) ∧
      (∀ χ : GChar B, χ ≠ 1 →
        ‖∑ x ∈ P, χ x.val‖ ≤ 25*Real.sqrt ((n:ℝ)*Real.log (2*X*χ.conductor))) ∧
      |(∑ x ∈ P, F B false x)-n*integral w (F B false)| ≤ 12*Real.sqrt n := by
  classical
  let I := (Bool × GChar B) ⊕ Unit
  let f : I → G B → ℝ := fun i x => match i with
    | .inl (true,χ) => (χ x.val).re
    | .inl (false,χ) => (χ x.val).im
    | .inr _ => F B false x
  let L : I → ℝ := fun i => match i with
    | .inl (_,χ) => 4*Real.log (2*X*χ.conductor)
    | .inr _ => 4
  have hlog (χ : GChar B) : 1 ≤ Real.log (2*X*χ.conductor) := by
    have hc : (1:ℝ) ≤ χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    have he : Real.exp 1 ≤ (4:ℝ) := by linarith [Real.exp_one_lt_d9]
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2*X*(χ.conductor:ℝ))).mpr
    exact he.trans (by nlinarith)
  have hf : ∀ i x, |f i x| ≤ 1 := by
    intro i x
    have hnorm (χ : GChar B) : ‖χ x.val‖ = 1 := by
      rw [← MulChar.coe_toUnitHom]
      exact finite_unit_hom_norm χ.toUnitHom x
    rcases i with ⟨b,χ⟩ | u
    · cases b
      · exact (Complex.abs_im_le_norm _).trans_eq (hnorm χ)
      · exact (Complex.abs_re_le_norm _).trans_eq (hnorm χ)
    · rcases avoid_values B x with h | h <;> simp [f,h]
  have hl : ∀ i, 1 ≤ L i := by
    rintro (⟨b,χ⟩ | u)
    · change 1 ≤ 4*Real.log (2*X*χ.conductor)
      linarith [hlog χ]
    · norm_num [L]
  have hbudget : 2 * ∑ i, Real.exp (-L i) ≤ 1 := by
    simpa [I,L,Fintype.sum_sum_type,Fintype.sum_prod_type,two_mul] using
      spectral_testing_budget (witnessLevel B) (X := X) (by linarith)
  obtain ⟨P,hP,hpos,hdisc⟩ := centered_discrepancy f w hw hf L hl hbudget hn hs
  have sqrt4 : Real.sqrt (4:ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨P,hP,hpos,fun χ hχ => ?_,?_⟩
  · let z := ∑ x ∈ P, χ x.val
    let m := moment w (fun x => χ x.val)
    let l := Real.log (2*X*χ.conductor)
    have hb : 6*Real.sqrt ((n:ℝ)*(4*l)) = 12*Real.sqrt (n*l) := by
      rw [show (n:ℝ)*(4*l) = 4*(n*l) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      rw [sqrt4]
      ring
    have hdRe : |(z-(n:ℂ)*m).re| ≤ 12*Real.sqrt (n*l) := by
      have h := hdisc (Sum.inl (true,χ))
      rw [hb] at h
      simpa [z,m,moment,integral,f,L,l,Complex.sub_re,Complex.mul_re,Complex.natCast_re,
        Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,map_sum] using h
    have hdIm : |(z-(n:ℂ)*m).im| ≤ 12*Real.sqrt (n*l) := by
      have h := hdisc (Sum.inl (false,χ))
      rw [hb] at h
      simpa [z,m,moment,integral,f,L,l,Complex.sub_im,Complex.mul_im,Complex.natCast_re,
        Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,map_sum] using h
    have hnorm (v : ℂ) : ‖v‖ ≤ |v.re|+|v.im| := by
      calc
        ‖v‖ = ‖(v.re:ℂ)+(v.im:ℂ)*Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(v.re:ℂ)‖ + ‖(v.im:ℂ)*Complex.I‖ := norm_add_le _ _
        _ = _ := by simp [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hroot : 1 ≤ Real.sqrt (n*l) := Real.le_sqrt_of_sq_le (by nlinarith [hlog χ])
    change ‖z‖ ≤ _
    calc
      ‖z‖ = ‖(z-(n:ℂ)*m)+(n:ℂ)*m‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-(n:ℂ)*m‖+‖(n:ℂ)*m‖ := norm_add_le _ _
      _ ≤ 25*Real.sqrt (n*l) := by
        rw [norm_mul,Complex.norm_natCast]
        linarith [hnorm (z-(n:ℂ)*m),hm χ hχ]
  · have h := hdisc (Sum.inr ())
    change |(∑ x ∈ P, F B false x)-n*integral w (F B false)| ≤ 6*Real.sqrt ((n:ℝ)*4) at h
    rw [show (n:ℝ)*4 = 4*(n:ℝ) by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h
    rw [sqrt4] at h
    linarith

#print axioms sample_avoidance_and_characters

/-- All analytic growth inputs for the two-set argument, isolated as scalar
inequalities. In particular neither sampling nor a conductor union bound
remains to be applied once these inequalities hold. -/
theorem two_residue_sets_at (B : ℕ) {X T ε : ℝ} {n : ℕ}
    (hX : 2 ≤ X) (hn : 0 < n)
    (ho : obstructionMeasure (F B false) (fun χ : GChar B => fun x : G B => χ x.val)
      (fun χ => χ.conductor) T)
    (hsize : 4*(n:ℝ)^2 ≤ Fintype.card (G B))
    (hbias : (n:ℝ)*Real.exp (-T) ≤ 1)
    (hfreq : 12*Real.sqrt n ≤ ε*n*mass B) :
      ∃ P₀ P₁ : Finset (G B), P₀.card = n ∧ P₁.card = n ∧
      (∀ χ : GChar B, χ ≠ 1 →
        let H := 25*Real.sqrt ((n:ℝ)*Real.log (2*X*χ.conductor))
        ‖∑ x ∈ P₀, χ x.val‖ ≤ H ∧ ‖∑ x ∈ P₁, χ x.val‖ ≤ H) ∧
      (∑ x ∈ P₀, F B false x) = 0 ∧
      |(∑ x ∈ P₁, F B false x) - n*mass B| ≤ ε*n*mass B := by
  classical
  obtain ⟨v,hv,hvw,hvz,_,hd⟩ := ho
  have hU : ∀ χ : GChar B, χ ≠ 1 →
      moment (weight : G B → ℝ) (fun x => χ x.val) = 0 := by
    intro χ hχ
    have he : χ.toUnitHom ≠ 1 := by
      intro he
      apply hχ
      apply MulChar.equivToUnitHom.injective
      rw [← MulChar.toUnitHom_eq, ← MulChar.toUnitHom_eq, he]
      ext x
      simp [MulChar.coe_toUnitHom,MulChar.one_apply,x.isUnit]
    simpa [moment,MulChar.coe_toUnitHom] using char_weight_zero χ.toUnitHom he
  have hvS (x : G B) : v x * (2*(n:ℝ)^2) ≤ 1 := by
    have hc : 0 < (Fintype.card (G B):ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_right (hvw x) (by positivity)).trans ?_
    change (2*(Fintype.card (G B):ℝ)⁻¹)*(2*(n:ℝ)^2) ≤ 1
    rw [show (2*(Fintype.card (G B):ℝ)⁻¹)*(2*(n:ℝ)^2) =
      4*(n:ℝ)^2 / Fintype.card (G B) by ring]
    exact (div_le_one hc).mpr hsize
  have hvM (χ : GChar B) (hχ : χ ≠ 1) :
      (n:ℝ)*‖moment v (fun x => χ x.val)‖ ≤ 1 := by
    have he : moment (fun x => v x-weight x) (fun x => χ x.val) =
        moment v (fun x => χ x.val) := by
      have h := hU χ hχ
      unfold moment at *
      simp only [Complex.ofReal_sub,sub_mul, Finset.sum_sub_distrib]
      rw [h,sub_zero]
    have h := hd χ
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hbias
  obtain ⟨P₀,h₀,h₀pos,h₀χ,_⟩ := sample_avoidance_and_characters B hX hn v hv hvM hvS
  obtain ⟨P₁,h₁,_,h₁χ,h₁f⟩ := sample_avoidance_and_characters B hX hn weight
    ⟨weight_nonneg,weight_total⟩
    (fun χ hχ => by rw [hU χ hχ]; simp)
    (fun x => by
      have h := hvS x
      unfold weight
      have hp : 0 < (Fintype.card (G B):ℝ) := by positivity
      rw [mul_comm, ← div_eq_mul_inv]
      apply (div_le_one hp).mpr
      nlinarith [sq_nonneg (n:ℝ)])
  refine ⟨P₀,P₁,h₀,h₁,fun χ hχ => ⟨h₀χ χ hχ,h₁χ χ hχ⟩,?_,h₁f.trans hfreq⟩
  apply Finset.sum_eq_zero
  intro x hx
  have hnon (y : G B) : 0 ≤ v y * F B false y := by
    rcases avoid_values B y with h | h <;> simp [h,hv.1 y]
  have hb := Finset.single_le_sum (f := fun y : G B => v y * F B false y)
    (fun y _ => hnon y) (Finset.mem_univ x)
  change (∑ y, v y * F B false y) = 0 at hvz
  rw [hvz] at hb
  rcases avoid_values B x with h | h
  · exact h
  · rw [h,mul_one] at hb
    exact False.elim ((not_le_of_gt (h₀pos x hx)) hb)

#print axioms two_residue_sets_at

end
end QuarterBarrier.Manuscript.ResidueSample
