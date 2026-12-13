import QuarterBarrier.Manuscript.NarrowProof

namespace QuarterBarrier.Manuscript
noncomputable section

/-- No asymptotic arithmetic is hidden here: this is the exact rounding
and exponential calculation that converts the cubic independent mass and
exponentially small local probabilities into the quartic barrier data. -/
theorem scale_from_narrow_bounds {L m C γ : ℝ} (hL : 0 ≤ L)
    (hm : 0 < m) (hC : 0 < C) (hγ : 0 < γ)
    (hlarge : 4 ≤ m*L^3)
    (hdecay : 8*C ≤ Real.exp ((γ/2)*L))
    (hlog : Real.log 2 ≤ (m*L^3/4)*((γ/2)*L)/2) :
    let d := ⌊m*L^3/2⌋₊
    let h := C*Real.exp (-γ*L)
    let W := h/(1-h)
    0 < d ∧ 2*(d : ℝ) ≤ m*L^3 ∧ (m/4)*L^3 ≤ d ∧
    0 ≤ W ∧ W ≤ 1/2 ∧ 4*W ≤ Real.exp (-((γ/2)*L)) ∧
    Real.log 2 ≤ (d : ℝ)*((γ/2)*L)/2 := by
  let d : ℕ := ⌊m*L^3/2⌋₊
  let a : ℝ := (γ/2)*L
  let h : ℝ := C*Real.exp (-γ*L)
  let W : ℝ := h/(1-h)
  have hdUp : (d : ℝ) ≤ m*L^3/2 := Nat.floor_le (by positivity)
  have hdDown : m*L^3/4 ≤ (d : ℝ) := by
    have hd := Nat.lt_floor_add_one (m*L^3/2)
    change m*L^3/2 < (d:ℝ)+1 at hd
    linarith
  have hdPos : 0 < d := by
    have hp : (0 : ℝ) < d := by linarith
    exact_mod_cast hp
  have ha : 0 ≤ a := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hh : 8*h ≤ Real.exp (-a) := by
    have hx := mul_le_mul_of_nonneg_right hdecay (Real.exp_pos (-γ*L)).le
    rw [← Real.exp_add] at hx
    convert hx using 1
    · dsimp [h]
      ring
    · congr 1
      dsimp [a]
      ring
  have hE : Real.exp (-a) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hden : 0 < 1-h := by linarith
  have hW0 : 0 ≤ W := div_nonneg hh0 hden.le
  have hW : W ≤ 2*h := by
    apply (div_le_iff₀ hden).mpr
    have ht : 0 ≤ h*(1-2*h) := mul_nonneg hh0 (by linarith)
    nlinarith
  have hW' : W ≤ 1/2 := by linarith
  have hsc : (m/4)*L^3 ≤ d := by convert hdDown using 1; ring
  have hlog' : Real.log 2 ≤ (d:ℝ)*a/2 :=
    hlog.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdDown ha) (by norm_num))
  exact ⟨hdPos, by linarith, hsc, hW0, hW', by linarith, hlog'⟩

#print axioms scale_from_narrow_bounds

/-- Only the two summed-mass inequalities remain for the narrow mass lemma:
the individual maximum is certified by the exact local combinatorics. -/
theorem unconditional_mass_from_cubic_sum
    (h : ∃ δ c C : ℝ, 0 < δ ∧ δ < 1/100 ∧ 0 < c ∧ 0 < C ∧
      ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ, z.Coprime (outsideLevel B) →
        c*(logB B)^3 ≤ ∑ q ∈ selected B, narrowProb δ B q z ∧
        (∑ q ∈ selected B, narrowProb δ B q z) ≤ C*(logB B)^3) :
    UnconditionalIndependentMass := by
  obtain ⟨δ,c,C,hd,hd',hc,hC,B₀,hB₀⟩ := h
  refine ⟨δ,c,max C 2,hd,hd',hc,lt_of_lt_of_le hC (le_max_left _ _),max B₀ 2,?_⟩
  intro B hB z hz
  obtain ⟨hlo,hhi⟩ := hB₀ B ((le_max_left _ _).trans hB) z hz
  have hB2 : 2 ≤ B := (le_max_right _ _).trans hB
  have hl : 0 ≤ logB B := by
    unfold logB
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ B)
  refine ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hl _)),?_⟩
  intro q hq
  exact (narrow_local_upper hB2 hd (by linarith) hq).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms unconditional_mass_from_cubic_sum
end
end QuarterBarrier.Manuscript
