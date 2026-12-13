import QuarterBarrier.Manuscript.ProductProof

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

/-- Transport ordinary uniform mass along a finite equivalence. -/
theorem equiv_weight {A T : Type*} [Fintype A] [Fintype T] (e : A ≃ T) (x : A) :
    weight x = weight (e x) := by simp [weight, Fintype.card_congr e]

def transportDual {A T : Type*} [Fintype A] [Fintype T] {F : T → ℝ}
    (e : A ≃ T) (D : Dual weight F) : Dual weight (F ∘ e) where
  sigma x := D.sigma (e x)
  abs_le x := by rw [equiv_weight e x]; exact D.abs_le (e x)
  mass_zero := (Fintype.sum_equiv e _ D.sigma fun _ => rfl).trans D.mass_zero
  agrees_on_support x hx := (D.agrees_on_support (e x) hx).trans (equiv_weight e x).symm

theorem transport_moment {A T : Type*} [Fintype A] [Fintype T] {F : T → ℝ}
    (e : A ≃ T) (D : Dual weight F) (χ : T → ℂ) :
    moment (transportDual e D).sigma (χ ∘ e) = moment D.sigma χ :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem general_congruence_proved : GeneralCongruenceObstruction := by
  classical
  intro B I Z _ _ _ _ X _ _ e bad q Q h d hQ hh hh' hd hq hpoint hmass hchar F₀ P hF hP hpos
  obtain ⟨D, _, hb⟩ := product_dual_proved I Z X bad h (2*d) d hh hh' hd
    (by push_cast; linarith) hpoint hmass
  let D₀ := (transportDual e D).restrictSupport hF
  let T := (d : ℝ)*Real.log (Q : ℝ)
  let W := h/(1-h)
  let C := fun χ : GChar B => fun x : G B => χ x.val
  have hW : 0 ≤ W := div_nonneg hh (by linarith)
  have hW' : W < 1 := (div_lt_one (by linarith : 0 < 1-h)).mpr (by linarith)
  have hsmall (χ : GChar B) :
      (logConductor B χ < T → moment D₀.sigma (C χ) = 0) ∧
      ‖moment D₀.sigma (C χ)‖ ≤ (2*W)^d/(1-W)^(d+1) := by
    obtain ⟨φ, ψ, hφ, hdiv, hfact⟩ := hchar χ
    let S := Finset.univ.filter fun i => ψ i ≠ 1
    let ψ₀ := fun x : Z × (∀ i, X i) => φ x.1 * ∏ i, (ψ i (x.2 i) : ℂ)
    have he : C χ = ψ₀ ∘ e := funext hfact
    change (_ → moment (transportDual e D).sigma (C χ) = 0) ∧
      ‖moment (transportDual e D).sigma (C χ)‖ ≤ _
    rw [he, transport_moment]
    obtain ⟨hb₀,hb₁⟩ := hb φ hφ ψ
    refine ⟨?_, hb₁⟩
    intro ht
    have hs : S.card < d := by
      by_contra! hn
      have hc : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
      have hQ' (i : I) : Real.log (Q : ℝ) ≤ Real.log (q i : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast (hq i).2)
      have hs₀ := log_conductor_from_primes hc (S.map q)
        (by
          intro p hp
          obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
          exact ⟨(hq i).1, hdiv i (Finset.mem_filter.mp hi).2⟩)
        (by
          intro p hp
          obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
          exact hQ' i)
      rw [Finset.card_map] at hs₀
      have hL : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      exact (not_le_of_gt ht) ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hL).trans hs₀)
    have hz : ‖moment D.sigma ψ₀‖ ≤ 0 := by
      simpa [S, ψ₀, hs] using hb₀
    exact norm_le_zero_iff.mp hz
  have hwp : Expands P C (coefficient B P) := unit_fourier_inversion P
  obtain ⟨⟨χ,hχ,hT⟩, hn⟩ := minorant_obstruction D₀ hwp hP hpos (logConductor B) T _
    (fun χ => (hsmall χ).1) (fun χ => (hsmall χ).2)
  refine ⟨⟨χ,hχ,?_⟩, ?_⟩
  · have hQn : 0 < Q^d := pow_pos (Nat.zero_lt_of_lt hQ) _
    have hLog : Real.log ((Q^d : ℕ) : ℝ) ≤ Real.log (χ.conductor : ℝ) := by
      simpa [T, logConductor, Nat.cast_pow, Real.log_pow] using hT
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hQn)
      (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)).mp hLog
  · have hden : 0 < (1-W)^(d+1) := pow_pos (sub_pos.mpr hW') _
    change (1-W)^(d+1)*avg P ≤ (2*W)^d*fourierNorm B P
    have hnorm : avg P ≤ fourierNorm B P*((2*W)^d/(1-W)^(d+1)) := hn
    rw [← mul_div_assoc] at hnorm
    simpa [mul_comm] using (le_div_iff₀ hden).mp hnorm

#print axioms general_congruence_proved
end
end QuarterBarrier.Manuscript
