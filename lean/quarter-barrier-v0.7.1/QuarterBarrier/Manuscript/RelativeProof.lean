import QuarterBarrier.Manuscript.CongruenceProof
import QuarterBarrier.Manuscript.Jacobi

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem avoidance_unit_one {B : ℕ} (hB : 840 ≤ B) (p : Bool) :
    F B p (1 : G B) = 1 := by
  have hL : 840 ≤ witnessLevel B :=
    Nat.le_of_dvd (NeZero.pos _) (witness_dvd_level (by decide) hB)
  have hval : ((1 : G B).val).val = 1 := by
    change (1 : RingResidue B).val = 1
    haveI : Fact (1 < witnessLevel B) := ⟨by omega⟩
    exact ZMod.val_one'' (by omega)
  have hw : ¬ TypeIIWitness B (1 : ℤ) := by
    rintro ⟨a,b,t,R,ha,hb,ht,_,_,hR,hw⟩
    apply jacobi_obstruction_proved.2 R 1 _ ⟨a,b,t,ha,hb,ht,hR,hw⟩
    intro q _ _
    exact ⟨1, isCoprime_one_left, by simp⟩
  unfold F avoidance
  rw [hval]
  norm_num
  exact hw

theorem avoidance_nonneg (B : ℕ) (p : Bool) (x : G B) : 0 ≤ F B p x := by
  unfold F avoidance
  split_ifs <;> norm_num

theorem avoidance_avg_pos {B : ℕ} (hB : 840 ≤ B) (p : Bool) : 0 < avg (F B p) := by
  unfold avg integral
  apply Finset.sum_pos' (fun x _ => mul_nonneg (weight_nonneg x) (avoidance_nonneg B p x))
  refine ⟨1,Finset.mem_univ _,?_⟩
  rw [avoidance_unit_one hB, mul_one]
  unfold weight
  have hp := Fintype.card_pos (α := G B)
  positivity

theorem get_dual {Ω Ψ : Type*} [Fintype Ω] [Nonempty Ω]
    {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) (χ : Ψ → Ω → ℂ)
    (cond : Ψ → ℕ) (T : ℝ)
    (h : obstructionMeasure g χ cond T) :
    ∃ D : Dual weight g,
      (∀ ψ, Real.log (cond ψ : ℝ) < T → moment D.sigma (χ ψ) = 0) ∧
      (∀ ψ, ‖moment D.sigma (χ ψ)‖ ≤ Real.exp (-T)) := by
  obtain ⟨ν,⟨hν,hn⟩,hupper,hint,hlo,hb⟩ := h
  let D : Dual weight g :=
    ⟨fun x => weight x-ν x, fun x => abs_le.mpr ⟨by linarith [hupper x], by linarith [hν x]⟩,
      by simp only [Finset.sum_sub_distrib, weight_total, hn, sub_self],
      by
        intro x hx
        have h0 := Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ) (f := fun y => ν y*g y) (fun y _ => mul_nonneg (hν y) (hg y))
        have h1 : ν x*g x = 0 := (h0.mp hint) x (Finset.mem_univ _)
        rw [(mul_eq_zero.mp h1).resolve_right hx, sub_zero]⟩
  have hmoment ψ : moment D.sigma (χ ψ) = moment weight (χ ψ) - moment ν (χ ψ) := by
    simp [D, moment, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  refine ⟨D,?_,?_⟩
  · intro ψ hψ
    rw [hmoment, hlo ψ hψ, sub_self]
  · intro ψ
    rw [hmoment, ← norm_neg, neg_sub]
    simpa [moment, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib] using hb ψ

/-- The relative obstruction is a consequence of the paper's main certified
measure. There is no extra analytic or arithmetic premise. -/
theorem relative_from_main (h : FourierObstruction) : RelativeObstruction := by
  obtain ⟨c,hc,B₀,hB₀,h⟩ := h
  refine ⟨c,hc,B₀,hB₀,?_⟩
  intro B hB p
  let g := F B p
  let T := c*(logB B)^4
  let χ := fun ψ : GChar B => fun x : G B => ψ x.val
  have hs : ∀ x, g x ≠ 0 → F B false x ≠ 0 := by
    intro x hx
    change F B p x ≠ 0 at hx
    unfold F at *
    split_ifs at hx ⊢ <;> simp_all
  obtain ⟨D,hv,hb⟩ := get_dual (avoidance_nonneg B false) χ
    (fun ψ : GChar B => ψ.conductor) T (h B hB).1
  let D' := D.restrictSupport hs
  have hp := avoidance_avg_pos (hB₀.trans hB) p
  refine ⟨?_, ⟨?_,?_⟩⟩
  · intro P η _ hη herr
    exact quarter_relative D' (unit_fourier_inversion P) hp η hη herr (logConductor B)
      (logB B) c hv hb
  · refine ⟨0,?_,?_⟩
    · intro ψ hn
      exact False.elim <| hn (by simp [coefficient, unitFourier])
    · apply Finset.sum_congr rfl
      intro x _
      simp [abs_of_nonneg (avoidance_nonneg B p x)]
  · rintro ε ⟨P,hP,rfl⟩
    exact low_cost_error_optimal D' (unit_fourier_inversion P)
      (fun ψ hψ => hv ψ (hP ψ hψ))

#print axioms relative_from_main
#print axioms avoidance_avg_pos
end
end QuarterBarrier.Manuscript
