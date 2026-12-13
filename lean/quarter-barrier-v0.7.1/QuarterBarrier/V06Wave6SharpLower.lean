import QuarterBarrier.V06Wave6FiberCutoffs
import QuarterBarrier.V06Wave6ExceptionalBoxes
import QuarterBarrier.V06Wave6RegularBoxes

/-! # Assembling the two witness-box bounds and the cubic lower estimate. -/
open Filter
namespace QuarterBarrier.Manuscript.LowerCRT
open FiberLoads
noncomputable section

private lemma threshold_cost {C ρ : ℝ} (hC : 0 < C) (hr : 0 < ρ) :
    ∀ᶠ B : ℕ in atTop,
      let L := logB B
      let T := ⌈2 * (Real.exp (L^ρ/10))^2⌉₊
      C*(1+L)^2*(1+logB T)*(1+logB (2*B))^((1+1/Real.log L)-1) ≤
        (16*C*Real.exp 2)*L^(2+ρ) := by
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 4,
      ((tendsto_rpow_atTop hr).comp hl).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with B hL hX hB
  intro L T
  change 1 ≤ L^ρ at hX
  change 4 ≤ L at hL
  have hp : 0 < L := by linarith
  have hs := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ L^ρ/10)
  have hlo : (1:ℝ) ≤ T := by
    refine le_trans ?_ (Nat.le_ceil (2*(Real.exp (L^ρ/10))^2))
    nlinarith
  have hhi : (T:ℝ) ≤ 3*(Real.exp (L^ρ/10))^2 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(Real.exp (L^ρ/10))^2)).le.trans ?_
    nlinarith
  have hlog := Real.log_le_log (by linarith : (0:ℝ) < T) hhi
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hlog
  have hT : 1+logB T ≤ 4*L^ρ := by
    unfold logB
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have hg := dyadic_growth hB hL (n := 2*B) le_rfl
  have hbt : 0 ≤ logB (2*B) := Real.log_nonneg (by exact_mod_cast
      (by omega : 1 ≤ 2*B) : (1:ℝ) ≤ ↑(2*B:ℕ))
  have hnt : 0 ≤ logB T := Real.log_nonneg hlo
  have ha : 1+L ≤ 2*L := by linarith
  calc
    _ ≤ C*(2*L)^2*(4*L^ρ)*Real.exp 2 := by gcongr
    _ = _ := by rw [Real.rpow_add hp,Real.rpow_two]; ring

def RegularInput : Prop :=
  ∀ {ρ : ℝ}, 0 < ρ → ∀ D : ℕ,
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℕ in atTop, ∀ y : ℕ,
        (logB B)^3 ≤ (y:ℝ) → (y:ℝ) ≤ (logB B)^5 → ∀ d : Cut B y,
        d.V = ExcBoxes.V ⌈2*d.S^2⌉₊ → d.H = ⌊Real.exp ((logB B)^ρ)⌋₊ →
        d.Q = ⌈(logB B)^D⌉₊ → d.S = Real.exp ((logB B)^ρ/10) →
        d.A = A*(logB B)^3 → ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) →
        q ≤ d.Q → ∀ z ∈ Ω B y,
        partialLoad y (1+1/Real.log (logB B)) (middle d q) (regular d) z ≤ d.A / q

theorem geometric_of_regular (hreg : RegularInput) :
    GeometricInput := by
  obtain ⟨C,hC,he⟩ := ExcBoxes.exceptional_bound
  intro ρ hr _ D _
  obtain ⟨A,hA,hreg⟩ := hreg hr D
  refine ⟨A,16*C*Real.exp 2,hA,by positivity,?_⟩
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hreg,threshold_cost hC hr,box_thresholds ρ hr D,
    (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1] with B hR hU hQ hL
  intro y hy hy'
  let T := ⌈2 * (Real.exp ((logB B)^ρ/10))^2⌉₊
  refine ⟨ExcBoxes.V T,ExcBoxes.V_subset T,?_⟩
  intro d hd hH hq hs ha hu
  constructor
  · exact hR y hy hy' d (by rw [hs]; exact hd) hH hq hs ha
  · refine he B y T d _ hd ?_ ?_ ?_ ?_ ?_
    · exact le_add_of_nonneg_right (div_nonneg (by norm_num) (zero_le_one.trans hL))
    · have hx : 1/Real.log (logB B) ≤ 1/1 := one_div_le_one_div_of_le zero_lt_one hL
      linarith
    · rw [hH]; exact hQ.1
    · rw [hH,hq,hs]; exact hQ.2
    · rw [hu]; exact hU

theorem good_fibers_of_regular (hreg : RegularInput) : GoodFibers :=
  good_fibers_of_geometry (geometric_of_regular hreg)

#print axioms geometric_of_regular
#print axioms good_fibers_of_regular



/-- Unconditional verification of the complete dyadic estimates in §4. -/
theorem geometric_input : GeometricInput := geometric_of_regular @RegularBoxes.regular

theorem dyadic_input : DyadicInput := dyadic_of_geometry geometric_input

theorem good_fibers : GoodFibers := good_fibers_of_dyadic dyadic_input

/-- Cubic lower bound on the two actual CRT groups. -/
theorem sharp_lower :
    ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
      Real.exp (-C*(logB B)^3) ≤ mass B ∧
      ∀ h : 840 ≤ B, Real.exp (-C*(logB B)^3) ≤ condMass B h :=
  lower_from_good_fibers good_fibers

#print axioms geometric_input
#print axioms dyadic_input
#print axioms good_fibers
#print axioms sharp_lower

end
end QuarterBarrier.Manuscript.LowerCRT

