import ESCBudgetEnvelope

open Filter
open scoped BigOperators
noncomputable section
namespace ESCBudgetGrowth

def bound (α : ℝ) (X : ℕ) : ℕ := ⌊Real.exp ((Real.log (X:ℝ))^α)⌋₊
def height (D : ℝ) (B : ℕ) : ℝ := D*(1+Real.log (B:ℝ))^40
def rounded (X : ℕ) : ℕ := 4*(X/4)

theorem params_eventually (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∀ᶠ X : ℕ in atTop,
      576 ≤ X ∧ 840 ≤ bound α X ∧ bound α X < X/2 ∧
      1 ≤ Real.log (X:ℝ) ∧
      Real.log (bound α X : ℝ) ≤ (Real.log (X:ℝ))^α ∧ (X:ℝ)/2 ≤ (rounded X:ℝ) := by
  have hLX : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdepth : Tendsto (fun L : ℝ => Real.exp (L^α)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hα)
  have hs := hLX.eventually (eventually_pow_absorbed 1 α (1/2) hα' (by norm_num))
  filter_upwards [eventually_ge_atTop (576:ℕ), hLX.eventually (eventually_ge_atTop (8:ℝ)),
     (hdepth.comp hLX).eventually (eventually_ge_atTop (840:ℝ)), hs] with X hX hL hlow hsmall
  let L := Real.log (X:ℝ)
  have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0 < X by omega)
  have heX : Real.exp L = X := Real.exp_log hX0
  have hB840 : 840 ≤ bound α X := by
    unfold bound
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast hlow)
  have hfloor : (bound α X : ℝ) ≤ Real.exp (L^α) := by
    exact Nat.floor_le (Real.exp_pos _).le
  have hB0 : (0:ℝ) < bound α X := by exact_mod_cast (show 0 < bound α X by omega)
  have hlogB : Real.log (bound α X:ℝ) ≤ L^α := by
    rw [← Real.log_exp (L^α)]
    exact Real.log_le_log hB0 hfloor
  have hsmall' : L^α ≤ L/2 := by change 1 * L^α ≤ (1/2)*L at hsmall; linarith
  have he4 : (4:ℝ) ≤ Real.exp (L/2) := by
    have hb := Real.add_one_le_exp (L/2)
    change 8 ≤ L at hL
    linarith
  have hBX : 4*(bound α X:ℝ) ≤ X := by
    calc
      _ ≤ 4*Real.exp (L^α) := mul_le_mul_of_nonneg_left hfloor (by norm_num)
      _ ≤ 4*Real.exp (L/2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall') (by norm_num)
      _ ≤ Real.exp (L/2)*Real.exp (L/2) :=
        mul_le_mul_of_nonneg_right he4 (Real.exp_nonneg _)
      _ = X := by rw [← Real.exp_add, show L/2+L/2=L by ring, heX]
  have hBX' : 4*bound α X ≤ X := by exact_mod_cast hBX
  have hr : X ≤ 2*rounded X := by unfold rounded; omega
  have hr' : (X:ℝ) ≤ 2*(rounded X:ℝ) := by exact_mod_cast hr
  exact ⟨hX,hB840,by omega,by linarith,hlogB,by linarith⟩

theorem height_ge_one (D : ℝ) (hD : 1 ≤ D) {B : ℕ} (hB : 840 ≤ B) :
    1 ≤ height D B := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hpow : 1 ≤ (1+Real.log (B:ℝ))^40 := one_le_pow₀ (by linarith [Real.log_nonneg hb])
  unfold height
  exact one_le_mul_of_one_le_of_one_le hD hpow

/-- An actual finite input supplies these raw measurements; no error budget,
counting assertion, or asymptotic growth claim is assumed. -/
structure Raw (B : ℕ) (H K : ℝ) where
  M : ℕ
  m : ℝ
  N : ℕ
  k : ℕ
  W : ℝ
  hM : 0 < M
  hlogM : Real.log (M:ℝ) ≤ 204*H*(1+Real.log (B:ℝ))^2
  hm0 : 0 ≤ m
  hm : m ≤ 300*(H+1+Real.log (B:ℝ))*(1+Real.log (B:ℝ))
  hN : (N:ℝ) ≤ (B:ℝ)*(100*(H+1+Real.log (B:ℝ)))
  hk : (k:ℝ) ≤ K*(m+10*H)^2
  hW0 : 0 ≤ W
  hW : W ≤ 2*((k:ℝ)+1)*((N:ℝ)+1)^k

/-- Fully assembles the analytic budget once the finite producer supplies a row.
Payload can retain dependent data (CRT class, encoding and polynomial). -/
theorem assemble (D K α : ℝ) (hD : 1 ≤ D) (hK : 0 < K) (hα : 0 < α)
    (hα' : α < 1/83)
    (Payload : ∀ (B : ℕ) (H : ℝ), Raw B H K → Prop)
    (produce : ∀ B : ℕ, 840 ≤ B →
      ∃ r : Raw B (height D B) K, Payload B (height D B) r) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let B := bound α X
      let H := height D B
      576 ≤ X ∧ B < X/2 ∧ 1 ≤ H ∧
      ∃ r : Raw B H K, Payload B H r ∧
        ((1+Real.exp (-10*H))*Real.exp (-10*H) + r.W*apError (X:ℝ) (r.M:ℝ) (B:ℝ) r.k
          ≤ Real.exp (-4*H)/2) ∧
        (((X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^(42*α))) *
          ((16*(r.M.totient:ℝ)/(rounded X:ℝ))*Real.log (X:ℝ)) ≤ Real.exp (-4*H)/2) := by
  obtain ⟨A,hA,he⟩ := envelope D K α hD hK hα
  obtain ⟨C,hC,hm⟩ := main_eventually A (42*α) hA (by linarith)
  have ha := margin_eventually A (83*α) (by linarith)
  have hLX : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := params_eventually α hα (by linarith)
  have hfinish : ∀ᶠ X : ℕ in atTop, let B := bound α X; let H := height D B
      576 ≤ X ∧ B < X/2 ∧ 1 ≤ H ∧
      ∃ r : Raw B H K, Payload B H r ∧
        ((1+Real.exp (-10*H))*Real.exp (-10*H) + r.W*apError (X:ℝ) (r.M:ℝ) (B:ℝ) r.k
          ≤ Real.exp (-4*H)/2) ∧
        (((X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^(42*α))) *
          ((16*(r.M.totient:ℝ)/(rounded X:ℝ))*Real.log (X:ℝ)) ≤ Real.exp (-4*H)/2) := by
    filter_upwards [hs,hLX.eventually hm,hLX.eventually ha] with X hX hmain hmargin
    obtain ⟨hX,hB840,hBX,hL,hBpow,hY⟩ := hX
    let B := bound α X
    let H := height D B
    have hH : 1 ≤ H := height_ge_one D hD hB840
    obtain ⟨r,hr⟩ := produce B hB840
    have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    have hM1 : (1:ℝ) ≤ r.M := by exact_mod_cast r.hM
    have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hMX : (0:ℝ) < r.M := by exact_mod_cast r.hM
    obtain ⟨hH42,hM42,hH83,hT,hweight⟩ := he (Real.log (X:ℝ)) B r.M H r.m r.N r.k
      hL hB1 hM1 hBpow le_rfl (by linarith) r.hlogM r.hm0 r.hm r.hN r.hk
    have hW := (exp_support_bound r.N r.k r.W r.hW).trans (Real.exp_le_exp.mpr hweight)
    have hφ : (r.M.totient:ℝ) ≤ (r.M:ℝ) := by exact_mod_cast Nat.totient_le r.M
    have hY' : Real.exp (Real.log (X:ℝ))/2 ≤ (rounded X:ℝ) := by simpa [Real.exp_log hX0] using hY
    refine ⟨hX,hBX,hH,r,hr,?_,?_⟩
    · simpa only [Real.exp_log hX0] using hmargin H r.M B r.W r.k
        hH hM1 hB1 r.hW0 hH83 hT hW
    · simpa only [Real.exp_log hX0] using hmain H r.M r.M.totient (rounded X)
        hH42 hM42 hMX (by positivity) hφ hY'
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hfinish
  exact ⟨C,hC,X₀,hX₀⟩

#print axioms params_eventually
#print axioms assemble
end ESCBudgetGrowth
