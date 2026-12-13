import QuarterBarrier.V06Wave5FiberScalar
import QuarterBarrier.V06Wave5DyadicProgression
import QuarterBarrier.V06Wave6LocalScales

/-! # Choosing all scalar cutoffs in §4
The moment exponents are chosen before the dyadic constants and the
constant multiplying L³ log L is chosen last, to avoid circularity. -/

open Filter
namespace QuarterBarrier.Manuscript.LowerCRT.FiberLoads
noncomputable section

def GeometricInput : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1/10 → ∀ D : ℕ, 5 ≤ D →
    ∃ A U : ℝ, 0 < A ∧ 0 < U ∧ ∀ᶠ B : ℕ in atTop, ∀ y : ℕ,
      (logB B)^3 ≤ (y:ℝ) → (y:ℝ) ≤ (logB B)^5 →
      ∃ V : ℕ → Finset ℕ, (∀ R, V R ⊆ witnessClasses R) ∧
      ∀ d : Cut B y, d.V = V → d.H = ⌊Real.exp ((logB B)^ρ)⌋₊ →
        d.Q = ⌈(logB B)^D⌉₊ → d.S = Real.exp ((logB B)^ρ/10) →
        d.A = A*(logB B)^3 → d.U = U*(logB B)^(2+ρ) →
        BoxEstimates d (1+1/Real.log (logB B))

private lemma limit : Tendsto logB atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ B : ℕ in atTop, b * Real.log (logB B) ≤ (logB B)^a := by
  filter_upwards [limit.eventually (eventually_ge_atTop 1),
    limit.eventually ((isLittleO_log_rpow_atTop ha).bound (inv_pos.mpr hb))] with B hL h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp h

private lemma log_cost {a : ℝ} (ha : 1 ≤ a) :
    1 / (2*a) ≤ Real.log (1+1/a) := by
  have hp : 0 < a := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  have he : 1-(1+1/a)⁻¹ = 1/(a+1) := by field_simp; ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma y_bounds {L A : ℝ} (hL : 2 ≤ L) (hl : 1 ≤ Real.log L)
    (hA : 0 < A) (hK : 20*A + 2 ≤ L) :
    let K := 20*A + 1
    let y := ⌈K*L^3*Real.log L⌉₊
    7 ≤ y ∧ L^3 ≤ (y:ℝ) ∧ (y:ℝ) ≤ L^5 ∧ (y:ℝ) ≤ (K+1)*L^3*Real.log L ∧
      A*L^3 / (y:ℝ) + 3*(1/(100*Real.log L)) ≤ Real.log (1+1/Real.log L)/2 := by
  intro K y
  have hp : 0 < L := by linarith
  have ht : 0 < Real.log L := by linarith
  have hk : 1 ≤ K := by unfold K; linarith
  have hx : K*L^3*Real.log L ≤ (y:ℝ) := Nat.le_ceil _
  have h₈ : (7:ℝ) ≤ L^3 := by
    exact le_trans (by norm_num : (7:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hL _)
  have h₃ : L^3 ≤ (y:ℝ) := by
    refine le_trans ?_ hx
    exact (le_mul_of_one_le_left (by positivity) hk).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have hhi : (y:ℝ) ≤ (K+1)*L^3*Real.log L := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ K*L^3*Real.log L)).le.trans ?_
    nlinarith [show 1 ≤ L^3 * Real.log L from one_le_mul_of_one_le_of_one_le
      (by linarith) hl]
  refine ⟨by exact_mod_cast (h₈.trans h₃), h₃, hhi.trans ?_, hhi, ?_⟩
  · have he : K+1 ≤ L := by unfold K; linarith
    have he' : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hp]
    calc
      _ ≤ L*L^3*L := by gcongr
      _ = _ := by ring
  · have hy : 0 < (y:ℝ) := by linarith
    have hq : A*L^3 / (y:ℝ) ≤ 1/(20*Real.log L) := by
      rw [div_le_div_iff₀ hy (by positivity),one_mul]
      unfold K at hx
      nlinarith [show 0 ≤ L^3 * Real.log L by positivity]
    have he := log_cost hl
    calc
      _ ≤ 1/(20*Real.log L) + 3*(1/(100*Real.log L)) := by gcongr
      _ ≤ (1 / (2*Real.log L))/2 := by field_simp; norm_num
      _ ≤ _ := by gcongr

private lemma power_cut {L ρ : ℝ} (hL : 2 ≤ L) (hr : 0 < ρ) (hr' : ρ < 1/10)
    (hbig : 2 ≤ L^ρ) (hlog : 5*Real.log L ≤ L^(ρ/2))
    (hsmall : 2 ≤ L^(ρ/2)) {B y : ℕ} (hB : L = logB B) (hB' : 0 < B)
    (hy : 7 ≤ y) (hy' : (y:ℝ) ≤ L^5) :
    2 ≤ ⌊Real.exp (L^ρ)⌋₊ ∧ ⌊Real.exp (L^ρ)⌋₊ ≤ B ∧
    logB ⌊Real.exp (L^ρ)⌋₊ ≤ L^ρ ∧
    L^(-ρ/2) ≤ 1/2 ∧ L^(-ρ/2)*logB y ≤ 1 := by
  have hp : 0 < L := by linarith
  have h₁ : 2 ≤ ⌊Real.exp (L^ρ)⌋₊ :=
    Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (L^ρ)])
  have he : Real.exp (L^ρ) ≤ (B:ℝ) := by
    have h : L^ρ ≤ L := (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ L) (by linarith : ρ ≤ 1)).trans_eq (Real.rpow_one _)
    have hbe : Real.exp L = B := by rw [hB,logB,Real.exp_log (by positivity)]
    exact (Real.exp_le_exp.mpr h).trans_eq hbe
  have h₂ := Nat.floor_le (Real.exp_pos (L^ρ)).le
  have h₃ : (0:ℝ) < ⌊Real.exp (L^ρ)⌋₊ := by exact_mod_cast (by omega : 0 < ⌊Real.exp (L^ρ)⌋₊)
  have h₄ := Real.log_le_log (by exact_mod_cast (by omega : 0 < y) : 0 < (y:ℝ)) hy'
  rw [Real.log_pow,Nat.cast_ofNat] at h₄
  refine ⟨h₁,by exact_mod_cast h₂.trans he, (Real.log_le_iff_le_exp h₃).mpr h₂,?_⟩
  rw [neg_div, Real.rpow_neg hp.le]
  exact ⟨by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hsmall,
    (inv_mul_le_iff₀ (by positivity)).mpr (by rw [mul_one]; exact h₄.trans hlog)⟩


private lemma q_bound (D : ℕ) :
    ∀ᶠ B : ℕ in atTop, ⌈(logB B)^D⌉₊ ≤ B := by
  filter_upwards [limit.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    limit.eventually ((Real.isLittleO_pow_exp_atTop (n := D)).bound zero_lt_one)] with B hL hb h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _),
    abs_of_pos (Real.exp_pos _),one_mul] at h
  rw [Nat.ceil_le]
  exact h.trans_eq (Real.exp_log (by exact_mod_cast hb : (0:ℝ) < B))

set_option maxHeartbeats 1200000 in
theorem dyadic_of_geometry (hg : GeometricInput) : DyadicInput := by
  intro C₁ C₆ K₁ K₆ h₁ h₆
  obtain ⟨ρ,D,hr,hr',hD,hsc⟩ := scalar_budget h₁ h₆ K₁ K₆
  obtain ⟨A,U,hA,hU,ha⟩ := hg ρ hr hr' D hD
  let k := 20*A+1
  let C₀ := Real.log 1680 + 4*(k+1)
  have hk : 1 ≤ k+1 := by unfold k; linarith
  have hC₀ : 0 < C₀ := by
    unfold C₀
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1680)]
  let C := C₀ + 2*(A+3)
  have goal : ∀ᶠ B : ℕ in atTop, ∃ D' T : ℝ,
      D' + 2*T ≤ C*(logB B)^3 ∧ Affordable B C₁ C₆ K₁ K₆ D' T := by
    filter_upwards [ha,hsc U,prime_cost hk,q_bound D,
      limit.eventually (eventually_ge_atTop 2),
      limit.eventually (eventually_ge_atTop (20*A+2)),
      (Real.tendsto_log_atTop.comp limit).eventually (eventually_ge_atTop 1),
      ((tendsto_rpow_atTop hr).comp limit).eventually (eventually_ge_atTop 2),
      ((tendsto_rpow_atTop (by positivity : 0 < ρ/2)).comp limit).eventually
        (eventually_ge_atTop 2), log_bound (ρ/2) 5 (by positivity) (by norm_num),
        eventually_ge_atTop 1] with B hgeom hscore hprime hQB hL hkL hll hbig hsmall hlog hB
    simp only [Function.comp_apply] at hll hbig hsmall
    let L := logB B
    let y := ⌈k*L^3*Real.log L⌉₊
    have hp : 0 < L := by unfold L; linarith
    have hl : 0 < Real.log L := by unfold L; linarith
    obtain ⟨hy,hyl,hyu,hyp,hfree⟩ := y_bounds hL hll hA hkL
    obtain ⟨V,hV,hv⟩ := hgeom y hyl hyu
    obtain ⟨hH,hHB,hHL,ht,hty⟩ := power_cut hL hr hr' hbig hlog hsmall rfl hB hy hyu
    have hq : L^D ≤ (⌈L^D⌉₊ : ℝ) := Nat.le_ceil _
    have hyq : y ≤ ⌈L^D⌉₊ := by
      exact_mod_cast hyu.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ logB B) hD).trans hq)
    let d : Cut B y :=
      { H := ⌊Real.exp (L^ρ)⌋₊, Q := ⌈L^D⌉₊, S := Real.exp (L^ρ/10), θ := L^(-ρ/2),
        V := V, U := U*L^(2+ρ), A := A*L^3,
        hH := hH, hHB := hHB, hQ := hyq, hQB := hQB,
        hS := Real.one_le_exp_iff.mpr (by positivity), hθ := by positivity,
        ht := ht, hty := hty, hV := hV, hU := by positivity, hA := by positivity }
    have hS : L^ρ/10 ≤ Real.log d.S := (Real.log_exp _).symm.le
    have hc : 1+1/Real.log L ≤ 2 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hll]
    refine ⟨C₀*L^3,(A+3)*L^3,?_,y,1+1/Real.log L,L^3,1/(100*Real.log L),d,hy,
      le_add_of_nonneg_right (by positivity),hc,by positivity,by positivity,
      hv d rfl rfl rfl rfl rfl rfl,
      hscore y hyl hyu d hHL hq hS le_rfl le_rfl,hfree,hprime y hyp,?_⟩
    · unfold C L; exact le_of_eq (by ring)
    · change A*L^3 + 3*L^3 ≤ _
      exact le_of_eq (by ring)
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp goal
  exact ⟨C, by unfold C; positivity, max B₀ 840, le_max_right _ _,
    fun B hB => hB₀ B (le_trans (le_max_left _ _) hB)⟩

theorem good_fibers_of_geometry (h : GeometricInput) : GoodFibers :=
  good_fibers_of_dyadic (dyadic_of_geometry h)

#print axioms dyadic_of_geometry
#print axioms good_fibers_of_geometry


lemma dyadic_growth {B n : ℕ} (hB : 0 < B) (hL : 4 ≤ logB B) (hn : n ≤ 2*B) :
    (1+logB n)^((1 + 1/Real.log (logB B)) - 1) ≤ Real.exp 2 := by
  have hp : 0 < logB B := by linarith
  have hl : 0 < Real.log (logB B) := Real.log_pos (by linarith)
  have hh : 0 ≤ logB n ∧ logB n ≤ 1 + logB B := by
    by_cases he : n = 0
    · have ha : logB n = 0 := by simp [he,logB]
      constructor <;> linarith
    have nh : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr he)
    have ha := Real.log_le_log (by linarith : (0:ℝ)<n)
      (by exact_mod_cast hn : (n:ℝ) ≤ 2*(B:ℝ))
    rw [Real.log_mul (by norm_num) (by positivity)] at ha
    exact ⟨Real.log_nonneg nh,ha.trans (add_le_add
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) le_rfl)⟩
  have hhi : 1+logB n ≤ (logB B)^2 := by nlinarith [hh.2]
  have hn' : 0 < 1+logB n := by linarith [hh.1]
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_rpow hn',add_sub_cancel_left,
    one_div,inv_mul_le_iff₀ hl]
  have h := Real.log_le_log hn' hhi
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith

/-- Size constraints for the dyadic axes, including the shift by one
arising from integer rounding of Q and the floor at H. -/
lemma box_thresholds (ρ : ℝ) (hr : 0 < ρ) (D : ℕ) :
    ∀ᶠ B : ℕ in atTop,
      32*64^3 ≤ ⌊Real.exp ((logB B)^ρ)⌋₊ ∧
      32*(Real.exp ((logB B)^ρ/10) * (⌈(logB B)^D⌉₊:ℝ))^9 ≤
        (⌊Real.exp ((logB B)^ρ)⌋₊:ℝ) := by
  filter_upwards [limit.eventually (eventually_ge_atTop 1),
      (Real.tendsto_log_atTop.comp limit).eventually (eventually_ge_atTop 1),
      ((tendsto_rpow_atTop hr).comp limit).eventually (eventually_ge_atTop (32*64^3:ℝ)),
      log_bound ρ (1000*((D:ℝ)+1)) hr (by positivity)] with B hL hll hbig hsmall
  simp only [Function.comp_apply] at hbig hll
  let L := logB B
  let Q := ⌈L^D⌉₊
  let X := L^ρ
  have hp : 0 < L := by unfold L; linarith
  have he : 1 ≤ L^D := one_le_pow₀ hL
  have hq : (0:ℝ) < Q := lt_of_lt_of_le (by positivity : 0 < L^D) (Nat.le_ceil _)
  have hq' : (Q:ℝ) ≤ 2*L^D := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^D)).le.trans (by linarith)
  have hQ := Real.log_le_log hq hq'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hQ
  have hQ' : Real.log Q ≤ X/1000 := by
    change 1000*((D:ℝ)+1)*Real.log L ≤ X at hsmall
    change 1 ≤ Real.log L at hll
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hbase : (32*64^3:ℕ) ≤ ⌊Real.exp X⌋₊ := by
    apply Nat.le_floor
    push_cast
    change 32*64^3 ≤ X at hbig
    linarith [Real.add_one_le_exp X]
  refine ⟨hbase,?_⟩
  have hsq : 2 * (32*(Real.exp (X/10)*(Q:ℝ))^9) ≤ Real.exp X := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hq.ne', Real.log_exp, Nat.cast_ofNat]
    change 32*64^3 ≤ X at hbig
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  have hlarge : (1:ℝ) ≤ (⌊Real.exp X⌋₊:ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊Real.exp X⌋₊)
  change 32*(Real.exp (X/10)*(Q:ℝ))^9 ≤ (⌊Real.exp X⌋₊:ℝ)
  linarith [Nat.lt_floor_add_one (Real.exp X)]

#print axioms box_thresholds


theorem dyadic_card :
    ∀ᶠ B : ℕ in atTop, ((Nat.log 2 B+1:ℕ):ℝ)^3 ≤ 125 * (logB B)^3 := by
  filter_upwards [limit.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with B hL hB
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hx : (2:ℝ)^(Nat.log 2 B) ≤ (B:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0)
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at h
  change (Nat.log 2 B:ℝ)*Real.log 2 ≤ logB B at h
  push_cast
  calc
    _ ≤ (5*logB B)^3 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 B)]
    _ = _ := by ring

#print axioms dyadic_card


theorem dyadic_sizes (ρ : ℝ) (hr : 0 < ρ) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∀ᶠ B : ℕ in atTop, ∀ y : ℕ,
    (logB B)^3 ≤ (y:ℝ) → (y:ℝ) ≤ (logB B)^5 → ∀ s q N : ℕ, 0 < s → 0 < q →
    (s:ℝ) ≤ Real.exp ((logB B)^ρ/10) → q ≤ ⌈(logB B)^D⌉₊ → N ≤ B →
    ⌊Real.exp ((logB B)^ρ)⌋₊ < 32*N^3 →
    64 ≤ N ∧ (s*q)^3 ≤ N ∧
    K*logB y*(1+Real.log (logB y)) ≤ logB (Progression.length N (s*q)) ∧
    (1+logB (Progression.length N (s*q)))^((1+1/Real.log (logB B))-1) ≤ δ := by
  refine ⟨Real.exp 2,Real.exp_pos _,?_⟩
  intro K hK
  filter_upwards [local_scales hr D K hK,limit.eventually_ge_atTop 4,
    eventually_ge_atTop 1] with B h hL hB
  intro y hy hy' s q N hs hq hs' hq' hn hN
  obtain ⟨ha,hb,hc⟩ := h y hy hy' N s q hN hs hs' hq hq'
  refine ⟨hb,ha,hc,dyadic_growth hB hL ?_⟩
  unfold Progression.length
  have := Nat.div_le_self N (s*q)
  omega

#print axioms dyadic_sizes

end
end QuarterBarrier.Manuscript.LowerCRT.FiberLoads

