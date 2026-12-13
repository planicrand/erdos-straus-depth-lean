import QuarterBarrier.V06Wave5FiberLoads

/-! # Power choices for the combined first- and sixth-moment score in §4
No estimates about witnesses enter these comparisons.  The implied constant
for the small-variable envelope may depend on the choices of ρ and D. -/
open Filter
namespace QuarterBarrier.Manuscript.LowerCRT.FiberLoads
noncomputable section

private def Up (L a u : ℝ) : Prop := 0 ≤ a ∧ a ≤ L^u
variable {L a b u v : ℝ}

private lemma Up.raise (h : Up L a u) (hL : 1 ≤ L) (hu : u ≤ v) : Up L a v :=
  ⟨h.1, h.2.trans (Real.rpow_le_rpow_of_exponent_le hL hu)⟩

private lemma Up.prod (h : Up L a u) (hL : 0 < L) (h' : Up L b v) : Up L (a*b) (u+v) := by
  refine ⟨mul_nonneg h.1 h'.1,?_⟩
  rw [Real.rpow_add hL]
  exact mul_le_mul h.2 h'.2 h'.1 (by positivity)

private lemma Up.power (h : Up L a u) (hL : 0 < L) (j : ℕ) : Up L (a^j) (u*j) := by
  refine ⟨pow_nonneg h.1 _,?_⟩
  rw [Real.rpow_mul_natCast hL.le]
  exact pow_le_pow_left₀ h.1 h.2 _

private lemma Up.quot (h : Up L a u) (hL : 0 < L) (h' : L^v ≤ b) (j : ℕ) :
    Up L (a/b^j) (u-v*j) := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) h'
  refine ⟨div_nonneg h.1 (by positivity),?_⟩
  rw [Real.rpow_sub hL,Real.rpow_mul_natCast hL.le]
  exact (div_le_div_of_nonneg_right h.2 (by positivity : 0 ≤ b^j)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) h' _))

private lemma Up.root (h : Up L a u) (hL : 0 < L) : Up L (Real.sqrt a) (u/2) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [← Real.rpow_mul_natCast hL.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  exact h.2

private lemma log_nn (n : ℕ) : 0 ≤ logB n := by
  by_cases hn : n = 0
  · simp [hn,logB]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : (1:ℝ) ≤ n)

variable {B y : ℕ} {ρ C T : ℝ} {K : ℕ}

private lemma cost_inputs (hL : 1 ≤ logB B) (hr : 0 < ρ) (hT : 1 ≤ T)
    (hC : 0 < C) (hc : C ≤ (logB B)^ρ) (hk : (K:ℝ) ≤ T)
    (hρ : ρ * (1+2*K) ≤ 1/16)
    (h2 : 2 ≤ (logB B)^ρ) (hy : 1+logB y ≤ (logB B)^ρ)
    (d : Cut B y) (hH : logB d.H ≤ (logB B)^ρ)
    (hS : (logB B)^ρ / 10 ≤ Real.log d.S) (ht : (logB B)^(-ρ/2) ≤ d.θ)
    (hex : 1000*T * Real.log (logB B) ≤ (logB B)^(ρ/2)) :
    Up (logB B) (factor C K y) (1/16) ∧
    Up (logB B) (factor C K d.H) (1/16) ∧
    Up (logB B) (factor C K B) (3*T) ∧
    Up (logB B) (tailFactor d C K) (-20*T) := by
  have hp : 0 < logB B := lt_of_lt_of_le zero_lt_one hL
  have hρ' : ρ ≤ 1/16 := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  have uc : Up (logB B) C ρ := ⟨hC.le,hc⟩
  have uy : Up (logB B) (1+logB y) ρ := ⟨by linarith [log_nn y],hy⟩
  have uh : Up (logB B) (1+logB d.H) (ρ+ρ) := by
    refine ⟨by linarith [log_nn d.H],?_⟩
    rw [Real.rpow_add hp]
    nlinarith
  have ub : Up (logB B) (1+logB B) 2 := by
    refine ⟨by linarith,?_⟩
    rw [Real.rpow_two]
    have h3 := h2.trans ((Real.rpow_le_rpow_of_exponent_le hL (by linarith : ρ ≤ 1)).trans_eq
      (Real.rpow_one _))
    nlinarith
  have uf : Up (logB B) (factor C K B) (3*T) :=
    (uc.prod hp (ub.power hp K)).raise hL (by linarith)
  refine ⟨(uc.prod hp (uy.power hp K)).raise hL (by nlinarith [Nat.cast_nonneg (α:=ℝ) K]),
    (uc.prod hp (uh.power hp K)).raise hL (by nlinarith), uf, ?_⟩
  have us : Up (logB B) (d.S^(-d.θ)) (-100*T) := by
    have hs : 0 < d.S := lt_of_lt_of_le zero_lt_one d.hS
    refine ⟨by positivity,(Real.log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
    rw [Real.log_rpow hs,Real.log_rpow hp]
    have he := mul_le_mul ht hS (by positivity) d.hθ.le
    rw [← mul_div_assoc, ← Real.rpow_add hp, show -ρ/2+ρ = ρ/2 by ring] at he
    linarith
  have ul : Up (logB B) (logB B) 1 := ⟨hp.le, (Real.rpow_one _).symm.le⟩
  exact ((uf.prod hp (((uc.prod hp ul).prod hp us).prod hp (uy.power hp 12))).root hp).raise hL
    (by norm_num; linarith)

private lemma score {C₁ C₆ : ℝ} {K₁ K₆ : ℕ} (d : Cut B y)
    (hL : 1 ≤ logB B) (hT : 1 ≤ T) (hy : (logB B)^3 ≤ (y:ℝ))
    (hQ : (logB B)^(6*T) ≤ (d.Q : ℝ))
    (hU : d.U ≤ (logB B)^(2+1/16:ℝ))
    (hsmall : 16 ≤ (logB B)^(1/2:ℝ))
    (ht : Up (logB B) (100*Real.log (logB B)) (1/16))
    (h₁ : Up (logB B) (factor C₁ K₁ y) (1/16) ∧
    Up (logB B) (factor C₁ K₁ d.H) (1/16) ∧
    Up (logB B) (factor C₁ K₁ B) (3*T) ∧
    Up (logB B) (tailFactor d C₁ K₁) (-20*T))
    (h₆ : Up (logB B) (factor C₆ K₆ y) (1/16) ∧
    Up (logB B) (factor C₆ K₆ d.H) (1/16) ∧
    Up (logB B) (factor C₆ K₆ B) (3*T) ∧
    Up (logB B) (tailFactor d C₆ K₆) (-20*T)) :
    firstBudget d C₁ K₁ / (logB B)^3 +
      sixthBudget d C₆ K₆ / (1/(100*Real.log (logB B)))^6 ≤ 1/2 := by
  have hp : 0 < logB B := lt_of_lt_of_le zero_lt_one hL
  have one {a u : ℝ} (h : Up (logB B) a u) (hu : u ≤ -(1/2)) : a ≤ 1/16 := by
    refine (h.raise hL hu).2.trans ?_
    rw [Real.rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hsmall
  have w : (logB B)^(1:ℝ) ≤ logB B := (Real.rpow_one _).le
  have z : (logB B)^(3:ℝ) ≤ (y:ℝ) := by norm_cast
  have u : Up (logB B) d.U (2+1/16) := ⟨d.hU,hU⟩
  obtain ⟨a,b,c,e⟩ := h₁
  obtain ⟨a',b',c',e'⟩ := h₆
  have t := ht.power hp 6
  have s₁ : shortCost C₁ K₁ y d.H 1 / (logB B)^3 ≤ 1/16 :=
    one (((a.prod hp (b.power hp 0)).prod hp b).quot hp w 3) (by norm_num)
  have t₁ : tailCost d C₁ K₁ 1 / (logB B)^3 ≤ 1/16 :=
    one (((a.prod hp (c.power hp 0)).prod hp e).quot hp w 3) (by norm_num; linarith)
  have u₁ : smallCost d C₁ K₁ 1 / (logB B)^3 ≤ 1/16 :=
    one ((a.prod hp (u.power hp 1)).quot hp w 3) (by norm_num)
  have s₆ := one ((((a'.prod hp (b'.power hp 5)).prod hp b').quot hp z 4).prod hp t)
    (by norm_num)
  have t₆ := one ((((a'.prod hp (c'.power hp 5)).prod hp e').quot hp z 4).prod hp t)
    (by norm_num;linarith)
  have v₆ := one ((((a'.prod hp (c'.power hp 5)).prod hp c').quot hp hQ 4).prod hp t)
    (by norm_num; linarith)
  have u₆ := one (((a'.prod hp (u.power hp 6)).quot hp z 5).prod hp t) (by norm_num)
  unfold firstBudget sixthBudget
  rw [one_div, inv_pow, div_inv_eq_mul]
  simp only [add_div,add_mul,shortCost,tailCost,smallCost,Nat.reduceSub] at *
  linarith only [s₁,t₁,u₁,s₆,t₆,v₆,u₆]


private lemma log_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ B : ℕ in atTop, b * Real.log (logB B) ≤ (logB B)^a := by
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    hl.eventually ((isLittleO_log_rpow_atTop ha).bound (inv_pos.mpr hb))] with B hL h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp h

set_option maxHeartbeats 900000 in
/-- Uniform cutoff selection.  The choice of powers precedes the bound C on
the small-variable boxes; no restriction on their implied constant is needed. -/
theorem scalar_budget {C₁ C₆ : ℝ} (h₁ : 0 < C₁) (h₆ : 0 < C₆) (K₁ K₆ : ℕ) :
    ∃ (ρ : ℝ) (D : ℕ), 0 < ρ ∧ ρ < 1/10 ∧ 5 ≤ D ∧
    ∀ C : ℝ, ∀ᶠ B : ℕ in atTop, ∀ y : ℕ,
    (logB B)^3 ≤ (y:ℝ) → (y:ℝ) ≤ (logB B)^5 → ∀ d : Cut B y,
    logB d.H ≤ (logB B)^ρ → (logB B)^D ≤ (d.Q : ℝ) →
    (logB B)^ρ / 10 ≤ Real.log d.S → (logB B)^(-ρ/2) ≤ d.θ →
    d.U ≤ C * (logB B)^(2+ρ) →
    firstBudget d C₁ K₁ / (logB B)^3 +
      sixthBudget d C₆ K₆ / (1/(100*Real.log (logB B)))^6 ≤ 1/2 := by
  let N := K₁+K₆+1
  let T := (N:ℝ)
  have hT : 1 ≤ T := by unfold T; exact_mod_cast (show 1 ≤ N by unfold N; omega)
  have hk₁ : (K₁:ℝ) ≤ T := by unfold T; exact_mod_cast (show K₁ ≤ N by unfold N;omega)
  have hk₆ : (K₆:ℝ) ≤ T := by unfold T; exact_mod_cast (show K₆ ≤ N by unfold N;omega)
  let ρ := 1/(100*T)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ*(100*T) = 1 := one_div_mul_cancel (by positivity)
  have hρ' : 2*ρ ≤ 1/16 := by nlinarith
  refine ⟨ρ,6*N,hr,by linarith,by unfold N; omega,?_⟩
  intro C
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_rpow_atTop hr).comp hl
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_ge_atTop C₁),
    hlim.eventually (eventually_ge_atTop C₆),
    hlim.eventually (eventually_ge_atTop C),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hl).eventually
      (eventually_ge_atTop 16), log_bound ρ 100 hr (by norm_num),
    log_bound (ρ/2) (1000*T) (by positivity) (by positivity)] with B hL hll h2 hc₁ hc₆ hc hsmall ht hex
  simp only [Function.comp_apply] at hll h2 hc₁ hc₆ hc hsmall
  intro y hy hy' d hH hQ hS hθ hU
  have hp : 0 < logB B := lt_of_lt_of_le zero_lt_one hL
  have hY : 1+logB y ≤ (logB B)^ρ := by
    have hlog := Real.log_le_log (lt_of_lt_of_le (by positivity) hy) hy'
    rw [Real.log_pow,Nat.cast_ofNat] at hlog
    change 1+Real.log (y:ℝ) ≤ _
    linarith
  have hu : d.U ≤ (logB B)^(2+1/16:ℝ) := by
    refine hU.trans ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (logB B)^(2+ρ))).trans ?_)
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hq : (logB B)^(6*T) ≤ (d.Q:ℝ) := by
    rw [← Real.rpow_natCast] at hQ
    push_cast at hQ
    exact hQ
  exact score d hL hT hy hq hu hsmall
    ⟨by linarith,ht.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))⟩
    (cost_inputs hL hr hT h₁ hc₁ hk₁ (by nlinarith) h2 hY d hH hS hθ hex)
    (cost_inputs hL hr hT h₆ hc₆ hk₆ (by nlinarith) h2 hY d hH hS hθ hex)

#print axioms scalar_budget
end
end QuarterBarrier.Manuscript.LowerCRT.FiberLoads
