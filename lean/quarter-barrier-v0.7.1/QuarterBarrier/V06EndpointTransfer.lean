import QuarterBarrier.Manuscript.EndpointClosure
open scoped BigOperators Topology
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
set_option maxHeartbeats 1500000

def EndpointPrimeInput : Prop := DirichletGRH →
  ∀ᶠ X : ℝ in atTop,
    X * Real.exp (-(Real.log X)^(3/4:ℝ)) ≤ ((intervalPrimes X false).card : ℝ) ∧
    ((intervalPrimes X false).card : ℝ) ≤ X ∧
    ∀ B : ℕ, ∀ h : (B:ℝ) ≤ X/2, ∀ χ : GChar B, χ ≠ 1 →
      logConductor B χ ≤ Real.log X/32 →
      ‖moment weight (fun p : ↑(intervalPrimes X false) =>
        χ (endpointPrimeUnit X B h p).val)‖ ≤ Real.exp (-(Real.log X/2)/3)

private theorem ep_shapes {κ : ℝ} (hk : 0 < κ) :
    Tendsto (fun X => quarterCutoff X κ) atTop atTop ∧
    ∀ᶠ X : ℝ in atTop, (quarterCutoff X κ : ℝ) ≤ X/2 ∧
      (κ/2)^3 * (Real.log X)^(3/4:ℝ) ≤ (logB (quarterCutoff X κ))^3 ∧
      (logB (quarterCutoff X κ))^3 ≤ κ^3 * (Real.log X)^(3/4:ℝ) := by
  let S (X : ℝ) := κ * (Real.log X)^(1/4 : ℝ)
  have hs : Tendsto S atTop atTop := ((tendsto_rpow_atTop
      (by norm_num : (0:ℝ) < 1/4)).comp Real.tendsto_log_atTop).const_mul_atTop hk
  have hc : Tendsto (fun X => quarterCutoff X κ) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp hs)
  refine ⟨hc,?_⟩
  filter_upwards [hc.eventually_ge_atTop 1,hs.eventually_ge_atTop (2*Real.log 2),
    hs.eventually_ge_atTop (2*κ^4), hs.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 0, eventually_gt_atTop (0:ℝ)]
    with X hb hs2 hsk hs1 hx hx0
  have hb1 : (1:ℝ) ≤ quarterCutoff X κ := by exact_mod_cast hb
  have hb0 : (0:ℝ) < quarterCutoff X κ := by linarith
  have hu : (quarterCutoff X κ : ℝ) ≤ Real.exp (S X) := Nat.floor_le (Real.exp_pos _).le
  have hd : Real.exp (S X) ≤ 2*(quarterCutoff X κ : ℝ) := by
    have h : Real.exp (S X) < (quarterCutoff X κ : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hlu : logB (quarterCutoff X κ) ≤ S X := by
    simpa only [logB,Real.log_exp] using Real.log_le_log hb0 hu
  have hld : S X/2 ≤ logB (quarterCutoff X κ) := by
    have h := Real.log_le_log (Real.exp_pos _) hd
    rw [Real.log_exp,Real.log_mul (by norm_num) hb0.ne'] at h
    unfold logB; linarith
  have h3 : (S X)^3 = κ^3*(Real.log X)^(3/4:ℝ) := by
    unfold S
    rw [mul_pow,← Real.rpow_mul_natCast hx]; norm_num
  have h4 : (S X)^4 = κ^4*Real.log X := by
    unfold S
    rw [mul_pow,← Real.rpow_mul_natCast hx]; norm_num
  have ha : S X ≤ Real.log X / 2 := by
    have h2 : 2*κ^4 ≤ (S X)^3 := hsk.trans (by
      simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 3 by decide))
    have hr := mul_le_mul_of_nonneg_left h2 (show 0 ≤ S X by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < κ^4 by positivity)
    linarith only [hr,h4]
  refine ⟨?_,?_,?_⟩
  · apply hu.trans
    apply (Real.le_log_iff_exp_le (by positivity : 0 < X/2)).mp
    rw [Real.log_div hx0.ne' (by norm_num)]
    linarith
  · have h := pow_le_pow_left₀ (show 0 ≤ S X / 2 by linarith) hld 3
    rw [div_pow,h3] at h
    rw [div_pow]; linarith only [h]
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ logB (quarterCutoff X κ)) hlu 3).trans_eq h3

private theorem ep_sum (X : ℝ) (B : ℕ) :
    (∑ p ∈ intervalPrimes X true, primeAvoidance B true p) =
      ∑ p ∈ intervalPrimes X false, primeAvoidance B true p := by
  classical
  apply Finset.sum_subset
  · intro p hp
    simp [intervalPrimes] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.1⟩
  · intro p hp hn
    have h : p % 840 ≠ 1 := by
      intro e
      apply hn
      simp [intervalPrimes] at hp ⊢
      exact ⟨hp.1,hp.2.1,hp.2.2,e⟩
    simp [primeAvoidance,h]

private theorem ep_count_of_relative (hi : EndpointPrimeInput) (hg : DirichletGRH)
    (hc : SharpCRTExponent) {κ : ℝ} (hk : 0 < κ)
    (hr : relativeLimit
      (fun X => primeMean X (primeAvoidance (quarterCutoff X κ) true))
      (fun X => avg (F (quarterCutoff X κ) true))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let n := ∑ p ∈ intervalPrimes X true, primeAvoidance (quarterCutoff X κ) true p
      X*Real.exp (-C*(Real.log X)^(3/4 : ℝ)) ≤ n ∧
      n ≤ X*Real.exp (-c*(Real.log X)^(3/4 : ℝ)) := by
  obtain ⟨C,hC,M,_,hm⟩ := progress_lower_from_sharp hc
  obtain ⟨c,hc,N,_,hn⟩ := hc.2
  let d := c*(κ/2)^3/2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,2+C*κ^3,hd,by positivity,?_⟩
  have hT := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp Real.tendsto_log_atTop
  obtain ⟨hcut,hshape⟩ := ep_shapes hk
  unfold relativeLimit at hr
  filter_upwards [hi hg,hcut.eventually_ge_atTop M,hcut.eventually_ge_atTop N,
    hshape,hr.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
      (by norm_num : (1:ℝ) < 2)),hT.eventually_ge_atTop (Real.log 2),
    (hT.const_mul_atTop hd).eventually_ge_atTop (Real.log 2),eventually_gt_atTop (0:ℝ)]
    with X hX hM hN hsh hrel h2 hd2 hx
  let B := quarterCutoff X κ
  let T := (Real.log X)^(3/4:ℝ)
  let n := ∑ p ∈ intervalPrimes X false, primeAvoidance B true p
  let m : ℝ := (intervalPrimes X false).card
  let μ := avg (F B true)
  have hl : Real.exp (-C*(logB B)^3) ≤ μ := hm B hM true
  have hu : μ ≤ Real.exp (-c*(logB B)^3) := by
    apply le_trans _ (hn B hN).1
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
    simp only [F, Bool.false_eq_true, false_and, ite_false]
    split
    · unfold avoidance; split <;> norm_num
    · exact le_rfl
  have hμ : 0 < μ := (Real.exp_pos _).trans_le hl
  have hml : X*Real.exp (-T) ≤ m := hX.1
  have hmu : m ≤ X := hX.2.1
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hml
  change n / m / μ ∈ Set.Ioo (1/2:ℝ) 2 at hrel
  have hnl := (lt_div_iff₀ hm0).mp ((lt_div_iff₀ hμ).mp hrel.1)
  have hnu := (div_lt_iff₀ hm0).mp ((div_lt_iff₀ hμ).mp hrel.2)
  change Real.log 2 ≤ T at h2
  change Real.log 2 ≤ d*T at hd2
  have hh₁ : (κ/2)^3*T ≤ (logB B)^3 := hsh.2.1
  have hh₂ : (logB B)^3 ≤ κ^3*T := hsh.2.2
  dsimp only
  rw [ep_sum X (quarterCutoff X κ)]
  constructor
  · apply le_trans _ hnl.le
    calc
      _ ≤ 1/2 * Real.exp (-C*(logB B)^3) * (X*Real.exp (-T)) := by
        rw [show (1:ℝ)/2 * Real.exp (-C*(logB B)^3) * (X*Real.exp (-T)) =
          X*(Real.exp (-C*(logB B)^3)*Real.exp (-T)/2) by ring]
        apply mul_le_mul_of_nonneg_left _ hx.le
        rw [← Real.exp_add, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        change -(Real.exp (Real.log 2) + C*κ^3)*T ≤ _
        rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
        linarith only [mul_le_mul_of_nonneg_left hh₂ hC.le,h2]
      _ ≤ _ := by gcongr
  · apply hnu.le.trans
    calc
      _ ≤ 2 * Real.exp (-c*(logB B)^3) * X := by gcongr
      _ ≤ _ := by
        rw [mul_comm _ X]
        apply mul_le_mul_of_nonneg_left _ hx.le
        rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change Real.log 2 + -c*(logB B)^3 ≤ -d*T
        unfold d at hd2 ⊢
        linarith only [mul_le_mul_of_nonneg_left hh₁ hc.le,hd2]


/-- A saving of one sixth in the normalized prime moments suffices.
In particular this reduction needs neither square-root cancellation nor
a prime number theorem in progressions for the final counting step. -/
theorem endpoint_count_from_prime_input (hi : EndpointPrimeInput)
    (hc : SharpCRTExponent) (ha : TwoSidedApproximation) :
    ConstantScaledQuarterRange := by
  intro hg
  obtain ⟨C,hC,M,hM,hm⟩ := progress_lower_from_sharp hc
  obtain ⟨K,hK,hA⟩ := ha
  let Q := K*(1+2*C)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨min 1 (1/(32*Q)),by positivity,?_⟩
  intro κ hk hk₀
  have hk' : Q*κ^4 ≤ 1/32 := by
    have h₁ := (le_min_iff.mp hk₀).1
    have h₂ := (le_div_iff₀ (by positivity : 0 < 32*Q)).mp (le_min_iff.mp hk₀).2
    have h₃ : κ^4 ≤ κ := by simpa using
      (pow_le_pow_of_le_one hk.le h₁ (show 1 ≤ 4 by decide))
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hQ.le]
  obtain ⟨hb,hshape⟩ := ep_shapes hk
  obtain ⟨hl,h₄⟩ := quarter_cutoff_log_budget hk
  let L (X : ℝ) := logB (quarterCutoff X κ)
  let a (X : ℝ) := (1+2*C)*L X^4
  let ξ (X : ℝ) := Real.exp (-2*C*L X^3)
  let T (X : ℝ) := Real.log X/2
  let ε (X : ℝ) := Real.exp (-(T X)/3)
  have ht : Tendsto T atTop atTop := Real.tendsto_log_atTop.atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  have hbudget : ∀ᶠ X : ℝ in atTop, K*a X ≤ Real.log X/32 := by
    filter_upwards [h₄,Real.tendsto_log_atTop.eventually_ge_atTop 0] with X h h0
    calc
      K*a X = Q*L X^4 := by unfold a Q; ring
      _ ≤ Q*(κ^4 * Real.log X) := mul_le_mul_of_nonneg_left h hQ.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hk' h0]
  have hη : ∀ᶠ X in atTop, 2*(K*a X) ≤ T X / 8 := by
    filter_upwards [hbudget] with X h
    unfold T; linarith only [h]
  have hquartic : ∀ᶠ X in atTop, (L X)^4 ≤ (2*κ)^4 * T X := by
    filter_upwards [h₄] with X h
    change L X ^ 4 ≤ κ^4*Real.log X at h
    unfold T; linarith only [h, show 0 ≤ L X^4 by positivity]
  have hrel (prog : Bool) : relativeLimit
      (fun X => primeMean X (primeAvoidance (quarterCutoff X κ) prog))
      (fun X => avg (F (quarterCutoff X κ) prog)) := by
    have hmass : ∀ᶠ X : ℝ in atTop,
        Real.exp (-C*L X^3) ≤ avg (F (quarterCutoff X κ) prog) := by
      filter_upwards [hb.eventually_ge_atTop M] with X hx using hm _ hx prog
    have hpos : ∀ᶠ X in atTop, 0 < avg (F (quarterCutoff X κ) prog) :=
      hmass.mono fun X h => (Real.exp_pos _).trans_le h
    have hsmall := endpoint_small_error_from_logs hC hK (by positivity : 0 ≤ 2*κ)
      (show Tendsto L atTop atTop from hl) ht hquartic hη hmass
    apply endpoint_relative_of_abs_estimate hpos _ hsmall
    filter_upwards [hb.eventually_ge_atTop 840, hshape, hi hg, hbudget,
      hl.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)] with X hB hs hx hbd hL hx0
    let B := quarterCutoff X κ
    have hcard : (0:ℝ) < (intervalPrimes X false).card := lt_of_lt_of_le (by positivity) hx.1
    have hne := Finset.card_pos.mp (show 0 < (intervalPrimes X false).card by exact_mod_cast hcard)
    obtain ⟨p,hp⟩ := hne
    let _ : Nonempty ↑(intervalPrimes X false) := ⟨⟨p,hp⟩⟩
    change 1 ≤ L X at hL
    have hL0 : 0 < L X := by linarith only [hL]
    have hξ : ξ X < 1 := by
      unfold ξ
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hC) (by positivity)
    obtain ⟨D,lo,up,_,hD,hpt,hgap,hlo,hup,hnlo,hnup⟩ :=
      hA B hB prog (ξ X) (Real.exp_pos _) hξ
    have hD' : D ≤ K*a X := by
      apply hD.trans
      change K*L X*(L X+Real.log (1/Real.exp (-2*C*L X^3))) ≤ _
      rw [one_div, Real.log_inv, Real.log_exp]
      have hr : L X ≤ L X^3 := by
        simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
      have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ K*L X by positivity)
      unfold a
      linarith only [h]
    rw [← endpointPrimeUnit_avg X B hs.1 hB prog]
    apply (finite_residue_sandwich_gap (endpointPrimeUnit X B hs.1)
      (Real.exp_pos (-(T X)/3)).le hpt hgap hlo hup hnlo hnup
        (fun χ hne hχ => hx.2.2 B hs.1 χ hne (hχ.trans (hD'.trans hbd)))).trans
    change ξ X + K * Real.exp (2*D) * ε X ≤ ξ X + K * Real.exp (2*(K*a X)) * ε X
    have : 0 ≤ ε X := (Real.exp_pos _).le
    gcongr
  exact ⟨hrel,ep_count_of_relative hi hg hc hk (hrel true)⟩

#print axioms endpoint_count_from_prime_input

/-- Only ordinary unweighted sums for primitive characters with modulus
at most X^(1/32), plus a weak count of all interval primes, are needed. -/
def EndpointPrimitivePowerInput : Prop := DirichletGRH →
  ∀ᶠ X : ℝ in atTop,
    X * Real.exp (-(Real.log X)^(3/4:ℝ)) ≤ ((intervalPrimes X false).card : ℝ) ∧
    ∀ m : ℕ, [NeZero m] → ∀ χ : DirichletCharacter ℂ m, χ.IsPrimitive → χ ≠ 1 →
      Real.log m ≤ Real.log X/32 →
      ‖∑ p ∈ intervalPrimes X false, χ p‖ ≤ X^(4/5:ℝ)

theorem endpoint_prime_input_of_primitive_power (hi : EndpointPrimitivePowerInput) :
    EndpointPrimeInput := by
  intro hg
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp Real.tendsto_log_atTop
  filter_upwards [hi hg,ht.eventually_ge_atTop 30,Real.tendsto_log_atTop.eventually_ge_atTop 0,
    eventually_gt_atTop (0:ℝ)] with X hX h30 hlog hx
  have hs : intervalPrimes X false ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro p hp
    obtain ⟨h1,hp',_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hp'.pos,Nat.le_of_lt_succ (Finset.mem_range.mp h1)⟩
  have hcard : ((intervalPrimes X false).card : ℝ) ≤ X := by
    apply le_trans _ (Nat.floor_le hx.le)
    exact_mod_cast (show (intervalPrimes X false).card ≤ ⌊X⌋₊ by
      simpa using Finset.card_le_card hs)
  refine ⟨hX.1,hcard,?_⟩
  intro B h χ hne hχ
  let ψ := χ.primitiveCharacter
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψ : ψ ≠ 1 := by
    intro he
    apply hne
    exact χ.changeLevel_primitiveCharacter.symm.trans (by rw [show χ.primitiveCharacter = 1 from he, map_one])
  have hc := hX.2 _ ψ χ.primitiveCharacter_isPrimitive hψ hχ
  have he (p : ↑(intervalPrimes X false)) :
      χ (endpointPrimeUnit X B h p).val = ψ p.val := by
    have e := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ χ.conductor_dvd_level
      (endpointPrimeUnit X B h p)
    rw [show DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ from
      χ.changeLevel_primitiveCharacter] at e
    apply e.trans
    rw [endpointPrimeUnit_apply, ZMod.cast_natCast χ.conductor_dvd_level]
  let m : ℝ := (intervalPrimes X false).card
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hX.1
  have hpow : X^(4/5:ℝ) ≤ Real.exp (-(Real.log X/2)/3)*m := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hX.1 (Real.exp_pos _).le)
    have hr : (Real.log X)^(3/4:ℝ)*(Real.log X)^(1/4:ℝ) = Real.log X := by
      rw [← Real.rpow_add' hlog (by norm_num : (3/4:ℝ)+(1/4:ℝ) ≠ 0)]
      norm_num
    change 30 ≤ (Real.log X)^(1/4:ℝ) at h30
    have hs' := mul_le_mul_of_nonneg_left h30 (show 0 ≤ (Real.log X)^(3/4:ℝ) by positivity)
    rw [hr] at hs'
    rw [Real.rpow_def_of_pos hx,show X*Real.exp (-(Real.log X)^(3/4:ℝ)) =
      Real.exp (Real.log X + -(Real.log X)^(3/4:ℝ)) by rw [Real.exp_add,Real.exp_log hx],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hs'])
  unfold moment
  simp only [he,weight,Fintype.card_coe,← Finset.mul_sum]
  rw [Finset.sum_coe_sort (intervalPrimes X false) (fun p : ℕ => ψ p),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm),inv_mul_eq_div]
  exact (div_le_iff₀ hm).mpr (hc.trans hpow)

theorem endpoint_count_from_primitive_power (hi : EndpointPrimitivePowerInput)
    (hc : SharpCRTExponent) (ha : TwoSidedApproximation) : ConstantScaledQuarterRange :=
  endpoint_count_from_prime_input (endpoint_prime_input_of_primitive_power hi) hc ha

#print axioms endpoint_count_from_primitive_power
end
end QuarterBarrier.Manuscript
