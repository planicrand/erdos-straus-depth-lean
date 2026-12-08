import V15Scalar

/-! Choose the cutoffs and moment order that give deterministic arithmetic
bounds for the Type II family, including the finite exceptional cutoffs. -/
namespace PrimeAvoidanceV11
open scoped BigOperators Topology
open Filter PrimeCongruenceAvoidanceV8 ESCDensityK7 ESCDepthStretched ESCDepthMain
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 16000000

private theorem eventual_logScale : Tendsto L atTop atTop := by
  apply tendsto_atTop_mono (fun B : ℕ => show Real.log (B:ℝ)≤L B by unfold L; linarith)
  exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem denom_power (x a : ℝ) (y m : ℕ) (hx : 0<x) (hy : x^a≤(y:ℝ)) :
    x^(a*(m:ℝ))≤(y:ℝ)^m := by
  rw [Real.rpow_mul hx.le,Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hy m

/-- Explicit eventual arithmetic construction. H and lam are not an input. -/
theorem deterministicArithmeticBounds_proved (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    DeterministicArithmeticBounds W840 (3+ε) := by
  classical
  let c : ℝ := 1+ε/4
  let a : ℝ := 3+ε/2
  have hc : 1<c := by dsimp [c]; linarith
  have hc3 : c≤3 := by dsimp [c]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  let lam : ℝ := min (1/4) (Real.log c/2)
  have hlam : 0<lam := lt_min (by norm_num) (div_pos (Real.log_pos hc) (by norm_num))
  have hlam4 : lam≤1/4 := min_le_left _ _
  have hlamc : 2*lam≤Real.log c := by dsimp [lam]; linarith [min_le_right (1/4:ℝ) (Real.log c/2)]
  obtain ⟨k,hkraw⟩ := exists_nat_gt (48/ε+4)
  have hk : 4≤k := by
    have h : (4:ℝ)<k := (by linarith [div_pos (by norm_num : 0<(48:ℝ)) hε] : (4:ℝ)<48/ε+4).trans hkraw
    exact_mod_cast h.le
  have hkε : 12<(k:ℝ)*ε/4 := by
    have h := (div_lt_iff₀ hε).mp (show 48/ε<(k:ℝ) by linarith)
    linarith
  obtain ⟨N,hN0,hN⟩ := exponent_bound_exists k
  let D : ℝ := 10*((N:ℝ)+1)^2
  have hD : 10≤D := by dsimp [D]; nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  let ρ : ℝ := ε/(100*D)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρD : ρ*D≤ε/4 := by
    have he : ρ*D=ε/100 := by dsimp [ρ]; field_simp [show D≠0 by linarith] <;> ring
    linarith
  have hρ4 : ρ≤1/4 := by nlinarith [mul_nonneg hρ.le (show 0≤D-1 by linarith)]
  obtain ⟨C,hC,hreg⟩ := regular_perPart c hc hc3
  let Hfun (B y : ℕ) : ℝ := max 1 (4*deterministicMoment W840 B y c (Finset.Icc 2 B) 1)
  have hH1 (B y : ℕ) : 1≤Hfun B y := le_max_left _ _
  have hHtotal (B y : ℕ) : deterministicMoment W840 B y c (Finset.Icc 2 B) 1≤Hfun B y/4 := by
    have h := le_max_right (1:ℝ) (4*deterministicMoment W840 B y c (Finset.Icc 2 B) 1)
    dsimp [Hfun]; linarith
  have hcut := eventual_logScale.eventually (cutoff_eventually a ρ D ha hρ (by linarith))
  have hdecay := eventual_logScale.eventually (rankin_decay_eventually ρ (10*D+100) hρ (by linarith))
  have h840const := eventual_logScale.eventually (eventually_const_le_power 840 ρ hρ)
  have h6const := eventual_logScale.eventually (eventually_const_le_power 6 ρ hρ)
  have hGBconst := eventual_logScale.eventually (eventually_const_le_power (5*(841:ℝ)^(2*k)) ρ hρ)
  have hCconst := eventual_logScale.eventually (eventually_const_le_power C ρ hρ)
  let Z : ℝ := C2*(1+3*(4:ℝ)^k)
  have hZ : 0<Z := by dsimp [Z]; exact mul_pos C2_pos (by positivity)
  have hscale := eventual_logScale.eventually (eventually_const_le_power (4*Z/lam^k) 2 (by norm_num))
  have hlarge : ∀ᶠ B : ℕ in atTop,
      840≤B ∧ ∃ y : ℕ, 7≤y ∧ Hfun B y≤48*(L B)^(3+ε) ∧
        Real.log (fixedMod B y:ℝ)≤48*(L B)^(4+ε) ∧
        (∑ q∈freePrimes B y,deterministicMoment W840 B y c (loadModuli B y q) k/lam^k)≤1/4 := by
    filter_upwards [eventually_ge_atTop (840:ℕ),hcut,hdecay,h840const,h6const,hGBconst,hCconst,hscale] with B hB hparams hdec h840 h6 hGB hCC hsc
    let x := L B
    let y := Y a x
    let T := T0 ρ x
    let S := S0 ρ x
    let u := U0 ρ x
    let Q := Q0 D x
    obtain ⟨hx,hy,hT,hylo,hyhi,hybase,htbase,he6,hu,hu2,hucost,hQ,hsize⟩ := hparams
    have hB2 : 2 ≤ B := le_trans (by decide) hB
    have hB1 : 1 ≤ B := le_trans (by decide) hB
    have hy7 : 7 ≤ y := hy
    have hy2 : 2 ≤ y := le_trans (by decide) hy7
    have hT840 : 840 ≤ T := hT
    have hT1 : 1 ≤ T := le_trans (by decide) hT840
    have hx0 : 0<x := by linarith
    have hS : 0<S := Real.exp_pos _
    have hBbase : baseLog B≤x^(2:ℝ) := by
      unfold baseLog
      rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,pow_two]
      exact mul_le_mul_of_nonneg_right he6 hx0.le
    have hb := coefficient_budgets B y k N T c C ρ ε D S u hB hy hT hk hN0 hN hρ hε hε1 rfl hρD hc hC hS hu hybase htbase hBbase h840 h6 hGB hCC hdec
    have hshort (j : ℕ) (hj : 0<j) (hjk : j≤k) : crudeC y j T≤x := by
      have h := (hb j hj hjk).2.1
      rw [← Real.rpow_add hx0] at h
      exact h.trans ((Real.rpow_le_rpow_of_exponent_le hx (show ρ+ε/4≤1 by linarith)).trans_eq (Real.rpow_one _))
    have hlargeC := (hb k (by omega) le_rfl).1
    have hE := (hb k (by omega) le_rfl).2.2.1
    have hR := (hb k (by omega) le_rfl).2.2.2
    have hqpow : x^((D+2)*((k-3:ℕ):ℝ))≤Q^(k-3) := by
      dsimp [Q,Q0]; rw [Real.rpow_mul hx0.le,Real.rpow_natCast]
    have hypow1 := denom_power x a y (k-3) hx0 hylo
    have hypow2 := denom_power x a y (k-2) hx0 hylo
    have hk3 : (1:ℝ)≤((k-3:ℕ):ℝ) := by exact_mod_cast (show 1≤k-3 by omega)
    have hlargeRatio : crudeC y k B/Q^(k-3)≤x^(-2:ℝ) := by
      have h0 : 0≤crudeC y k B := mul_nonneg (mul_nonneg (kernelBudget_nonneg y (k-1) hy2) (pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg 4 B hB1)) _)) (GB_nonneg k 1 B hB1)
      refine (rpow_quotient_bound hx0 h0 hqpow hlargeC).trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
      nlinarith [mul_nonneg (show 0≤D+2 by linarith) (sub_nonneg.mpr hk3)]
    have hshortRatio : crudeC y k T/(y:ℝ)^(k-3)≤x^(-2:ℝ) := by
      have h0 : 0≤crudeC y k T := mul_nonneg (mul_nonneg (kernelBudget_nonneg y (k-1) hy2) (pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg 4 T hT1)) _)) (GB_nonneg k 1 T hT1)
      have hh := rpow_quotient_bound hx0 h0 hypow1 (show crudeC y k T≤x^(1:ℝ) by rw [Real.rpow_one]; exact hshort k (by omega) le_rfl)
      refine hh.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
      dsimp [a] at *
      nlinarith [mul_nonneg (show 0≤3+ε/2 by linarith) (sub_nonneg.mpr hk3)]
    have hExcRatio : exceptionC B y k S u/(y:ℝ)^(k-3)≤x^(-2:ℝ) := by
      have h0 : 0≤exceptionC B y k S u := mul_nonneg (mul_nonneg (kernelBudget_nonneg y (k-1) hy2) (pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg 4 B hB1)) _)) (Real.sqrt_nonneg _)
      exact (rpow_quotient_bound hx0 h0 hypow1 hE).trans (Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [mul_nonneg ha.le (show 0≤((k-3:ℕ):ℝ) by positivity)]))
    have hRegRatio : regularC B y k c C/(y:ℝ)^(k-2)≤x^(-2:ℝ) := by
      have h0 : 0≤regularC B y k c C := by unfold regularC; exact mul_nonneg (kernelBudget_nonneg y k hy2) (pow_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hx0.le _)) _)
      refine (rpow_quotient_bound hx0 h0 hypow2 hR).trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
      rw [Nat.cast_sub (by omega : 2≤k)]
      push_cast
      dsimp [c,a]
      nlinarith
    have hsum := load_sum_bound B y k T c C S u Q hB2 hy2 hk hT840 hc hc3 hC hS hu hu2 hucost (by linarith) hsize hreg
    have hsum' : (∑ q∈freePrimes B y,deterministicMoment W840 B y c (loadModuli B y q) k)≤Z*x^(-2:ℝ) := by
      refine hsum.trans ?_
      rw [add_div]
      have hinner : crudeC y k T/(y:ℝ)^(k-3)+exceptionC B y k S u/(y:ℝ)^(k-3)+regularC B y k c C/(y:ℝ)^(k-2)≤3*x^(-2:ℝ) := by linarith
      have hh := add_le_add hlargeRatio (mul_le_mul_of_nonneg_left hinner (by positivity : 0≤(4:ℝ)^k))
      exact (mul_le_mul_of_nonneg_left hh C2_pos.le).trans_eq (by dsimp [Z]; ring)
    have hscaled : (∑ q∈freePrimes B y,deterministicMoment W840 B y c (loadModuli B y q) k/lam^k)≤1/4 := by
      rw [← Finset.sum_div]
      apply (div_le_iff₀ (pow_pos hlam _)).mpr
      apply hsum'.trans
      rw [Real.rpow_neg hx0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv]
      apply (div_le_iff₀ (pow_pos hx0 _)).mpr
      rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] at hsc
      have hh := (div_le_iff₀ (pow_pos hlam k)).mp hsc
      nlinarith only [hh]
    have htot := three_region_bound B y 1 T 1 c C S u Q (Finset.Icc 2 B) hB2 hy2 (by decide) hT840 hc hc3 hC hS hu hu2 hucost (Or.inl rfl) (by simpa using hQ) hsize (fun _ h => h) (fun R _ => one_dvd _) hreg
    simp only [Nat.cast_one,one_pow,div_one,pow_one,Nat.sub_self] at htot
    have hXpow : 1≤x^(3+ε) := Real.one_le_rpow hx (by linarith)
    have hT1 : crudeC y 1 T≤x^(3+ε) := (hshort 1 (by decide) (by omega)).trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show (1:ℝ)≤3+ε by linarith))
    have hE1 : exceptionC B y 1 S u≤x^(3+ε) := ((hb 1 (by decide) (by omega)).2.2.1).trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    have hR1 : regularC B y 1 c C≤x^(3+ε) := ((hb 1 (by decide) (by omega)).2.2.2).trans (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [c]; norm_num; linarith))
    have hH : Hfun B y≤48*x^(3+ε) := by
      apply max_le
      · linarith
      · linarith only [htot,hT1,hE1,hR1]
    have hM : Real.log (fixedMod B y:ℝ)≤48*x^(4+ε) := by
      have hlog : 0≤Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤B by omega))
      have hlogx : Real.log (B:ℝ)≤x := by dsimp [x,L]; linarith
      calc
        _ ≤ (y:ℝ)*Real.log (B:ℝ) := log_fixedMod_le B y (by omega)
        _ ≤ (2*x^a)*x := mul_le_mul hyhi hlogx hlog (by positivity)
        _ = 2*x^(a+1) := by
          have he : x^(a+1) = x^a*x := by
            simpa only [Real.rpow_one] using (Real.rpow_add hx0 a 1)
          rw [he]
          ring
        _ ≤ 2*x^(4+ε) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [a]; linarith)) (by norm_num)
        _ ≤ _ := by nlinarith [Real.rpow_nonneg hx0.le (4+ε)]
    exact ⟨hB,y,hy,hH,hM,hscaled⟩
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp hlarge
  -- Finite exceptional B: fix every coordinate. No estimate is needed
  -- for the load sum. Enlarge one common constant, not the exponent.
  let F (b : ℕ) : ℝ := Hfun b b+|(b:ℝ)*Real.log (b:ℝ)|
  let A : ℝ := 48+∑ b∈Finset.range B₀,F b
  have hF (b : ℕ) : 0≤F b := by dsimp [F]; linarith [hH1 b b,abs_nonneg ((b:ℝ)*Real.log (b:ℝ))]
  have hA : 48≤A := by dsimp [A]; linarith [Finset.sum_nonneg (s := Finset.range B₀) (fun b _ => hF b)]
  refine ⟨A,by linarith,?_⟩
  intro B hB
  have hx : 1≤L B := logScale_one (by omega)
  have hp : 1≤(L B)^(3+ε) := Real.one_le_rpow hx (by linarith)
  have hp' : 1≤(L B)^(3+ε+1) := Real.one_le_rpow hx (by linarith)
  by_cases hlargeB : B₀≤B
  · obtain ⟨_,y,hy,hH,hM,hsum⟩ := hB₀ B hlargeB
    refine ⟨y,k,c,Hfun B y,lam,hy,by omega,hc,hH1 B y,hlam,hlam4,hlamc,?_,?_,fixing_nonempty_of_bounds hB hy,?_,hHtotal B y,hsum⟩
    · exact hH.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by linarith : 0≤L B) _))
    · exact hM.trans (by rw [show 3+ε+1=4+ε by ring]; exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by linarith : 0≤L B) _))
    · intro R hR; exact smallPart_dvd_fixedMod hR
  · have hmem : B∈Finset.range B₀ := Finset.mem_range.mpr (lt_of_not_ge hlargeB)
    have hsingle := Finset.single_le_sum (s:=Finset.range B₀) (f:=F) (fun b _ => hF b) hmem
    have hHb : Hfun B B≤A := by dsimp [A,F] at *; linarith [abs_nonneg ((B:ℝ)*Real.log (B:ℝ))]
    have hMb : Real.log (fixedMod B B:ℝ)≤A := by
      have h := log_fixedMod_le B B (by omega)
      have hh := le_abs_self ((B:ℝ)*Real.log (B:ℝ))
      dsimp [A,F] at *
      linarith [hH1 B B]
    refine ⟨B,k,c,Hfun B B,lam,by omega,by omega,hc,hH1 B B,hlam,hlam4,hlamc,?_,?_,fixing_nonempty_of_bounds hB (by omega),?_,hHtotal B B,?_⟩
    · exact hHb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0≤A by linarith))
    · exact hMb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp' (show 0≤A by linarith))
    · intro R hR; exact smallPart_dvd_fixedMod hR
    · rw [freePrimes_all_fixed,Finset.sum_empty]; norm_num

/-- Counting theorem with the arithmetic bounds discharged. The exact
CRT realization remains an argument of this intermediate theorem. -/
theorem es_counting_one_quarter_mod840_of_crt
    (hGRH : DirichletGRH) (hCRT : CRTRealization W840)
    (α : ℝ) (hα : 0<α) (hα' : α<1/4) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ α<1/(4+ε) ∧
      ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
        (((esGoodPrimes α X).filter (fun p => p%840=1)).card:ℝ) :=
  es_counting_one_quarter_mod840_of_deterministic hGRH deterministicArithmeticBounds_proved hCRT α hα hα'

end
end PrimeAvoidanceV11
