import PrimeAvoidanceV9Complete

/-! The prime-counting refinement in the fixed class 1 modulo 840.
The Boolean approximation and GRH input are unchanged. -/
open Filter
open scoped BigOperators
noncomputable section
namespace PrimeAvoidanceV9
open ESCDepthStretched ESCDepthMain ESCDepthCRTCounting ESCDensityK7 ESCDensityShifted
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 10000000

def goodPrimes840 (W : Family) (B X : ℕ) : Finset ℕ :=
  (goodPrimes W B X).filter (fun p => p % 840 = 1)

def CountingConclusion840 (W : Family) (K α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+1)*α)) ≤
      ((goodPrimes840 W (ESCBudgetGrowth.bound α X) X).card:ℝ)

def GeneralCRTProducer840 : Prop :=
  ∀ (W : Family) (S : SafetyFamily) (η c K : ℝ),
    0 < η → η ≤ 1 → 1 < c*η → 0 ≤ K → LocalSafety S η → SafetyBarrier W S →
    (∀ q ∈ (840:ℕ).primeFactors, 1 ∈ S q) → DensityBound W c K → ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B →
      ∃ (H : ℝ) (g : GeneralEncoding W B H),
        (840 ∣ g.M ∧ g.a % 840 = 1) ∧ 1 ≤ H ∧ H ≤ A*logScale B^K ∧
        Real.log (g.M:ℝ) ≤ A*logScale B^(K+1) ∧
        Real.log ((g.F.length:ℝ)+2) ≤ A*logScale B ∧
        Real.log (((g.n*g.t:ℕ):ℝ)+1) ≤ A*logScale B ∧
        (g.w:ℝ) ≤ A*logScale B


theorem general_crt_producer840 (lib : Libraries) : GeneralCRTProducer840 := by
  intro W S η c K hη hη1 hc hK hSafe hBarrier hOne hDensity
  obtain ⟨β,ell,hβ,hell,hell4,hgap⟩ := parameters c η hη hη1 hc
  obtain ⟨D,hD,hden⟩ := hDensity
  obtain ⟨Cd,hCd,hdesc⟩ := SafetyDescent.weighted_local_safety_descent840 W S η c ell hη hη1 hc hell hSafe hBarrier hOne
  obtain ⟨Ce,hCe,henc⟩ := lib.encoding β hβ
  let A : ℝ := 1+(192*D+1)+Cd*(192*D+1)+Ce
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ Cd by linarith) (show 0 ≤ 192*D+1 by linarith)]
  have hAD : 192*D+1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ Cd by linarith) (show 0 ≤ 192*D+1 by linarith)]
  have hACd : Cd*(192*D+1) ≤ A := by dsimp [A]; linarith
  have hACe : Ce ≤ A := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ Cd by linarith) (show 0 ≤ 192*D+1 by linarith)]
  refine ⟨A,hA,?_⟩
  intro B hB
  let L := logScale B
  have hL : 1 ≤ L := by
    dsimp [L,logScale]
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega) : (1:ℝ) ≤ B)]
  have hL0 : 0 < L := by linarith
  have hpow1 : 1 ≤ L^K := by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hL hK)
  let H := max 1 (192*density W c B)
  have hH : 1 ≤ H := le_max_left _ _
  have hHden : 192*density W c B ≤ H := le_max_right _ _
  have hHbound : H ≤ (192*D+1)*L^K := by
    apply max_le
    · nlinarith [mul_nonneg hD.le (Real.rpow_nonneg hL0.le K)]
    · calc
        _ ≤ 192*(D*L^K) := mul_le_mul_of_nonneg_left (hden B (by omega)) (by norm_num)
        _ ≤ _ := by nlinarith [Real.rpow_nonneg hL0.le K]
  obtain ⟨d,hd840,ha840⟩ := hdesc B H hB hH hHden
  let s := d.state
  obtain ⟨e⟩ := henc W B s hB d.hspace
  have hnon (R : ℕ) (_ : R ∈ Finset.Icc 2 B) : 0 ≤ s.prob W R := by
    unfold CRTState.prob
    positivity
  have hu := lib.lll s.n e.t (Finset.Icc 2 B) s.support e.bad (s.prob W) c β ell H
    hβ hell hell4 hgap hnon d.hzero e.hdepends e.hinflate d.hload d.hsum
  let g : GeneralEncoding W B H :=
    { M := s.M, a := s.a, n := s.n, t := e.t, E := e.E, F := e.F, w := e.w
      hwidth := e.hwidth, hM := s.hM, ha := s.ha, hcop := s.hcop, hd := e.hd
      hc := fun i => by rw [e.hblocks i]; exact s.hcopBlock i
      hpairs := fun i j hij => by
        change (e.E.d i).Coprime (e.E.d j)
        rw [e.hblocks i,e.hblocks j]
        exact s.hpair hij
      hratio := e.hratioHi, hsurv := model_survival e H hH hu
      haccept := fun p hp hc' => lift_sound e p hp hc' }
  have hMbound : Real.log (s.M:ℝ) ≤ (Cd*(192*D+1))*L^(K+1) := by
    calc
      _ ≤ Cd*H*L := d.hlogM
      _ ≤ Cd*((192*D+1)*L^K)*L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHbound (by linarith)) hL0.le
      _ = _ := by rw [Real.rpow_add hL0,Real.rpow_one]; ring
  exact ⟨H,g,⟨hd840,ha840⟩,hH,hHbound.trans (mul_le_mul_of_nonneg_right hAD (by positivity)),
    hMbound.trans (mul_le_mul_of_nonneg_right hACd (by positivity)),
    e.hsize.trans (mul_le_mul_of_nonneg_right hACe hL0.le),
    e.hbits.trans (mul_le_mul_of_nonneg_right hACe hL0.le),
    e.hw.trans (mul_le_mul_of_nonneg_right hACe hL0.le)⟩

theorem general_count_bridge840 (g : GeneralEncoding W B H) (X : ℕ)
    (hX : 576 ≤ X) (hB : B < X/2) (h840 : 840 ∣ g.M) (ha840 : g.a % 840 = 1) :
    expect (g.ν X) (cnfValue g.F) ≤
      (16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ)*
        ((goodPrimes840 W B X).card:ℝ) := by
  classical
  let U := ESCMoment.primeClass X g.M g.a
  let V := U.filter (Avoids W B)
  let scale : ℝ := 16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ)
  have hmem (p : ℕ) (hp : p ∈ U) : p.Prime ∧ X/2 < p ∧ p ≤ X ∧ p % g.M = g.a := by
    have h := Finset.mem_filter.mp (show p ∈ ESCMoment.primeClass X g.M g.a from hp)
    have hi := Finset.mem_Ioc.mp h.1
    exact ⟨h.2.1,hi.1,hi.2,h.2.2⟩
  have hdecode (p : ℕ) (hp : p ∈ U) :
      expect (ESCMoment.liftWeight g.E p) (cnfValue g.F) ≤ (if Avoids W B p then 1 else 0) := by
    obtain ⟨hpr,hpL,hpX,hpm⟩ := hmem p hp
    apply g.haccept p hpm
    intro i
    exact ESCMoment.small_coprime hB (g.hd i) hpL hpr (g.E.hpos i)
  have hsum : expect (g.ν X) (cnfValue g.F) =
      scale * ∑ p ∈ U, primeWeight X p * expect (ESCMoment.liftWeight g.E p) (cnfValue g.F) := by
    unfold expect
    change (∑ b, (scale * ∑ p ∈ U, primeWeight X p * ESCMoment.liftWeight g.E p b) * cnfValue g.F b) = _
    calc
      _ = ∑ b, ∑ p ∈ U, scale * (primeWeight X p * ESCMoment.liftWeight g.E p b) * cnfValue g.F b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum,Finset.sum_mul]
      _ = ∑ p ∈ U, ∑ b, scale * (primeWeight X p * ESCMoment.liftWeight g.E p b) * cnfValue g.F b := Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
  have hfilter : (∑ p ∈ U, primeWeight X p * expect (ESCMoment.liftWeight g.E p) (cnfValue g.F)) ≤
      ∑ p ∈ V, primeWeight X p := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p hp
    calc
      _ ≤ primeWeight X p * (if Avoids W B p then 1 else 0) :=
        mul_le_mul_of_nonneg_left (hdecode p hp) (primeWeight_nonneg X p)
      _ = _ := by split_ifs <;> ring
  have hsub : V ⊆ goodPrimes840 W B X := by
    intro p hp
    have hv := Finset.mem_filter.mp hp
    obtain ⟨hpr,hpL,hpX,hpm⟩ := hmem p hv.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpL,hpX⟩,hpr,hv.2⟩,?_⟩
    rw [← Nat.mod_mod_of_dvd _ h840,hpm,ha840]
  have hsumle : (∑ p ∈ V, primeWeight X p) ≤ Real.log (X:ℝ)*((goodPrimes840 W B X).card:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ V, Real.log (X:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpr,hpL,hpX,hpm⟩ := hmem p (Finset.mem_filter.mp hp).1
        exact primeWeight_le_log X p hX hpr.pos hpX
      _ = Real.log (X:ℝ)*(V.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  rw [hsum]
  calc
    _ ≤ scale * ∑ p ∈ V, primeWeight X p := mul_le_mul_of_nonneg_left hfilter (by dsimp [scale]; positivity)
    _ ≤ scale * (Real.log (X:ℝ)*((goodPrimes840 W B X).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hsumle (by dsimp [scale]; positivity)
    _ = _ := by dsimp [scale]; ring

/-- Approximation and moment transfer at a single finite scale. -/
theorem count_at_scale840 (g : GeneralEncoding W B H) (hGRH : DirichletGRH)
    (X : ℕ) (hX : 576 ≤ X) (hB : B < X/2) (hB1 : 1 ≤ B)
    (h840 : 840 ∣ g.M) (ha840 : g.a % 840 = 1)
    (k : ℕ) (P : FourierPoly (Fin g.n × Fin g.t)) (hdeg : P.degreeLE k)
    (hbelow : ∀ b, P.eval b ≤ cnfValue g.F b)
    (happ : expect uniform (fun b => cnfValue g.F b-P.eval b) ≤ Real.exp (-10*H))
    (hmargin : 2*Real.exp (-10*H)+P.l1*ESCBudgetGrowth.apError X g.M B k ≤ Real.exp (-4*H)/2) :
    Real.exp (-4*H)/2 ≤ (16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*
      Real.log (X:ℝ)*((goodPrimes840 W B X).card:ℝ) := by
  have hm := constant_ratio_sandwich uniform (ESCMoment.model g.E) (g.ν X) g.F P
    (Real.exp (-10*H)) (ESCBudgetGrowth.apError X g.M B k)
    (prime_measure_nonneg g X) hbelow g.hratio happ
    (fun S hS => general_prime_moment g hGRH X hX hB hB1 k S (hdeg S hS))
  have hc := general_count_bridge840 g X hX hB h840 ha840
  linarith [g.hsurv]

theorem general_count_from_envelopes840 (W : Family) (K α A : ℝ)
    (hGRH : DirichletGRH) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 1+2)) (hA : 0 ≤ A)
    (hproduce : ∀ᶠ X : ℕ in atTop, (∃ d : LogEnvelope W α K A X, 840 ∣ d.g.M ∧ d.g.a % 840 = 1)) :
    CountingConclusion840 W K α := by
  have hd : 0 < max K 1+2 := by linarith [le_max_right K (1:ℝ)]
  have hβ : (max K 1+2)*α < 1 := by
    have hh := (lt_div_iff₀ hd).mp hα'
    simpa [mul_comm] using hh
  have hα1 : α < 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ max K 1+2 by linarith [le_max_right K (1:ℝ)]) hα.le
    linarith
  have hγ : 0 < (K+1)*α := mul_pos (by linarith) hα
  obtain ⟨C,hC,hmain⟩ := ESCBudgetGrowth.main_eventually A ((K+1)*α) hA hγ
  have hmargin := ESCBudgetGrowth.margin_eventually A ((max K 1+2)*α) hβ
  have hLX : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hparams := ESCBudgetGrowth.params_eventually α hα hα1
  have hfinish : ∀ᶠ X : ℕ in atTop,
      (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+1)*α)) ≤
        ((goodPrimes840 W (ESCBudgetGrowth.bound α X) X).card:ℝ) := by
    filter_upwards [hproduce,hparams,hLX.eventually hmain,hLX.eventually hmargin] with X he hp hm hr
    obtain ⟨d,hd840,ha840⟩ := he
    obtain ⟨hX,hB840,hBX,hL,hBlog,hY⟩ := hp
    have hB1 : 1 ≤ ESCBudgetGrowth.bound α X := by omega
    have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hM0 : (0:ℝ) < d.g.M := by exact_mod_cast d.g.hM
    have hM1 : (1:ℝ) ≤ d.g.M := by exact_mod_cast (show 1 ≤ d.g.M by have := d.g.hM; omega)
    have hB1' : (1:ℝ) ≤ ESCBudgetGrowth.bound α X := by exact_mod_cast hB1
    have hW0 : 0 ≤ d.P.l1 := Finset.sum_nonneg (fun S _ => abs_nonneg _)
    have herr := hr d.H d.g.M (ESCBudgetGrowth.bound α X) (2*d.P.l1) d.k
      d.hH hM1 hB1' (by linarith) d.hHerr d.hTerr d.hWerr
    rw [Real.exp_log hX0] at herr
    have happrox := twice_error d.H d.hH
    have hnon : 0 ≤ (1+Real.exp (-10*d.H))*Real.exp (-10*d.H) := by positivity
    have hmul : d.P.l1*ESCBudgetGrowth.apError X d.g.M
        (ESCBudgetGrowth.bound α X) d.k ≤ Real.exp (-4*d.H)/4 := by
      linarith only [herr,hnon]
    have hmg : 2*Real.exp (-10*d.H)+d.P.l1*ESCBudgetGrowth.apError X d.g.M
        (ESCBudgetGrowth.bound α X) d.k ≤ Real.exp (-4*d.H)/2 := by
      linarith only [hmul,happrox]
    have hlo := count_at_scale840 d.g hGRH X hX hBX hB1 hd840 ha840 d.k d.P d.hdeg d.hbelow d.happ hmg
    have hφ : (d.g.M.totient:ℝ) ≤ (d.g.M:ℝ) := by exact_mod_cast Nat.totient_le d.g.M
    have hY' : Real.exp (Real.log (X:ℝ))/2 ≤ (ESCBudgetGrowth.rounded X:ℝ) := by
      simpa only [Real.exp_log hX0] using hY
    have hmain' := hm d.H d.g.M d.g.M.totient (ESCBudgetGrowth.rounded X)
      d.hHmain d.hMmain hM0 (by positivity) hφ hY'
    rw [Real.exp_log hX0] at hmain'
    have hφ0 : (0:ℝ) < d.g.M.totient := by exact_mod_cast Nat.totient_pos.mpr d.g.hM
    have hY0 : (0:ℝ) < ESCBudgetGrowth.rounded X := by linarith [hY]
    have hlog0 : 0 < Real.log (X:ℝ) := by linarith [hL]
    have hscale : 0 < (16*(d.g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hscale).mp
    calc
      _ ≤ Real.exp (-4*d.H)/2 := by convert hmain' using 1 <;> ring
      _ ≤ _ := by convert hlo using 1 <;> ring
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hfinish
  exact ⟨C,hC,X₀,hX₀⟩

theorem construct_envelopes840 (W : Family) (S : SafetyFamily) (η c K α : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hc : 1 < c*η)
    (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 1+2)) (hSafe : LocalSafety S η) (hBarrier : SafetyBarrier W S)
    (hDensity : DensityBound W c K) (hOne : ∀ q ∈ (840:ℕ).primeFactors, 1 ∈ S q)
    (hCRT : GeneralCRTProducer840) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, (∃ d : LogEnvelope W α K A X, 840 ∣ d.g.M ∧ d.g.a % 840 = 1) := by
  classical
  obtain ⟨A₀,hA₀,hraw⟩ := hCRT W S η c K hη hη1 hc hK hSafe hBarrier hOne hDensity
  let J : ℝ := max K 1
  let C₀ : ℝ := A₀*(2:ℝ)^K
  let CM : ℝ := A₀*(2:ℝ)^(K+1)
  let Cs : ℝ := 2*A₀
  let Cn : ℝ := 2*A₀
  let Ck : ℝ := 3000*(2*A₀+1)*(Cs+10*C₀)
  let A : ℝ := C₀+CM+2+Ck*(2+Cn)
  have hA₀non : 0 ≤ A₀ := by linarith
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs]; linarith
  have hCn : 0 ≤ Cn := by dsimp [Cn]; linarith
  have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJK : K ≤ J := le_max_left _ _
  have hβ : α*(J+2) < 1 := by
    have hh := (lt_div_iff₀ (by linarith : 0 < J+2)).mp hα'
    simpa [J] using hh
  have hα1 : α < 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ J+2 by linarith) hα.le
    linarith
  refine ⟨A,hA,?_⟩
  filter_upwards [ESCBudgetGrowth.params_eventually α hα hα1] with X hp
  obtain ⟨hX,hB840,hBX,hL,hBlog,hY⟩ := hp
  let B := ESCBudgetGrowth.bound α X
  let L := Real.log (X:ℝ)
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hBlog' : Real.log (B:ℝ) ≤ L^α := hBlog
  obtain ⟨H,g,⟨hd840,ha840⟩,hH,hHeight,hM,hF,hN,hwraw⟩ := hraw B hB840
  let w := g.w
  obtain ⟨k,P,hk,hdeg,hbelow,happ,hcoeff⟩ :=
    PrimeAvoidanceWidth.bounded_cnf_sandwich_exp g.n g.t w g.F g.hwidth H hH
  have hp (a b : ℝ) (hab : a ≤ b) : L^(a*α) ≤ L^(b*α) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (mul_le_mul_of_nonneg_right hab hα.le)
  have hone (a : ℝ) (ha : 0 ≤ a) : 1 ≤ L^(a*α) := by
    simpa using hp 0 a ha
  have hUp : 1+Real.log (B:ℝ) ≤ 2*L^α := by
    have h := hone 1 (by norm_num)
    simp only [one_mul] at h
    linarith
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hlogB0 : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg hB1
  have hpow (r : ℝ) (hr : 0 ≤ r) :
      (1+Real.log (B:ℝ))^r ≤ (2:ℝ)^r * L^(r*α) := by
    calc
      _ ≤ (2*L^α)^r := Real.rpow_le_rpow (by linarith) hUp hr
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hL0.le _),
          ← Real.rpow_mul hL0.le, mul_comm α r]
  have hmul (a b : ℝ) : L^(a*α)*L^(b*α)=L^((a+b)*α) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hH0 : H ≤ C₀*L^(K*α) := by
    refine hHeight.trans ?_
    have h := mul_le_mul_of_nonneg_left (hpow K hK) (show 0 ≤ A₀ by linarith)
    simpa only [logScale,C₀,mul_assoc] using h
  have hM0 : Real.log (g.M:ℝ) ≤ CM*L^((K+1)*α) := by
    refine hM.trans ?_
    have h := mul_le_mul_of_nonneg_left (hpow (K+1) (by linarith)) (show 0 ≤ A₀ by linarith)
    simpa only [logScale,CM,mul_assoc] using h
  let m := Real.log ((g.F.length:ℝ)+2)
  let N := g.n*g.t
  have hmnon : 0 ≤ m := by
    dsimp [m]
    apply Real.log_nonneg
    linarith [show (0:ℝ) ≤ g.F.length by positivity]
  have hm : m ≤ Cs*L^α := by
    refine hF.trans ?_
    have h := mul_le_mul_of_nonneg_left hUp (show 0 ≤ A₀ by linarith)
    dsimp [logScale,Cs]
    calc
      _ ≤ A₀*(2*L^α) := h
      _ = _ := by ring
  have hwupper : (w:ℝ)+1 ≤ (2*A₀+1)*L^α := by
    have hw' : (w:ℝ) ≤ (2*A₀)*L^α := by
      refine hwraw.trans ?_
      have hh := mul_le_mul_of_nonneg_left hUp (show 0 ≤ A₀ by linarith)
      dsimp [logScale]
      calc
        _ ≤ A₀*(2*L^α) := hh
        _ = _ := by ring
    have h := hone 1 (by norm_num)
    simp only [one_mul] at h
    nlinarith only [hw',h]
  have hn : Real.log ((N:ℝ)+1) ≤ Cn*L^α := by
    refine hN.trans ?_
    have hh := mul_le_mul_of_nonneg_left hUp (show 0 ≤ A₀ by linarith)
    dsimp [logScale,Cn]
    calc
      _ ≤ A₀*(2*L^α) := hh
      _ = _ := by ring
  have hmJ := (show m ≤ Cs*L^(1*α) by simpa using hm).trans (mul_le_mul_of_nonneg_left (hp 1 J hJ1) hCs)
  have hHJ := hH0.trans (mul_le_mul_of_nonneg_left (hp K J hJK) hC₀)
  have hplus : m+10*H ≤ (Cs+10*C₀)*L^(J*α) := by
    linarith only [hmJ,hHJ]
  have hk0 : (k:ℝ) ≤ Ck*L^((J+1)*α) := by
    calc
      _ ≤ 3000*((w:ℝ)+1)*(m+10*H) := hk
      _ ≤ (3000*((2*A₀+1)*L^α))*((Cs+10*C₀)*L^(J*α)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hwupper (by norm_num)) hplus
        · linarith
        · positivity
      _ = Ck*(L^(1*α)*L^(J*α)) := by dsimp [Ck]; simp only [one_mul]; ring
      _ = _ := by rw [hmul]; congr 2; ring
  have htimes (v D : ℝ) (hv : 0 ≤ v) (hD : 0 ≤ D) (hb : v ≤ D*L^α) :
      (k:ℝ)*v ≤ Ck*D*L^((J+2)*α) := by
    calc
      _ ≤ (Ck*L^((J+1)*α))*(D*L^α) := mul_le_mul hk0 hb hv (by positivity)
      _ = Ck*D*(L^((J+1)*α)*L^(1*α)) := by simp only [one_mul]; ring
      _ = _ := by rw [hmul]; congr 2; ring
  have hBk := htimes _ 1 hlogB0 (by norm_num) (by simpa using hBlog')
  have hNnon : 0 ≤ Real.log ((N:ℝ)+1) := by
    apply Real.log_nonneg
    linarith [show (0:ℝ) ≤ N by positivity]
  have hNk := htimes _ Cn hNnon hCn hn
  have hA₁ : C₀ ≤ A := by dsimp [A]; nlinarith only [hCM,hCk,hCn,mul_nonneg hCk hCn]
  have hA₂ : CM ≤ A := by dsimp [A]; nlinarith only [hC₀,hCk,hCn,mul_nonneg hCk hCn]
  have hA₃ : CM+Ck ≤ A := by dsimp [A]; nlinarith only [hC₀,hCk,hCn,mul_nonneg hCk hCn]
  have hA₄ : 2+Ck+Ck*Cn ≤ A := by dsimp [A]; nlinarith only [hC₀,hCM,hCk]
  have hHmain := (hH0.trans (mul_le_mul_of_nonneg_left (hp K (K+1) (by linarith)) hC₀)).trans
    (mul_le_mul_of_nonneg_right hA₁ (Real.rpow_nonneg hL0.le _))
  have hMmain := hM0.trans (mul_le_mul_of_nonneg_right hA₂ (Real.rpow_nonneg hL0.le _))
  have hHerr := hHmain.trans (mul_le_mul_of_nonneg_left (hp (K+1) (J+2) (by linarith)) hA)
  have hMerr := hM0.trans (mul_le_mul_of_nonneg_left (hp (K+1) (J+2) (by linarith)) hCM)
  have hkerr := hk0.trans (mul_le_mul_of_nonneg_left (hp (J+1) (J+2) (by linarith)) hCk)
  have hTerr : Real.log (g.M:ℝ)+(k:ℝ)*Real.log (B:ℝ) ≤ A*L^((J+2)*α) := by
    have hh := mul_le_mul_of_nonneg_right hA₃ (Real.rpow_nonneg hL0.le ((J+2)*α))
    linarith only [hMerr,hBk,hh]
  have hW : P.l1 ≤ 2*((k:ℝ)+1)*((N:ℝ)+1)^k := by
    simpa only [FourierPoly.l1, N, Fintype.card_prod, Fintype.card_fin] using
      ESCBudgetGrowth.coeff_l1_le P.support P.coeff k hdeg hcoeff
  have hW' := ESCBudgetGrowth.exp_support_bound N k P.l1 hW
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : 1 ≤ L^((J+2)*α) := hone (J+2) (by linarith)
  have hWe : 2*Real.log 2 + (k:ℝ) + k*Real.log ((N:ℝ)+1) ≤ A*L^((J+2)*α) := by
    have hh := mul_le_mul_of_nonneg_right hA₄ (Real.rpow_nonneg hL0.le ((J+2)*α))
    linarith only [hlog2,ht,hkerr,hNk,hh]
  have hWerr : 2*P.l1 ≤ Real.exp (A*L^((J+2)*α)) := by
    calc
      _ ≤ 2*Real.exp (Real.log 2 + k + k*Real.log ((N:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hW' (by norm_num)
      _ = Real.exp (2*Real.log 2 + k + k*Real.log ((N:ℝ)+1)) := by
        calc
          _ = Real.exp (Real.log 2)*Real.exp (Real.log 2+k+k*Real.log ((N:ℝ)+1)) := by
            rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hWe
  exact ⟨⟨H,g,k,P,hH,hdeg,hbelow,happ,hHmain,hMmain,hHerr,hTerr,hWerr⟩,hd840,ha840⟩

theorem es_counting_one_sixth_mod840 (hGRH : DirichletGRH)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(6+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α)) ≤ ((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card := by
  let ε := (1-6*α)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 := by dsimp [ε]; linarith
  have ha1 : α ≤ 1 := by linarith
  have hprod : α*ε ≤ ε := by simpa using mul_le_mul_of_nonneg_right ha1 he.le
  have ha : α < 1/(6+ε) := by
    apply (lt_div_iff₀ (show 0 < 6+ε by linarith)).mpr
    have hh : 6*α+ε < 1 := by dsimp [ε]; linarith
    nlinarith only [hprod,hh]
  let c := 2+ε
  have hc : 2 < c := by dsimp [c]; linarith
  have hc3 : c ≤ 3 := by dsimp [c]; linarith
  have hden : DensityBound esFamily c (4+ε) := by
    have hd := es_density_shifted c hc (ESCShiftedRankin.shifted_mean c hc hc3)
    simpa only [show c+2=4+ε by dsimp [c]; ring] using hd
  have hαmax : α < 1/(max (4+ε) 1+2) := by
    rw [max_eq_left (by linarith : (1:ℝ) ≤ 4+ε), show 4+ε+2=6+ε by ring]
    exact ha
  have hOne (q : ℕ) (hq : q ∈ (840:ℕ).primeFactors) : 1 ∈ squareSafety q := by
    have hq' := (Nat.prime_of_mem_primeFactors hq).one_lt
    simp [squareSafety,reducedRange,hq',jacobiSym.one_left]
  have hmul : 1 < c*(1/2) := by linarith
  obtain ⟨A,hA,hdata⟩ := construct_envelopes840 esFamily squareSafety (1/2) c (4+ε) α
    (by norm_num) (by norm_num) hmul (by linarith) hα hαmax
    square_local_safety es_safety_barrier hden hOne
    (general_crt_producer840 complete_libraries)
  have h := general_count_from_envelopes840 esFamily (4+ε) α A hGRH
    (by linarith) hα hαmax hA hdata
  refine ⟨ε,he,he1,ha,?_⟩
  unfold CountingConclusion840 goodPrimes840 at h
  simpa only [show (4+ε)+1=5+ε by ring, goodPrimes, es_goodPrimes_eq] using h

#print axioms es_counting_one_sixth_mod840
end PrimeAvoidanceV9
