import PrimeCongruenceAvoidanceV8Spec
import PrimeAvoidanceWidthSandwich

/-! General prime congruence avoidance, using a width-sensitive CNF sandwich.
    The existing v7 LMN/BR results are sufficient; no TalSandwich input.
    GeneralCRTIntegration supplies the concrete general CRT producer.
    The count can retain a predicate satisfied by the CRT progression. -/

open Filter
open scoped BigOperators
noncomputable section
namespace PrimeCongruenceAvoidanceV8
open ESCDepthStretched ESCDepthMain
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

/-- Constant density domination, independent of the target error. -/
theorem constant_ratio_transfer {Ω : Type*} [Fintype Ω]
    (u μ f P : Ω → ℝ) (ε : ℝ)
    (hbelow : ∀ b, P b ≤ f b) (hratio : ∀ b, μ b ≤ 2*u b)
    (happ : expect u (fun b => f b-P b) ≤ ε) :
    expect μ f - 2*ε ≤ expect μ P := by
  have h : expect μ (fun b => f b-P b) ≤ 2*expect u (fun b => f b-P b) := by
    unfold expect
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun b _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hratio b) (sub_nonneg.mpr (hbelow b)))
  rw [expect_sub] at h
  linarith

/-- The finite transfer lemma for an arbitrary Boolean acceptance function. -/
theorem constant_ratio_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u μ ν : Bits ι → ℝ) (F : CNF ι) (P : FourierPoly ι) (ε e : ℝ)
    (hν : ∀ b, 0 ≤ ν b) (hbelow : ∀ b, P.eval b ≤ cnfValue F b)
    (hratio : ∀ b, μ b ≤ 2*u b)
    (happ : expect u (fun b => cnfValue F b-P.eval b) ≤ ε)
    (hm : ∀ S ∈ P.support,
      |expect ν (fourierChar S)-expect μ (fourierChar S)| ≤ e) :
    expect μ (cnfValue F) - 2*ε - P.l1*e ≤ expect ν (cnfValue F) := by
  have h1 := constant_ratio_transfer u μ (cnfValue F) P.eval ε hbelow hratio happ
  have h2 := (abs_le.mp (fourier_transfer μ ν P e hm)).1
  have h3 := expect_mono ν P.eval (cnfValue F) hν hbelow
  linarith

/-- Reuse v7's finite LLL and exponential product estimate, with no ES input. -/
theorem finite_survival {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (U : Finset Ω) (hU : U.Nonempty) (I : Finset ι)
    (bad : ι → Ω → Prop) (adj : ι → ι → Prop) (H : ℝ)
    (hp : ∀ i ∈ I, ESCDepthFiniteLLL.u U bad i ≤ 1/4)
    (hnear : ∀ i ∈ I,
      (∑ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), ESCDepthFiniteLLL.u U bad j) ≤ 1/4)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬ adj i j) →
      ESCDepthFiniteLLL.mass U (ESCDepthFiniteLLL.hit U bad i T) =
        ESCDepthFiniteLLL.u U bad i * ESCDepthFiniteLLL.A U bad T)
    (hsum : (∑ i ∈ I, ESCDepthFiniteLLL.u U bad i) ≤ H) :
    Real.exp (-4*H) ≤ ESCDepthFiniteLLL.A U bad I := by
  have hprod := ESCDepthFiniteLLL.finite_local_lemma U hU I bad adj hp hnear hind
  have hexp := lll_product_exp I (ESCDepthFiniteLLL.u U bad) (fun i hi =>
    ⟨ESCDepthFiniteLLL.mass_nonneg _ _, hp i hi⟩)
  exact (Real.exp_le_exp.mpr (by linarith)).trans (hexp.trans hprod)

variable {W : Family} {B : ℕ} {H : ℝ}

def GeneralEncoding.ν (g : GeneralEncoding W B H) (X : ℕ) :=
  ESCMoment.liftedPrimeMeasure g.E X g.M g.a (4*(X/4)) tentKernel

theorem prime_measure_nonneg (g : GeneralEncoding W B H) (X : ℕ)
    (b : Bits (Fin g.n × Fin g.t)) : 0 ≤ g.ν X b := by
  unfold GeneralEncoding.ν ESCMoment.liftedPrimeMeasure
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro p hp
  apply mul_nonneg
  · exact primeWeight_nonneg X p
  · unfold ESCMoment.liftWeight
    apply Finset.prod_nonneg
    intro i hi
    split_ifs <;> positivity

/-- The generic v7 CRT moment theorem applies directly, without ES witnesses. -/
theorem general_prime_moment (g : GeneralEncoding W B H) (hGRH : DirichletGRH)
    (X : ℕ) (hX : 576 ≤ X) (hB : B < X/2) (hB1 : 1 ≤ B)
    (k : ℕ) (S : Finset (Fin g.n × Fin g.t)) (hS : S.card ≤ k) :
    |expect (g.ν X) (fourierChar S) - expect (ESCMoment.model g.E) (fourierChar S)| ≤
      ESCBudgetGrowth.apError (X:ℝ) (g.M:ℝ) (B:ℝ) k := by
  classical
  let Y : ℕ := 4*(X/4)
  have hY0 : (0:ℝ) ≤ Y := by positivity
  have ht0 (p : ℕ) : 0 ≤ tentKernel (Y:ℝ) (p:ℝ) := tent_nonneg _ _ hY0
  have ht1 (p : ℕ) : tentKernel (Y:ℝ) (p:ℝ) ≤ (Y:ℝ) := by
    rw [tent_piecewise _ _ hY0]
    have hp : (0:ℝ) ≤ p := by positivity
    split_ifs <;> linarith
  have hts (p : ℕ) (hp : Y < p) : tentKernel (Y:ℝ) (p:ℝ) = 0 := by
    have hp' : (Y:ℝ) < p := by exact_mod_cast hp
    rw [tent_piecewise _ _ hY0]
    split_ifs <;> first | rfl | linarith
  have haP (Q a : ℕ) (hQ : 0 < Q) (ha : a<Q) (hco : a.Coprime Q) :
      |ESCMoment.tentSum tentKernel Y Y Q a -
        (Y:ℝ)/(16*(Q.totient:ℝ))| ≤
      800*Real.sqrt (Y:ℝ)*(Real.log ((Y:ℝ)*(Q:ℝ)))^2 := by
    letI : NeZero Q := ⟨hQ.ne'⟩
    exact ESCDepthEndpoint.Integration.tent_ap_unmasked hGRH Q a Y ha hco
      (by dsimp [Y]; omega) (by dsimp [Y]; omega)
  have hm := ESCMoment.prime_moment_of_AP g.E X B g.M g.a k S hX hB hB1 hS
    g.hM g.ha g.hcop g.hd g.hc g.hpairs tentKernel ht0 ht1 hts haP
  simpa only [GeneralEncoding.ν, ESCMoment.moment, ESCMoment.char, ESCMoment.bitSign,
    expect, fourierChar, ESCBudgetGrowth.apError] using hm

/-- Counting bridge for arbitrary W. All inequalities are finite sums. -/
theorem general_count_bridge_on (Q : ℕ → Prop) (g : GeneralEncoding W B H) (X : ℕ)
    (hX : 576 ≤ X) (hB : B < X/2) (hQ : ∀ p : ℕ, p % g.M = g.a → Q p) :
    expect (g.ν X) (cnfValue g.F) ≤
      (16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ)*
        ((goodPrimesOn Q W B X).card:ℝ) := by
  classical
  let U := ESCMoment.primeClass X g.M g.a
  let V := U.filter (Avoids W B)
  let scale : ℝ := 16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ)
  have hmem (p : ℕ) (hp : p ∈ U) : p.Prime ∧ X/2 < p ∧ p ≤ X ∧ p % g.M = g.a := by
    have h := Finset.mem_filter.mp (show p ∈ ESCMoment.primeClass X g.M g.a from hp)
    have hi := Finset.mem_Ioc.mp h.1
    exact ⟨h.2.1,hi.1,hi.2,h.2.2⟩
  have hdecode (p : ℕ) (hp : p ∈ U) :
      expect (ESCMoment.liftWeight g.E p) (cnfValue g.F) = if Avoids W B p then 1 else 0 := by
    obtain ⟨hpr,hpL,hpX,hpm⟩ := hmem p hp
    apply g.haccept p hpm
    intro i
    exact ESCMoment.small_coprime hB (g.hd i) hpL hpr (g.E.hpos i)
  have hsum : expect (g.ν X) (cnfValue g.F) =
      scale * ∑ p ∈ U, primeWeight X p * expect (ESCMoment.liftWeight g.E p) (cnfValue g.F) := by
    change (∑ b, (scale * ∑ p ∈ U, primeWeight X p * ESCMoment.liftWeight g.E p b) * cnfValue g.F b) = _
    unfold expect
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro b hb
    ring
  have hfilter : (∑ p ∈ U, primeWeight X p * expect (ESCMoment.liftWeight g.E p) (cnfValue g.F)) =
      ∑ p ∈ V, primeWeight X p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hdecode p hp]
    split_ifs <;> ring
  have hsub : V ⊆ goodPrimesOn Q W B X := by
    intro p hp
    have hv := Finset.mem_filter.mp hp
    obtain ⟨hpr,hpL,hpX,hpm⟩ := hmem p hv.1
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpL,hpX⟩,hpr,hv.2⟩, hQ p hpm⟩
  have hsumle : (∑ p ∈ V, primeWeight X p) ≤ Real.log (X:ℝ)*((goodPrimesOn Q W B X).card:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ V, Real.log (X:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpr,hpL,hpX,hpm⟩ := hmem p (Finset.mem_filter.mp hp).1
        exact primeWeight_le_log X p hX hpr.pos hpX
      _ = Real.log (X:ℝ)*(V.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  rw [hsum,hfilter]
  calc
    _ ≤ scale * (Real.log (X:ℝ)*((goodPrimesOn Q W B X).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hsumle (by dsimp [scale]; positivity)
    _ = _ := by dsimp [scale]; ring

/-- Approximation and moment transfer at a single finite scale. -/
theorem count_at_scale_on (Q : ℕ → Prop) (g : GeneralEncoding W B H) (hGRH : DirichletGRH)
    (X : ℕ) (hX : 576 ≤ X) (hB : B < X/2) (hB1 : 1 ≤ B)
    (hQ : ∀ p : ℕ, p % g.M = g.a → Q p)
    (k : ℕ) (P : FourierPoly (Fin g.n × Fin g.t)) (hdeg : P.degreeLE k)
    (hbelow : ∀ b, P.eval b ≤ cnfValue g.F b)
    (happ : expect uniform (fun b => cnfValue g.F b-P.eval b) ≤ Real.exp (-10*H))
    (hmargin : 2*Real.exp (-10*H)+P.l1*ESCBudgetGrowth.apError X g.M B k ≤ Real.exp (-4*H)/2) :
    Real.exp (-4*H)/2 ≤ (16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*
      Real.log (X:ℝ)*((goodPrimesOn Q W B X).card:ℝ) := by
  have hm := constant_ratio_sandwich uniform (ESCMoment.model g.E) (g.ν X) g.F P
    (Real.exp (-10*H)) (ESCBudgetGrowth.apError X g.M B k)
    (prime_measure_nonneg g X) hbelow g.hratio happ
    (fun S hS => general_prime_moment g hGRH X hX hB hB1 k S (hdeg S hS))
  have hc := general_count_bridge_on Q g X hX hB hQ
  linarith [g.hsurv]

/-- Scalar approximation bound for the constant-ratio encoder. -/
theorem twice_error (H : ℝ) (hH : 1 ≤ H) :
    2*Real.exp (-10*H) ≤ Real.exp (-4*H)/4 := by
  have he : (8:ℝ) ≤ Real.exp (6*H) := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h3 := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) h2 3
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    exact h3.trans (Real.exp_le_exp.mpr (by linarith))
  have hi : Real.exp (-6*H) ≤ (1:ℝ)/8 := by
    rw [show -6*H = -(6*H) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he
  calc
    _ = 2*(Real.exp (-4*H)*Real.exp (-6*H)) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ 2*(Real.exp (-4*H)*(1/8)) := by gcongr
    _ = _ := by ring

/-- Numeric estimates needed from the logarithmic size analysis. -/
structure LogEnvelopeOn (Q : ℕ → Prop) (W : Family) (α K A : ℝ) (X : ℕ) where
  H : ℝ
  g : GeneralEncoding W (ESCBudgetGrowth.bound α X) H
  hQ : ∀ p : ℕ, p % g.M = g.a → Q p
  k : ℕ
  P : FourierPoly (Fin g.n × Fin g.t)
  hH : 1 ≤ H
  hdeg : P.degreeLE k
  hbelow : ∀ b, P.eval b ≤ cnfValue g.F b
  happ : expect uniform (fun b => cnfValue g.F b-P.eval b) ≤ Real.exp (-10*H)
  hHmain : H ≤ A*(Real.log (X:ℝ))^((K+2)*α)
  hMmain : Real.log (g.M:ℝ) ≤ A*(Real.log (X:ℝ))^((K+2)*α)
  hHerr : H ≤ A*(Real.log (X:ℝ))^((max K 2+3)*α)
  hTerr : Real.log (g.M:ℝ)+(k:ℝ)*Real.log (ESCBudgetGrowth.bound α X:ℝ) ≤
    A*(Real.log (X:ℝ))^((max K 2+3)*α)
  hWerr : 2*P.l1 ≤ Real.exp (A*(Real.log (X:ℝ))^((max K 2+3)*α))

/-- The analytic asymptotic endgame is proved using the audited v7 budget
lemmas. Only finite encodings, not a prime-mass estimate, are supplied. -/
theorem general_count_from_envelopes_on (Q : ℕ → Prop) (W : Family) (K α A : ℝ)
    (hGRH : DirichletGRH) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 2+3)) (hA : 0 ≤ A)
    (hproduce : ∀ᶠ X : ℕ in atTop, Nonempty (LogEnvelopeOn Q W α K A X)) :
    CountingConclusionOn Q W K α := by
  have hd : 0 < max K 2+3 := by linarith [le_max_right K (2:ℝ)]
  have hβ : (max K 2+3)*α < 1 := by
    have hh := (lt_div_iff₀ hd).mp hα'
    simpa [mul_comm] using hh
  have hα1 : α < 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ max K 2+3 by linarith [le_max_right K (2:ℝ)]) hα.le
    linarith
  have hγ : 0 < (K+2)*α := mul_pos (by linarith) hα
  obtain ⟨C,hC,hmain⟩ := ESCBudgetGrowth.main_eventually A ((K+2)*α) hA hγ
  have hmargin := ESCBudgetGrowth.margin_eventually A ((max K 2+3)*α) hβ
  have hLX : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hparams := ESCBudgetGrowth.params_eventually α hα hα1
  have hfinish : ∀ᶠ X : ℕ in atTop,
      (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+2)*α)) ≤
        ((goodPrimesOn Q W (ESCBudgetGrowth.bound α X) X).card:ℝ) := by
    filter_upwards [hproduce,hparams,hLX.eventually hmain,hLX.eventually hmargin] with X he hp hm hr
    obtain ⟨d⟩ := he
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
    have hmg : 2*Real.exp (-10*d.H)+d.P.l1*ESCBudgetGrowth.apError X d.g.M
        (ESCBudgetGrowth.bound α X) d.k ≤ Real.exp (-4*d.H)/2 := by
      linarith only [herr, happrox, hnon]
    have hlo := count_at_scale_on Q d.g hGRH X hX hBX hB1 d.hQ d.k d.P d.hdeg d.hbelow d.happ hmg
    have hφ : (d.g.M.totient:ℝ) ≤ (d.g.M:ℝ) := by exact_mod_cast Nat.totient_le d.g.M
    have hY' : Real.exp (Real.log (X:ℝ))/2 ≤ (ESCBudgetGrowth.rounded X:ℝ) := by
      simpa only [Real.exp_log hX0] using hY
    have hmain' := hm d.H d.g.M d.g.M.totient (ESCBudgetGrowth.rounded X)
      d.hHmain d.hMmain hM0 (by positivity) hφ hY'
    rw [Real.exp_log hX0] at hmain'
    have hφ0 : (0:ℝ) < d.g.M.totient := by exact_mod_cast Nat.totient_pos.mpr d.g.hM
    have hY0 : (0:ℝ) < ESCBudgetGrowth.rounded X := by linarith
    have hlog0 : 0 < Real.log (X:ℝ) := by linarith
    have hscale : 0 < (16*(d.g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ) := by positivity
    apply le_of_mul_le_mul_right _ hscale
    calc
      _ ≤ Real.exp (-4*d.H)/2 := hmain'
      _ ≤ _ := by convert hlo using 1 <;> ring
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hfinish
  exact ⟨C,hC,X₀,hX₀⟩

/-- From the raw CRT sizes and the proven clause-width bound to the exponent
    max(K,2)+3, using only the v7 width-sensitive LMN/BR construction. -/
theorem construct_envelopes_on (Q : ℕ → Prop) (W : Family) (c K α : ℝ)
    (hc : 2 < c) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 2+3)) (hJacobi : JacobiBarrier W)
    (hDensity : DensityBound W c K) (hCRT : GeneralCRTProducerOn Q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop, Nonempty (LogEnvelopeOn Q W α K A X) := by
  classical
  obtain ⟨A₀,hA₀,hraw⟩ := hCRT W c K hc hK hJacobi hDensity
  let J : ℝ := max K 2
  let C₀ : ℝ := A₀*(2:ℝ)^K
  let CM : ℝ := A₀*(2:ℝ)^(K+2)
  let Cs : ℝ := 4*A₀
  let Cn : ℝ := 2*A₀
  let Ck : ℝ := 3000*1608*(Cs+10*C₀)
  let A : ℝ := C₀+CM+2+Ck*(2+Cn)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs]; linarith
  have hCn : 0 ≤ Cn := by dsimp [Cn]; linarith
  have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ2 : 2 ≤ J := le_max_right _ _
  have hJK : K ≤ J := le_max_left _ _
  have hβ : α*(J+3) < 1 := (lt_div_iff₀ (by linarith : 0 < J+3)).mp hα'
  have hα1 : α < 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ J+3 by linarith) hα.le
    linarith
  refine ⟨A,hA,?_⟩
  filter_upwards [ESCBudgetGrowth.params_eventually α hα hα1] with X hp
  obtain ⟨hX,hB840,hBX,hL,hBlog,hY⟩ := hp
  let B := ESCBudgetGrowth.bound α X
  let L := Real.log (X:ℝ)
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := by linarith
  have hBlog' : Real.log (B:ℝ) ≤ L^α := hBlog
  obtain ⟨H,g,hH,hHeight,hM,hF,hN,hQ⟩ := hraw B hB840
  let w : ℕ := ⌈400*(1+Real.log (B:ℝ))^2⌉₊
  have hw : ∀ cl ∈ g.F, cl.length ≤ w := by
    intro cl hcl
    have h := (g.hwidth cl hcl).trans (Nat.le_ceil (400*(1+Real.log (B:ℝ))^2))
    exact_mod_cast (show (cl.length:ℝ) ≤ (w:ℝ) from h)
  obtain ⟨k,P,hk,hdeg,hbelow,happ,hcoeff⟩ :=
    PrimeAvoidanceWidth.bounded_cnf_sandwich_exp g.n g.t w g.F hw H hH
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
    simpa only [C₀,mul_assoc] using h
  have hM0 : Real.log (g.M:ℝ) ≤ CM*L^((K+2)*α) := by
    refine hM.trans ?_
    have h := mul_le_mul_of_nonneg_left (hpow (K+2) (by linarith)) (show 0 ≤ A₀ by linarith)
    simpa only [CM,mul_assoc] using h
  let m := Real.log ((g.F.length:ℝ)+2)
  let N := g.n*g.t
  have hmnon : 0 ≤ m := by
    dsimp [m]
    apply Real.log_nonneg
    linarith [show (0:ℝ) ≤ g.F.length by positivity]
  have hBL2 : (1+Real.log (B:ℝ))^2 ≤ 4*L^(2*α) := by
    calc
      _ ≤ (2*L^α)^2 := pow_le_pow_left₀ (by linarith) hUp 2
      _ = 4*(L^α*L^α) := by ring
      _ = _ := by
        rw [← Real.rpow_add hL0, show α+α = 2*α by ring]
  have hm : m ≤ Cs*L^(2*α) := by
    refine hF.trans ?_
    have h := mul_le_mul_of_nonneg_left hBL2 (show 0 ≤ A₀ by linarith)
    dsimp [Cs]
    linarith only [h]
  have hwupper : (w:ℝ)+1 ≤ 1608*L^(2*α) := by
    have hceil := (Nat.ceil_lt_add_one
      (show 0 ≤ 400*(1+Real.log (B:ℝ))^2 by positivity)).le
    change (w:ℝ) ≤ 400*(1+Real.log (B:ℝ))^2+1 at hceil
    have h := hone 2 (by norm_num)
    linarith only [hceil,hBL2,h]
  have hn : Real.log ((N:ℝ)+1) ≤ Cn*L^α := by
    refine hN.trans ?_
    have hh := mul_le_mul_of_nonneg_left hUp (show 0 ≤ A₀ by linarith)
    dsimp [Cn]
    nlinarith only [hh]
  have hmJ := hm.trans (mul_le_mul_of_nonneg_left (hp 2 J hJ2) hCs)
  have hHJ := hH0.trans (mul_le_mul_of_nonneg_left (hp K J hJK) hC₀)
  have hplus : m+10*H ≤ (Cs+10*C₀)*L^(J*α) := by
    linarith only [hmJ,hHJ]
  have hk0 : (k:ℝ) ≤ Ck*L^((J+2)*α) := by
    calc
      _ ≤ 3000*((w:ℝ)+1)*(m+10*H) := hk
      _ ≤ (3000*(1608*L^(2*α)))*((Cs+10*C₀)*L^(J*α)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hwupper (by norm_num)) hplus
        · linarith
        · positivity
      _ = Ck*(L^(2*α)*L^(J*α)) := by dsimp [Ck]; ring
      _ = _ := by rw [hmul]; congr 2; ring
  have htimes (v D : ℝ) (hv : 0 ≤ v) (hD : 0 ≤ D) (hb : v ≤ D*L^α) :
      (k:ℝ)*v ≤ Ck*D*L^((J+3)*α) := by
    calc
      _ ≤ (Ck*L^((J+2)*α))*(D*L^α) := mul_le_mul hk0 hb hv (by positivity)
      _ = Ck*D*(L^((J+2)*α)*L^(1*α)) := by simp only [one_mul]; ring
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
  have hHmain := (hH0.trans (mul_le_mul_of_nonneg_left (hp K (K+2) (by linarith)) hC₀)).trans
    (mul_le_mul_of_nonneg_right hA₁ (Real.rpow_nonneg hL0.le _))
  have hMmain := hM0.trans (mul_le_mul_of_nonneg_right hA₂ (Real.rpow_nonneg hL0.le _))
  have hHerr := hHmain.trans (mul_le_mul_of_nonneg_left (hp (K+2) (J+3) (by linarith)) hA)
  have hMerr := hM0.trans (mul_le_mul_of_nonneg_left (hp (K+2) (J+3) (by linarith)) hCM)
  have hkerr := hk0.trans (mul_le_mul_of_nonneg_left (hp (J+2) (J+3) (by linarith)) hCk)
  have hTerr : Real.log (g.M:ℝ)+(k:ℝ)*Real.log (B:ℝ) ≤ A*L^((J+3)*α) := by
    have hh := mul_le_mul_of_nonneg_right hA₃ (Real.rpow_nonneg hL0.le ((J+3)*α))
    linarith only [hMerr,hBk,hh]
  have hW : P.l1 ≤ 2*((k:ℝ)+1)*((N:ℝ)+1)^k := by
    simpa only [FourierPoly.l1, N, Fintype.card_prod, Fintype.card_fin] using
      ESCBudgetGrowth.coeff_l1_le P.support P.coeff k hdeg hcoeff
  have hW' := ESCBudgetGrowth.exp_support_bound N k P.l1 hW
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : 1 ≤ L^((J+3)*α) := hone (J+3) (by linarith)
  have hWe : 2*Real.log 2 + k + k*Real.log ((N:ℝ)+1) ≤ A*L^((J+3)*α) := by
    have hh := mul_le_mul_of_nonneg_right hA₄ (Real.rpow_nonneg hL0.le ((J+3)*α))
    linarith only [hlog2,ht,hkerr,hNk,hh]
  have hWerr : 2*P.l1 ≤ Real.exp (A*L^((J+3)*α)) := by
    calc
      _ ≤ 2*Real.exp (Real.log 2 + k + k*Real.log ((N:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hW' (by norm_num)
      _ = Real.exp (2*Real.log 2 + k + k*Real.log ((N:ℝ)+1)) := by
        calc
          _ = Real.exp (Real.log 2)*Real.exp (Real.log 2+k+k*Real.log ((N:ℝ)+1)) := by
            rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hWe
  exact ⟨⟨H,g,hQ,k,P,hH,hdeg,hbelow,happ,hHmain,hMmain,hHerr,hTerr,hWerr⟩⟩

/-- Main composition theorem. The finite CRT producer is the only intermediate input. -/
theorem prime_congruence_avoidance_on (Q : ℕ → Prop) (W : Family) (c K α : ℝ)
    (hGRH : DirichletGRH) (hc : 2 < c) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 2+3)) (hJacobi : JacobiBarrier W)
    (hDensity : DensityBound W c K)
    (hCRT : GeneralCRTProducerOn Q) :
    CountingConclusionOn Q W K α := by
  obtain ⟨A,hA,hData⟩ := construct_envelopes_on Q W c K α hc hK hα hα' hJacobi hDensity hCRT
  exact general_count_from_envelopes_on Q W K α A hGRH hK hα hα' hA hData

/-- Unrestricted form of the counting theorem. -/
theorem prime_congruence_avoidance (W : Family) (c K α : ℝ)
    (hGRH : DirichletGRH) (hc : 2 < c) (hK : 0 ≤ K) (hα : 0 < α)
    (hα' : α < 1/(max K 2+3)) (hJacobi : JacobiBarrier W)
    (hDensity : DensityBound W c K) (hCRT : GeneralCRTProducer) :
    CountingConclusion W K α := by
  have hOn : GeneralCRTProducerOn (fun _ => True) := by
    intro W' c' K' hc' hK' hj hd
    obtain ⟨A,hA,hraw⟩ := hCRT W' c' K' hc' hK' hj hd
    refine ⟨A,hA,?_⟩
    intro B hB
    obtain ⟨H,g,hH,hHeight,hM,hF,hN⟩ := hraw B hB
    exact ⟨H,g,hH,hHeight,hM,hF,hN,fun _ _ => trivial⟩
  have h := prime_congruence_avoidance_on (fun _ => True) W c K α
    hGRH hc hK hα hα' hJacobi hDensity hOn
  simpa only [CountingConclusionOn, CountingConclusion, goodPrimesOn_true] using h

#print axioms constant_ratio_sandwich
#print axioms finite_survival
#print axioms general_prime_moment
#print axioms general_count_bridge_on
#print axioms construct_envelopes_on
#print axioms general_count_from_envelopes_on
#print axioms prime_congruence_avoidance_on
end PrimeCongruenceAvoidanceV8
