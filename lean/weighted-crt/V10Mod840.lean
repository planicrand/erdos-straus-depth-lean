import V10ES

namespace PrimeAvoidanceV10Mod840
open scoped BigOperators
open Filter ESCDepthStretched ESCDepthMain WeightedCRT WeightedCRT.DirectAlphabet
open V10ExactModel V10CharacterMoment PrimeCongruenceAvoidanceV8 ESCMoment
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

open PrimeAvoidanceV10 ESCDensityK7 ESCDensityShifted GeneralCRTProof ESCDepthCRTCounting

/-- The primes counted by the restricted version of the Type II bound. -/
def goodPrimes840 (W : Family) (B X : ℕ) : Finset ℕ :=
  (goodPrimes W B X).filter (fun p => p % 840 = 1)

def esGoodPrimes840 (α : ℝ) (X : ℕ) : Finset ℕ :=
  (esGoodPrimes α X).filter (fun p => p % 840 = 1)

theorem es_goodPrimes840_eq (α : ℝ) (X : ℕ) :
    goodPrimes840 esFamily (ESCBudgetGrowth.bound α X) X = esGoodPrimes840 α X := by
  unfold goodPrimes840 esGoodPrimes840
  rw [es_goodPrimes_eq]

theorem in_class_mod840 (p M a : ℕ) (hM : 840 ∣ M)
    (ha : a % 840 = 1) (hp : p % M = a) : p % 840 = 1 := by
  rw [← Nat.mod_mod_of_dvd p hM, hp, ha]


def CountingConclusion840 (W : Family) (K α : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
    (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+1)*α)) ≤
      ((goodPrimes840 W (ESCBudgetGrowth.bound α X) X).card:ℝ)

def ExactProducer840 (W : Family) (K : ℝ) : Prop :=
  ∃ A : ℝ, 1≤A ∧ ∀ B≥840, ∃ (H : ℝ) (g : Model B),
    1≤H ∧ H≤A*logScale B^K ∧ Real.log (g.M:ℝ)≤A*logScale B^(K+1) ∧
    Real.exp (-4*H)≤ V10CharacterMoment.mean (accept g W) ∧ 840 ∣ g.M ∧ g.r % 840 = 1

/-- Real test produced by the exact finite CRT/DNF and weighted minorant. -/

theorem count_bridge840 {B : ℕ} (g : Model B) (W : Family) (P : (ZMod g.N)ˣ→ℝ)
    (hle : ∀ x,P x≤accept g W x) (X : ℕ) (hX : 576≤X) (hB : B<X/2)
    (hM : 840 ∣ g.M) (hr : g.r % 840 = 1) :
    primeMean X g.M g.r P ≤
      (16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ)*((goodPrimes840 W B X).card:ℝ) := by
  classical
  let U := primeClass X g.M g.r
  let V := U.filter (Avoids W B)
  let scale := 16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ)
  have hp (p : ℕ) (hp : p∈U) : p.Prime ∧ X/2<p ∧ p≤X ∧ p%g.M=g.r := by
    have h := Finset.mem_filter.mp hp
    exact ⟨h.2.1,(Finset.mem_Ioc.mp h.1).1,(Finset.mem_Ioc.mp h.1).2,h.2.2⟩
  have hacc (p : ℕ) (h : p∈U) : accept g W (unitAt g.N p) = if Avoids W B p then 1 else 0 := by
    have hmod := g.prime_representative p (g.prime_coprime X hB p h) (hp p h).2.2.2
    have he : Avoids W B (g.representative (unitAt g.N p)) ↔ Avoids W B p := by
      unfold Avoids
      have hc (R : ℕ) (hR : 2≤R) (hRB : R≤B) :
          (g.representative (unitAt g.N p):ZMod R)=(p:ZMod R) := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hmod.of_dvd (mod_lcm hR hRB))
      constructor <;> intro ha R hR hRB
      · rw [← hc R hR hRB]; exact ha R hR hRB
      · rw [hc R hR hRB]; exact ha R hR hRB
    simp [accept,he]
  have hsum : (∑ p∈U,primeWeight X p*P (unitAt g.N p))≤∑ p∈V,primeWeight X p := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p hp
    have hh := mul_le_mul_of_nonneg_left (hle (unitAt g.N p)) (primeWeight_nonneg X p)
    rw [hacc p hp] at hh
    exact hh.trans_eq (by split_ifs <;> ring)
  have hsub : V⊆goodPrimes840 W B X := by
    intro p h
    obtain ⟨hu,hgood⟩ := Finset.mem_filter.mp h
    obtain ⟨hpr,hL,hU,hclass⟩ := hp p hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hL,hU⟩,hpr,hgood⟩,
        in_class_mod840 p g.M g.r hM hr hclass⟩
  have hbound : (∑ p∈V,primeWeight X p)≤Real.log (X:ℝ)*((goodPrimes840 W B X).card:ℝ) := by
    calc
      _ ≤ ∑ p∈V,Real.log (X:ℝ) := by
        apply Finset.sum_le_sum; intro p h
        obtain ⟨hpr,_,hpx,_⟩ := hp p (Finset.mem_filter.mp h).1
        exact primeWeight_le_log X p hX hpr.pos hpx
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hcard : (V.card : ℝ) ≤ (goodPrimes840 W B X).card := by
          exact_mod_cast Finset.card_le_card hsub
        have hlog : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
        simpa only [mul_comm (Real.log (X:ℝ))] using mul_le_mul_of_nonneg_left hcard hlog
  unfold primeMean
  change scale * (∑ p∈U,_)≤_
  exact (mul_le_mul_of_nonneg_left (hsum.trans hbound) (by dsimp [scale]; positivity)).trans_eq (by dsimp [scale]; ring)

theorem packet_count840 {W : Family} {B : ℕ} {H : ℝ} (p : SpectralPacket W B H)
    (hGRH : DirichletGRH) (X : ℕ) (hX : 576≤X) (hB : B<X/2)
    (hM : 840 ∣ p.g.M) (hr : p.g.r % 840 = 1)
    (hmargin : Real.exp (-10*H)+2*Real.exp (2*p.d)*error X ((p.g.M:ℝ)*Real.exp p.d)≤Real.exp (-4*H)/2) :
    Real.exp (-4*H)/2≤(16*(p.g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ)*((goodPrimes840 W B X).card:ℝ) := by
  have hU (χ : DirichletCharacter ℂ p.g.N) (hχ : χ∈conductorBall p.g.N p.d) :
      (p.g.M:ℝ)*(χ.conductor:ℝ)≤(p.g.M:ℝ)*Real.exp p.d := by
    have hh := Real.exp_le_exp.mpr (Finset.mem_filter.mp hχ).2
    rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)] at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have h := sparse_transfer hGRH (conductorBall p.g.N p.d) (dirichletCoeff (fun y=>(p.P y:ℂ))) p.P p.hex X p.g.M p.g.r hX p.g.hM p.g.hr p.g.hrc p.g.hco (p.g.prime_coprime X hB) _ hU
  have he : 0≤error X ((p.g.M:ℝ)*Real.exp p.d) := by unfold error; positivity
  have htrans := (abs_le.mp h).1
  have hl1 := mul_le_mul_of_nonneg_right p.hl1 he
  have hcount := count_bridge840 p.g W p.P p.hpoint X hX hB hM hr
  linarith only [htrans,hl1,p.hmean,hmargin,hcount]

theorem from_exact_producer840 (W : Family) (K α : ℝ) (hGRH : DirichletGRH)
    (hK : 0≤K) (hα : 0<α) (hα' : α<1/(max K 1+1)) (hproducer : ExactProducer840 W K) :
    CountingConclusion840 W K α := by
  classical
  obtain ⟨A,hA,hprod⟩ := hproducer
  let J := max K 1
  let β := (J+1)*α
  let γ := (K+1)*α
  let C₀ := A*(2:ℝ)^K
  let CM := A*(2:ℝ)^(K+1)
  let CD := 20000000*(2+C₀)
  let E := C₀+CM+2*CD+2
  have hJ1 : 1≤J := le_max_right _ _
  have hJK : K≤J := le_max_left _ _
  have hβ : β<1 := by dsimp [β,J]; have h := (lt_div_iff₀ (show 0 < max K 1+1 by linarith [le_max_right K (1:ℝ)])).mp hα'; nlinarith only [h]
  have hγ : 0<γ := mul_pos (by linarith) hα
  have hα1 : α<1 := by
    have h := mul_le_mul_of_nonneg_right (show 1≤J+1 by linarith) hα.le
    dsimp [β] at hβ; linarith
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hCD : 0 ≤ CD := by dsimp [CD]; positivity
  have hE : 0≤E := by dsimp [E]; linarith
  obtain ⟨C,hC,hmain⟩ := ESCBudgetGrowth.main_eventually E γ hE hγ
  have hmargin := ESCBudgetGrowth.margin_eventually E β hβ
  have hLX : Tendsto (fun X : ℕ=>Real.log (X:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfinish : ∀ᶠ X : ℕ in atTop,
      (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^γ) ≤ ((goodPrimes840 W (ESCBudgetGrowth.bound α X) X).card:ℝ) := by
    filter_upwards [ESCBudgetGrowth.params_eventually α hα hα1,hLX.eventually hmain,hLX.eventually hmargin] with X hp hm hr
    obtain ⟨hX,hB840,hBX,hL,hBlog,hY⟩ := hp
    let B := ESCBudgetGrowth.bound α X
    let L := Real.log (X:ℝ)
    have hL0 : 0<L := by dsimp [L]; linarith
    have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    obtain ⟨H,g,hH,hHraw,hMraw,hsurv,h840,hbase⟩ := hprod B hB840
    obtain ⟨p,hpg,hdraw⟩ := make_packet W hB840 H hH g hsurv
    have hmono (a b : ℝ) (hab : a≤b) : L^(a*α)≤L^(b*α) := Real.rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_right hab hα.le)
    have hpow (a : ℝ) (ha : 0≤a) : logScale B^a≤(2:ℝ)^a*L^(a*α) := by
      have h1 : 1≤L^α := by simpa using hmono 0 1 (by norm_num)
      calc
        _ ≤ (2*L^α)^a := Real.rpow_le_rpow (by dsimp [logScale]; positivity) (by dsimp [logScale]; linarith [hBlog]) ha
        _ = _ := by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _),← Real.rpow_mul hL0.le,mul_comm α a]
    have hH0 : H≤C₀*L^(K*α) := hHraw.trans (by simpa [C₀,mul_assoc] using mul_le_mul_of_nonneg_left (hpow K hK) (show 0≤A by linarith))
    have hM0 : Real.log (p.g.M:ℝ)≤CM*L^γ := by rw [hpg]; exact hMraw.trans (by simpa [CM,γ,mul_assoc] using mul_le_mul_of_nonneg_left (hpow (K+1) (by linarith)) (show 0≤A by linarith))
    have hHmain : H≤E*L^γ := hH0.trans ((mul_le_mul_of_nonneg_left (hmono K (K+1) (by linarith)) (by dsimp [C₀]; positivity)).trans (mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) (Real.rpow_nonneg hL0.le _)))
    have hMmain : Real.log (p.g.M:ℝ)≤E*L^γ := hM0.trans (mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) (Real.rpow_nonneg hL0.le _))
    have hHJ : H≤C₀*L^(J*α) := hH0.trans (mul_le_mul_of_nonneg_left (hmono K J hJK) (by dsimp [C₀]; positivity))
    have hLB : logScale B≤2*L^α := by simpa using hpow 1 (by norm_num)
    have hLBJ : logScale B≤2*L^(J*α) := hLB.trans (mul_le_mul_of_nonneg_left (by simpa using hmono 1 J hJ1) (by norm_num))
    have hsum : logScale B+H≤(2+C₀)*L^(J*α) := by linarith
    have hd : p.d≤CD*L^β := by
      calc
        _ ≤ _ := hdraw
        _ ≤ (10000000*(2*L^α))*((2+C₀)*L^(J*α)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hLB (by norm_num)) hsum
          · have : 0≤Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤B by omega)); dsimp [logScale]; linarith
          · positivity
        _ = CD*L^β := by
          dsimp [CD,β]
          rw [show 10000000*(2*L^α)*((2+C₀)*L^(J*α))=20000000*(2+C₀)*(L^α*L^(J*α)) by ring,← Real.rpow_add hL0]
          congr 2; ring
    have hLβ : 1≤L^β := by simpa [β] using hmono 0 (J+1) (by linarith)
    have hMβ := hM0.trans (mul_le_mul_of_nonneg_left (hmono (K+1) (J+1) (by linarith)) (by dsimp [CM]; positivity))
    have hHβ : H≤E*L^β := hHmain.trans (mul_le_mul_of_nonneg_left (hmono (K+1) (J+1) (by linarith)) hE)
    let U := (p.g.M:ℝ)*Real.exp p.d
    have hU1 : 1≤U := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤p.g.M by have := p.g.hM; omega)) (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr p.hd)
    have hlogU : Real.log U=Real.log (p.g.M:ℝ)+p.d := by dsimp [U]; rw [Real.log_mul (ne_of_gt (show (0:ℝ)<p.g.M by exact_mod_cast p.g.hM)) (Real.exp_pos _).ne',Real.log_exp]
    have hT : Real.log U≤E*L^β := by
      rw [hlogU]; have hh : CM+CD≤E := by dsimp [E]; linarith
      nlinarith only [hMβ,hd,mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hL0.le β)]
    have hcoeff : 2*Real.exp (2*p.d)≤Real.exp (E*L^β) := by
      rw [show (2:ℝ)*Real.exp (2*p.d) = Real.exp (Real.log 2+2*p.d) by
        rw [Real.exp_add, Real.exp_log (by norm_num : 0<(2:ℝ))]]
      apply Real.exp_le_exp.mpr
      have hh : 2*CD+1≤E := by dsimp [E]; linarith
      nlinarith only [hd,hLβ,mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hL0.le β),Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
    have herr := hr H U 1 (2*Real.exp (2*p.d)) 0 hH hU1 (by norm_num) (by positivity) hHβ (by simpa using hT) hcoeff
    have hmargin' : Real.exp (-10*H)+2*Real.exp (2*p.d)*error X U≤Real.exp (-4*H)/2 := by
      rw [Real.exp_log hX0] at herr
      have hh : (1+Real.exp (-10*H))*Real.exp (-10*H)≥Real.exp (-10*H) := by nlinarith [sq_nonneg (Real.exp (-10*H))]
      unfold ESCBudgetGrowth.apError at herr
      simp only [pow_zero,mul_one] at herr
      unfold error
      linarith only [hh,herr]
    have hlo := packet_count840 p hGRH X hX hBX (by simpa only [hpg] using h840) (by simpa only [hpg] using hbase) hmargin'
    have hφ : (p.g.M.totient:ℝ)≤p.g.M := by exact_mod_cast Nat.totient_le p.g.M
    have hMpos : (0:ℝ)<p.g.M := by exact_mod_cast p.g.hM
    have hY' : Real.exp L/2≤(ESCBudgetGrowth.rounded X:ℝ) := by simpa [L,Real.exp_log hX0] using hY
    have hmain' := hm H p.g.M p.g.M.totient (ESCBudgetGrowth.rounded X) hHmain hMmain hMpos (by positivity) hφ hY'
    rw [Real.exp_log hX0] at hmain'
    have hscale : 0<(16*(p.g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*L := by
      have hφ0 : (0:ℝ)<p.g.M.totient := by exact_mod_cast Nat.totient_pos.mpr p.g.hM
      have hY0 : (0:ℝ)<ESCBudgetGrowth.rounded X := by linarith
      positivity
    apply (mul_le_mul_iff_right₀ hscale).mp
    simpa only [L, mul_comm, mul_left_comm, mul_assoc] using hmain'.trans hlo
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hfinish
  exact ⟨C,hC,X₀,hX₀⟩

theorem jacobi_producer840 (W : Family) (c K : ℝ) (hc : 2<c) (hK : 0≤K)
    (hj : JacobiBarrier W) (hden : DensityBound W c K) : ExactProducer840 W K := by
  classical
  obtain ⟨A,hA,hraw⟩ := hden
  let cfg : Config := ⟨W,c,hc,hj⟩
  let C := 64/dropFactor cfg+5
  let A₀ := 840*A+1
  let D := A₀+C*A₀
  have hd := dropFactor_pos cfg
  have hC : 0≤C := by dsimp [C]; positivity
  have hA₀ : 1≤A₀ := by dsimp [A₀]; linarith
  have hD : 1≤D := by dsimp [D]; nlinarith [mul_nonneg hC (show 0≤A₀ by linarith)]
  refine ⟨D,hD,?_⟩
  intro B hB
  let L := logScale B
  let H := A₀*L^K
  have hL : 1≤L := by dsimp [L,logScale]; linarith [Real.log_nonneg (show (1:ℝ)≤B by exact_mod_cast (show 1≤B by omega))]
  have hLpos : 0<L := by linarith
  have hH : 1≤H := one_le_mul_of_one_le_of_one_le hA₀ (by simpa using (Real.rpow_le_rpow_of_exponent_le hL hK : L^(0:ℝ)≤L^K))
  have hbound : weightedDensity cfg B≤H := by
    have h := weightedDensity_le cfg B
    have hD' := hraw B (by omega)
    have h0 : 0≤L^K := Real.rpow_nonneg hLpos.le _
    change weightedDensity cfg B≤A₀*L^K
    change weightedDensity cfg B≤840*density W c B at h
    change density W c B≤A*L^K at hD'
    have hh := mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ)≤840)
    dsimp [A₀]; nlinarith only [h,hh,h0]
  obtain ⟨f⟩ := V10CRT.fixed_crt_exists (cfg:=cfg) B hB H hH hbound
  obtain ⟨g,hgM,hgr⟩ := model_of_fixed f hB
  refine ⟨H,g,hH,?_,?_,?_,by simpa only [hgM] using f.h840,
    by simpa only [hgr] using f.hbase⟩
  · exact mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [mul_nonneg hC (show 0≤A₀ by linarith)]) (Real.rpow_nonneg hLpos.le _)
  · rw [hgM]
    have hs := f.hsize
    change Real.log (f.M:ℝ)≤C*H*L at hs
    have heq : C*H*L=(C*A₀)*L^(K+1) := by
      have hh : L^K * L = L^(K+1) := by
        calc
          _ = L^K * L^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := (Real.rpow_add hLpos K 1).symm
      dsimp [H]
      rw [← hh]
      ring
    rw [heq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (Real.rpow_nonneg hLpos.le _))
  · change Real.exp (-4*H)≤ V10CharacterMoment.mean (accept g cfg.W)
    rw [mean_accept_eq g cfg,hgM,hgr]; exact f.hsurv

/-- V10 general Jacobi-barrier theorem. Only Dirichlet GRH is an analytic
hypothesis; the density bound is the explicit structural hypothesis. -/
theorem jacobi_noncovering840 (W : Family) (c K α : ℝ) (hGRH : DirichletGRH)
    (hc : 2<c) (hK : 0≤K) (hα : 0<α) (hα' : α<1/(max K 1+1))
    (hj : JacobiBarrier W) (hden : DensityBound W c K) : CountingConclusion840 W K α :=
  from_exact_producer840 W K α hGRH hK hα hα' (jacobi_producer840 W c K hc hK hj hden)

/-- ES application: state the shifted-V10CharacterMoment.mean dependency separately for audit. -/
theorem es_counting_one_fifth_mod840_of_mean (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (α : ℝ) (hα : 0<α) (hα' : α<1/5) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ α<1/(5+ε) ∧
      ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α))≤(esGoodPrimes840 α X).card := by
  let ε := (1-5*α)/2
  have he : 0<ε := by dsimp [ε]; linarith
  have he1 : ε≤1 := by dsimp [ε]; linarith
  have hprod : α*ε≤ε := by nlinarith only [mul_le_mul_of_nonneg_right (show α≤1 by linarith) he.le]
  have ha : α<1/(5+ε) := by
    apply (lt_div_iff₀ (show 0<5+ε by linarith)).mpr
    have hh : 5*α+ε<1 := by dsimp [ε]; linarith
    nlinarith only [hprod,hh]
  let c := 2+ε
  have hc : 2<c := by dsimp [c]; linarith
  have hc3 : c≤3 := by dsimp [c]; linarith
  have hden : DensityBound esFamily c (4+ε) := by
    have h := es_density_shifted c hc (hmean c hc hc3)
    simpa only [show c+2=4+ε by dsimp [c]; ring] using h
  have hαmax : α<1/(max (4+ε) 1+1) := by
    rw [max_eq_left (by linarith : (1:ℝ)≤4+ε),show 4+ε+1=5+ε by ring]; exact ha
  have h := jacobi_noncovering840 esFamily c (4+ε) α hGRH hc (by linarith) hα hαmax es_barrier hden
  refine ⟨ε,he,he1,ha,?_⟩
  unfold CountingConclusion840 at h
  simpa only [show (4+ε)+1=5+ε by ring,es_goodPrimes840_eq] using h

/-- Final V10 theorem. GRH is the sole explicit analytic premise. The entire
source dependency graph, especially the inherited Rankin proof, must still
be elaborated and axiom-audited in the pinned Lean project. -/
theorem es_counting_one_fifth_mod840 (hGRH : DirichletGRH) (α : ℝ) (hα : 0<α) (hα' : α<1/5) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ α<1/(5+ε) ∧
      ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α))≤(esGoodPrimes840 α X).card :=
  es_counting_one_fifth_mod840_of_mean hGRH ESCShiftedRankin.shifted_mean α hα hα'


/-- Forgetting the congruence restriction enlarges the counted set. -/
theorem es_counting_one_fifth_unrestricted (hGRH : DirichletGRH) (α : ℝ)
    (hα : 0 < α) (hα' : α < 1/5) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(5+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ) * Real.exp (-C * (Real.log (X:ℝ))^((5+ε)*α)) ≤
          (esGoodPrimes α X).card := by
  obtain ⟨ε, he, he1, ha, C, hC, X₀, hcount⟩ :=
    es_counting_one_fifth_mod840 hGRH α hα hα'
  refine ⟨ε, he, he1, ha, C, hC, X₀, fun X hX => (hcount X hX).trans ?_⟩
  have hs : esGoodPrimes840 α X ⊆ esGoodPrimes α X := by
    classical
    exact Finset.filter_subset _ _
  exact_mod_cast Finset.card_le_card hs

#check es_counting_one_fifth_unrestricted
#print axioms es_counting_one_fifth_unrestricted
#check es_counting_one_fifth_mod840
#print axioms es_counting_one_fifth_mod840
end
end PrimeAvoidanceV10Mod840
