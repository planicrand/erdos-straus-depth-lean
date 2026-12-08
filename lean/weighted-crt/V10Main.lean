import V10ExactModel
import ESCBudgetAssemble

/-! End-to-end analytic composition. The weighted Fourier library supplies
an actual minorant, not a prime-counting hypothesis. -/
namespace PrimeAvoidanceV10
open scoped BigOperators
open Filter ESCDepthStretched ESCDepthMain WeightedCRT WeightedCRT.DirectAlphabet
open V10ExactModel V10CharacterMoment PrimeCongruenceAvoidanceV8 ESCMoment
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def CountingConclusion (W : Family) (K α : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
    (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+1)*α)) ≤
      ((goodPrimes W (ESCBudgetGrowth.bound α X) X).card:ℝ)

abbrev logScale (B : ℕ) : ℝ := 1+Real.log (B:ℝ)

def accept {B : ℕ} (g : Model B) (W : Family) (x : (ZMod g.N)ˣ) : ℝ :=
  if Avoids W B (g.representative x) then 1 else 0

/-- Raw producer contains only finite CRT data and survival mass. No
approximation, analytic input, or prime counting is hidden in its fields. -/
def ExactProducer (W : Family) (K : ℝ) : Prop :=
  ∃ A : ℝ, 1≤A ∧ ∀ B≥840, ∃ (H : ℝ) (g : Model B),
    1≤H ∧ H≤A*logScale B^K ∧ Real.log (g.M:ℝ)≤A*logScale B^(K+1) ∧
    Real.exp (-4*H)≤ V10CharacterMoment.mean (accept g W)

/-- Real test produced by the exact finite CRT/DNF and weighted minorant. -/
structure SpectralPacket (W : Family) (B : ℕ) (H : ℝ) where
  g : Model B
  d : ℝ
  P : (ZMod g.N)ˣ → ℝ
  hd : 0≤d
  hpoint : ∀ x,P x≤accept g W x
  hmean : Real.exp (-4*H)-Real.exp (-10*H)≤ V10CharacterMoment.mean P
  hex : ∀ x,(∑ χ∈conductorBall g.N d,dirichletCoeff (fun y=>(P y:ℂ)) χ*unitCharacter χ x)=(P x:ℂ)
  hl1 : (∑ χ∈conductorBall g.N d,‖dirichletCoeff (fun y=>(P y:ℂ)) χ‖)≤2*Real.exp (2*d)

/-- An explicit budget bound for the direct library's ceiling/log choice. -/
theorem depth_budget (s : ℕ) (H : ℝ) (hH : 1≤H) :
    (errorDepth s (Real.exp (-10*H)):ℝ)+1 ≤ 300*(1+Real.log ((s:ℝ)+2)+H) := by
  let a := 100*((s:ℝ)+2)/(Real.exp (-10*H))^2
  have ha : 1≤a := by
    dsimp [a]
    have he : Real.exp (-10*H)≤1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    apply (le_div_iff₀ (by positivity : 0<(Real.exp (-10*H))^2)).mpr
    nlinarith only [sq_nonneg (Real.exp (-10*H)),pow_le_pow_left₀ (Real.exp_nonneg _) he 2,(show (0:ℝ) ≤ (s:ℝ) by positivity)]
  have hlog : Real.log a=Real.log 100+Real.log ((s:ℝ)+2)+20*H := by
    dsimp [a]
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp]
    ring
  have h2 : (1:ℝ)/2≤Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hh; norm_num at hh; linarith
  have hquot : 0≤Real.log a/Real.log 2 := div_nonneg (Real.log_nonneg ha) (by positivity)
  have hceil := Nat.ceil_lt_add_one hquot
  change (errorDepth s (Real.exp (-10*H)):ℝ)<Real.log a/Real.log 2+1 at hceil
  have hupper : Real.log a/Real.log 2≤2*Real.log a := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    nlinarith only [mul_nonneg (Real.log_nonneg ha) (show 0≤2*Real.log 2-1 by linarith)]
  have h100 := Real.log_le_sub_one_of_pos (by norm_num : 0<(100:ℝ))
  linarith [Real.log_nonneg (show (1:ℝ)≤(s:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) s])]

theorem make_packet (W : Family) {B : ℕ} (hB : 840≤B) (H : ℝ) (hH : 1≤H)
    (g : Model B) (hsurv : Real.exp (-4*H)≤ V10CharacterMoment.mean (accept g W)) :
    ∃ p : SpectralPacket W B H, p.g=g ∧ p.d≤10000000*logScale B*(logScale B+H) := by
  classical
  let T := g.terms W
  let w := 4*logScale B
  let ε := Real.exp (-10*H)
  let d := 2*(400*w*((errorDepth T.length ε:ℝ)+1))+w
  have hB1 : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by omega)
  have hlogB := Real.log_nonneg hB1
  have hw : 0<w := by dsimp [w,logScale]; linarith
  have he : 0<ε := Real.exp_pos _
  have he1 : ε≤1 := by dsimp [ε]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hm (i : Fin (Fintype.card (DyadicIndex g.e))) : 0≤g.Layout.weight i ∧ g.Layout.weight i≤w := by
    let z := (Fintype.equivFin (DyadicIndex g.e)).symm i
    have hz : g.Layout.weight i=(endpoint (g.e z.1) z.2.val:ℝ)*Real.log (g.q z.1) := rfl
    have hl : 0≤Real.log (g.q z.1:ℝ) := Real.log_nonneg (by exact_mod_cast (g.hq z.1).one_lt.le)
    have hp : (g.e z.1:ℝ)*Real.log (g.q z.1)≤Real.log B := by
      rw [← Real.log_pow,← Nat.cast_pow]
      exact Real.log_le_log (by exact_mod_cast pow_pos (g.hq z.1).pos (g.e z.1)) (by exact_mod_cast g.hsmall z.1)
    rw [hz]
    refine ⟨by positivity,?_⟩
    have hh := mul_le_mul_of_nonneg_right (show (endpoint (g.e z.1) z.2.val:ℝ)≤g.e z.1 by exact_mod_cast min_le_left _ _) hl
    dsimp [w,logScale]; linarith
  obtain ⟨P,hpoint,hgap,hex,hcard,hl1⟩ := fin_dyadic_dnf_transfer g.q g.e g.hq g.he g.hi T w ε hw he he1 hm
    (fun C hC=>g.terms_cost W C hC)
  simp only [T] at hpoint hgap hex hcard hl1
  have hacc (x : (ZMod g.N)ˣ) : 1-indicatorDNF (g.terms W) (g.decode x)=accept g W x := g.terms_exact W x
  simp_rw [hacc] at hpoint hgap
  have hdiff : V10CharacterMoment.mean (accept g W)-V10CharacterMoment.mean P≤ε := by
    unfold V10CharacterMoment.mean
    rw [← sub_div,← Finset.sum_sub_distrib]
    exact hgap
  have hd0 : 0≤d := by dsimp [d]; positivity
  let p : SpectralPacket W B H := ⟨g,d,P,hd0,hpoint,by dsimp [ε] at hdiff; linarith,hex,hl1⟩
  refine ⟨p,rfl,?_⟩
  have hs : Real.log ((T.length:ℝ)+2)≤3*logScale B := by
    have hs' : (T.length:ℝ)≤(B:ℝ)^2 := by exact_mod_cast g.terms_length W
    have hB2 : (1:ℝ)≤(B:ℝ)^2 := one_le_pow₀ hB1
    calc
      _ ≤ Real.log (3*(B:ℝ)^2) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3+2*Real.log (B:ℝ) := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
      _ ≤ _ := by dsimp [logScale]; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
  have ht := depth_budget T.length H hH
  have ht' : (errorDepth T.length ε:ℝ)+1≤1200*(logScale B+H) := by
    dsimp [ε]; dsimp [logScale] at *; linarith
  have hL : 1≤logScale B := by dsimp [logScale]; linarith
  have hmul := mul_le_mul_of_nonneg_left ht' (show 0≤800*w by positivity)
  dsimp [p,d,w] at *
  nlinarith only [hmul,hL,hH,mul_nonneg (show 0≤logScale B by linarith) (show 0≤logScale B+H-1 by linarith)]

/-- Positivity of the test measure turns the minorant into an upper bound
by the weighted number of avoiding primes in the desired window. -/
theorem count_bridge {B : ℕ} (g : Model B) (W : Family) (P : (ZMod g.N)ˣ→ℝ)
    (hle : ∀ x,P x≤accept g W x) (X : ℕ) (hX : 576≤X) (hB : B<X/2) :
    primeMean X g.M g.r P ≤
      (16*(g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ)*((goodPrimes W B X).card:ℝ) := by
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
  have hsub : V⊆goodPrimes W B X := by
    intro p h
    obtain ⟨hu,hgood⟩ := Finset.mem_filter.mp h
    obtain ⟨hpr,hL,hU,_⟩ := hp p hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hL,hU⟩,hpr,hgood⟩
  have hbound : (∑ p∈V,primeWeight X p)≤Real.log (X:ℝ)*((goodPrimes W B X).card:ℝ) := by
    calc
      _ ≤ ∑ p∈V,Real.log (X:ℝ) := by
        apply Finset.sum_le_sum; intro p h
        obtain ⟨hpr,_,hpx,_⟩ := hp p (Finset.mem_filter.mp h).1
        exact primeWeight_le_log X p hX hpr.pos hpx
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hcard : (V.card : ℝ) ≤ (goodPrimes W B X).card := by
          exact_mod_cast Finset.card_le_card hsub
        have hlog : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
        simpa only [mul_comm (Real.log (X:ℝ))] using mul_le_mul_of_nonneg_left hcard hlog
  unfold primeMean
  change scale * (∑ p∈U,_)≤_
  exact (mul_le_mul_of_nonneg_left (hsum.trans hbound) (by dsimp [scale]; positivity)).trans_eq (by dsimp [scale]; ring)

/-- AP error with U=M exp(d), using only the small primitive conductors. -/
theorem packet_count {W : Family} {B : ℕ} {H : ℝ} (p : SpectralPacket W B H)
    (hGRH : DirichletGRH) (X : ℕ) (hX : 576≤X) (hB : B<X/2)
    (hmargin : Real.exp (-10*H)+2*Real.exp (2*p.d)*error X ((p.g.M:ℝ)*Real.exp p.d)≤Real.exp (-4*H)/2) :
    Real.exp (-4*H)/2≤(16*(p.g.M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*Real.log (X:ℝ)*((goodPrimes W B X).card:ℝ) := by
  have hU (χ : DirichletCharacter ℂ p.g.N) (hχ : χ∈conductorBall p.g.N p.d) :
      (p.g.M:ℝ)*(χ.conductor:ℝ)≤(p.g.M:ℝ)*Real.exp p.d := by
    have hh := Real.exp_le_exp.mpr (Finset.mem_filter.mp hχ).2
    rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)] at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have h := sparse_transfer hGRH (conductorBall p.g.N p.d) (dirichletCoeff (fun y=>(p.P y:ℂ))) p.P p.hex X p.g.M p.g.r hX p.g.hM p.g.hr p.g.hrc p.g.hco (p.g.prime_coprime X hB) _ hU
  have he : 0≤error X ((p.g.M:ℝ)*Real.exp p.d) := by unfold error; positivity
  have htrans := (abs_le.mp h).1
  have hl1 := mul_le_mul_of_nonneg_right p.hl1 he
  have hcount := count_bridge p.g W p.P p.hpoint X hX hB
  linarith only [htrans,hl1,p.hmean,hmargin,hcount]

/-- General analytic endgame for any producer of exact finite CRT classes. -/
theorem from_exact_producer (W : Family) (K α : ℝ) (hGRH : DirichletGRH)
    (hK : 0≤K) (hα : 0<α) (hα' : α<1/(max K 1+1)) (hproducer : ExactProducer W K) :
    CountingConclusion W K α := by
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
      (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^γ) ≤ ((goodPrimes W (ESCBudgetGrowth.bound α X) X).card:ℝ) := by
    filter_upwards [ESCBudgetGrowth.params_eventually α hα hα1,hLX.eventually hmain,hLX.eventually hmargin] with X hp hm hr
    obtain ⟨hX,hB840,hBX,hL,hBlog,hY⟩ := hp
    let B := ESCBudgetGrowth.bound α X
    let L := Real.log (X:ℝ)
    have hL0 : 0<L := by dsimp [L]; linarith
    have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    obtain ⟨H,g,hH,hHraw,hMraw,hsurv⟩ := hprod B hB840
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
    have hlo := packet_count p hGRH X hX hBX hmargin'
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

end
end PrimeAvoidanceV10
