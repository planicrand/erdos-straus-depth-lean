import QuarterBarrier.V06BoxCRT
import QuarterBarrier.V06WaveRate
import QuarterBarrier.V06EndpointTransfer
import QuarterBarrier.Manuscript.WeightedFullClosure

/-! Transfer to explicit box families and normalize by the actual count in 1 mod 840.
The prime input is the same primitive small-conductor estimate as the endpoint result.
-/
open scoped BigOperators Topology
open Filter
open QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.RatePrime
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

private abbrev Mode := Option (Finset Box)

private def raw (m : Mode) (B : ℕ) : ℕ → ℝ :=
  match m with
  | none => primeAvoidance B false
  | some K => boxAvoid K B

private def prog (m : Mode) (B p : ℕ) : ℝ := if p % 840 = 1 then raw m B p else 0
private def grp (m : Mode) (B : ℕ) (x : G B) := prog m B x.val.val

private def bHit (K : Finset Box) (B R p : ℕ) : Prop :=
  ∃ q s a t, boxTriple K B q s a t ∧ R = q*s ∧ R ∣ p*t+a

private theorem bHit_mod {K : Finset Box} {B R p r : ℕ} (he : p ≡ r [MOD R])
    (hp : bHit K B R p) : bHit K B R r := by
  obtain ⟨q,s,a,t,h,hR,hd⟩ := hp
  exact ⟨q,s,a,t,h,hR,Nat.modEq_zero_iff_dvd.mp
    (((he.symm.mul_right t).add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

private theorem bHit_bounds {K : Finset Box} {B q s a t : ℕ}
    (h : boxTriple K B q s a t) : 2 ≤ q*s ∧ q*s ≤ B :=
  ⟨h.1.two_le.trans (Nat.le_mul_of_pos_right _ h.2.1),h.2.2.2.2.2.2.1⟩

private lemma none_group (B : ℕ) : grp none B = F B true := by
  funext x
  by_cases h : x.val.val % 840 = 1 <;> simp [grp,prog,raw,primeAvoidance,F,avoidance,h]

private lemma raw_empty (B : ℕ) : raw (some ∅) B = fun _ => 1 := by
  funext p
  simp [raw,boxAvoid,boxTriple]

private lemma grp_lower (m : Mode) (B : ℕ) : avg (F B true) ≤ avg (grp m B) := by
  cases m with
  | none => rw [none_group]
  | some K =>
    apply avg_le_avg
    intro x
    by_cases h : x.val.val % 840 = 1
    · simp only [grp,prog,h,ite_true,F,ne_eq,not_true_eq_false,and_false,ite_false,
        raw,avoidance,boxAvoid]
      split_ifs with ht hw hw
      · exact le_rfl
      · norm_num
      · obtain ⟨q,s,a,t,htr,hd⟩ := hw
        obtain ⟨hR,hB⟩ := bHit_bounds htr
        obtain ⟨_,_,_,ha,ht',_,_,_,b,hb,he⟩ := htr
        exact (ht ⟨a,b,t,q*s,ha,hb,ht',hR,hB,he,by exact_mod_cast hd⟩).elim
      · exact le_rfl
    · simp [F,grp,prog,h]

def bTests (B : ℕ) (K : Finset Box) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 B) ×ˢ (Finset.range (B+1))).filter fun p =>
    p.2 < p.1 ∧ p.2.Coprime p.1 ∧
    (bHit K B p.1 p.2 ∨ (p.1 = 840 ∧ p.2 ≠ 1))

theorem bTests_card (B : ℕ) (K : Finset Box) :
    (bTests B K).card ≤ (B+1)^2 := by
  unfold bTests
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_range,Nat.card_Icc,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.sub_le ..)

theorem bTests_exact {B : ℕ} (hB : 840 ≤ B) (K : Finset Box) (x : G B) :
    (∃ z ∈ bTests B K, x.val.val ≡ z.2 [MOD z.1]) ↔
      ((∃ q s a t, boxTriple K B q s a t ∧ q*s ∣ x.val.val*t+a) ∨ x.val.val % 840 ≠ 1) := by
  classical
  have hc {R : ℕ} (hR : 2 ≤ R) (hR' : R ≤ B) :
      (x.val.val % R).Coprime R :=
    by
      have hd : x.val.val.Coprime R :=
        (ZMod.val_coe_unit_coprime x).coprime_dvd_right (witness_dvd_level (by omega) hR')
      rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec R x.val.val,Nat.gcd_comm]
      exact hd
  constructor
  · rintro ⟨⟨R,r⟩,hz,he⟩
    obtain ⟨hmem,hr,_,hw⟩ := Finset.mem_filter.mp hz
    obtain ⟨hR,hR'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1
    rcases hw with hw | ⟨rfl,hr₁⟩
    · obtain ⟨q,s,a,t,htr,hR,hd⟩ := bHit_mod he.symm hw
      exact Or.inl ⟨q,s,a,t,htr,by rw [← hR]; exact hd⟩
    · exact Or.inr (fun hz => hr₁ ((Nat.mod_eq_of_lt hr).symm.trans ((show x.val.val % 840 = r % 840 from he).symm.trans hz)))
  · have hmod (R : ℕ) : x.val.val ≡ x.val.val % R [MOD R] := (Nat.mod_modEq _ _).symm
    intro hf
    rcases hf with ⟨q,s,a,t,htr,hd⟩ | hr
    · generalize hR0 : q*s = R at hd
      obtain ⟨hR,hR'⟩ := bHit_bounds htr
      rw [hR0] at hR hR'
      refine ⟨(R,x.val.val % R), Finset.mem_filter.mpr ⟨?_,?_,hc hR hR',Or.inl ?_⟩,hmod R⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hR,hR'⟩,
          Finset.mem_range.mpr ((Nat.mod_lt _ (by omega)).trans_le (by omega))⟩
      · exact Nat.mod_lt _ (by omega)
      · exact bHit_mod (hmod R) ⟨q,s,a,t,htr,hR0.symm,hd⟩
    · refine ⟨(840,x.val.val % 840), Finset.mem_filter.mpr ⟨?_,?_,hc (by decide) hB,Or.inr ⟨rfl,hr⟩⟩,hmod _⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨show 2 ≤ (840:ℕ) by decide,hB⟩,
          Finset.mem_range.mpr ((Nat.mod_lt _ (by decide)).trans_le (by omega))⟩
      · exact Nat.mod_lt _ (by decide)


private def tests (B : ℕ) (m : Mode) :=
  match m with
  | none => forbiddenCRT B true
  | some K => bTests B K

private theorem tests_card (B : ℕ) (m : Mode) : (tests B m).card ≤ (B+1)^2 := by
  cases m with
  | none => exact forbiddenCRT_card B true
  | some K => exact bTests_card B K

private theorem tests_mem (B : ℕ) (m : Mode) (z : ℕ × ℕ) (hz : z ∈ tests B m) :
    2 ≤ z.1 ∧ z.1 ≤ B ∧ z.2.Coprime z.1 := by
  cases m <;> simp only [tests,forbiddenCRT,bTests,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hz <;>
    exact ⟨hz.1.1.1,hz.1.1.2,hz.2.2.1⟩

private theorem tests_indicator {B : ℕ} (hB : 840 ≤ B) (m : Mode) (x : G B) :
    grp m B x =
      if ∃ z ∈ tests B m, x.val.val ≡ z.2 [MOD z.1] then 0 else 1 := by
  cases m with
  | none => rw [none_group]; exact forbiddenCRT_indicator hB true x
  | some K =>
    simp only [tests, bTests_exact hB,grp,prog,raw,boxAvoid]
    by_cases h : x.val.val % 840 = 1 <;> simp [h]

private def FamilyApprox : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 840 ≤ B → ∀ (progress : Mode) (ξ : ℝ), 0 < ξ → ξ < 1 →
    ∃ (D : ℝ) (lower upper : G B → ℝ),
      0 ≤ D ∧ D ≤ C*(logB B)*(logB B+Real.log (1/ξ)) ∧
      (∀ x, lower x ≤ grp progress B x ∧ grp progress B x ≤ upper x) ∧
      avg (fun x => upper x-lower x) ≤ ξ ∧ supportsCost B lower D ∧ supportsCost B upper D ∧
      fourierNorm B lower ≤ C*Real.exp (2*D) ∧ fourierNorm B upper ≤ C*Real.exp (2*D)

private theorem familyApprox : FamilyApprox := by
  classical
  obtain ⟨K,hK,h⟩ := finite_alphabet_sandwich weightedAlphabetMinorant_proved
  refine ⟨max 2 (20*K),lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _),?_⟩
  intro B hB progress ξ hξ hξ₁
  have hBpos : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hL : 1 ≤ logB B := (Real.le_log_iff_exp_le hBpos).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ B)))
  obtain ⟨e,_,hc,ht,hchar⟩ := crtDigitCosts_proved B
  let (i : Block B) : Fintype (digitAlphabet i) := by unfold digitAlphabet; infer_instance
  let (i : Block B) : Nonempty (digitAlphabet i) := ⟨e 1 i⟩
  let T := tests B progress
  let s := T.card
  let idx : Fin s ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hs (j : Fin s) : 2 ≤ (idx j).val.1 ∧ (idx j).val.1 ≤ B ∧
      (idx j).val.2.Coprime (idx j).val.1 := by
    exact tests_mem B progress _ (idx j).property
  have htest j := ht (idx j).val.1 (idx j).val.2
    (witness_dvd_level (by have := (hs j).1; omega) (hs j).2.1) (hs j).2.2
  choose C A hcost hA using htest
  have hcost' (j : Fin s) : (∑ i ∈ C j, digitCost i) ≤ 4*logB B := by
    have hpos : (0:ℝ) < (idx j).val.1 := by exact_mod_cast (by have := (hs j).1; omega)
    exact (hcost j).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (by exact_mod_cast (hs j).2.1)) (by norm_num))
  have hEsc (x : G B) : grp progress B x = 1-unionOfTests digitAlphabet C A (e x) := by
    rw [tests_indicator hB]
    unfold unionOfTests
    have he : (∃ j, ∀ i ∈ C j,e x i ∈ A j i) ↔
        ∃ z ∈ tests B progress, x.val.val ≡ z.2 [MOD z.1] := by
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨(idx j).val,(idx j).property,(hA j x).mpr hj⟩
      · rintro ⟨z,hz,hm⟩
        obtain ⟨j,hj⟩ := idx.surjective ⟨z,hz⟩
        exact ⟨j,(hA j x).mp (by rw [hj]; exact hm)⟩
    by_cases hx : ∃ j, ∀ i ∈ C j,e x i ∈ A j i
    · simp only [ite_eq_left hx,ite_eq_left (he.mp hx),sub_self]
    · simp only [ite_eq_right hx,ite_eq_right (fun hz => hx (he.mpr hz)),sub_zero]
  obtain ⟨a,b,hab,hgap,ha,hb⟩ := h (Block B) digitAlphabet digitCost (4*logB B) ξ s C A
    (fun i => (hc i).1) (by linarith) hξ hξ₁ hcost'
  let D := K*(4*logB B)*(1+Real.log (s+2)+Real.log (1/ξ))
  let lo := a ∘ e
  let hi := b ∘ e
  have hpts (x : G B) : lo x ≤ grp progress B x ∧ grp progress B x ≤ hi x := by
    rw [hEsc]; exact hab (e x)
  have hG : avg (fun x => hi x-lo x) ≤ ξ := by
    change avg ((fun z => b z-a z) ∘ e) ≤ ξ
    rw [avg_comp_equiv]
    exact hgap
  have hs₀ : s ≤ (B+1)^2 := tests_card B progress
  have hs₁ : (s:ℝ)+2 ≤ (B:ℝ)^4 := by
    have hu : (s:ℝ) ≤ ((B:ℝ)+1)^2 := by exact_mod_cast hs₀
    have htw : (3:ℝ) ≤ B := by exact_mod_cast (by omega : 3 ≤ B)
    have htB : (B:ℝ)+1 ≤ 2*B := by linarith
    have hBsq := pow_le_pow_left₀ (by positivity : 0 ≤ (B:ℝ)+1) htB 2
    have hsB : (9:ℝ) ≤ (B:ℝ)^2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) htw 2
      norm_num at this
      exact this
    have hx := mul_le_mul_of_nonneg_right hsB (sq_nonneg (B:ℝ))
    nlinarith only [hu,hBsq,hsB,hx]
  have hlogS := Real.log_le_log (by positivity : 0 < (s:ℝ)+2) hs₁
  rw [Real.log_pow] at hlogS
  have hlogξ := Real.log_nonneg ((le_div_iff₀ hξ).mpr (by linarith : (1:ℝ)*ξ ≤ 1))
  have hL₀ : 0 ≤ logB B := by linarith
  have hD : D ≤ (20*K)*logB B*(logB B+Real.log (1/ξ)) := by
    have hlogS' : Real.log ((s:ℝ)+2) ≤ 4*logB B := by simpa [logB] using hlogS
    have hh := mul_le_mul_of_nonneg_left
      (show 1+Real.log ((s:ℝ)+2)+Real.log (1/ξ) ≤ 5*(logB B+Real.log (1/ξ)) by linarith)
      (show 0 ≤ K*(4*logB B) by positivity)
    calc D ≤ K*(4*logB B)*(5*(logB B+Real.log (1/ξ))) := hh
         _ = _ := by ring
  have heα (f : (∀ i : Block B,digitAlphabet i) → ℝ) : (f ∘ e) ∘ e.symm = f := by
    funext x
    simp
  have hlow := hchar D lo (by simpa only [lo,heα] using ha)
  have hhigh := hchar D hi (by simpa only [hi,heα] using hb)
  have hF (x : G B) : 0 ≤ grp progress B x ∧ grp progress B x ≤ 1 := by
    rw [tests_indicator hB]
    split_ifs <;> norm_num
  obtain ⟨hmag₁,hmag₂⟩ := avg_abs_sandwich (grp progress B) lo hi hξ₁.le hF hpts hG
  have hlogS₀ : 0 ≤ Real.log ((s:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have hD₀ : 0 ≤ D := mul_nonneg (mul_nonneg hK.le (by positivity)) (by linarith)
  refine ⟨D,lo,hi,hD₀,hD.trans ?_,hpts,hG,hlow,hhigh,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL₀) (by positivity)
  · calc
      _ ≤ Real.exp (2*D) * avg (fun x => |lo x|) := fourier_norm_le_exp_two_mul_avg_abs hlow
      _ ≤ max 2 (20*K)*Real.exp (2*D) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hmag₁.trans (le_max_left _ _)) (by positivity)
  · calc
      _ ≤ Real.exp (2*D) * avg (fun x => |hi x|) := fourier_norm_le_exp_two_mul_avg_abs hhigh
      _ ≤ max 2 (20*K)*Real.exp (2*D) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hmag₂.trans (le_max_left _ _)) (by positivity)


#print axioms familyApprox

private theorem prime_grp_avg (X : ℝ) (B : ℕ) (h : (B : ℝ) ≤ X/2) (hB : 840 ≤ B)
    (m : Mode) :
    avg (grp m B ∘ endpointPrimeUnit X B h) = primeMean X (prog m B) := by
  have he (p : ↑(intervalPrimes X false)) :
      grp m B (endpointPrimeUnit X B h p) = prog m B p.val := by
    let x := endpointPrimeUnit X B h p
    have he : (x.val.val : RingResidue B) = (p.val : RingResidue B) :=
      (ZMod.natCast_zmod_val _).trans (endpointPrimeUnit_apply X B h p)
    have hmod : x.val.val ≡ p.val [MOD witnessLevel B] :=
      (ZMod.natCast_eq_natCast_iff' _ _ (witnessLevel B)).mp he
    have h840 : x.val.val % 840 = p.val % 840 := hmod.of_dvd (witness_dvd_level (by decide) hB)
    cases m with
    | none =>
      rw [none_group,endpointPrimeUnit_F X B h hB]
      by_cases h' : p.val % 840 = 1 <;> simp [prog,raw,primeAvoidance,h']
    | some K =>
      have hiff : (∃ q s a t, boxTriple K B q s a t ∧ q*s ∣ x.val.val*t+a) ↔
          ∃ q s a t, boxTriple K B q s a t ∧ q*s ∣ p.val*t+a := by
        constructor <;> rintro ⟨q,s,a,t,htr,hd⟩ <;> refine ⟨q,s,a,t,htr,?_⟩
        · have he := hmod.of_dvd (witness_dvd_level (by have := (bHit_bounds htr).1; omega)
            (bHit_bounds htr).2)
          exact Nat.modEq_zero_iff_dvd.mp (((he.symm.mul_right t).add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hd))
        · have he := hmod.of_dvd (witness_dvd_level (by have := (bHit_bounds htr).1; omega)
            (bHit_bounds htr).2)
          exact Nat.modEq_zero_iff_dvd.mp (((he.mul_right t).add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hd))
      change prog (some K) B x.val.val = _
      simp only [prog,raw,boxAvoid,hiff,h840]
  unfold avg QuarterBarrier.integral primeMean weight
  simp only [Function.comp_apply, he, Fintype.card_coe, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort]
  ring

-- TransferBase
private theorem shapes {κ : ℝ} (hk : 0 < κ) :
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


private def transfer (cut : ℝ → ℕ) : Prop :=
  Tendsto cut atTop atTop ∧ ∀ m : Mode, relativeLimit
    (fun X => primeMean X (prog m (cut X))) (fun X => avg (grp m (cut X)))

private theorem small_cut {α κ : ℝ} (hα : 0 < α) (hα' : α < 1/4) (hk : 0 < κ) :
    Tendsto (fun X => cubeCutoff X α) atTop atTop ∧
    ∀ᶠ X in atTop, cubeCutoff X α ≤ quarterCutoff X κ := by
  refine ⟨tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop hα).comp Real.tendsto_log_atTop)),?_⟩
  have h := (tendsto_rpow_atTop (sub_pos.mpr hα')).comp Real.tendsto_log_atTop
  filter_upwards [h.eventually_ge_atTop (1/κ),Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hx hX
  change 1/κ ≤ Real.log X ^ (1/4-α) at hx
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  rw [show (1/4:ℝ) = (1/4-α)+α by ring,Real.rpow_add hX,← mul_assoc]
  have hk' : 1 ≤ κ*(Real.log X)^(1/4-α) := by
    rw [mul_comm]; exact (div_le_iff₀ hk).mp hx
  exact le_mul_of_one_le_left (by positivity) hk'

private theorem all_transfer (hi : EndpointPrimeInput) (hg : DirichletGRH)
    (hc : SharpCRTExponent) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ cut : ℝ → ℕ, Tendsto cut atTop atTop →
      (∀ᶠ X in atTop, cut X ≤ quarterCutoff X κ) → transfer cut := by
  obtain ⟨C,hC,M,hM,hm⟩ := progress_lower_from_sharp hc
  obtain ⟨K,hK,hA⟩ := familyApprox
  let Q := K*(1+2*C)
  have hQ : 0 < Q := by unfold Q; positivity
  let κ := min 1 (1/(32*Q))
  have hk : 0 < κ := by unfold κ; positivity
  have hk₀ : κ ≤ min 1 (1/(32*Q)) := le_rfl
  refine ⟨κ,hk,?_⟩
  intro cut hb hcut
  have hk' : Q*κ^4 ≤ 1/32 := by
    have h₁ := (le_min_iff.mp hk₀).1
    have h₂ := (le_div_iff₀ (by positivity : 0 < 32*Q)).mp (le_min_iff.mp hk₀).2
    have h₃ : κ^4 ≤ κ := by simpa using
      (pow_le_pow_of_le_one hk.le h₁ (show 1 ≤ 4 by decide))
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hQ.le]

  have hshape : ∀ᶠ X in atTop, (cut X : ℝ) ≤ X/2 := by
    filter_upwards [hcut,(shapes hk).2] with X h h'
    exact le_trans (by exact_mod_cast h : (cut X : ℝ) ≤ quarterCutoff X κ) h'.1
  have hl : Tendsto (fun X => logB (cut X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hb)
  have h₄ : ∀ᶠ X in atTop, (logB (cut X))^4 ≤ κ^4 * Real.log X := by
    filter_upwards [hcut,(quarter_cutoff_log_budget hk).2,hb.eventually_gt_atTop 0]
      with X h h' h0
    exact (pow_le_pow_left₀ (Real.log_natCast_nonneg _)
      (Real.log_le_log (by positivity : 0 < (cut X : ℝ)) (by exact_mod_cast h : (cut X:ℝ) ≤ quarterCutoff X κ)) 4).trans h'
  let L (X : ℝ) := logB (cut X)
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
  have hrel (m : Mode) : relativeLimit
      (fun X => primeMean X (prog m (cut X)))
      (fun X => avg (grp m (cut X))) := by
    have hmass : ∀ᶠ X : ℝ in atTop,
        Real.exp (-C*L X^3) ≤ avg (grp m (cut X)) := by
      filter_upwards [hb.eventually_ge_atTop M] with X hx using (hm _ hx true).trans (grp_lower m _)
    have hpos : ∀ᶠ X in atTop, 0 < avg (grp m (cut X)) :=
      hmass.mono fun X h => (Real.exp_pos _).trans_le h
    have hsmall := endpoint_small_error_from_logs hC hK (by positivity : 0 ≤ 2*κ)
      (show Tendsto L atTop atTop from hl) ht hquartic hη hmass
    apply endpoint_relative_of_abs_estimate hpos _ hsmall
    filter_upwards [hb.eventually_ge_atTop 840, hshape, hi hg, hbudget,
      hl.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)] with X hB hs hx hbd hL hx0
    let B := cut X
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
      hA B hB m (ξ X) (Real.exp_pos _) hξ
    have hD' : D ≤ K*a X := by
      apply hD.trans
      change K*L X*(L X+Real.log (1/Real.exp (-2*C*L X^3))) ≤ _
      rw [one_div, Real.log_inv, Real.log_exp]
      have hr : L X ≤ L X^3 := by
        simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
      have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ K*L X by positivity)
      unfold a
      linarith only [h]
    rw [← prime_grp_avg X B hs hB m]
    apply (finite_residue_sandwich_gap (endpointPrimeUnit X B hs)
      (Real.exp_pos (-(T X)/3)).le hpt hgap hlo hup hnlo hnup
        (fun χ hne hχ => hx.2.2 B hs χ hne (hχ.trans (hD'.trans hbd)))).trans
    change ξ X + K * Real.exp (2*D) * ε X ≤ ξ X + K * Real.exp (2*(K*a X)) * ε X
    have : 0 ≤ ε X := (Real.exp_pos _).le
    gcongr
  exact ⟨hb,hrel⟩

#print axioms all_transfer
-- CRTBase
end
end QuarterBarrier.PaperV06.RatePrime
open QuarterBarrier.PaperV06.RatePrime
namespace QuarterBarrier.PaperV06.BoxCRT
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1300000
variable {K : Finset Box} {B : ℕ}

private theorem out_mod (hv : validUnion K) (hB : 2 ≤ B) (x : G B)
    {s : ℕ} (hso : s ∣ boxOutside K B) :
    x.val.val ≡ ((selectedUnitEquiv hv hB x).1.val).val [MOD s] := by
    let z := ((selectedUnitEquiv hv hB x).1.val).val
    have : NeZero (boxOutside K B) := ⟨(outside_pos K B).ne'⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have he := congrArg (ZMod.castHom hso (ZMod s)) (outside_val_eq_cast hv hB x)
    have hZ : (↑z : ZMod (boxOutside K B)) = (selectedUnitEquiv hv hB x).1.val :=
      ZMod.natCast_zmod_val _
    rw [← hZ, map_natCast, ← ZMod.natCast_zmod_val x.val, map_natCast, map_natCast] at he
    exact he.symm

private theorem split_congruence (hv : validUnion K) (hB : 2 ≤ B) (x : G B) (q : Pick K B)
    {s a t : ℕ} (htr : boxTriple K B q.val s a t) :
    (q.val*s ∣ x.val.val*t+a) ↔
      s ∣ ((selectedUnitEquiv hv hB x).1.val).val*t+a ∧
      q.val ∣ (((selectedUnitEquiv hv hB x).2 q).val).val*t+a := by
  obtain ⟨hq',hs,_,ha₀,ht₀,_,hRB,_,b,hb,hR⟩ := htr
  have hsB : s ≤ B := (Nat.le_mul_of_pos_left _ hq'.pos).trans hRB
  have hsmall (p : ℕ) (hp : p ∈ boxSelected K B) : s < p := by
    by_contra! h
    have h1 := selected_square_gt hv hB hp
    have h2 := selected_square_gt hv hB q.property
    rcases le_total q.val p with e|e
    · nlinarith [Nat.mul_le_mul_left q.val (e.trans h)]
    · nlinarith [Nat.mul_le_mul e h]
  have hqR : q.val.Coprime s :=
    hq'.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt (hsmall _ q.property)) (Nat.le_of_dvd hs h)
  let r := (((selectedUnitEquiv hv hB x).2 q).val).val
  let z := ((selectedUnitEquiv hv hB x).1.val).val
  have hr : x.val.val ≡ r [MOD q.val] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := congrArg (ZMod.castHom (selected_dvd_level q.property) (ZMod q.val))
      (ZMod.natCast_zmod_val x.val)
    rw [map_natCast] at hh
    exact hh.trans ((selected_val_eq_cast hv hB x q).symm.trans (ZMod.natCast_zmod_val _).symm)

  have hz := out_mod hv hB x (small_dvd_outside hs hsB hsmall)
  have helper {p r m : ℕ} (he : p ≡ r [MOD m]) (hd : m ∣ p*t+a) : m ∣ r*t+a :=
    Nat.modEq_zero_iff_dvd.mp (((he.symm.mul_right t).add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  constructor
  · intro h
    exact ⟨helper hz (dvd_trans (dvd_mul_left _ _) h),helper hr (dvd_trans (dvd_mul_right _ _) h)⟩
  · rintro ⟨h₁,h₂⟩
    exact hqR.mul_dvd_of_dvd_of_dvd (helper hr.symm h₂) (helper hz.symm h₁)

private theorem box_pattern (hv : validUnion K) (hB : 2 ≤ B) (x : G B) :
    boxAvoid K B x.val.val =
    Construction.allGood (actualBad K B ((selectedUnitEquiv hv hB x).1.val).val)
      (selectedUnitEquiv hv hB x).2 := by
  let z := ((selectedUnitEquiv hv hB x).1.val).val
  let y := (selectedUnitEquiv hv hB x).2
  let T := Construction.badPattern (actualBad K B z) y
  have he : (∃ q s a t, boxTriple K B q s a t ∧ q*s ∣ x.val.val*t+a) ↔ T.Nonempty := by
    constructor
    · rintro ⟨q,s,a,t,htr,hd⟩
      have hmem : q ∈ boxSelected K B := by
        obtain ⟨hq,hs,_,_,_,_,hRB,⟨k,hk,hbox⟩,_⟩ := htr
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le,
          (Nat.le_mul_of_pos_right _ hs).trans hRB⟩,hq,k,hk,hbox.1⟩
      let i : Pick K B := ⟨q,hmem⟩
      have : NeZero i.val := ⟨htr.1.ne_zero⟩
      have hr : (y i).val.val < q := ZMod.val_lt _
      have hpos : 0 < (y i).val.val := by
        have hh := ZMod.val_coe_unit_coprime (y i)
        by_contra! h0
        rw [Nat.eq_zero_of_le_zero h0,Nat.coprime_zero_left] at hh
        exact htr.1.ne_one hh
      obtain ⟨hsz,hqr⟩ := (split_congruence hv hB x i htr).mp hd
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      simp only [actualBad,decide_eq_true_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,by change _ ≤ q-1; omega⟩,a,t,s,htr,hsz,hqr⟩
    · rintro ⟨q,hq⟩
      have hh := (Finset.mem_filter.mp hq).2
      simp only [actualBad,decide_eq_true_eq] at hh
      obtain ⟨_,a,t,s,htr,hsz,hqr⟩ := Finset.mem_filter.mp hh
      exact ⟨q.val,s,a,t,htr,(split_congruence hv hB x q htr).mpr ⟨hsz,hqr⟩⟩
  unfold boxAvoid Construction.allGood
  rw [if_congr he rfl rfl]
  change (if T.Nonempty then (0:ℝ) else 1) = if T = ∅ then 1 else 0
  by_cases h : T = ∅ <;> simp [Finset.nonempty_iff_ne_empty,h]

/-- Uniform bounds on the conditional CRT product pass to the joint mean, with the
progression density as an exact factor, not an assumed asymptotic for primes. -/
private theorem group_compare (hv : validUnion K) (hbb : 840^2 ≤ B) {l u : ℝ}
    (hb : ∀ z : ℕ, z.Coprime (boxOutside K B) → l ≤ boxFiberMass K B z ∧ boxFiberMass K B z ≤ u) :
    l * avg (grp (some ∅) B) ≤ avg (grp (some K) B) ∧
      avg (grp (some K) B) ≤ u * avg (grp (some ∅) B) := by
  have hB : 2 ≤ B := by omega
  have hd : 840 ∣ boxOutside K B := by
    apply small_dvd_outside (by decide) (by omega)
    intro p hp
    by_contra! h
    have := selected_square_gt hv hB hp
    exact this.not_ge ((Nat.pow_le_pow_left h 2).trans hbb)
  let : NeZero (boxOutside K B) := ⟨(outside_pos K B).ne'⟩
  let e := (selectedUnitEquiv hv hB).toEquiv
  let W := (ZMod (boxOutside K B))ˣ
  let flag (z : W) : ℝ := if z.val.val % 840 = 1 then 1 else 0
  let f (k : Finset Box) : W × FiberPoint K B → ℝ := fun p => grp (some k) B (e.symm p)
  let inner (k : Finset Box) (z : W) := integral (fun x : FiberPoint K B => ∏ i, weight (x i))
    (fun x => f k (z,x))
  have hav (k : Finset Box) : avg (grp (some k) B) = ∑ z : W, weight z * inner k z := by
    have hm : avg (grp (some k) B) = avg (f k) := by
      unfold avg integral
      apply Fintype.sum_equiv e
      intro x
      rw [equiv_weight e x]
      simp [f]
    rw [hm]
    unfold avg inner integral
    rw [Fintype.sum_prod_type]
    simp only [weight_split,mul_assoc,← Finset.mul_sum]
  have he (z : W) (x : FiberPoint K B) : (e.symm (z,x)).val.val % 840 = z.val.val % 840 := by
    have hh := out_mod hv hB (e.symm (z,x)) hd
    rw [show selectedUnitEquiv hv hB (e.symm (z,x)) = (z,x) from e.apply_symm_apply _] at hh
    exact hh
  have hzero (z : W) : inner ∅ z = flag z := by
    have hh (x : FiberPoint K B) : f ∅ (z,x) = flag z := by
      simp only [f,grp,prog,he,raw_empty,flag]
    have hw : (∑ x : FiberPoint K B, ∏ i, weight (x i)) = 1 := by
      rw [← Fintype.prod_sum (fun i : Pick K B => (weight : FiberUnit i → ℝ))]
      simp [weight_total]
    unfold inner integral
    simp only [hh,← Finset.sum_mul,hw,one_mul]
  have hk (z : W) : inner K z = flag z * boxFiberMass K B z.val.val := by
    have hh (x : FiberPoint K B) :
        f K (z,x) = flag z * Construction.allGood (actualBad K B z.val.val) x := by
      simp only [f,grp,prog,he,raw,box_pattern hv hB,
        show selectedUnitEquiv hv hB (e.symm (z,x)) = (z,x) from e.apply_symm_apply _,flag]
      split <;> simp
    have hf : inner K z = flag z * integral (fun x : FiberPoint K B => ∏ i, weight (x i))
        (Construction.allGood (actualBad K B z.val.val)) := by
      unfold inner integral
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [hh]; ring
    rw [hf]
    congr 1
    rw [independent_density (fun i : Pick K B => (weight : FiberUnit i → ℝ)) _ (fun _ => weight_total)]
    change (∏ q : Pick K B, (1 - localProb (fun i : Pick K B => (weight : FiberUnit i → ℝ))
          (actualBad K B z.val.val) q)) = _
    simp_rw [local_probability_eq_box]
    exact Finset.prod_coe_sort (boxSelected K B) (fun q => 1 - boxLocalProb K B q z.val.val)

  rw [hav,hav,Finset.mul_sum,Finset.mul_sum]
  have hn (z : W) : 0 ≤ weight z * flag z :=
    mul_nonneg (weight_nonneg _) (by unfold flag; split <;> norm_num)
  constructor
  · refine Finset.sum_le_sum fun z _ => ?_
    rw [hzero,hk,mul_comm l,← mul_assoc (weight z) (flag z)]
    exact mul_le_mul_of_nonneg_left (hb _ (ZMod.val_coe_unit_coprime z)).1 (hn z)
  · refine Finset.sum_le_sum fun z _ => ?_
    rw [hzero,hk,← mul_assoc,mul_comm u]
    exact mul_le_mul_of_nonneg_left (hb _ (ZMod.val_coe_unit_coprime z)).2 (hn z)

#print axioms group_compare
end
end QuarterBarrier.PaperV06.BoxCRT
namespace QuarterBarrier.PaperV06.RatePrime
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1300000

private def ρ (m : Mode) (B : ℕ) : ℝ :=
  avg (grp m B) / avg (grp (some ∅) B)

private lemma prog_ratio {X : ℝ} (B : ℕ) (m : Mode)
    (h : 0 < primeMean X (prog (some ∅) B)) :
    primeMean X (raw m B) true =
      primeMean X (prog m B) / primeMean X (prog (some ∅) B) := by
  have hh (n : Mode) : (∑ p ∈ intervalPrimes X false, prog n B p) =
      ∑ p ∈ intervalPrimes X true, raw n B p := by
    have he : intervalPrimes X true =
        (intervalPrimes X false).filter fun p => p % 840 = 1 := by
      ext p
      simp [intervalPrimes]
      tauto
    rw [he, Finset.sum_filter]
    rfl
  unfold primeMean at h ⊢
  rw [hh,raw_empty,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [hh,hh,raw_empty,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hn : ((intervalPrimes X false).card : ℝ) ≠ 0 := by
    intro he
    rw [he,div_zero] at h
    exact lt_irrefl _ h
  rw [div_div_div_cancel_right₀ hn]

private lemma avg_pos (hc : SharpCRTExponent) (m : Mode) :
    ∀ᶠ B in atTop, 0 < avg (grp m B) := by
  obtain ⟨C,_,n,_,h⟩ := progress_lower_from_sharp hc
  filter_upwards [eventually_ge_atTop n] with B hb
  exact ((Real.exp_pos _).trans_le (h B hb true)).trans_le (grp_lower m B)

private lemma prime_pos {cut : ℝ → ℕ} (hc : SharpCRTExponent) (ht : transfer cut) (m : Mode) :
    ∀ᶠ X in atTop, 0 < primeMean X (prog m (cut X)) := by
  filter_upwards [ht.1.eventually (avg_pos hc m),
    (ht.2 m).eventually (lt_mem_nhds zero_lt_one)] with X h hp
  simpa using (lt_div_iff₀ h).mp hp

private lemma transfer_ratio {cut : ℝ → ℕ} (hc : SharpCRTExponent) (ht : transfer cut) (m : Mode) :
    Tendsto (fun X => primeMean X (raw m (cut X)) true / ρ m (cut X)) atTop (𝓝 1) := by
  have h := (show Tendsto _ atTop (𝓝 (1:ℝ)) from ht.2 m).div
    (show Tendsto _ atTop (𝓝 (1:ℝ)) from ht.2 (some ∅)) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [prime_pos hc ht (some ∅)] with X hx
  rw [prog_ratio _ _ hx,ρ,Pi.div_apply]
  ring

private theorem box_group_rate (hc : SharpCRTExponent) (hr : ExplicitIndependentRate)
    (hg : DirichletGRH) {K : Finset Box} (hv : validUnion K) :
    Tendsto (fun B => -Real.log (ρ (some K) B)/(logB B)^3) atTop (𝓝 (unionRate K)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,h⟩ := (hr hg).1 _ hv (ε/2) (by positivity)
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (840^2:ℕ),avg_pos hc (some ∅),
    hl.eventually_gt_atTop 0,Rate.box_log_sandwich hv one_pos] with B hn hb hp hL hs
  let D := (logB B)^3
  have hd : 0 < D := by unfold D; positivity
  let l := Real.exp (-(unionRate K+ε/2)*D)
  let u := Real.exp (-(unionRate K-ε/2)*D)
  have hz (z : ℕ) (hz : z.Coprime (boxOutside K B)) :
      l ≤ boxFiberMass K B z ∧ boxFiberMass K B z ≤ u := by
    obtain ⟨hl',hu'⟩ := abs_le.mp (h B hn z hz)
    have hp' := (hs z).1
    have hu'' := (div_le_iff₀ hd).mp (show -Real.log (boxFiberMass K B z)/D ≤ unionRate K+ε/2 by
      unfold D; linarith)
    have hl'' := (le_div_iff₀ hd).mp (show unionRate K-ε/2 ≤ -Real.log (boxFiberMass K B z)/D by
      unfold D; linarith)
    exact ⟨(Real.le_log_iff_exp_le hp').mp (by linarith),
      (Real.log_le_iff_le_exp hp').mp (by linarith)⟩
  obtain ⟨ha,hb'⟩ := BoxCRT.group_compare hv hb hz
  have ha' : l ≤ ρ (some K) B := (le_div_iff₀ hp).mpr ha
  have hb'' : ρ (some K) B ≤ u := (div_le_iff₀ hp).mpr hb'
  have ha1 := Real.log_le_log (Real.exp_pos _) ha'
  have hb1 := Real.log_le_log ((Real.exp_pos _).trans_le ha') hb''
  unfold u at hb1
  rw [Real.log_exp] at ha1 hb1
  rw [Real.dist_eq,abs_sub_lt_iff]
  change -Real.log (ρ (some K) B)/D - unionRate K < ε ∧ unionRate K - -Real.log (ρ (some K) B)/D < ε
  constructor
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hd]; nlinarith
  · rw [sub_lt_comm,lt_div_iff₀ hd]; nlinarith

private theorem prime_box_rate (hc : SharpCRTExponent) (hr : ExplicitIndependentRate)
    (hg : DirichletGRH) {K : Finset Box} (hv : validUnion K) {cut : ℝ → ℕ} (ht : transfer cut) :
    Tendsto (fun X => -Real.log (primeMean X (boxAvoid K (cut X)) true)/(logB (cut X))^3)
      atTop (𝓝 (unionRate K)) := by
  have hl : Tendsto (fun X => (logB (cut X))^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht.1))
  have hzero := ((transfer_ratio hc ht (some K)).log one_ne_zero).div_atTop hl
  have h := ((box_group_rate hc hr hg hv).comp ht.1).sub hzero
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [prime_pos hc ht (some ∅),prime_pos hc ht (some K),
    ht.1.eventually (avg_pos hc (some K)),ht.1.eventually (avg_pos hc (some ∅))]
      with X he hp hm hm'
  have hp' : 0 < primeMean X (raw (some K) (cut X)) true := by
    rw [prog_ratio _ _ he]; exact div_pos hp he
  have hρ : 0 < ρ (some K) (cut X) := div_pos hm hm'
  simp only [Function.comp_apply,Real.log_div hp'.ne' hρ.ne']
  change -Real.log (ρ (some K) (cut X)) / _ -
    (Real.log (primeMean X (boxAvoid K (cut X)) true) - Real.log (ρ (some K) (cut X))) / _ = _
  ring

#print axioms prime_box_rate

private theorem lower_full {cut : ℝ → ℕ} (hc : SharpCRTExponent) (ht : transfer cut) :
    ∃ C : ℝ, ∀ᶠ X in atTop, 0 < primeMean X (primeAvoidance (cut X) false) true ∧
      -Real.log (primeMean X (primeAvoidance (cut X) false) true) / (logB (cut X))^3 ≤ C := by
  obtain ⟨C,hC,n,_,h⟩ := progress_lower_from_sharp hc
  have hL : Tendsto (fun X => (logB (cut X))^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht.1))
  refine ⟨C+1,?_⟩
  filter_upwards [ht.1.eventually_ge_atTop n,hL.eventually_gt_atTop 0,
    hL.eventually_ge_atTop (Real.log 2),prime_pos hc ht (some ∅),
    (ht.2 none).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with X hn hd hd' he hr
  let B := cut X
  let d := (logB B)^3
  have hm : Real.exp (-C*d) ≤ avg (grp none B) := by
    rw [none_group]; exact h _ hn true
  have hp : (1:ℝ)/2 * avg (grp none B) < primeMean X (prog none B) :=
    (lt_div_iff₀ ((Real.exp_pos _).trans_le hm)).mp hr
  have hf : primeMean X (prog (some ∅) B) ≤ 1 := by
    unfold primeMean at he ⊢
    have hcard : 0 < ((intervalPrimes X false).card : ℝ) := by
      by_contra! h0
      have h1 := le_antisymm h0 (Nat.cast_nonneg _)
      rw [h1,div_zero] at he
      exact lt_irrefl _ he
    rw [div_le_iff₀ hcard, one_mul]
    calc
      _ ≤ ∑ _ ∈ intervalPrimes X false, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        rw [prog,raw_empty]
        split <;> norm_num
      _ = _ := by simp
  have hmain : Real.exp (-C*d-Real.log 2) ≤ primeMean X (raw none B) true := by
    rw [prog_ratio _ _ he,le_div_iff₀ he]
    apply le_trans (mul_le_of_le_one_right (Real.exp_pos _).le hf)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hmain
  rw [Real.log_exp] at hlog
  change 0 < primeMean X (raw none B) true ∧ -Real.log (primeMean X (raw none B) true)/d ≤ _
  exact ⟨(Real.exp_pos _).trans_le hmain,(div_le_iff₀ hd).mpr (by change Real.log 2 ≤ d at hd'; linarith)⟩

private theorem full_liminf (hc : SharpCRTExponent) (hr : ExplicitIndependentRate)
    (hg : DirichletGRH) {cut : ℝ → ℕ} (ht : transfer cut) :
    explicitRateLower ≤ liminf (fun X : ℝ => -Real.log
      (primeMean X (primeAvoidance (cut X) false) true)/(logB (cut X))^3) atTop := by
  let f := fun X : ℝ => -Real.log
      (primeMean X (primeAvoidance (cut X) false) true)/(logB (cut X))^3
  obtain ⟨C,h⟩ := lower_full hc ht
  have hbd : IsBoundedUnder (· ≤ ·) atTop f := ⟨C,h.mono fun _ h => h.2⟩
  by_contra! hn
  obtain ⟨r,h₁,h₂⟩ := exists_between hn
  obtain ⟨K,hv,hK⟩ := WaveRate.rate_exhaustion r h₂
  apply h₁.not_ge
  apply le_liminf_of_le hbd.isCoboundedUnder_flip
  filter_upwards [h,(prime_box_rate hc hr hg hv ht).eventually (lt_mem_nhds hK)] with X hp hk
  apply le_trans hk.le
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Real.log_natCast_nonneg _) _)
  apply neg_le_neg
  apply Real.log_le_log hp.1
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [primeAvoidance,Bool.false_eq_true,false_and,ite_false,boxAvoid]
  split_ifs with hh hw hw
  · exact le_rfl
  · norm_num
  · obtain ⟨q,s,a,t,htr,hd⟩ := hw
    obtain ⟨hR,hB⟩ := bHit_bounds htr
    obtain ⟨_,_,_,ha,ht',_,_,_,b,hb,he⟩ := htr
    exact (hh ⟨a,b,t,q*s,ha,hb,ht',hR,hB,he,by exact_mod_cast hd⟩).elim
  · exact le_rfl

/-- Progression-relative prime counts with the exact leading constant for every
valid finite union, and the explicit lower bound for the complete family. -/
theorem prime_counts_from_primitive (hi : EndpointPrimitivePowerInput)
    (hr : ExplicitIndependentRate) (hc : SharpCRTExponent) : ExplicitSubfamilyPrimeCounts := by
  intro hg
  obtain ⟨κ,hκ,h⟩ := all_transfer (endpoint_prime_input_of_primitive_power hi) hg hc
  have hsmall (α : ℝ) (hα : 0 < α) (ha : α < 1/4) :
      transfer (fun X => cubeCutoff X α) :=
    h _ (small_cut hα ha hκ).1 (small_cut hα ha hκ).2
  constructor
  · intro K hv
    constructor
    · exact fun α hα ha => prime_box_rate hc hr hg hv (hsmall α hα ha)
    · refine ⟨κ,hκ,?_⟩
      intro k hk hk'
      apply prime_box_rate hc hr hg hv
      apply h _ (shapes hk).1
      filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hx
      exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk' (by positivity)))
  · exact fun α hα ha => full_liminf hc hr hg (hsmall α hα ha)

#print axioms prime_counts_from_primitive
end
end QuarterBarrier.PaperV06.RatePrime
