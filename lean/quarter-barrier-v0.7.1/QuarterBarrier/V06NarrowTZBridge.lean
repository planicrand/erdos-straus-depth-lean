import QuarterBarrier.V06ExceptionalBias
open Filter Finset
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable
open DirichletCharacter
namespace Bias

private theorem exp_neg_le_inv {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 1/u := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])

private theorem multiplier_abs_le {X m r : ℕ} (hX : 1 ≤ X)
    (d : Option (ModulusExceptionalZero m)) : |globalModulusMultiplier X m r d| ≤ 3 := by
  cases d with
  | none => norm_num [globalModulusMultiplier]
  | some e =>
    let _ := e.pos
    have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hh : 0 < e.beta := by linarith [e.half_le]
    have hp := Real.rpow_le_rpow_of_exponent_le hX' (show e.beta-1 ≤ 0 by linarith [e.lt_one])
    rw [Real.rpow_zero] at hp
    have hn : 0 ≤ (X:ℝ)^(e.beta-1) := Real.rpow_nonneg (by positivity) _
    let u := (e.char (r:ZMod m)).re
    have hu : |u| ≤ 1 := (Complex.abs_re_le_norm _).trans (e.char.norm_le_one _)
    have he : |u*(X:ℝ)^(e.beta-1)/e.beta| ≤ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hh]
      apply (div_le_iff₀ hh).mpr
      have hpp := mul_le_mul hu hp hn (by norm_num : (0:ℝ)≤1)
      linarith [e.half_le]
    change |1-u*(X:ℝ)^(e.beta-1)/e.beta| ≤ 3
    rw [abs_le] at he ⊢
    constructor <;> linarith

/-- A single fixed absolute tolerance suffices. The exceptional
character need only be consistent across X within one scale Q, not
across Q, and no decay exponent for the error is required. -/
def CoarseFits (K Q₀ : ℝ) (D : ℝ → ∀ m, Option (ModulusExceptionalZero m)) : Prop :=
  ∀ Q ≥ Q₀, ∀ X : ℕ, Q^K ≤ (X:ℝ) →
    ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ Q^2 → Fits X m (D Q m)

def CoarseInput : Prop :=
  ∃ K Q₀ : ℝ, 1 ≤ K ∧ 2 ≤ Q₀ ∧
    ∃ D : ℝ → ∀ m, Option (ModulusExceptionalZero m), CoarseFits K Q₀ D

set_option maxHeartbeats 800000 in
theorem coarse_from_TZ (hTZ : ThornerZamanModulusInput) : CoarseInput := by
  obtain ⟨C,c,hC,hc,E,hE₀,hE,d,hTZ⟩ := hTZ
  let K := 24 + 128*(C+1)/c
  have hK : 24 ≤ K := by dsimp [K]; linarith [show 0 < 128*(C+1)/c by positivity]
  have hK₀ : 0 < K := by linarith
  obtain ⟨X₀,hXE⟩ := eventually_atTop.mp ((tendsto_order.mp hE).2 _ (by norm_num : (0:ℝ)<1/64))
  refine ⟨K,max 2 (X₀:ℝ),by linarith,le_max_left _ _,fun _ => d,?_⟩
  intro Q hQ
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1 < Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  intro X hx
  have hQX : Q ≤ (X:ℝ) := by
    exact (Real.self_le_rpow_of_one_le hQ1.le (by linarith : 1 ≤ K)).trans hx
  have hxR : (0:ℝ) < X := hQ₀.trans_le hQX
  have hx₀ : 0 < X := by exact_mod_cast hxR
  intro m hm hmQ r hr
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hmX : m^12 ≤ X := by
    have hp : (m:ℝ)^12 ≤ (Q^2)^12 := pow_le_pow_left₀ hm₀.le hmQ _
    rw [← pow_mul, show 2*12=24 by decide, ← Real.rpow_natCast Q 24] at hp
    push_cast at hp
    exact_mod_cast hp.trans ((Real.rpow_le_rpow_of_exponent_le hQ1.le hK).trans hx)
  have hlg : K/2 ≤ Real.log X / Real.log m := by
    have h₁ := Real.log_le_log hm₀ hmQ
    rw [Real.log_pow] at h₁
    push_cast at h₁
    have h₂ := Real.log_le_log (Real.rpow_pos_of_pos hQ₀ K) hx
    rw [Real.log_rpow hQ₀] at h₂
    apply (le_div_iff₀ hlogm).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hK₀.le, h₂]
  have hexp : C*Real.exp (-c*(Real.log X/Real.log m)) ≤ 1/64 := by
    have hl : 0 < c*(K/2) := by positivity
    have hh := (Real.exp_le_exp.mpr (show -c*(Real.log X / Real.log m) ≤ -(c*(K/2)) by
      nlinarith only [mul_le_mul_of_nonneg_left hlg hc.le])).trans (exp_neg_le_inv hl)
    apply (mul_le_mul_of_nonneg_left hh hC.le).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hl).mpr
    have he : c*K = 24*c+128*(C+1) := by dsimp [K]; field_simp
    linarith only [he,hc]
  have h₀ : (X₀:ℝ) ≤ (X:ℝ) := ((le_max_right _ _).trans hQ).trans hQX
  have hE' : E X ≤ 1/64 := (hXE X (by exact_mod_cast h₀)).le
  have hrange : C*Real.exp (-c*(Real.log X/Real.log m)) + E X ≤ 1/32 := by
    linarith only [hexp,hE']
  have ht : 0 ≤ (X:ℝ)/(m.totient:ℝ) := by positivity
  have he := (hTZ X m r hm hmX hr).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (multiplier_abs_le (r:=r) hx₀ (d m)) ht)
      hrange (add_nonneg (by positivity) (hE₀ X)) (by positivity))
  linarith only [he,ht]

#print axioms coarse_from_TZ

set_option maxHeartbeats 800000 in
theorem odd_prime_from_coarse {K Q₁ : ℝ} {D : ℝ → ∀ m, Option (ModulusExceptionalZero m)}
    (hK : 1 ≤ K) (hQ₁ : 2 ≤ Q₁) (hfits : CoarseFits K Q₁ D) :
    ∃ a : ℝ, 0 < a ∧ ∃ Q₀ : ℝ, Q₁ ≤ Q₀ ∧
      ∀ Q ≥ Q₀, ∃ ex : Option ℕ, (∀ p ∈ ex, p.Prime ∧ Odd p) ∧
        ∀ m : ℕ, (m:ℝ) ≤ Q → 2 ≤ m → ∀ e ∈ D Q m,
          (∀ p ∈ ex, ¬ p ∣ m) → e.beta ≤ 1-a/Real.log Q := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨ε,hε,hodd⟩ := quadratic_exceptional_has_odd_prime
  let a := 1/(8*(K+1))
  have ha : 0 < a := by dsimp [a]; positivity
  let Q₀ := max Q₁ (Real.exp (a/ε))
  refine ⟨a,ha,Q₀,le_max_left _ _,?_⟩
  intro Q hQ
  have hQ' : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQ2 := hQ₁.trans hQ'
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hsmall : a/Real.log Q ≤ ε := by
    have h₁ : Real.exp (a/ε) ≤ Q := (le_max_right _ _).trans hQ
    have h₂ := Real.log_le_log (Real.exp_pos _) h₁
    rw [Real.log_exp] at h₂
    exact (div_le_iff₀ hlog).mpr (by linarith only [(div_le_iff₀ hε).mp h₂])
  have hQ1 : 1 < Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  let d := D Q
  let X := ⌈Q^K⌉₊
  have hx : Q^K ≤ (X:ℝ) := Nat.le_ceil _
  have hQX : Q ≤ (X:ℝ) := by
    exact (Real.self_le_rpow_of_one_le hQ1.le (by linarith : 1 ≤ K)).trans hx
  have hxR : (0:ℝ) < X := hQ₀.trans_le hQX
  have hx₀ : 0 < X := by exact_mod_cast hxR
  have hx' : (X:ℝ) ≤ Q^(K+1) := by
    rw [Real.rpow_add hQ₀,Real.rpow_one]
    have hp := Real.one_le_rpow hQ1.le hK₀.le
    have hh : (X:ℝ) < Q^K+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [hp,hQ2,hh]
  have hX := hx₀
  have hxlog : Real.log X ≤ (K+1)*Real.log Q := by
    simpa only [Real.log_rpow hQ₀] using Real.log_le_log hxR hx'
  have hfit := hfits Q hQ' X hx
  have hQQ : Q ≤ Q^2 := by nlinarith
  have close {m : ℕ} (e : ModulusExceptionalZero m) (he : 1-a/Real.log Q < e.beta) :
      (1-e.beta)*Real.log X ≤ 1/8 := by
    have h₁ := mul_le_mul_of_nonneg_left hxlog (sub_nonneg.mpr e.lt_one.le)
    have h₂ : 1-e.beta ≤ a/Real.log Q := by linarith
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_right h₂ (mul_pos (show 0 < K+1 by positivity) hlog).le).trans_eq
    dsimp [a]
    field_simp
  by_cases hex : ∃ m : ℕ, (m:ℝ) ≤ Q ∧ 2 ≤ m ∧
      ∃ e ∈ d m, 1-a/Real.log Q < e.beta
  · obtain ⟨m,hmQ,hm,e,he,hβ⟩ := hex
    let _ : NeZero m := e.pos
    have hd : dist (e.beta:ℂ) 1 < ε := by
      rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num, Complex.isometry_ofReal.dist_eq,
          Real.dist_eq, abs_of_neg (by linarith [e.lt_one] : e.beta-1<0)]
      linarith
    have hp := primitive_character_positive_real_zero e.char e.not_principal e.quadratic
        (by linarith [e.half_le] : 0 < e.beta) e.zero
    let _ : NeZero e.char.conductor := ⟨e.char.conductor_ne_zero⟩
    obtain ⟨p,hp',ho,hpd⟩ := hodd e.char.conductor e.char.primitiveCharacter hp.1 hp.2.1 hp.2.2.1 e.beta hd hp.2.2.2
    have hpf : p ∣ e.char.conductor := (show e.char.primitiveCharacter.conductor =
        e.char.conductor from hp.1) ▸ hpd
    refine ⟨some p,?_,?_⟩
    · intro q hq
      have hqp : p = q := by simpa using hq
      subst q
      exact ⟨hp',ho⟩
    intro n hnQ hn f hf hav
    by_contra! hγ
    let _ : NeZero n := f.pos
    have hmn : (↑(m*n):ℝ) ≤ Q^2 := by
      rw [Nat.cast_mul,sq]
      exact mul_le_mul hmQ hnQ (by positivity) (by linarith)
    have h₁ := hfit m hm (hmQ.trans hQQ)
    have h₂ := hfit n hn (hnQ.trans hQQ)
    have h₃ := hfit (m*n) (by nlinarith) hmn
    rw [show D Q m = some e by simpa using he] at h₁
    rw [show D Q n = some f by simpa using hf] at h₂
    obtain ⟨u,hu,heu⟩ := lift (dvd_mul_right m n) hX e _ h₁ h₃ (close e hβ)
    obtain ⟨v,hv,hfv⟩ := lift (dvd_mul_left n m) hX f _ h₂ h₃ (close f hγ)
    have huv : u = v := Option.some.inj ((show d (m*n) = some u by simpa using hu).symm.trans
        (show d (m*n) = some v by simpa using hv))
    subst v
    have hcon := congrArg DirichletCharacter.conductor (heu.trans hfv.symm)
    rw [conductor_changeLevel,conductor_changeLevel] at hcon
    exact (hav p (by simp)) ((hcon ▸ hpf : p ∣ f.char.conductor).trans f.char.conductor_dvd_level)
  · refine ⟨none,by simp,?_⟩
    intro m hmq hm e he _
    exact le_of_not_gt fun h => hex ⟨m,hmq,hm,e,he,h⟩

#print axioms odd_prime_from_coarse

private theorem narrow_reciprocal_mod_one {B r : ℕ}
    (hB : (2:ℝ) < (B:ℝ)^(3/4:ℝ)) :
    narrowReciprocalAP B 1 r = narrowReciprocalAP B 2 1 := by
  unfold narrowReciprocalAP
  congr 1
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq,_⟩
    have hlo := (Finset.mem_filter.mp hq).2.2.1
    have hn : q ≠ 2 := by
      intro he
      subst q
      exact (not_le_of_gt hB) hlo
    exact ⟨hq,show q % 2 = 1 % 2 by
      simpa using ((selected_prime hq).mod_two_eq_one_iff_ne_two).mpr hn⟩
  · rintro ⟨hq,_⟩
    exact ⟨hq,show q % 1 = r % 1 by omega⟩

set_option maxHeartbeats 1500000 in
theorem narrow_prime_estimates_coarse (h : CoarseInput) : NarrowPrimeEstimates := by
  classical
  obtain ⟨K,Q₁,hK,hQ₁,D,hfits⟩ := h
  have hK₀ : 0 < K := by linarith only [hK]
  obtain ⟨a,ha,Q₀,hQ₀,hPage⟩ := odd_prime_from_coarse hK hQ₁ hfits
  let δ : ℝ := min (1/1000) (min (1/(4*K)) (a/128))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₀ : δ ≤ 1/1000 := min_le_left _ _
  have hδ₁ : δ ≤ 1/(4*K) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ a/128 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ' : δ < 1/100 := by linarith only [hδ₀]
  have hδa : 2*Real.exp (-a/(4*δ)) ≤ 1/16 := by
    have hu : 0 < a/(4*δ) := by positivity
    have hh : Real.exp (-a/(4*δ)) ≤ 4*δ/a := by
      rw [neg_div]
      have he := exp_neg_le_inv hu
      rw [one_div_div] at he
      simpa using he
    apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha).mpr
    field_simp at hδ₂ ⊢
    linarith only [hδ₂]
  let Q (B : ℕ) := (B:ℝ)^(3*δ)
  let ex (B : ℕ) : Option ℕ :=
    if hB : Q₀ ≤ Q B then Classical.choose (hPage (Q B) hB) else none
  have hex (B p : ℕ) (hp : p ∈ ex B) : p.Prime ∧ Odd p := by
    by_cases hb : Q₀ ≤ Q B
    · have hp' : p ∈ Classical.choose (hPage (Q B) hb) := by simpa [ex,hb] using hp
      exact (Classical.choose_spec (hPage (Q B) hb)).1 p hp'
    · simp [ex,hb] at hp
  have hnat : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun B : ℕ => (B:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp hnat
  have hQtop : Tendsto Q atTop atTop := (tendsto_rpow_atTop (by positivity : 0 < 3*δ)).comp hnat
  have hδtop : Tendsto (fun B : ℕ => (B:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hnat
  refine ⟨δ,1/(128*Real.log 2),96/Real.log 2,hδ,hδ',by positivity,by positivity,ex,hex,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hQtop.eventually_ge_atTop Q₀,
    hδtop.eventually_ge_atTop 4,
    hpow.eventually_gt_atTop 2,
    dyadic_indices_card_eventually (μ:=3/4) (ν:=7/8) (by norm_num) (by norm_num)]
      with B hB hBQ hBδ hB2 hcard
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hL : 0 < logB B := Real.log_pos hB1
  have hQ : 4*(B:ℝ)^(2*δ) ≤ Q B := by
    change _ ≤ (B:ℝ)^(3*δ)
    rw [show 3*δ=δ+2*δ by ring, Real.rpow_add hB0]
    exact mul_le_mul_of_nonneg_right hBδ (by positivity)
  have hQlog : Real.log (Q B) = 3*δ*logB B := by simp [Q,logB,Real.log_rpow hB0]
  let d := D (Q B)
  have hQB : Q₁ ≤ Q B := hQ₀.trans hBQ
  have hQB2 : Q B ≤ (Q B)^2 := by nlinarith only [hQ₁.trans hQB]
  have hbounds (m r : ℕ) (hm : 2 ≤ m) (hmB : (m:ℝ) ≤ 4*(B:ℝ)^(2*δ))
      (hr : r.Coprime m) :
      narrowReciprocalAP B m r ≤ (96/Real.log 2)*((m.totient:ℝ)⁻¹) ∧
      ((∀ p ∈ ex B, ¬p ∣ m) →
        (1/(128*Real.log 2))*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r) := by
    have hm₀ : 0 < m := by omega
    have hmQ : (m:ℝ) ≤ Q B := hmB.trans hQ
    have both (X : ℕ) (hl : (B:ℝ)^(3/4:ℝ) ≤ X) :
        let t := (X:ℝ)/(m.totient:ℝ)
        let mult := globalModulusMultiplier X m r (d m)
        |mult| ≤ 3 ∧ |globalAPTheta X m r - mult*t| ≤ (1/8:ℝ)*t ∧
          ((∀ p ∈ ex B, ¬ p ∣ m) → |mult-1| ≤ 1/16) := by
      dsimp
      have hx₀ : (0:ℝ) < X := (Real.rpow_pos_of_pos hB0 _).trans_le hl
      have hx₁ : 1 ≤ X := by
        have h : 0 < X := by exact_mod_cast hx₀
        omega
      have hxlog : (3/4:ℝ)*logB B ≤ Real.log (X:ℝ) := by
        have he := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hl
        simpa [logB,Real.log_rpow hB0] using he
      have hX : (Q B)^K ≤ (X:ℝ) := by
        dsimp [Q]
        rw [← Real.rpow_mul hB0.le]
        apply le_trans _ hl
        apply Real.rpow_le_rpow_of_exponent_le hB1.le
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
        linarith only [(le_div_iff₀ (show 0 < 4*K by positivity)).mp hδ₁]
      have herror := hfits (Q B) hQB X hX m hm (hmQ.trans hQB2) r hr
      refine ⟨multiplier_abs_le (r:=r) hx₁ (d m),herror,fun hav => ?_⟩
      have hδa' : 2*Real.exp (-(a/(4*δ))) ≤ 1/16 := by simpa only [neg_div] using hδa
      rw [globalModulusMultiplier_eq]
      apply (multiplier_retained_close hx₁ _ ?_ (by positivity : 0 ≤ a/(4*δ))).trans hδa'
      intro e he
      obtain ⟨e₀,he₀,rfl⟩ := Option.mem_map.mp he
      change (1-e₀.beta)*Real.log X ≥ a/(4*δ)
      have hPage' := (Classical.choose_spec (hPage (Q B) hBQ)).2
        m hmQ hm e₀ he₀ (by simpa [ex,hBQ] using hav)
      rw [hQlog] at hPage'
      have hden : 0 < 3*δ*logB B := by positivity
      have hg := mul_le_mul_of_nonneg_right
        (show a/(3*δ*logB B) ≤ 1-e₀.beta from le_sub_comm.mp hPage')
        (show 0 ≤ Real.log (X:ℝ) from Real.log_nonneg (by exact_mod_cast hx₁))
      refine le_trans ?_ hg
      have heq : a/(4*δ) = (a/(3*δ*logB B))*((3/4:ℝ)*logB B) := by
        field_simp [hδ.ne',hL.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hxlog (by positivity)
    constructor
    · have H := narrow_ap_upper_from_global hB hm₀ (K:=6) (by norm_num) (by
        intro X hl _
        obtain ⟨hmult,herr,_⟩ := both X hl
        have h := (abs_le.mp herr).2
        have ht : 0 ≤ (X:ℝ)/(m.totient:ℝ) := by positivity
        have H := mul_le_mul_of_nonneg_right ((abs_le.mp hmult).2) ht
        calc
          _ ≤ (1/8:ℝ)*((X:ℝ)/(m.totient:ℝ)) + 3*((X:ℝ)/(m.totient:ℝ)) :=
            (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl H)
          _ ≤ 6*((X:ℝ)/(m.totient:ℝ)) := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) ht
          _ = _ := by ring)
      norm_num [div_eq_mul_inv] at H ⊢
      exact H
    · intro hav
      have H := narrow_ap_lower_from_global hB hm₀ hcard (by
        intro X hl _
        obtain ⟨_,herr,hmult⟩ := both X hl
        let t := (X:ℝ)/(m.totient:ℝ)
        let mult := globalModulusMultiplier X m r (d m)
        have ht : 0 ≤ t := by dsimp [t]; positivity
        have he : |mult*t-t| ≤ (1/16:ℝ)*t := by
          rw [← sub_one_mul,abs_mul,abs_of_nonneg ht]
          exact mul_le_mul_of_nonneg_right (hmult hav) ht
        calc
          _ ≤ |globalAPTheta X m r-mult*t|+|mult*t-t| := by
            convert abs_add_le (globalAPTheta X m r-mult*t) (mult*t-t) using 2 ; ring
          _ ≤ (1/8:ℝ)*t+(1/16:ℝ)*t := add_le_add herr he
          _ ≤ _ := by
            have heq : (X:ℝ)/(4*(m.totient:ℝ)) = t/4 := by dsimp [t]; ring
            rw [heq, ← add_mul, show t / 4 = (1/4:ℝ)*t by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) ht)
      simpa [div_eq_mul_inv] using H
  intro m r hm hmb hr
  by_cases htwo : 2 ≤ m
  · exact hbounds m r htwo hmb hr
  · have h1 : m = 1 := by omega
    subst m
    have hm' : (2:ℝ) ≤ 4*(B:ℝ)^(2*δ) := by
      have hh := Real.one_le_rpow hB1.le (by positivity : 0 ≤ 2*δ)
      linarith only [hh]
    have htwo' := hbounds 2 1 (by decide) hm' (by decide)
    have hn : ∀ p ∈ ex B, ¬ p ∣ 2 := by
      intro p hp hd
      have he := hex B p hp
      have : p = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := he.1.two_le; omega
      subst p
      exact (by norm_num : ¬ Odd 2) he.2
    rw [narrow_reciprocal_mod_one hB2]
    have hφ : Nat.totient 1 = Nat.totient 2 := by decide
    rw [hφ]
    exact ⟨htwo'.1,fun _ => htwo'.2 hn⟩

end Bias

theorem narrow_independent_mass_coarse (h : Bias.CoarseInput) :
    UnconditionalIndependentMass :=
  unconditional_independent_mass_from_narrow_prime_estimates
    (Bias.narrow_prime_estimates_coarse h)

theorem narrow_classical_AP_consequences_coarse (h : Bias.CoarseInput) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets := by
  have hm := narrow_independent_mass_coarse h
  exact ⟨hm,fourier_obstruction_from_narrow_mass hm,
    additive_obstruction_from_narrow_mass hm,relative_obstruction_from_narrow_mass hm,
    fullDimensionalExceptionalSets_of_mass hm⟩

theorem narrow_independent_mass_TZ_only (h : ThornerZamanModulusInput) :
    UnconditionalIndependentMass := narrow_independent_mass_coarse (Bias.coarse_from_TZ h)

theorem narrow_classical_AP_consequences_TZ_only (h : ThornerZamanModulusInput) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets :=
  narrow_classical_AP_consequences_coarse (Bias.coarse_from_TZ h)

#print axioms narrow_independent_mass_coarse
#print axioms narrow_classical_AP_consequences_coarse
#print axioms narrow_independent_mass_TZ_only
#print axioms narrow_classical_AP_consequences_TZ_only
end
end QuarterBarrier.Manuscript
