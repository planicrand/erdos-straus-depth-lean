import QuarterBarrier.Manuscript.GlobalAPClosure
import QuarterBarrier.Manuscript.TwoAdicClosure

open scoped BigOperators
open Filter Finset
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A real zero of a primitive nonprincipal quadratic Dirichlet character. -/
def PrimitiveQuadraticZero (f : ℕ) (β : ℝ) : Prop :=
  ∃ h : NeZero f, letI := h
    ∃ χ : DirichletCharacter ℂ f,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ^2 = 1 ∧ χ.LFunction (β:ℂ) = 0

/-- The conductor uniqueness consequence of Landau–Page, sufficient here. -/
def LandauPageInput : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ (f g : ℕ) (β γ : ℝ),
    (f:ℝ) ≤ Q → (g:ℝ) ≤ Q →
    1-a/Real.log Q < β → β < 1 → 1-a/Real.log Q < γ → γ < 1 →
    PrimitiveQuadraticZero f β → PrimitiveQuadraticZero g γ → f = g


/-- The two-zero estimate furnished by logarithmic derivatives of the
product of four L-functions in the classical Page argument. -/
def PagePairZeroEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ (f g : ℕ) (β γ s : ℝ),
    f ≠ g → (f:ℝ) ≤ Q → (g:ℝ) ≤ Q →
    0 < β → β < 1 → 0 < γ → γ < 1 → 1 < s → s ≤ 2 →
    PrimitiveQuadraticZero f β → PrimitiveQuadraticZero g γ →
    1/(s-β)+1/(s-γ) ≤ 1/(s-1)+C*Real.log Q

theorem landau_page_from_pair_estimate (h : PagePairZeroEstimate) : LandauPageInput := by
  obtain ⟨C,hC,hpair⟩ := h
  let K := C+1/(Real.log 2)+1
  have hlog₂ : 0 < Real.log 2 := by positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hCK : C ≤ K := by dsimp [K]; linarith [one_div_pos.mpr hlog₂]
  refine ⟨1/(8*K),by positivity,?_⟩
  intro Q hQ f g β γ hf hg hβ hβ' hγ hγ' hz₁ hz₂
  by_contra hne
  let L := Real.log Q
  have hL₂ : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hQ
  have hL : 0 < L := hlog₂.trans_le hL₂
  let T := K*L
  have hT : 0 < T := mul_pos hK hL
  have hT₁ : 1 ≤ T := by
    have hd : 1/(Real.log 2) ≤ K := by dsimp [K]; linarith
    calc
      _ = (1/(Real.log 2))*Real.log 2 := by field_simp [hlog₂.ne']
      _ ≤ K*L := mul_le_mul hd hL₂ hlog₂.le hK.le
  let e := 1/(8*T)
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1/8 := (div_le_iff₀ (by positivity : 0 < 8*T)).mpr (by linarith)
  have heq : (1/(8*K))/Real.log Q = e := by dsimp [L,T,e]; ring
  rw [heq] at hβ hγ
  let s := 1+4*e
  have hsg : 1 < s := by dsimp [s]; linarith
  have hs₂ : s ≤ 2 := by dsimp [s]; linarith
  have hbound₁ : (8/5:ℝ)*T < 1/(s-β) := by
    have hd : 0 < s-β := by linarith
    have hsmall : s-β < 5*e := by dsimp [s]; linarith
    have hmono := one_div_lt_one_div_of_lt hd hsmall
    have hcon : 1/(5*e) = (8/5:ℝ)*T := by dsimp [e]; field_simp [hT.ne'] <;> ring
    rwa [hcon] at hmono
  have hbound₂ : (8/5:ℝ)*T < 1/(s-γ) := by
    have hd : 0 < s-γ := by linarith
    have hsmall : s-γ < 5*e := by dsimp [s]; linarith
    have hmono := one_div_lt_one_div_of_lt hd hsmall
    have hcon : 1/(5*e) = (8/5:ℝ)*T := by dsimp [e]; field_simp [hT.ne'] <;> ring
    rwa [hcon] at hmono
  have h := hpair Q hQ f g β γ s hne hf hg (by linarith) hβ' (by linarith) hγ' hsg hs₂ hz₁ hz₂
  have hs : 1/(s-1) = 2*T := by dsimp [s,e]; field_simp [hT.ne'] <;> ring
  rw [hs] at h
  have hCt : C*Real.log Q ≤ T := mul_le_mul_of_nonneg_right hCK hL.le
  linarith only [h,hbound₁,hbound₂,hCt,hT]

#print axioms landau_page_from_pair_estimate

/-- Removing at most one odd prime excludes all inducing primitive conductors
whose real exceptional zero is above the Page threshold. The deduction uses
the verified two-primary classification and zero-freeness at each small level. -/
theorem odd_prime_from_page (h : LandauPageInput) :
    ∃ a : ℝ, 0 < a ∧ ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ Q ≥ Q₀, ∃ ex : Option ℕ, (∀ p ∈ ex, p.Prime ∧ Odd p) ∧
        ∀ (m f : ℕ) (β : ℝ), (m:ℝ) ≤ Q → 0 < m → f ∣ m →
          PrimitiveQuadraticZero f β → β < 1 →
          (∀ p ∈ ex, ¬ p ∣ m) → β ≤ 1-a/Real.log Q := by
  obtain ⟨a,ha,hPage⟩ := h
  obtain ⟨ε,hε,hodd⟩ := quadratic_exceptional_has_odd_prime
  let Q₀ := max 2 (Real.exp (a/ε))
  refine ⟨a,ha,Q₀,le_max_left _ _,?_⟩
  intro Q hQ
  have hQ2 : 2 ≤ Q := (le_max_left _ _ : (2:ℝ) ≤ Q₀).trans hQ
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hsmall : a/Real.log Q ≤ ε := by
    have h₁ : Real.exp (a/ε) ≤ Q := (le_max_right _ _ : Real.exp (a/ε) ≤ Q₀).trans hQ
    have h₂ := Real.log_le_log (Real.exp_pos _) h₁
    rw [Real.log_exp] at h₂
    exact (div_le_iff₀ hlog).mpr (by linarith only [(div_le_iff₀ hε).mp h₂])
  by_cases hex : ∃ (f : ℕ) (β : ℝ), (f:ℝ) ≤ Q ∧
        1-a/Real.log Q < β ∧ β < 1 ∧ PrimitiveQuadraticZero f β
  · obtain ⟨f,β,hf,hβ,hβ',hz⟩ := hex
    obtain ⟨hpos,χ,hprim,hne,hquad,hzero⟩ := hz
    letI : NeZero f := hpos
    have hd : dist (β:ℂ) 1 < ε := by
      rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_neg (by linarith : β-1<0)]
      linarith
    obtain ⟨p,hp,ho,hpd⟩ := hodd f χ hprim hne hquad β hd hzero
    have hpf : p ∣ f := (show χ.conductor = f from hprim) ▸ hpd
    refine ⟨some p,?_,?_⟩
    · intro q hq
      have hqp : p = q := by simpa using hq
      subst q
      exact ⟨hp,ho⟩
    · intro m g γ hm hm₀ hgm hz' hγ' hav
      by_contra! hγ
      have hg : (g:ℝ) ≤ Q := (by exact_mod_cast Nat.le_of_dvd hm₀ hgm : (g:ℝ) ≤ m).trans hm
      have he := hPage Q hQ2 f g β γ hf hg hβ hβ' hγ hγ' ⟨hpos,χ,hprim,hne,hquad,hzero⟩ hz'
      exact (hav p (by simp)) ((he ▸ hpf).trans hgm)
  · refine ⟨none,by simp,?_⟩
    intro m f β hm hm₀ hfm hz hβ hav
    by_contra! hβ'
    exact hex ⟨f,β,(by exact_mod_cast Nat.le_of_dvd hm₀ hfm : (f:ℝ) ≤ m).trans hm,hβ',hβ,hz⟩

/-- Optional real correction data for the global Thorner–Zaman form;
the inducing conductor divides the working modulus. -/
structure APExceptionalData (m r : ℕ) where
  conductor : ℕ
  beta : ℝ
  chi : ℝ
  conductor_dvd : conductor ∣ m
  zero : PrimitiveQuadraticZero conductor beta
  half_le : 1/2 ≤ beta
  lt_one : beta < 1
  abs_chi_le : |chi| ≤ 1

def globalAPMultiplier (X m r : ℕ) (d : Option (APExceptionalData m r)) : ℝ :=
  match d with
  | none => 1
  | some e => 1 - e.chi * (X:ℝ)^(e.beta-1) / e.beta

/-- A direct asymptotic reformulation of Corollary 1.4 and Remark 1.5 of
Thorner–Zaman (arXiv:2108.10878v2). The saving independent of the modulus
is represented by a nonnegative error tending to zero. This is an
explicit input, not a proof of their prime number theorem. -/
def ThornerZamanGlobalInput : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ E : ℕ → ℝ,
    (∀ X, 0 ≤ E X) ∧ Tendsto E atTop (nhds 0) ∧
    ∃ d : ∀ (m r : ℕ), Option (APExceptionalData m r),
      ∀ X m r : ℕ, 2 ≤ m → m^12 ≤ X → r.Coprime m →
      |globalAPTheta X m r - globalAPMultiplier X m r (d m r)*((X:ℝ)/(m.totient:ℝ))| ≤
        |globalAPMultiplier X m r (d m r)| *((X:ℝ)/(m.totient:ℝ))*
          (C*Real.exp (-c*(Real.log X/Real.log m)) + E X)

private theorem multiplier_abs_le {X m r : ℕ} (hX : 1 ≤ X)
    (d : Option (APExceptionalData m r)) : |globalAPMultiplier X m r d| ≤ 3 := by
  cases d with
  | none => norm_num [globalAPMultiplier]
  | some e =>
    have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hh : 0 < e.beta := by linarith [e.half_le]
    have hp := Real.rpow_le_rpow_of_exponent_le hX' (show e.beta-1 ≤ 0 by linarith [e.lt_one])
    rw [Real.rpow_zero] at hp
    have hn : 0 ≤ (X:ℝ)^(e.beta-1) := Real.rpow_nonneg (by positivity) _
    have he : |e.chi*(X:ℝ)^(e.beta-1)/e.beta| ≤ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hh]
      apply (div_le_iff₀ hh).mpr
      have hpp := mul_le_mul e.abs_chi_le hp hn (by norm_num : (0:ℝ)≤1)
      linarith [e.half_le]
    calc
      _ = |1-e.chi*(X:ℝ)^(e.beta-1)/e.beta| := rfl
      _ ≤ |(1:ℝ)| + |e.chi*(X:ℝ)^(e.beta-1)/e.beta| := by simpa only [← sub_eq_add_neg,abs_neg] using abs_add_le (1:ℝ) (-(e.chi*(X:ℝ)^(e.beta-1)/e.beta))
      _ ≤ _ := by norm_num; linarith

theorem multiplier_retained_close {X m r : ℕ} {u : ℝ}
    (hX : 1 ≤ X) (d : Option (APExceptionalData m r))
    (hgap : ∀ e ∈ d, (1-e.beta)*Real.log X ≥ u) (hu : 0 ≤ u) :
    |globalAPMultiplier X m r d-1| ≤ 2*Real.exp (-u) := by
  cases d with
  | none => simp [globalAPMultiplier]; positivity
  | some e =>
    have hh : 0 < e.beta := by linarith [e.half_le]
    have hX' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have he := hgap e (by simp)
    have hr : (X:ℝ)^(e.beta-1) ≤ Real.exp (-u) := by
      rw [Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.mpr
      nlinarith only [he]
    have hn : 0 ≤ (X:ℝ)^(e.beta-1) := Real.rpow_nonneg (by positivity) _
    simp only [globalAPMultiplier,sub_sub_cancel_left,abs_neg,abs_div,abs_mul,
      abs_of_nonneg hn,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    have hp := mul_le_mul e.abs_chi_le hr hn (by norm_num : (0:ℝ)≤1)
    nlinarith only [hp,mul_le_mul_of_nonneg_right e.half_le (Real.exp_pos (-u)).le]

private theorem exp_neg_le_inv {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 1/u := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])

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
/-- The narrow reciprocal-prime bounds follow from the global form of
Thorner–Zaman together with Landau–Page. In particular no independent
Brun–Titchmarsh input, nor short-interval asymptotic, is needed. -/
theorem narrow_prime_estimates_from_global_TZ (hP : LandauPageInput)
    (hTZ : ThornerZamanGlobalInput) : NarrowPrimeEstimates := by
  classical
  obtain ⟨a,ha,Q₀,hQ₀,hPage⟩ := odd_prime_from_page hP
  obtain ⟨C,c,hC,hc,E,hE₀,hE,d,hTZ⟩ := hTZ
  let δ : ℝ := min (1/1000) (min (c/(256*(C+1))) (a/128))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₀ : δ ≤ 1/1000 := min_le_left _ _
  have hδ₁ : δ ≤ c/(256*(C+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ a/128 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ' : δ < 1/100 := by linarith
  have hδc : C*Real.exp (-c/(4*δ)) ≤ 1/64 := by
    have hu : 0 < c/(4*δ) := by positivity
    have hh : Real.exp (-c/(4*δ)) ≤ 4*δ/c := by
      rw [neg_div]
      have he := exp_neg_le_inv hu
      rw [one_div_div] at he
      simpa using he
    have he := (le_div_iff₀ (show 0 < 256*(C+1) by positivity)).mp hδ₁
    apply (mul_le_mul_of_nonneg_left hh hC.le).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hc).mpr
    nlinarith only [he,hδ.le]
  have hδa : 2*Real.exp (-a/(4*δ)) ≤ 1/16 := by
    have hu : 0 < a/(4*δ) := by positivity
    have hh : Real.exp (-a/(4*δ)) ≤ 4*δ/a := by
      rw [neg_div]
      have he := exp_neg_le_inv hu
      rw [one_div_div] at he
      simpa using he
    apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans
    rw [← mul_div_assoc]
    exact (div_le_iff₀ ha).mpr (by linarith only [hδ₂])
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
  obtain ⟨X₀,hXE⟩ := eventually_atTop.mp ((tendsto_order.mp hE).2 _ (by norm_num : (0:ℝ)<1/64))
  refine ⟨δ,1/(128*Real.log 2),96/Real.log 2,hδ,hδ',by positivity,by positivity,ex,hex,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hQtop.eventually_ge_atTop Q₀,
    hδtop.eventually_ge_atTop 4,hpow.eventually_ge_atTop (X₀:ℝ),
    hpow.eventually_gt_atTop 2,
    dyadic_indices_card_eventually (μ:=3/4) (ν:=7/8) (by norm_num) (by norm_num)]
      with B hB hBQ hBδ hBX₀ hB2 hcard
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hL : 0 < logB B := Real.log_pos hB1
  have hQ : 4*(B:ℝ)^(2*δ) ≤ Q B := by
    change _ ≤ (B:ℝ)^(3*δ)
    rw [show 3*δ=δ+2*δ by ring, Real.rpow_add hB0]
    exact mul_le_mul_of_nonneg_right hBδ (by positivity)
  have hQlog : Real.log (Q B) = 3*δ*logB B := by simp [Q,logB,Real.log_rpow hB0]
  have hbounds (m r : ℕ) (hm : 2 ≤ m) (hmB : (m:ℝ) ≤ 4*(B:ℝ)^(2*δ))
      (hr : r.Coprime m) :
      narrowReciprocalAP B m r ≤ (96/Real.log 2)*((m.totient:ℝ)⁻¹) ∧
      ((∀ p ∈ ex B, ¬p ∣ m) →
        (1/(128*Real.log 2))*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r) := by
    have hm₀ : 0 < m := by omega
    have hmR : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hmφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm₀
    have hlogm : 0 < Real.log (m:ℝ) := Real.log_pos hmR
    have hmQ : (m:ℝ) ≤ Q B := hmB.trans hQ
    have hmLog : Real.log (m:ℝ) ≤ 3*δ*logB B := hQlog ▸
      Real.log_le_log (by positivity : (0:ℝ)<m) hmQ
    have both (X : ℕ) (hl : (B:ℝ)^(3/4:ℝ) ≤ X) :
        let t := (X:ℝ)/(m.totient:ℝ)
        let mult := globalAPMultiplier X m r (d m r)
        |mult| ≤ 3 ∧ |globalAPTheta X m r - mult*t| ≤ (3/32:ℝ)*t ∧
          ((∀ p ∈ ex B, ¬ p ∣ m) → |mult-1| ≤ 1/16) := by
      dsimp
      have hx₀ : (0:ℝ) < X := (Real.rpow_pos_of_pos hB0 _).trans_le hl
      have hx₁ : 1 ≤ X := by
        have h : 0 < X := by exact_mod_cast hx₀
        omega
      have hxlog : (3/4:ℝ)*logB B ≤ Real.log (X:ℝ) := by
        have he := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hl
        simpa [logB,Real.log_rpow hB0] using he
      have hlg : 1/(4*δ) ≤ Real.log (X:ℝ)/Real.log (m:ℝ) := by
        apply (le_div_iff₀ hlogm).mpr
        have he : 1/(4*δ)*Real.log (m:ℝ) = Real.log (m:ℝ)/(4*δ) := by ring
        rw [he]
        exact (div_le_iff₀ (by positivity)).mpr
          (hmLog.trans (by nlinarith only [mul_le_mul_of_nonneg_right hxlog (by positivity : 0 ≤ 4*δ)]))
      have hmpow : m^12 ≤ X := by
        have h : ((m:ℝ)^12) ≤ (Q B)^12 :=
          pow_le_pow_left₀ (by positivity) hmQ 12
        have hQp : (Q B)^12 = (B:ℝ)^(36*δ) := by
          dsimp [Q]
          rw [← Real.rpow_mul_natCast hB0.le]
          congr 1
          push_cast
          ring
        rw [hQp] at h
        have he := Real.rpow_le_rpow_of_exponent_le hB1.le (by linarith : 36*δ ≤ (3/4:ℝ))
        exact_mod_cast h.trans (he.trans hl)
      have hE' : E X ≤ 1/64 := (hXE X (by exact_mod_cast hBX₀.trans hl)).le
      have hExp : C*Real.exp (-c*(Real.log (X:ℝ)/Real.log (m:ℝ))) ≤ 1/64 := by
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le).trans hδc
        have h := mul_le_mul_of_nonneg_left hlg hc.le
        have he : c*(1/(4*δ)) = c/(4*δ) := by ring
        rw [he] at h
        convert neg_le_neg h using 1 <;> ring
      have hmult := multiplier_abs_le hx₁ (d m r)
      have ht : 0 ≤ (X:ℝ)/(m.totient:ℝ) := by positivity
      have hrange : C*Real.exp (-c*(Real.log (X:ℝ)/Real.log (m:ℝ))) + E X ≤ 1/32 := by
        linarith only [hExp,hE']
      have herror := (hTZ X m r hm hmpow hr).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hmult ht) hrange
          (add_nonneg (by positivity) (hE₀ X))
          (by positivity : 0 ≤ 3*((X:ℝ)/(m.totient:ℝ))))
      refine ⟨hmult,herror.trans_eq (by ring),fun hav => ?_⟩
      have hδa' : 2*Real.exp (-(a/(4*δ))) ≤ 1/16 := by simpa only [neg_div] using hδa
      apply (multiplier_retained_close hx₁ (d m r) ?_ (by positivity : 0 ≤ a/(4*δ))).trans hδa' 
      intro e he
      have hPage' := (Classical.choose_spec (hPage (Q B) hBQ)).2
        m e.conductor e.beta hmQ hm₀ e.conductor_dvd e.zero e.lt_one
        (by simpa [ex,hBQ] using hav)
      rw [hQlog] at hPage'
      have hden : 0 < 3*δ*logB B := by positivity
      have hg := mul_le_mul_of_nonneg_right
        (show a/(3*δ*logB B) ≤ 1-e.beta by linarith only [hPage'])
        (show 0 ≤ Real.log (X:ℝ) from Real.log_nonneg (by exact_mod_cast hx₁))
      refine le_trans ?_ hg
      have heq : a/(4*δ) = (a/(3*δ*logB B))*((3/4:ℝ)*logB B) := by
        field_simp [hδ.ne',hL.ne']
        <;> ring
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
          _ ≤ 6*((X:ℝ)/(m.totient:ℝ)) := by linarith only [h,H,ht]
          _ = _ := by ring)
      norm_num [div_eq_mul_inv] at H ⊢
      exact H
    · intro hav
      have H := narrow_ap_lower_from_global hB hm₀ hcard (by
        intro X hl _
        obtain ⟨_,herr,hmult⟩ := both X hl
        let t := (X:ℝ)/(m.totient:ℝ)
        let mult := globalAPMultiplier X m r (d m r)
        have ht : 0 ≤ t := by dsimp [t]; positivity
        have he : |mult*t-t| ≤ (1/16:ℝ)*t := by
          rw [← sub_one_mul,abs_mul,abs_of_nonneg ht]
          exact mul_le_mul_of_nonneg_right (hmult hav) ht
        calc
          _ ≤ |globalAPTheta X m r-mult*t|+|mult*t-t| := by
            convert abs_add_le (globalAPTheta X m r-mult*t) (mult*t-t) using 2 <;> ring
          _ ≤ (3/32:ℝ)*t+(1/16:ℝ)*t := add_le_add herr he
          _ ≤ _ := by
            have heq : (X:ℝ)/(4*(m.totient:ℝ)) = t/4 := by dsimp [t]; ring
            rw [heq]
            linarith only [ht])
      simpa [div_eq_mul_inv] using H
  intro m r hm hmb hr
  by_cases htwo : 2 ≤ m
  · exact hbounds m r htwo hmb hr
  · have h1 : m = 1 := by omega
    subst m
    have hm' : (2:ℝ) ≤ 4*(B:ℝ)^(2*δ) := by
      have hh := Real.one_le_rpow hB1.le (by positivity : 0 ≤ 2*δ)
      linarith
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

theorem narrow_independent_mass_from_global_TZ (hP : LandauPageInput)
    (hTZ : ThornerZamanGlobalInput) : UnconditionalIndependentMass :=
  unconditional_independent_mass_from_narrow_prime_estimates
    (narrow_prime_estimates_from_global_TZ hP hTZ)

#print axioms narrow_prime_estimates_from_global_TZ
#print axioms narrow_independent_mass_from_global_TZ
#print axioms odd_prime_from_page
#print axioms multiplier_retained_close
end
end QuarterBarrier.Manuscript
