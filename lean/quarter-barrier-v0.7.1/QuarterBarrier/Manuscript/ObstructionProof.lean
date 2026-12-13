import QuarterBarrier.Manuscript.ConductorProof
import QuarterBarrier.Manuscript.ScaleProof

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem dual_to_obstruction {Ω Ψ : Type*} [Fintype Ω] [Nonempty Ω]
    {F₀ : Ω → ℝ} (D : Dual weight F₀) (C : Ψ → Ω → ℂ) (cond : Ψ → ℕ) (T : ℝ)
    (hv : ∀ ψ, Real.log (cond ψ : ℝ) < T → moment D.sigma (C ψ) = 0)
    (hb : ∀ ψ, ‖moment D.sigma (C ψ)‖ ≤ Real.exp (-T)) :
    obstructionMeasure F₀ C cond T := by
  have hdiff (ψ : Ψ) :
      moment (fun x => D.nu x - weight x) (C ψ) = -moment D.sigma (C ψ) := by
    simp [Dual.nu,moment,Finset.sum_neg_distrib,neg_mul]
  refine ⟨D.nu,⟨D.nu_nonneg,D.nu_mass.trans weight_total⟩,D.nu_le,D.integral_nu_zero,?_,?_⟩
  · intro ψ hψ
    have hd := hdiff ψ
    rw [hv ψ hψ, neg_zero] at hd
    simp only [moment,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib] at hd
    exact sub_eq_zero.mp hd
  · intro ψ
    rw [hdiff,norm_neg]
    exact hb ψ

theorem selected_log_bound {B : ℕ} (hB : 2 ≤ B) {Ψ : Type*}
    (cond : Ψ → ℕ) (ψ : Ψ) (hψ : 0 < cond ψ)
    (S : Finset (Pick B)) (hS : ∀ q ∈ S, q.val ∣ cond ψ) :
    (S.card : ℝ)*((3/4)*logB B) ≤ Real.log (cond ψ : ℝ) := by
  let qmap : Pick B ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have hs := log_conductor_from_primes hψ (S.map qmap)
    (fun n hn => by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hn
      exact ⟨selected_prime q.property,hS q hq⟩)
    (A := (3/4)*logB B) (fun n hn => by
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hn
      have h := (Finset.mem_filter.mp q.property).2.2.1
      have hpos : (0:ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos _) h
      rw [Real.log_rpow hpos] at hlog
      simpa [logB,qmap,mul_comm] using hlog)
  simpa using hs

theorem selected_dual {B : ℕ} (hB : 2 ≤ B)
    {Ω Z Ψ : Type} [Fintype Ω] [Fintype Z] [Nonempty Z]
    (e : Ω ≃ Z × FiberPoint B) (zval : Z → ℕ)
    (F₀ : Ω → ℝ) (C : Ψ → Ω → ℂ) (cond : Ψ → ℕ)
    (δ h : ℝ) (d : ℕ) (T : ℝ)
    (hh : 0 ≤ h) (hh' : h < 1/2) (hd : 0 < d)
    (hlocal : ∀ z (q : Pick B), narrowProb δ B q.val (zval z) ≤ h)
    (hmass : ∀ z, (2*(d : ℝ)) ≤ ∑ q : Pick B, narrowProb δ B q.val (zval z))
    (hF : ∀ x q, actualBad δ B (zval (e x).1) q ((e x).2 q) = true → F₀ x = 0)
    (hχ : ∀ χ, 0 < cond χ ∧
      ∃ (φ : Z → ℂ) (ψ : ∀ q : Pick B, FiberUnit q →* ℂˣ),
        (∀ z, ‖φ z‖ ≤ 1) ∧ (∀ q, ψ q ≠ 1 → q.val ∣ cond χ) ∧
        ∀ x, C χ x = φ (e x).1 * ∏ q, (ψ q ((e x).2 q) : ℂ))
    (hT : T ≤ (d : ℝ)*((3/4)*logB B))
    (hExp : let w := h/(1-h); (2*w)^d/(1-w)^(d+1) ≤ Real.exp (-T)) :
    ∃ D : Dual weight F₀,
      (∀ χ, Real.log (cond χ : ℝ) < T → moment D.sigma (C χ) = 0) ∧
      (∀ χ, ‖moment D.sigma (C χ)‖ ≤ Real.exp (-T)) := by
  classical
  let g := fun z : Z => actualBad δ B (zval z)
  obtain ⟨D,_,hD⟩ := product_dual_proved (Pick B) Z FiberUnit g h (2*d) d hh hh' hd
    (by push_cast; linarith)
    (fun z q => (local_probability_eq_narrow δ B _ q).trans_le (hlocal z q))
    (fun z => by change _ ≤ ∑ q : Pick B, localProb _ _ q
                 simp_rw [show ∀ q, localProb _ (g z) q = _ from local_probability_eq_narrow δ B (zval z)]
                 exact hmass z)
  have hs (x : Ω) (hx : F₀ x ≠ 0) : Construction.allGood (g (e x).1) (e x).2 ≠ 0 := by
    unfold Construction.allGood
    have hempty : Construction.badPattern (g (e x).1) (e x).2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hx (hF x q (Finset.mem_filter.mp hq).2)
    simp [hempty]
  let D₀ := (transportDual e D).restrictSupport hs
  have hc (χ : Ψ) :
      (Real.log (cond χ : ℝ) < T → moment D₀.sigma (C χ) = 0) ∧
      ‖moment D₀.sigma (C χ)‖ ≤ Real.exp (-T) := by
    obtain ⟨hpos,φ,ψ,hφ,hdiv,hfact⟩ := hχ χ
    let S := Finset.univ.filter fun q => ψ q ≠ 1
    let ψ₀ := fun x : Z × FiberPoint B => φ x.1 * ∏ q, (ψ q (x.2 q) : ℂ)
    have he : C χ = ψ₀ ∘ e := funext hfact
    change (_ → moment (transportDual e D).sigma (C χ) = 0) ∧
      ‖moment (transportDual e D).sigma (C χ)‖ ≤ _
    rw [he,transport_moment]
    obtain ⟨h1,h2⟩ := hD φ hφ ψ
    refine ⟨?_,h2.trans hExp⟩
    intro ht
    have hSc : S.card < d := by
      by_contra! hn
      have hL : 0 ≤ (3/4 : ℝ)*logB B := by
        have htB : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
        unfold logB
        positivity [Real.log_nonneg htB]
      have hcost := selected_log_bound hB cond χ hpos S (fun q hq => hdiv q (Finset.mem_filter.mp hq).2)
      exact (not_le_of_gt ht) (hT.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hL).trans hcost))
    rw [if_pos hSc] at h1
    exact norm_le_zero_iff.mp h1
  exact ⟨D₀,fun χ => (hc χ).1,fun χ => (hc χ).2⟩

theorem both_selected_duals {B : ℕ} (h : 840 ≤ B) (hd840 : 840 ∣ outsideLevel B)
    (δ hmax : ℝ) (d : ℕ) (T : ℝ) (hδ : δ < 1/100)
    (hh : 0 ≤ hmax) (hh' : hmax < 1/2) (hd : 0 < d)
    (hlocal : ∀ z, z.Coprime (outsideLevel B) → ∀ q ∈ selected B,
      narrowProb δ B q z ≤ hmax)
    (hmass : ∀ z, z.Coprime (outsideLevel B) →
      (2*(d : ℝ)) ≤ ∑ q ∈ selected B, narrowProb δ B q z)
    (hT : T ≤ (d : ℝ)*((3/4)*logB B))
    (hExp : let w := hmax/(1-hmax); (2*w)^d/(1-w)^(d+1) ≤ Real.exp (-T)) :
    (∃ D : Dual weight (F B false),
      (∀ χ : GChar B, logConductor B χ < T → moment D.sigma (fun x : G B => χ x.val) = 0) ∧
      (∀ χ : GChar B, ‖moment D.sigma (fun x : G B => χ x.val)‖ ≤ Real.exp (-T))) ∧
    (∀ h' : 840 ≤ B, obstructionMeasure (fun x : H B h' => F B false x.val)
      (fun χ : H B h' →* ℂˣ => fun x => (χ x : ℂ)) (restrictedConductor B h') T) := by
  classical
  have hB : 2 ≤ B := by omega
  letI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
  have hc (z : exteriorAt B) : z.val.val.Coprime (outsideLevel B) := ZMod.val_coe_unit_coprime z
  have hmass' (z : exteriorAt B) :
      (2*(d : ℝ)) ≤ ∑ q : Pick B, narrowProb δ B q.val z.val.val := by
    rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z.val.val)]
    exact hmass _ (hc z)
  have hw (x : G B) (q : Pick B)
      (hx : actualBad δ B (selectedUnitEquiv hB x).1.val.val q ((selectedUnitEquiv hB x).2 q) = true) :
      F B false x = 0 := by
    have hn := actual_witness_from_selected_coordinate hB hδ x q
      (by simpa only [actualBad,decide_eq_true_eq] using hx)
    unfold F
    rw [if_neg (by simp)]
    exact if_pos hn
  constructor
  · exact selected_dual hB (selectedUnitEquiv hB).toEquiv (fun z => z.val.val)
      (F B false) (fun χ : GChar B => fun x => χ x.val) (fun χ => χ.conductor)
      δ hmax d T hh hh' hd (fun z q => hlocal _ (hc z) _ q.property) hmass' hw
      (fun χ => ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, selected_character_certificate hB χ⟩) hT hExp
  · intro h'
    obtain ⟨D,hv,hbias⟩ := selected_dual hB (selectedProgEquiv hB h' hd840)
      (fun z => z.val.val.val) (fun x => F B false x.val)
      (fun χ : H B h' →* ℂˣ => fun x => (χ x : ℂ)) (restrictedConductor B h')
      δ hmax d T hh hh' hd (fun z q => hlocal _ (hc z.val) _ q.property) (fun z => hmass' z.val)
      (fun x q hx => hw x.val q hx) (restricted_character_certificate hB h' hd840) hT hExp
    exact dual_to_obstruction D _ _ _ hv hbias

/-- For the barriers only a cubic *lower* sum is needed. The individual
pointwise upper bound is already a theorem of finite combinatorics. -/
def NarrowLowerMass : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ δ < 1/100 ∧ 0 < c ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ,
    z.Coprime (outsideLevel B) → c*(logB B)^3 ≤ ∑ q ∈ selected B, narrowProb δ B q z

theorem narrow_lower_mass_of_full (h : UnconditionalIndependentMass) : NarrowLowerMass := by
  obtain ⟨δ,c,_,hδ,hδ',hc,_,B₀,h⟩ := h
  exact ⟨δ,c,hδ,hδ',hc,B₀,fun B hB z hz => (h B hB z hz).1⟩

/-- The conductor and Fourier conclusions of the main theorem follow from
the *actual* narrow-family mass lemma, without a further CRT, character
factorization, or error-budget input. -/
theorem fourier_obstruction_from_lower_mass (hm : NarrowLowerMass) :
    FourierObstruction := by
  classical
  obtain ⟨δ,m,hδ₀,hδ,hm,B₁,hB₁⟩ := hm
  let C : ℝ := 2
  have hC : 0 < C := by norm_num [C]
  let γ : ℝ := 3/4-2*δ
  let β : ℝ := γ/2
  let c : ℝ := m/4*β/2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 3/4 := by dsimp [β,γ]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hlt : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : ∀ᶠ B : ℕ in atTop, 4 ≤ m*(logB B)^3 :=
    (tendsto_atTop.1 ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hlt |>.const_mul_atTop hm)) 4
  have h₂ : ∀ᶠ B : ℕ in atTop, 8*C ≤ Real.exp (β*logB B) :=
    (tendsto_atTop.1 (Real.tendsto_exp_atTop.comp (hlt.const_mul_atTop hβ))) (8*C)
  have h₃ : ∀ᶠ B : ℕ in atTop, Real.log 2 ≤ c*(logB B)^4 :=
    (tendsto_atTop.1 ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hlt |>.const_mul_atTop hc)) (Real.log 2)
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (h₁.and (h₂.and h₃))
  let Bmin := max (max B₁ B₀) (840^2)
  have hmin : 840 ≤ Bmin := (by decide : 840 ≤ 840^2).trans (le_max_right _ _)
  refine ⟨c,hc,Bmin,hmin,?_⟩
  intro B hB
  have hbig := hmin.trans hB
  have hB2 : 2 ≤ B := by omega
  have hlog : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hlogpos : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBpower : 840^2 ≤ B := (le_max_right _ _).trans hB
  have h840 : 840 ∣ outsideLevel B := by
    apply small_dvd_outside (by decide) hbig
    intro q hq
    have hsq := selected_square_gt hB2 hq
    nlinarith
  obtain ⟨hlarge,hdecay,hsz⟩ := hB₀ B ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  let a : ℝ := C*Real.exp (-γ*logB B)
  let d : ℕ := ⌊m*(logB B)^3/2⌋₊
  let T := c*(logB B)^4
  have hsz' : Real.log 2 ≤ (m*(logB B)^3/4)*(γ/2*logB B)/2 := by
    convert hsz using 1
    dsimp [c,β]
    ring
  obtain ⟨hd,hdmass,hdlow,hw,hw',hbias,hl2⟩ :=
    scale_from_narrow_bounds hlog hm hC hγ hlarge hdecay hsz'
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 1/2 := by
    have ht := mul_le_mul_of_nonneg_right hdecay (Real.exp_pos (-γ*logB B)).le
    rw [← Real.exp_add] at ht
    have hzero : β*logB B + -γ*logB B ≤ 0 := by
      dsimp [β]; nlinarith [mul_nonneg hγ.le hlog]
    have hx := ht.trans (Real.exp_le_one_iff.mpr hzero)
    dsimp [a]
    linarith
  have hscale : T ≤ (d:ℝ)*(β*logB B)/2 := by
    have ht := quarter_exponent hlog (by positivity : 0 ≤ m/4) hβ.le hdlow
    unfold T c
    linarith
  have hcut : T ≤ (d:ℝ)*((3/4)*logB B) := by
    refine hscale.trans ?_
    have hdiff : 0 ≤ ((d:ℝ)*logB B)*((3/4)-β/2) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hb : let w := a/(1-a); (2*w)^d/(1-w)^(d+1) ≤ Real.exp (-T) :=
    (geometric_exponential hw hw' hbias hl2).trans (Real.exp_le_exp.mpr (by change -(d:ℝ)*(β*logB B)/2 ≤ -T; linarith only [hscale]))
  have hB₁' : B₁ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hpoint (z : ℕ) (hz : z.Coprime (outsideLevel B)) (q : ℕ) (hq : q ∈ selected B) : narrowProb δ B q z ≤ a := by
    have ht := narrow_local_upper (z:=z) hB2 hδ₀ (by linarith) hq
    rw [Real.rpow_def_of_pos hlogpos] at ht
    convert ht using 1
    dsimp [a,γ,logB,C]
    ring_nf
  obtain ⟨⟨D,hv,hbias⟩,hprog⟩ := both_selected_duals hbig h840 δ a d T hδ ha ha' hd hpoint
    (fun z hz => hdmass.trans (hB₁ B hB₁' z hz)) hcut hb
  refine ⟨dual_to_obstruction D _ _ _ hv hbias,hprog,?_⟩
  intro prog P hP
  have hs (x : G B) (hx : F B prog x ≠ 0) : F B false x ≠ 0 := by
    unfold F at *
    split_ifs at hx ⊢ <;> simp_all
  exact quarter_minorant (D.restrictSupport hs) (unit_fourier_inversion P) hP.1 hP.2
    (logConductor B) (logB B) c hv hbias

theorem fourier_obstruction_from_narrow_mass (hm : UnconditionalIndependentMass) :
    FourierObstruction :=
  fourier_obstruction_from_lower_mass (narrow_lower_mass_of_full hm)

theorem relative_obstruction_from_lower_mass (hm : NarrowLowerMass) :
    RelativeObstruction :=
  relative_from_main (fourier_obstruction_from_lower_mass hm)

#print axioms fourier_obstruction_from_lower_mass
#print axioms relative_obstruction_from_lower_mass

theorem relative_obstruction_from_narrow_mass (hm : UnconditionalIndependentMass) :
    RelativeObstruction :=
  relative_from_main (fourier_obstruction_from_narrow_mass hm)

#print axioms both_selected_duals
#print axioms fourier_obstruction_from_narrow_mass
#print axioms relative_obstruction_from_narrow_mass
end
end QuarterBarrier.Manuscript
