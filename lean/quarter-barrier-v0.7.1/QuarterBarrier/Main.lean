import QuarterBarrier.Barrier
import QuarterBarrier.Dirichlet
import QuarterBarrier.Arithmetic

open scoped BigOperators
namespace QuarterBarrier
open Product Construction Bias

variable {I Z Ψ : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
variable {X : I → Type*} [∀ i, Fintype (X i)]

/-- One fiber of the independent forbidden family, with its actual finite
probability masses and local forbidden sets. -/
structure Fiber (d : ℕ) (W : ℝ) where
  u : ∀ i, X i → ℝ
  bad : ∀ i, X i → Bool
  odds : I → ℝ
  u_nonneg : ∀ i x, 0 ≤ u i x
  u_mass : ∀ i, ∑ x, u i x = 1
  odds_eq : ∀ i, let p := ∑ x, if bad i x then u i x else 0; odds i*(1-p) = p
  odds_nonneg : ∀ i, 0 ≤ odds i
  odds_le : ∀ i, odds i ≤ W
  enough_mass : (2 : ℝ)*d ≤ ∑ i, odds i

def localProb (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (i : I) : ℝ :=
  ∑ x, if bad i x then u i x else 0

/-- Translate the probability hypotheses of v0.4 to the odds formulation used
by the finite construction. -/
noncomputable def Fiber.ofProbabilities (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool)
    (hu : ∀ i x, 0 ≤ u i x) (hu' : ∀ i, ∑ x, u i x = 1)
    (d : ℕ) (h : ℝ) (hh : h < 1)
    (hmax : ∀ i, localProb u bad i ≤ h)
    (hM : (2 : ℝ)*d ≤ ∑ i, localProb u bad i) :
    Fiber (X := X) d (h/(1-h)) := by
  let p := localProb u bad
  have hp (i : I) : 0 ≤ p i := Finset.sum_nonneg fun x _ => by split <;> simp [hu]
  have hp1 (i : I) : 0 < 1-p i := sub_pos.mpr ((hmax i).trans_lt hh)
  refine ⟨u, bad, fun i => p i/(1-p i), hu, hu', ?_, ?_, ?_, ?_⟩
  · intro i
    change p i / (1-p i) * (1-p i) = p i
    exact div_mul_cancel₀ _ (hp1 i).ne'
  · exact fun i => div_nonneg (hp i) (hp1 i).le
  · intro i
    apply (div_le_div_iff₀ (hp1 i) (sub_pos.mpr hh)).mpr
    linarith [hmax i]
  · refine hM.trans (Finset.sum_le_sum fun i _ => ?_)
    apply (le_div_iff₀ (hp1 i)).mpr
    nlinarith [sq_nonneg (p i)]

variable {d : ℕ} {W : ℝ}

noncomputable def Fiber.cert (f : Fiber (X := X) d W) (hd : 0 < d) (hW : W < 1) :
    Dual (fun x : ∀ i, X i => ∏ i, f.u i (x i)) (allGood f.bad) :=
  construct f.u f.bad f.odds f.u_nonneg f.u_mass
    (odds_balance f.u f.bad f.u_mass f.odds f.odds_eq)
    d hd f.odds_nonneg (fun i => (f.odds_le i).trans hW.le) f.enough_mass

/-- Main finite theorem: one measure simultaneously annihilates the target,
matches character moments below the threshold, and has exponential bias above.
The arithmetic step is precisely the task of producing these fibers and the
cost certificate from the Type II congruences. -/
theorem quarter_dual_from_fibers
    (fibers : Z → Fiber (X := X) d W)
    (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z)
    (F : (Z × (∀ i, X i)) → ℝ)
    (hF : ∀ z x, F (z,x) ≠ 0 → allGood (fibers z).bad x ≠ 0)
    (φ : Ψ → Z → ℂ) (χ : Ψ → ∀ i, X i → ℂ) (S : Ψ → Finset I)
    (hφ : ∀ ψ z, ‖φ ψ z‖ ≤ 1)
    (hχ : ∀ ψ i x, ‖χ ψ i x‖ ≤ 1)
    (htriv : ∀ ψ i, i ∉ S ψ → ∀ x, χ ψ i x = 1)
    (horth : ∀ ψ z i, i ∈ S ψ → ∑ x, ((fibers z).u i x : ℂ) * χ ψ i x = 0)
    (cost : Ψ → ℝ) (L δ β c : ℝ)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hc : c ≤ δ*β/2)
    (hd : 0 < d) (hdL : δ*L^3 ≤ d)
    (hcst : ∀ ψ, (S ψ).card ≥ d → (d:ℝ)*(β*L) ≤ cost ψ)
    (hW : 0 ≤ W) (hW2 : W ≤ 1/2)
    (hdecay : 4*W ≤ Real.exp (-(β*L)))
    (hlog : Real.log 2 ≤ (d:ℝ)*(β*L)/2)
    (hmass : ∑ z, v z = 1) :
    ∃ D : Dual (fun x : Z × (∀ i, X i) =>
        v x.1 * ∏ i, (fibers x.1).u i (x.2 i)) F,
      (∀ ψ, cost ψ < c*L^4 →
        moment D.sigma (fun x => φ ψ x.1 * ∏ i, χ ψ i (x.2 i)) = 0) ∧
      (∀ ψ, ‖moment D.sigma (fun x => φ ψ x.1 * ∏ i, χ ψ i (x.2 i))‖ ≤
        Real.exp (-(c*L^4))) := by
  have hW1 : W < 1 := by linarith
  let DD := fun z => (fibers z).cert hd hW1
  let D := (mix DD v hv).restrictSupport (fun x hx => hF x.1 x.2 hx)
  have hscale := quarter_exponent hL hδ hβ hdL
  have hscale' : c*L^4 ≤ (d:ℝ)*(β*L)/2 := by
    have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg hL 4)
    linarith
  refine ⟨D, ?_, ?_⟩
  · intro ψ hlow
    have hdS : (S ψ).card < d := by
      by_contra! hn
      have he := hcst ψ hn
      have hnon : 0 ≤ (d:ℝ)*(β*L) := by positivity
      linarith
    exact mix_vanishing DD v hv (φ ψ) (fun _ x => ∏ i, χ ψ i (x i)) (fun z =>
      construct_vanishing _ _ _ _ _ _ _ hd _ _ _ (χ ψ) (S ψ) hdS (htriv ψ))
  · intro ψ
    have hlocal (z : Z) : ‖moment (DD z).sigma (fun x => ∏ i, χ ψ i (x i))‖ ≤
        (2*W)^d / (1-W)^(d+1) :=
      construct_bias _ _ _ _ _ (fibers z).odds_eq _ hd _ W hW hW1 (fibers z).odds_le _ _ _
        (hχ ψ) (htriv ψ) (horth ψ z)
    have hmix := mix_bias DD v hv hmass (φ ψ) (fun _ x => ∏ i, χ ψ i (x i)) (hφ ψ)
      (show 0 ≤ (2*W)^d / (1-W)^(d+1) by positivity) hlocal
    exact hmix.trans <| (geometric_exponential hW hW2 hdecay hlog).trans <|
      Real.exp_le_exp.mpr (by linarith)

theorem quarter_relative {Ω J : Type*} [Fintype Ω] [Fintype J]
    {U F P : Ω → ℝ} {χ : J → Ω → ℂ} {a : J → ℂ} (D : Dual U F)
    (hex : Expands P χ a) (hF : 0 < integral U F) (η : ℝ) (hη : η < 1)
    (herr : integral U (fun x => |P x - F x|) ≤ η * integral U F)
    (cost : J → ℝ) (scale c : ℝ)
    (hv : ∀ i, cost i < c*scale^4 → moment D.sigma (χ i) = 0)
    (hb : ∀ i, ‖moment D.sigma (χ i)‖ ≤ Real.exp (-(c*scale^4))) :
    (∃ i, a i ≠ 0 ∧ c*scale^4 ≤ cost i) ∧
      Real.exp (c*scale^4) * ((1-η)*integral U F) ≤ ∑ i, ‖a i‖ := by
  obtain ⟨hc, hn⟩ := relative_obstruction D hex hF η hη herr cost _ _ hv hb
  exact ⟨hc, exponential_norm hn⟩

theorem low_cost_error_optimal {Ω J : Type*} [Fintype Ω] [Fintype J]
    {U F P : Ω → ℝ} {χ : J → Ω → ℂ} {a : J → ℂ} (D : Dual U F)
    (hex : Expands P χ a) (hvanish : ∀ i, a i ≠ 0 → moment D.sigma (χ i) = 0) :
    integral U F ≤ integral U (fun x => |P x - F x|) := by
  have hz : (integral D.sigma P : ℂ) = 0 := by
    rw [expansion_integral D.sigma hex]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : a i = 0
    · simp [hi]
    · simp [hvanish i hi]
  have h := D.approximation_le_dual (P := P)
  rw [Complex.ofReal_eq_zero.mp hz] at h
  linarith

#print axioms quarter_dual_from_fibers
#print axioms quarter_relative

/-- Specialization to the actual Dirichlet coefficients and the actual
primitive conductor, rather than an arbitrary Fourier expansion. -/
theorem dirichlet_quarter_barrier {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ)]
    {F P : (ZMod n)ˣ → ℝ} (D : Dual (unitUniform n) F)
    (hP : ∀ x, P x ≤ F x) (hpos : 0 < integral (unitUniform n) P)
    (L c : ℝ)
    (hv : ∀ χ : DirichletCharacter ℂ n, Real.log (χ.conductor : ℝ) < c*L^4 →
      moment D.sigma (fun x => χ (x : ZMod n)) = 0)
    (hb : ∀ χ : DirichletCharacter ℂ n,
      ‖moment D.sigma (fun x => χ (x : ZMod n))‖ ≤ Real.exp (-(c*L^4))) :
    (∃ χ : DirichletCharacter ℂ n, unitFourier P χ ≠ 0 ∧
      c*L^4 ≤ Real.log (χ.conductor : ℝ)) ∧
    Real.exp (c*L^4) * integral (unitUniform n) P ≤
      ∑ χ : DirichletCharacter ℂ n, ‖unitFourier P χ‖ :=
  quarter_minorant D (unit_fourier_inversion P) hP hpos
    (fun χ : DirichletCharacter ℂ n => Real.log (χ.conductor : ℝ)) L c hv hb

#print axioms dirichlet_quarter_barrier
#print axioms low_cost_error_optimal
end QuarterBarrier
