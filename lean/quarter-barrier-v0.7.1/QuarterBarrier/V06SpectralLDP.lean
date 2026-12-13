import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import QuarterBarrier.Manuscript.Spectral

/-! Spectral large deviations, v0.6. The finite laws may vary along an arbitrary
filter (in particular the filter of all sufficiently large B, uniformly in z).
We only need convergence of the log-MGF, not convergence of its derivatives:
two auxiliary tilts localize the principal tilt on an open interval. -/

open Filter Topology Real
namespace QuarterBarrier.PaperV06.SpectralLDP
noncomputable section
attribute [local instance] Classical.propDecidable

structure Law where
  Ω : Type
  fin : Fintype Ω
  w : Ω → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  Z : Ω → ℝ

attribute [instance] Law.fin

def Law.mass (μ : Law) (P : ℝ → Prop) := ∑ i, if P (μ.Z i) then μ.w i else 0
def Law.mgf (μ : Law) (s t : ℝ) := ∑ i, μ.w i * exp (s * (t * μ.Z i))
def Law.cgf (μ : Law) (s t : ℝ) := log (μ.mgf s t) / s

theorem Law.mgf_pos (μ : Law) (s t : ℝ) : 0 < μ.mgf s t := by
  have hex : ∃ i, 0 < μ.w i := by
    by_contra! hn
    have hz : ∑ i, μ.w i ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    rw [μ.total] at hz
    norm_num at hz
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (exp_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (exp_pos _)⟩

theorem Law.mgf_eq (μ : Law) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    μ.mgf s t = exp (s * μ.cgf s t) := by
  rw [Law.cgf, mul_div_cancel₀ _ hs.ne', exp_log (μ.mgf_pos s t)]

theorem Law.chernoff (μ : Law) {s t r : ℝ} (hs : 0 < s)
    (P : ℝ → Prop) (hP : ∀ x, P x → t * r ≤ t * x) :
    μ.mass P * exp (s * (t * r)) ≤ μ.mgf s t := by
  unfold Law.mass Law.mgf
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (exp_monotone
      (mul_le_mul_of_nonneg_left (hP _ ‹_›) hs.le)) (μ.nonneg i)
  · rw [zero_mul]; exact mul_nonneg (μ.nonneg i) (exp_pos _).le

/-- Change of measure with two exponential bounds on the mass outside
the open interval (a,b). The event need not contain its boundary. -/
theorem Law.tilt (μ : Law) {s t h k a b c : ℝ} (hs : 0 < s)
    (hh : h < 0) (hk : 0 < k) (P : ℝ → Prop)
    (hP : ∀ x, a < x → x < b → P x ∧ t * x ≤ c) :
    μ.mgf s t ≤ μ.mass P * exp (s * c) +
      μ.mgf s (t + h) * exp (s * (-(h * a))) +
      μ.mgf s (t + k) * exp (s * (-(k * b))) := by
  unfold Law.mass Law.mgf
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := μ.nonneg i
  have hp : 0 ≤ (if P (μ.Z i) then μ.w i else 0) * exp (s * c) :=
    mul_nonneg (by split <;> simp [hw]) (exp_pos _).le
  have ht : ∀ d e : ℝ, 0 ≤ μ.w i * exp d * exp e :=
    fun d e => mul_nonneg (mul_nonneg hw (exp_pos _).le) (exp_pos _).le
  rcases le_or_gt (μ.Z i) a with hl|hl
  · refine le_trans ?_ (le_add_of_nonneg_right (ht _ _))
    refine le_trans ?_ (le_add_of_nonneg_left hp)
    rw [mul_assoc, ← exp_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_left ?_ hs.le)) hw
    nlinarith
  rcases le_or_gt b (μ.Z i) with hr|hr
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hp (ht _ _)))
    rw [mul_assoc, ← exp_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_left ?_ hs.le)) hw
    nlinarith
  obtain ⟨hpi, hci⟩ := hP _ hl hr
  refine le_trans ?_ (le_add_of_nonneg_right (ht _ _))
  refine le_trans ?_ (le_add_of_nonneg_right (ht _ _))
  rw [ite_eq_left hpi]
  exact mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_left hci hs.le)) hw

variable {α : Type*} {l : Filter α} {s : α → ℝ} {μ : α → Law}
  {K : ℝ → ℝ}

private theorem negligible {f g : α → ℝ} {a b : ℝ}
    (hs : Tendsto s l atTop) (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hab : a < b) :
    ∀ᶠ i in l, exp (s i * f i) < (1 / 3) * exp (s i * g i) := by
  have h := tendsto_exp_atBot.comp (hs.atTop_mul_neg (sub_neg.mpr hab) (hf.sub hg))
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1 / 3 by norm_num)] with i hi
  change exp (s i * (f i - g i)) < 1 / 3 at hi
  rwa [mul_sub, exp_sub, div_lt_iff₀ (exp_pos _)] at hi

private theorem perturb {t r a b : ℝ} (hd : HasDerivAt K r t)
    (ha : a < r) (hb : r < b) :
    (∃ h : ℝ, h < 0 ∧ K (t+h) + -(h*a) < K t) ∧
    (∃ h : ℝ, 0 < h ∧ K (t+h) + -(h*b) < K t) := by
  have hD : Tendsto (fun h => (K (t+h) - K t) / h) (𝓝[≠] 0) (𝓝 r) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero
  constructor
  · have hm := hD.mono_left (nhdsWithin_mono 0 (show Set.Iio (0:ℝ) ⊆ {0}ᶜ from
      fun _ hx => ne_of_lt hx))
    obtain ⟨h, hh, he⟩ := (show ∀ᶠ h in 𝓝[<] (0:ℝ), h < 0 ∧
        a < (K (t+h) - K t) / h from
      (show ∀ᶠ h in 𝓝[<] (0:ℝ), h < 0 from self_mem_nhdsWithin).and
        (hm.eventually_const_lt ha)).exists
    exact ⟨h, hh, by nlinarith [(lt_div_iff_of_neg hh).mp he]⟩
  · have hm := hD.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from
      fun _ hx => ne_of_gt hx))
    obtain ⟨h, hh, he⟩ := (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧
        (K (t+h) - K t) / h < b from
      (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
        (hm.eventually_lt_const hb)).exists
    exact ⟨h, hh, by nlinarith [(div_lt_iff₀ hh).mp he]⟩

/-- Local lower large-deviation bound for every neighborhood of the exposed point. -/
theorem local_lower (hs : Tendsto s l atTop)
    (hK : ∀ t, Tendsto (fun i => (μ i).cgf (s i) t) l (𝓝 (K t)))
    {t r d : ℝ} (hd : HasDerivAt K r t) (P : ℝ → Prop)
    (hP : ∀ᶠ x in 𝓝 r, P x) (hd' : d < K t - t * r) :
    ∀ᶠ i in l, exp (s i * d) < (μ i).mass P := by
  obtain ⟨c, hc, hc'⟩ := exists_between (show t*r < K t - d by linarith)
  have hev : ∀ᶠ x in 𝓝 r, t * x < c :=
    ((continuous_const.mul continuous_id).tendsto r).eventually_lt_const hc
  obtain ⟨a, b, ⟨ha, hb⟩, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | P x ∧ t * x < c} ∈ 𝓝 r from hP.and hev)
  obtain ⟨⟨h, hh, h₁⟩, ⟨k, hk, h₂⟩⟩ := perturb hd ha hb
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    negligible hs ((hK (t+h)).add_const (-(h*a))) (hK t) h₁,
    negligible hs ((hK (t+k)).add_const (-(k*b))) (hK t) h₂,
    negligible hs tendsto_const_nhds (hK t) (show d+c < K t by linarith)]
    with i hi u v w
  have hp := (μ i).tilt hi hh hk P (fun x hx hy =>
    ⟨(hI ⟨hx, hy⟩).1, (hI ⟨hx, hy⟩).2.le⟩)
  rw [Law.mgf_eq _ hi, Law.mgf_eq _ hi, Law.mgf_eq _ hi,
      ← exp_add, ← exp_add, ← mul_add, ← mul_add] at hp
  by_contra! he
  have hw := mul_le_mul_of_nonneg_right he (exp_pos (s i * c)).le
  rw [← exp_add, ← mul_add] at hw
  linarith only [hp, u, v, w, hw]

def rate (K : ℝ → ℝ) (r : ℝ) := sSup (Set.range (fun t => t*r - K t))

/-- Regularity of the limiting cumulant, as for the compound Poisson law. -/
structure Regular (K : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ K
  cont : Continuous (deriv K)
  mono : StrictMono (deriv K)
  low : Tendsto (deriv K) atBot (𝓝 0)
  high : Tendsto (deriv K) atTop atTop

theorem Regular.exposed (H : Regular K) {r : ℝ} (hr : 0 < r) :
    ∃ t, deriv K t = r := by
  obtain ⟨a, ha⟩ := (H.low.eventually_lt_const hr).exists
  obtain ⟨b, hb⟩ := (H.high.eventually (eventually_gt_atTop r)).exists
  have hab := H.mono.lt_iff_lt.mp (ha.trans hb)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab.le H.cont.continuousOn
    (show r ∈ Set.Icc (deriv K a) (deriv K b) from ⟨ha.le, hb.le⟩)
  exact ⟨t, ht⟩

theorem Regular.legendre (H : Regular K) (t : ℝ) :
    rate K (deriv K t) = t * deriv K t - K t := by
  have cv := H.mono.monotone.convexOn_univ_of_deriv H.diff
  have ht := (H.diff t).hasDerivAt
  refine IsGreatest.csSup_eq ⟨⟨t, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rcases lt_trichotomy x t with h|h|h
  · have hv := cv.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h ht
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hv
    dsimp
    nlinarith
  · rw [h]
  · have hv := cv.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h ht
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hv
    dsimp
    nlinarith

theorem Law.log_mass_le (μ : Law) {s t r : ℝ} (hs : 0 < s)
    (P : ℝ → Prop) (hP : ∀ x, P x → t * r ≤ t * x) (hp : 0 < μ.mass P) :
    log (μ.mass P) / s ≤ μ.cgf s t - t * r := by
  have h := Real.log_le_log (mul_pos hp (exp_pos _)) (μ.chernoff hs P hP)
  rw [Real.log_mul hp.ne' (exp_pos _).ne', log_exp, μ.mgf_eq hs, log_exp] at h
  rw [div_le_iff₀ hs]
  nlinarith

/-- The event is contained in one supporting half-line, and contains
neighborhoods of exposed points approaching the boundary from the inside. -/
theorem exposed_limit (hs : Tendsto s l atTop)
    (hK : ∀ t, Tendsto (fun i => (μ i).cgf (s i) t) l (𝓝 (K t)))
    (H : Regular K) (t : ℝ) (P : ℝ → Prop)
    (hP : ∀ x, P x → t * deriv K t ≤ t * x)
    {g : Filter ℝ} [g.NeBot] (hg : g ≤ 𝓝 t)
    (hinside : ∀ᶠ u in g, ∀ᶠ x in 𝓝 (deriv K u), P x) :
    (∀ᶠ i in l, 0 < (μ i).mass P) ∧
    Tendsto (fun i => log ((μ i).mass P) / s i) l (𝓝 (-rate K (deriv K t))) := by
  rw [H.legendre, neg_sub]
  have hh : ∀ d < K t - t * deriv K t, ∀ᶠ i in l, exp (s i * d) < (μ i).mass P := by
    intro d hd
    have hc : Continuous (fun u => K u - u * deriv K u) :=
      H.diff.continuous.sub (continuous_id.mul H.cont)
    obtain ⟨u, hu, hud⟩ := (hinside.and
      (((hc.tendsto t).mono_left hg).eventually_const_lt hd)).exists
    exact local_lower hs hK (H.diff u).hasDerivAt P hu hud
  have hp : ∀ᶠ i in l, 0 < (μ i).mass P := by
    filter_upwards [hh _ (sub_one_lt (K t - t * deriv K t))] with i hi
    exact (exp_pos _).trans hi
  refine ⟨hp, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro d hd
    filter_upwards [hh d hd, hp, hs.eventually (eventually_gt_atTop 0)] with i hi hi' hi''
    rw [lt_div_iff₀ hi'', mul_comm d, Real.lt_log_iff_exp_lt hi']
    exact hi
  · intro d hd
    filter_upwards [((hK t).sub_const (t * deriv K t)).eventually_lt_const hd,
      hp, hs.eventually (eventually_gt_atTop 0)] with i hi hi' hi''
    exact ((μ i).log_mass_le hi'' P hP hi').trans_lt hi

theorem upper_tail (hs : Tendsto s l atTop)
    (hK : ∀ t, Tendsto (fun i => (μ i).cgf (s i) t) l (𝓝 (K t)))
    (H : Regular K) {r : ℝ} (hr : 0 < r) (h : deriv K 0 < r) :
    (∀ᶠ i in l, 0 < (μ i).mass (fun x => r < x)) ∧
    Tendsto (fun i => log ((μ i).mass (fun x => r < x)) / s i) l (𝓝 (-rate K r)) := by
  obtain ⟨t, rfl⟩ := H.exposed hr
  have ht := H.mono.lt_iff_lt.mp h
  apply exposed_limit hs hK H t _ (fun _ hx => mul_le_mul_of_nonneg_left (le_of_lt hx) ht.le)
    (g := 𝓝[>] t) nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact eventually_gt_nhds (H.mono hu)

theorem lower_tail (hs : Tendsto s l atTop)
    (hK : ∀ t, Tendsto (fun i => (μ i).cgf (s i) t) l (𝓝 (K t)))
    (H : Regular K) {r : ℝ} (hr : 0 < r) (h : r < deriv K 0) :
    (∀ᶠ i in l, 0 < (μ i).mass (fun x => x ≤ r)) ∧
    Tendsto (fun i => log ((μ i).mass (fun x => x ≤ r)) / s i) l (𝓝 (-rate K r)) := by
  obtain ⟨t, rfl⟩ := H.exposed hr
  have ht := H.mono.lt_iff_lt.mp h
  apply exposed_limit hs hK H t _ (fun _ hx => mul_le_mul_of_nonpos_left hx ht.le)
    (g := 𝓝[<] t) nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (eventually_lt_nhds (H.mono hu)).mono fun _ hx => hx.le

open QuarterBarrier.Manuscript

theorem Law.complement (μ : Law) (r : ℝ) :
    μ.mass (fun x => x ≤ r) = 1 - μ.mass (fun x => r < x) := by
  rw [eq_sub_iff_add_eq, ← μ.total]
  unfold Law.mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : μ.Z i ≤ r
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- One Bernoulli conductor fiber; ℓ is the unscaled cost, L the logarithmic scale. -/
structure Fiber where
  I : Type
  fin : Fintype I
  p : I → ℝ
  hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  ℓ : I → ℝ
  L : ℝ

attribute [instance] Fiber.fin

def Fiber.law (F : Fiber) : Law where
  Ω := F.I → Bool
  fin := inferInstance
  w := bernoulliWeight F.p
  nonneg := by
    intro y
    refine Finset.prod_nonneg fun i _ => ?_
    split
    · exact (F.hp i).1
    · exact sub_nonneg.mpr (F.hp i).2
  total := bernoulli_total F.p
  Z := fun y => (∑ i, if y i then F.ℓ i else 0) / F.L ^ 4

theorem Fiber.mass_eq (F : Fiber) (hL : 0 < F.L) (r : ℝ) :
    F.law.mass (fun x => r < x) = bernoulliTail F.p F.ℓ (r * F.L ^ 4) := by
  simp only [Law.mass, Fiber.law, bernoulliTail, lt_div_iff₀ (show 0 < F.L ^ 4 by positivity)]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem Fiber.mgf_prod (F : Fiber) (hL : 0 < F.L) (t : ℝ) :
    F.law.mgf (F.L^3) t = ∏ j, (1 + F.p j * (exp (t * (F.ℓ j / F.L)) - 1)) := by
  let g (i : F.I) (b : Bool) :=
    (if b then F.p i else 1 - F.p i) * exp (if b then t * (F.ℓ i / F.L) else 0)
  have hg (i : F.I) : 1 + F.p i * (exp (t * (F.ℓ i / F.L)) - 1) = ∑ b, g i b := by
    simp [g]; ring
  simp_rw [hg]
  rw [Fintype.prod_sum]
  simp only [Law.mgf, Fiber.law, bernoulliWeight, g, Finset.prod_mul_distrib, ← Real.exp_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · field_simp
  · simp


private theorem log_bounds {p δ x : ℝ} (hp : 0 ≤ p) (hδ : p ≤ δ) (hd : δ ≤ 1/2)
    (hx : -1 ≤ x) :
    p*x - 2*δ*(p*x^2) ≤ log (1 + p*x) ∧ log (1 + p*x) ≤ p*x := by
  have hb : 1/2 ≤ 1 + p*x := by nlinarith
  have hu : 0 < 1 + p*x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at he
  have he' : p*x - 2*δ*(p*x^2) ≤ 1 - (1 + p*x)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hu]
    have hv := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*δ*(p*x^2) by
      have := hp.trans hδ; positivity)
    nlinarith [mul_le_mul_of_nonneg_right hδ (show 0 ≤ p*x^2 by positivity)]
  constructor
  · linarith
  · linarith [Real.log_le_sub_one_of_pos hu]

def Fiber.weighted (F : Fiber) (f : ℝ → ℝ) : ℝ :=
  (∑ j, F.p j * f (F.ℓ j / F.L)) / F.L ^ 3

def kernel (t x : ℝ) := exp (t*x) - 1

theorem Fiber.sandwich (F : Fiber) (hL : 0 < F.L) (t δ : ℝ)
    (hm : ∀ i, F.p i ≤ δ) (hd : δ ≤ 1/2) :
    F.weighted (kernel t) - 2*δ * F.weighted (fun x => kernel t x ^ 2) ≤
      F.law.cgf (F.L ^ 3) t ∧ F.law.cgf (F.L ^ 3) t ≤ F.weighted (kernel t) := by
  have hx (i : F.I) : -1 ≤ kernel t (F.ℓ i / F.L) := by
    unfold kernel; linarith [Real.exp_pos (t * (F.ℓ i / F.L))]
  have hu (i : F.I) (_ : i ∈ Finset.univ) :
      1 + F.p i * (exp (t * (F.ℓ i / F.L)) - 1) ≠ 0 := by
    change 1 + F.p i * kernel t (F.ℓ i / F.L) ≠ 0
    nlinarith [(F.hp i).1, hm i, hx i]
  unfold Law.cgf Fiber.weighted
  rw [F.mgf_prod hL, Real.log_prod hu, ← mul_div_assoc, ← sub_div,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hL' : 0 ≤ F.L ^ 3 := by positivity
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (log_bounds (F.hp i).1 (hm i) hd (hx i)).1) hL'
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (log_bounds (F.hp i).1 (hm i) hd (hx i)).2) hL'

variable {F : α → Fiber} {δ : α → ℝ} {T : (ℝ → ℝ) → ℝ}

/-- Weighted independent mass for continuous test functions suffices. -/
def WeightedLimit (F : α → Fiber) (l : Filter α) (T : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (1/2) 1) →
    Tendsto (fun i => (F i).weighted f) l (𝓝 (T f))

theorem cgf_of_weighted (hL : Tendsto (fun i => (F i).L) l atTop)
    (hδ : Tendsto δ l (𝓝 0)) (hp : ∀ᶠ i in l, ∀ j, (F i).p j ≤ δ i)
    (hT : WeightedLimit F l T) (t : ℝ) :
    Tendsto (fun i => (F i).law.cgf ((F i).L ^ 3) t) l (𝓝 (T (kernel t))) := by
  have hc : Continuous (kernel t) := by unfold kernel; fun_prop
  have h₁ := hT _ hc.continuousOn
  have h₂ := hT _ (hc.pow 2).continuousOn
  have h₃ := h₁.sub ((hδ.const_mul 2).mul h₂)
  rw [mul_zero, zero_mul, sub_zero] at h₃
  have he : ∀ᶠ i in l, (F i).weighted (kernel t) -
        2 * δ i * (F i).weighted (fun x => kernel t x ^ 2) ≤
      (F i).law.cgf ((F i).L ^ 3) t ∧
      (F i).law.cgf ((F i).L ^ 3) t ≤ (F i).weighted (kernel t) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0), hp,
      hδ.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi hi' hi''
    exact (F i).sandwich hi t _ hi' hi''.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ h₁
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

def Fiber.err (F : Fiber) (r : ℝ) := bernoulliTail F.p F.ℓ (r * F.L ^ 4)

/-- v0.6 large deviations on the exact finite Bernoulli tails. Take the
filter to be the pullback of atTop by (B,z) ↦ B for uniformity in z. -/
theorem bernoulli_ldp (hL : Tendsto (fun i => (F i).L) l atTop)
    (hδ : Tendsto δ l (𝓝 0)) (hp : ∀ᶠ i in l, ∀ j, (F i).p j ≤ δ i)
    (hT : WeightedLimit F l T) (H : Regular (fun t => T (kernel t))) :
    let K := fun t => T (kernel t)
    (∀ r : ℝ, 0 < r → deriv K 0 < r →
      Tendsto (fun i => log ((F i).err r) / (F i).L ^ 3) l (𝓝 (-rate K r))) ∧
    (∀ r : ℝ, 0 < r → r < deriv K 0 →
      Tendsto (fun i => log (1 - (F i).err r) / (F i).L ^ 3) l (𝓝 (-rate K r))) := by
  have hs : Tendsto (fun i => (F i).L ^ 3) l atTop := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hL
  have hm := cgf_of_weighted hL hδ hp hT
  constructor
  · intro r hr hr'
    apply (upper_tail (μ := fun i => (F i).law) hs hm H hr hr').2.congr'
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    rw [(F i).mass_eq hi]
    rfl
  · intro r hr hr'
    apply (lower_tail (μ := fun i => (F i).law) hs hm H hr hr').2.congr'
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    rw [Law.complement, (F i).mass_eq hi]
    rfl

open MeasureTheory

open Set

def test (τ : Measure ℝ) (f : ℝ → ℝ) := ∫ x in Ico (1/2) 1, f x ∂τ

variable (τ : Measure ℝ) [IsFiniteMeasure τ]

private theorem test_int {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (τ.restrict (Ico (1/2) 1)) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := 1/2) (b := 1))).mono_set
    Ico_subset_Icc_self

private theorem test_diff {f g : ℝ → ℝ → ℝ} (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g)) (hd : ∀ t x, HasDerivAt (f · x) (g t x) t)
    (t : ℝ) : HasDerivAt (fun u => test τ (f u)) (test τ (g t)) t := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_Icc (a := (1:ℝ)/2) (b := 1))).exists_bound_of_continuousOn hg.continuousOn
  have hc : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (.of_forall fun u => (hf u).aestronglyMeasurable) (test_int τ (hf t))
    hc.aestronglyMeasurable ?_ (integrable_const M) (.of_forall fun x u _ => hd u x)).2
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact fun u hu => hM (u, x) ⟨hu, Ico_subset_Icc_self hx⟩

def first (t x : ℝ) := exp (t*x) * x
def second (t x : ℝ) := exp (t*x) * x * x

theorem test_first (t : ℝ) :
    HasDerivAt (fun u => test τ (kernel u)) (test τ (first t)) t := by
  refine test_diff τ (fun u => by unfold kernel; fun_prop)
    (by unfold Function.uncurry first; fun_prop) ?_ t
  intro u x
  simpa [kernel, first] using (((hasDerivAt_id' u).mul_const x).exp.sub_const 1)

theorem test_second (t : ℝ) :
    HasDerivAt (fun u => test τ (first u)) (test τ (second t)) t := by
  refine test_diff τ (fun u => by unfold first; fun_prop)
    (by unfold Function.uncurry second; fun_prop) ?_ t
  intro u x
  simpa [first, second] using (((hasDerivAt_id' u).mul_const x).exp.mul_const x)



end
end QuarterBarrier.PaperV06.SpectralLDP
