import QuarterBarrier.V06PoissonExpansion
import QuarterBarrier.Manuscript.ProductProof
open Filter Finset
open scoped Topology BigOperators
namespace QuarterBarrier.PaperV06.BlockLift
open QuarterBarrier.Selector QuarterBarrier.Construction QuarterBarrier.Product QuarterBarrier.Manuscript
noncomputable section
open QuarterBarrier.Bias
universe u
set_option linter.unusedSectionVars false

/-- Uniformity is over the alphabet of coordinates, their weights, and the
choice of up to N deleted coordinates. -/
structure Block (N : ℕ) where
  I : Type u
  fin : Fintype I
  deq : DecidableEq I
  w : I → ℝ
  h : ℝ
  nonneg : 0 ≤ h
  lower : ∀ i, 0 ≤ w i
  upper : ∀ i, w i ≤ h
  K : Finset I
  small : K.card ≤ N

attribute [instance] Block.fin Block.deq

variable {N : ℕ}
def Block.W (A : Block N) := ∑ i, A.w i
def Block.error (Λ : ℝ) (A : Block N) := |A.W - Λ| + A.h
def smallBlocks (Λ : ℝ) (N : ℕ) : Filter (Block.{u} N) :=
  comap (Block.error Λ) (𝓝 0)

theorem mass_limit (Λ : ℝ) (N : ℕ) :
    Tendsto Block.W (smallBlocks.{u} Λ N) (𝓝 Λ) ∧
    Tendsto Block.h (smallBlocks.{u} Λ N) (𝓝 0) := by
  have h : Tendsto (Block.error Λ) (smallBlocks.{u} Λ N) (𝓝 0) := tendsto_comap
  constructor
  · have h₁ := (tendsto_const_nhds (x := Λ)).sub h
    have h₂ := (tendsto_const_nhds (x := Λ)).add h
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
    · intro A
      change Λ - (|A.W - Λ| + A.h) ≤ A.W
      linarith [neg_le_abs (A.W - Λ), A.nonneg]
    · intro A
      change A.W ≤ Λ + (|A.W - Λ| + A.h)
      linarith [le_abs_self (A.W - Λ), A.nonneg]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun A => A.nonneg) ?_
    intro A
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem Block.sum_bounds (A : Block N) (s : Finset A.I) (hs : univ \ A.K ⊆ s) :
    A.W - N*A.h ≤ ∑ i ∈ s, A.w i ∧ (∑ i ∈ s, A.w i) ≤ A.W := by
  have hmon {a b : Finset A.I} (hab : a ⊆ b) :
      ∑ i ∈ a, A.w i ≤ ∑ i ∈ b, A.w i :=
    sum_le_sum_of_subset_of_nonneg hab fun i _ _ => A.lower i
  refine ⟨le_trans ?_ (hmon hs), hmon (subset_univ _)⟩
  have ht : ∑ i ∈ A.K, A.w i ≤ (N:ℝ)*A.h := by
    calc
      _ ≤ ∑ _i ∈ A.K, A.h := sum_le_sum fun i _ => A.upper i
      _ = A.K.card * A.h := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast A.small) A.nonneg
  unfold W
  linarith [sum_sdiff (f := A.w) (subset_univ A.K)]

/-- A deletion-stable squeeze, without a positive lower bound on individual odds. -/
theorem Block.step (A : Block N) (s : Finset A.I) (hs : univ \ A.K ⊆ s) (n : ℕ) :
    esum s A.w n * (A.W - (N + (n:ℝ))*A.h) ≤ ((n+1:ℕ):ℝ) * esum s A.w (n+1) ∧
    ((n+1:ℕ):ℝ) * esum s A.w (n+1) ≤ esum s A.w n * A.W := by
  rw [esum_recurrence]
  have h := A.sum_bounds s hs
  have hb (J : Finset A.I) (hJ : J ∈ s.powersetCard n) :
      A.W - (N + (n:ℝ))*A.h ≤ ∑ i ∈ s \ J, A.w i ∧ (∑ i ∈ s \ J, A.w i) ≤ A.W := by
    obtain ⟨hJs,hc⟩ := mem_powersetCard.mp hJ
    have hsum : ∑ i ∈ J, A.w i ≤ (n:ℝ)*A.h := by
      refine (sum_le_sum fun i (_ : i ∈ J) => A.upper i).trans_eq ?_
      simp [hc, nsmul_eq_mul]
    have hz : 0 ≤ ∑ i ∈ J, A.w i := sum_nonneg fun i _ => A.lower i
    have he := sum_sdiff (f := A.w) hJs
    constructor <;> linarith [h.1,h.2]
  unfold esum
  rw [sum_mul, sum_mul]
  constructor
  · exact sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (hb J hJ).1
      (prod_nonneg fun i _ => A.lower i)
  · exact sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (hb J hJ).2
      (prod_nonneg fun i _ => A.lower i)

/-- Elementary symmetric sums converge uniformly even when the index type varies. -/
theorem esum_limit (Λ : ℝ) (s : ∀ A : Block.{u} N, Finset A.I)
    (hs : ∀ A, univ \ A.K ⊆ s A) (n : ℕ) :
    Tendsto (fun A => esum (s A) A.w n) (smallBlocks Λ N) (𝓝 (Λ^n / (n.factorial:ℝ))) := by
  induction n with
  | zero => simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := smallBlocks.{u} Λ N))
  | succ n ih =>
    obtain ⟨hw,hh⟩ := mass_limit.{u} Λ N
    have hl := ih.mul (hw.sub (hh.const_mul ((N:ℝ) + n)))
    have hu := ih.mul hw
    rw [mul_zero, sub_zero] at hl
    have ht : Tendsto (fun A : Block.{u} N => ((n+1:ℕ):ℝ) * esum (s A) A.w (n+1))
        (smallBlocks Λ N) (𝓝 (Λ^n / (n.factorial:ℝ) * Λ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
        (fun A => (A.step (s A) (hs A) n).1) (fun A => (A.step (s A) (hs A) n).2)
    have ht' := ht.div_const ((n+1:ℕ):ℝ)
    have hc : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    have he : Λ^n / (n.factorial:ℝ) * Λ / ((n+1:ℕ):ℝ) =
        Λ^(n+1) / ((n+1).factorial:ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [he] at ht'
    simpa only [mul_div_cancel_left₀ _ hc] using ht'

def StrictMargin (Λ : ℝ) (d N : ℕ) (b : ℕ → ℝ) : Prop :=
  (∑ j ∈ Icc d N, b j) = 1 ∧
  ∀ k ∈ Icc 1 N, |∑ j ∈ Icc d N, b j * ((Λ^j / (j.factorial:ℝ))⁻¹ *
    (if k ≤ j then (-1:ℝ)^k * (Λ^(j-k) / ((j-k).factorial:ℝ)) else 0))| < 1

variable {Λ : ℝ} {d : ℕ} {b : ℕ → ℝ}

def Block.density (A : Block N) (d : ℕ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Icc d N, b j * ((esum univ A.w j)⁻¹ *
    (if k ≤ j then (-1:ℝ)^k * esum (univ \ A.K) A.w (j-k) else 0))

theorem density_limit (hΛ : 0 < Λ) (d N k : ℕ) (b : ℕ → ℝ) :
    Tendsto (fun A : Block.{u} N => A.density d b k) (smallBlocks Λ N)
      (𝓝 (∑ j ∈ Icc d N, b j * ((Λ^j / (j.factorial:ℝ))⁻¹ *
        (if k ≤ j then (-1:ℝ)^k * (Λ^(j-k) / ((j-k).factorial:ℝ)) else 0)))) := by
  unfold Block.density
  apply tendsto_finsetSum
  intro j _
  have h₁ := esum_limit Λ (fun _ : Block.{u} N => univ) (fun _ => subset_univ _) j
  have h₂ := esum_limit Λ (fun A : Block.{u} N => univ \ A.K) (fun _ => Subset.rfl) (j-k)
  by_cases hk : k ≤ j
  · simp only [ite_eq_left hk]
    exact ((h₁.inv₀ (by positivity)).mul (h₂.const_mul _)).const_mul _
  · simp only [ite_eq_right hk, mul_zero]
    exact tendsto_const_nhds

/-- A single tolerance works for *all* finite blocks and deletion sets. -/
theorem block_tolerance (hΛ : 0 < Λ) (hb : StrictMargin Λ d N b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Block.{u} N, A.error Λ < δ →
      A.h < 1/2 ∧
      (∀ j ∈ Icc d N, (Λ^j / (j.factorial:ℝ))/2 < esum univ A.w j) ∧
      (∀ k ∈ Icc 1 N, |A.density d b k| < 1) := by
  have h₁ := (mass_limit.{u} Λ N).2.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)
  have h₂ : ∀ᶠ A : Block.{u} N in smallBlocks Λ N,
      ∀ j ∈ Icc d N, (Λ^j / (j.factorial:ℝ))/2 < esum univ A.w j := by
    apply (eventually_all_finset _).mpr
    intro j _
    have hj : 0 < Λ^j / (j.factorial:ℝ) := by positivity
    exact (esum_limit Λ (fun _ : Block.{u} N => univ) (fun _ => subset_univ _) j
      ).eventually_const_lt (half_lt_self hj)
  have h₃ : ∀ᶠ A : Block.{u} N in smallBlocks Λ N,
      ∀ k ∈ Icc 1 N, |A.density d b k| < 1 := by
    apply (eventually_all_finset _).mpr
    intro k hk
    exact (density_limit.{u} hΛ d N k b).abs.eventually_lt_const (hb.2 k hk)
  obtain ⟨s,hs,hsub⟩ := mem_comap.mp (h₁.and (h₂.and h₃))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ,hδ,fun A hA => hsub (a := A) (hball ?_)⟩
  have ha : 0 ≤ A.error Λ := add_nonneg (abs_nonneg _) A.nonneg
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ha] using hA

variable {I : Type u} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

def componentBound (Λ : ℝ) (j : ℕ) : ℝ :=
  ((Λ^j / (j.factorial:ℝ))/2)⁻¹ * (2^j / (1/2:ℝ)^(j+1))

/-- No lower total-odds requirement of the form W ≥ 2j is used here. -/
theorem component_bias (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (ho : ∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p)
    (j : ℕ) (hdj : d ≤ j) (hw : ∀ i, 0 ≤ w i) (h : ℝ)
    (hh : 0 ≤ h) (hh' : h < 1/2) (hwh : ∀ i, w i ≤ h)
    (hΛ : 0 < Λ) (hD : (Λ^j / (j.factorial:ℝ))/2 < esum univ w j)
    (χ : ∀ i, X i → ℂ) (S : Finset I)
    (hχ : ∀ i x, ‖χ i x‖ ≤ 1)
    (hsupp : ∀ i, i ∉ S → ∀ x, χ i x = 1)
    (hnontriv : ∀ i ∈ S, ∑ x, (u i x : ℂ) * χ i x = 0) :
    let L := localData u bad w hmass (odds_balance u bad hmass w ho)
    ‖moment (L.signed (univ.powersetCard j) (fun _ => (esum univ w j)⁻¹))
      (fun x => ∏ i, χ i (x i))‖ ≤ componentBound Λ j * h^d := by
  let L := localData u bad w hmass (odds_balance u bad hmass w ho)
  let a : Finset I → ℝ := fun _ => (esum univ w j)⁻¹
  change ‖moment (L.signed (univ.powersetCard j) a) (fun x => ∏ i, χ i (x i))‖ ≤ _
  by_cases hs : S.card < j
  · have hz := L.moment_vanish_of_card (univ.powersetCard j) a χ S j
      (fun _ hJ => (mem_powersetCard.mp hJ).2) hs hsupp
    rw [hz, norm_zero]
    unfold componentBound
    positivity
  have hle := L.moment_le_weighted (univ.powersetCard j) a χ S h
    (by
      intro J _ hJS
      obtain ⟨i, hi, hiS⟩ : ∃ i ∈ J, i ∉ S := by
        by_contra! he
        exact hJS (by intro i hi; exact he i hi)
      refine ⟨i, ?_⟩
      simp [Local.coordMoment, Local.tensor, hi, hsupp i hiS, ← Complex.ofReal_sum,
        L.contrast_zero])
    (by
      intro J _ _ i
      obtain ⟨hg1, hgM, hc⟩ := local_bounds (X i) (u i) (bad i) (w i) h (χ i)
        (hu i) (hmass i) (hχ i) (hw i) (hwh i) (ho i)
      by_cases hi : i ∈ J
      · simpa [Local.coordMoment, Local.tensor, hi, L, localData] using hc
      · by_cases hiS : i ∈ S
        · simpa [Local.coordMoment, Local.tensor, hi, hiS, L, localData] using hgM (hnontriv i hiS)
        · simpa [Local.coordMoment, Local.tensor, hi, hiS, L, localData] using hg1)
    hh
  refine hle.trans ?_
  rw [← sum_filter]
  have he : (univ.powersetCard j).filter (fun J => J ⊆ S) = S.powersetCard j := by
    ext J
    simp [and_comm]
  rw [he]
  have hp : 0 < (Λ^j / (j.factorial:ℝ))/2 := by positivity
  have ha : |(esum univ w j)⁻¹| ≤ ((Λ^j / (j.factorial:ℝ))/2)⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hp.trans hD).le)]
    exact one_div_le_one_div_of_le hp hD.le |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])
  have hh1 : h < 1 := by linarith
  have hz : 2^j * h^S.card * (S.card.choose j : ℝ) ≤
      2^j / (1/2:ℝ)^(j+1) * h^d := by
    refine (geometric_bound j S.card (le_of_not_gt hs) h hh hh1).trans ?_
    calc
      _ ≤ (2*h)^j / (1/2:ℝ)^(j+1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = 2^j / (1/2:ℝ)^(j+1) * h^j := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh hh1.le hdj) (by positivity)
  calc
    _ = ∑ _J ∈ S.powersetCard j, |(esum univ w j)⁻¹| * (2^j * h^S.card) := by
      apply sum_congr rfl
      intro J hJ
      obtain ⟨hJS,hJj⟩ := mem_powersetCard.mp hJ
      rw [product_bound J S hJS, hJj]
    _ = |(esum univ w j)⁻¹| * (2^j * h^S.card * (S.card.choose j : ℝ)) := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      unfold componentBound
      rw [mul_assoc _ (_ / _) _]
      exact mul_le_mul ha hz (by positivity) (by positivity)

universe v
/-- A uniform tolerance and a uniform Fourier constant, for arbitrary finite
alphabets. The Fourier clause works for arbitrary bounded zero-mean local
contrasts; in particular it applies to nonprincipal group characters. -/
def LiftConclusion (Λ : ℝ) (d : ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
  ∀ {I : Type u} [Fintype I] [DecidableEq I] {X : I → Type v}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (u : ∀ i, X i → ℝ) (bad : ∀ i, X i → Bool) (w : I → ℝ) (h : ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i, ∑ x, u i x = 1) →
    (∀ i, let p := ∑ x, if bad i x then u i x else 0; w i * (1 - p) = p) →
    0 ≤ h → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ h) → |(∑ i, w i) - Λ| + h < δ →
    ∃ D : Dual (fun x : ∀ i, X i => ∏ i, u i (x i)) (allGood bad),
      (∀ (S : Finset I) (f : (∀ i, X i) → ℝ), S.card < d →
        (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) → integral D.sigma f = 0) ∧
      (∀ (χ : ∀ i, X i → ℂ) (S : Finset I),
        (∀ i x, ‖χ i x‖ ≤ 1) → (∀ i, i ∉ S → ∀ x, χ i x = 1) →
        (∀ i ∈ S, ∑ x, (u i x : ℂ) * χ i x = 0) →
        ‖moment D.sigma (fun x => ∏ i, χ i (x i))‖ ≤ C * h^d)

set_option maxHeartbeats 1000000 in
theorem strict_margin_block_lift (hΛ : 0 < Λ) (hd : 0 < d) (hb : StrictMargin Λ d N b) :
    LiftConclusion.{u,v} Λ d := by
  obtain ⟨δ,hδ,hbound⟩ := block_tolerance.{u} hΛ hb
  let C := ∑ j ∈ Icc d N, |b j| * componentBound Λ j
  have hC : 0 ≤ C := sum_nonneg fun j _ => by unfold componentBound; positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro I fi deq X fx nx u bad w h hu hmass ho hh hw hwh hsmall
  let A (K : Finset I) (hk : K.card ≤ N) : Block N := ⟨I,fi,deq,w,h,hh,hw,hwh,K,hk⟩
  have h₀ := hbound (A ∅ (by simp)) hsmall
  have hh' : h < 1/2 := h₀.1
  have hD (j : ℕ) (hj : j ∈ Icc d N) : (Λ^j / (j.factorial:ℝ))/2 < esum univ w j :=
    h₀.2.1 j hj
  have hD' (j : ℕ) (hj : j ∈ Icc d N) : esum univ w j ≠ 0 :=
    (lt_trans (by positivity) (hD j hj)).ne'
  let L := localData u bad w hmass (odds_balance u bad hmass w ho)
  let T (j : ℕ) := L.signed (univ.powersetCard j) (fun _ => (esum univ w j)⁻¹)
  let σ := fun x => ∑ j ∈ Icc d N, b j * T j x
  have hden (x : ∀ i, X i) :
      σ x = L.baseline x * ∑ j ∈ Icc d N, b j * ((esum univ w j)⁻¹ *
        (if (badPattern bad x).card ≤ j then (-1:ℝ)^(badPattern bad x).card *
          esum (univ \ badPattern bad x) w (j-(badPattern bad x).card) else 0)) := by
    unfold σ
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold T L
    rw [density_eq]
    ring
  have hagree (x : ∀ i, X i) (hx : badPattern bad x = ∅) : σ x = L.baseline x := by
    rw [hden, hx]
    suffices (∑ j ∈ Icc d N, b j * ((esum univ w j)⁻¹ *
        (if (∅ : Finset I).card ≤ j then (-1:ℝ)^(∅ : Finset I).card *
          esum (univ \ (∅ : Finset I)) w (j-(∅ : Finset I).card) else 0))) = 1 by
      rw [this,mul_one]
    refine Eq.trans ?_ hb.1
    exact sum_congr rfl fun j hj => by simp [hD' j hj]
  have hdom (x : ∀ i, X i) : |σ x| ≤ L.baseline x := by
    have hu' : 0 ≤ L.baseline x := prod_nonneg fun i _ => hu i (x i)
    by_cases he : badPattern bad x = ∅
    · rw [hagree x he,abs_of_nonneg hu']
    rw [hden,abs_mul,abs_of_nonneg hu']
    apply mul_le_of_le_one_right hu'
    by_cases hk : (badPattern bad x).card ≤ N
    · have hk' : (badPattern bad x).card ∈ Icc 1 N :=
        mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr he),hk⟩
      exact ((hbound (A (badPattern bad x) hk) hsmall).2.2 _ hk').le
    · rw [sum_eq_zero]
      · simp
      · intro j hj
        have hn : ¬ (badPattern bad x).card ≤ j := fun hle => hk (hle.trans (mem_Icc.mp hj).2)
        simp [hn]
  have hann (S : Finset I) (f : (∀ i, X i) → ℝ) (hS : S.card < d)
      (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : integral σ f = 0 := by
    simp only [integral, σ, sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    simp only [mul_assoc, ← mul_sum]
    have hz : integral (T j) f = 0 :=
      signed_integral_zero L j _ S (hS.trans_le (mem_Icc.mp hj).1)
        (fun x : Unit × (∀ i, X i) => f x.2) (fun _ => hf) ()
    exact mul_eq_zero_of_right (b j) hz
  have hzero : ∑ x, σ x = 0 := by
    simpa [integral] using hann ∅ (fun _ => 1) (by simpa using hd) (by simp)
  let D : Dual L.baseline (allGood bad) :=
    ⟨σ,hdom,hzero,fun x hx => hagree x (by
      by_contra he
      exact hx (by simp [allGood,he]))⟩
  refine ⟨D,hann,?_⟩
  intro χ S hχ hsupp hnontriv
  let ψ := fun x : ∀ i, X i => ∏ i, χ i (x i)
  change ‖moment σ ψ‖ ≤ C * h^d
  have he : moment σ ψ = ∑ j ∈ Icc d N, (b j : ℂ) * moment (T j) ψ := by
    simp only [moment, σ, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  unfold C
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (component_bias u bad w hu hmass ho j
    (mem_Icc.mp hj).1 hw h hh hh' hwh hΛ (hD j hj) χ S hχ hsupp hnontriv) (abs_nonneg _)

/-- Manuscript v0.6, Lemma 'Strict-margin block lift', from the preceding
finite strict Poisson certificate. No limit theorem on Bernoulli arrays
or additional selection, density, or character estimates are assumed. -/
theorem poisson_block_lift {g : ℕ → ℝ} (hΛ : 0 < Λ) (hd : 0 < d) (h₀ : g 0 = 1)
    (hg : ∀ k, 1 ≤ k → k ≤ N → |g k| < 1)
    (hv : polynomialMomentVanishing Λ d N g) : LiftConclusion.{u,v} Λ d := by
  obtain ⟨b,hb,hcoeff⟩ := poisson_certificate_density_transform hΛ h₀ hv
  apply strict_margin_block_lift (b := b) (N := N) hΛ hd
  refine ⟨hb,?_⟩
  intro k hk
  obtain ⟨hk1,hkN⟩ := mem_Icc.mp hk
  rw [hcoeff k hkN]
  exact hg k hk1 hkN

#print axioms esum_limit
#print axioms block_tolerance
#print axioms component_bias
#print axioms strict_margin_block_lift
#print axioms poisson_block_lift

end
end QuarterBarrier.PaperV06.BlockLift
