import QuarterBarrier.V06SpectralRegularity

open Filter Topology Real MeasureTheory Set
open QuarterBarrier.Manuscript QuarterBarrier.PaperV06.WeightedMass
namespace QuarterBarrier.PaperV06.SpectralLDP
noncomputable section
attribute [local instance] Classical.propDecidable

variable {τ : Measure ℝ} [IsFiniteMeasure τ] {K : Finset Box}

/-- All coprime exterior fibers, with B tending to infinity, not a choice of one fiber. -/
abbrev GoodPair (K : Finset Box) := {i : ℕ × ℕ // i.2.Coprime (boxOutside K i.1)}

def boxFilter (K : Finset Box) : Filter (GoodPair K) :=
  comap (fun i : GoodPair K => i.val.1) atTop

lemma uniform_iff_tendsto {g : ℕ → ℕ → ℝ} {r : ℝ} :
    UniformFiberLimit K g r ↔
      Tendsto (fun i : GoodPair K => g i.val.1 i.val.2) (boxFilter K) (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    apply eventually_comap.mpr
    filter_upwards [h (ε/2) (by positivity)] with B hB
    rintro ⟨⟨b,z⟩, hz⟩ rfl
    rw [Real.dist_eq]
    exact (hB z hz).trans_lt (by linarith)
  · intro h ε hε
    filter_upwards [eventually_comap.mp (h ε hε)] with B hB
    intro z hz
    have he := hB ⟨(B,z),hz⟩ rfl
    rw [Real.dist_eq] at he
    exact he.le

def boxFiber (K : Finset Box) (B z : ℕ) : Fiber where
  I := ↥(boxSelected K B)
  fin := inferInstance
  p := fun q => boxLocalProb K B q.val z
  hp := by
    intro q
    obtain ⟨hq,_⟩ := Finset.mem_filter.mp q.property
    have hq' := (Finset.mem_Icc.mp hq).1
    have hd : 0 < ((q.val-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q.val-1)
    unfold boxLocalProb
    refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    apply Nat.cast_le.mpr
    exact (Finset.card_filter_le _ _).trans (by simp)
  ℓ := fun q => logB q.val
  L := logB B

def BoxWeightedLimit (K : Finset Box) (τ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc (1/2) 1) →
    UniformFiberLimit K (fun B z =>
      (∑ q ∈ boxSelected K B, boxLocalProb K B q z * f (logB q / logB B)) / (logB B)^3)
      (∫ x in Ico (1/2) 1, f x ∂τ)

lemma box_weighted (hm : BoxWeightedLimit K τ) :
    WeightedLimit (fun i : GoodPair K => boxFiber K i.val.1 i.val.2) (boxFilter K) (test τ) := by
  intro f hf
  have h := uniform_iff_tendsto.mp (hm f hf)
  refine h.congr' (.of_forall fun i => ?_)
  dsimp only [Fiber.weighted, boxFiber]
  rw [← Finset.sum_attach]
  rfl

private def Fiber.vals (F : Fiber) := insert (0:ℝ) (Finset.univ.image F.p)
private def Fiber.peak (F : Fiber) : ℝ :=
  F.vals.max' ⟨0, Finset.mem_insert_self _ _⟩

private lemma Fiber.le_peak (F : Fiber) (j : F.I) : F.p j ≤ F.peak :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))

private lemma Fiber.peak_dist (F : Fiber) {ε : ℝ} (hε : 0 < ε) (h : ∀ j, F.p j ≤ ε/2) :
    dist F.peak 0 < ε := by
  have h0 : 0 ≤ F.peak := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hh : F.peak ∈ F.vals := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hh with h'|h'
  · rwa [h']
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h'
  exact hj ▸ ((h j).trans_lt (by linarith) : F.p j < ε)

/-- The box large-deviation argument. The only three non-geometric inputs are the
weighted mass estimate, a nonzero target, and the eventual identification
of the selected error with its finite Bernoulli projection. The smallness
hypothesis follows from Rate.box_local_small. -/
theorem box_ldp_of_projection (hm : BoxWeightedLimit K τ)
    (hτ : 0 < τ.real (Ico (1/2) 1))
    (hsmall : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ B in atTop,
      ∀ q ∈ boxSelected K B, ∀ z : ℕ, boxLocalProb K B q z ≤ δ)
    (E : ℕ → ℕ → ℝ → ℝ)
    (he : ∀ r : ℝ, 0 < r → ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
      E B z (r*(logB B)^4) = (boxFiber K B z).err r) :
    let m := ∫ x in Ico (1/2) 1, x ∂τ
    let C := fun t => test τ (kernel t)
    (∀ r : ℝ, m < r → UniformFiberLimit K
      (fun B z => log (E B z (r*(logB B)^4))/(logB B)^3) (-rate C r)) ∧
    (∀ r : ℝ, 0 < r → r < m → UniformFiberLimit K
      (fun B z => log (1-E B z (r*(logB B)^4))/(logB B)^3) (-rate C r)) := by
  let F := fun i : GoodPair K => boxFiber K i.val.1 i.val.2
  have hL : Tendsto (fun i => (F i).L) (boxFilter K) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp tendsto_comap
  have hp : Tendsto (fun i => (F i).peak) (boxFilter K) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    apply eventually_comap.mpr
    filter_upwards [hsmall (by positivity : 0 < ε/2)] with B hB
    rintro ⟨⟨b,z⟩,hz⟩ rfl
    apply Fiber.peak_dist _ hε
    exact fun j => hB _ j.property z
  have hb := bernoulli_ldp_test hL hp (.of_forall fun i j => (F i).le_peak j)
    (box_weighted hm) hτ
  have h0 : 0 ≤ ∫ x in Ico (1/2) 1, x ∂τ :=
    setIntegral_nonneg measurableSet_Ico fun x hx => le_trans (by norm_num) hx.1
  constructor
  · intro r hr
    have hr' := h0.trans_lt hr
    apply uniform_iff_tendsto.mpr
    refine (hb.1 r hr' hr).congr' ?_
    apply eventually_comap.mpr
    filter_upwards [he r hr'] with B hB
    rintro ⟨⟨b,z⟩,hz⟩ rfl
    dsimp only
    rw [hB z hz]
    rfl
  · intro r hr hr'
    apply uniform_iff_tendsto.mpr
    refine (hb.2 r hr hr').congr' ?_
    apply eventually_comap.mpr
    filter_upwards [he r hr] with B hB
    rintro ⟨⟨b,z⟩,hz⟩ rfl
    dsimp only
    rw [hB z hz]
    rfl

#print axioms box_ldp_of_projection
end
end QuarterBarrier.PaperV06.SpectralLDP
