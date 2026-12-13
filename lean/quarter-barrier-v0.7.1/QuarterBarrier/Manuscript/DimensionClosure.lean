import QuarterBarrier.Manuscript.ExceptionalSetProof

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

private theorem level_dvd_of_le {m n : ℕ} (h : m ≤ n) : witnessLevel m ∣ witnessLevel n := by
  unfold witnessLevel
  exact Finset.lcm_dvd fun q hq => Finset.dvd_lcm (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2.trans h⟩)

private def agreesAt (n : ℕ) (u v : ProfiniteUnits) : Prop :=
  u.val (depthLevel n) = v.val (depthLevel n)

private theorem agreesAt_down {m n : ℕ} {u v : ProfiniteUnits} (h : m ≤ n)
    (he : agreesAt n u v) : agreesAt m u v := by
  let hd : (depthLevel m).val ∣ (depthLevel n).val := level_dvd_of_le h
  have hh := congrArg (ZMod.unitsMap hd) he
  rw [u.property _ _ hd,v.property _ _ hd] at hh
  exact hh

private theorem agreesAt_one (u v : ProfiniteUnits) : agreesAt 1 u v := by
  unfold agreesAt
  have hm : (depthLevel 1).val = 1 := by
    change (Finset.Icc 1 1).lcm id = 1
    simp
  generalize depthLevel 1 = d at *
  rcases d with ⟨m,hmpos⟩
  change m = 1 at hm
  subst m
  exact Subsingleton.elim _ _

private theorem eq_of_agreesAt (u v : ProfiniteUnits) (h : ∀ n, agreesAt n u v) : u = v := by
  apply Subtype.ext
  funext n
  let hd : n.val ∣ (depthLevel n.val).val := witness_dvd_level n.property le_rfl
  have he := congrArg (ZMod.unitsMap hd) (h n.val)
  rwa [u.property _ _ hd,v.property _ _ hd] at he

private def commonLevels (u v : ProfiniteUnits) : Set ℕ :=
  {n | 1 ≤ n ∧ agreesAt n u v}

private theorem commonLevels_finite {u v : ProfiniteUnits} (hn : u ≠ v) :
    (commonLevels u v).Finite := by
  have he : ∃ N, ¬ agreesAt N u v := by
    by_contra! hall
    exact hn (eq_of_agreesAt u v hall)
  obtain ⟨N, hN⟩ := he
  refine (Set.finite_Iio N).subset ?_
  intro n hn'
  exact lt_of_not_ge fun h => hN (agreesAt_down h hn'.2)

private theorem lastCommonLevel_mem {u v : ProfiniteUnits} (hn : u ≠ v) :
    lastCommonLevel u v ∈ commonLevels u v :=
  (show (commonLevels u v).Nonempty from ⟨1, le_rfl, agreesAt_one u v⟩).csSup_mem
    (commonLevels_finite hn)

private theorem level_le_lastCommonLevel {n : ℕ} {u v : ProfiniteUnits} (hn : u ≠ v) (h1 : 1 ≤ n)
    (h : agreesAt n u v) : n ≤ lastCommonLevel u v :=
  le_csSup (commonLevels_finite hn).bddAbove ⟨h1,h⟩

private theorem lastCommonLevel_comm (u v : ProfiniteUnits) :
    lastCommonLevel u v = lastCommonLevel v u := by
  unfold lastCommonLevel
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, eq_comm]

private def crtScale (n : ℕ) : ℝ := (Fintype.card (G n) : ℝ)⁻¹

private theorem crtScale_pos (n : ℕ) : 0 < crtScale n := by
  unfold crtScale
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

private theorem crtScale_anti : Antitone crtScale := by
  intro m n h
  apply inv_anti₀ (by exact_mod_cast (Fintype.card_pos (α := G m)))
  exact_mod_cast Fintype.card_le_of_surjective _ (ZMod.unitsMap_surjective (level_dvd_of_le h))

private theorem crtScale_small {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ crtScale n < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (ε⁻¹)
  let n : ℕ := (2:ℕ)^(k+1)
  have hn : 0 < n := by positivity
  have hd : n ∣ witnessLevel n := witness_dvd_level hn le_rfl
  have hcard : 2^k ≤ Fintype.card (G n) := by
    have hle := Fintype.card_le_of_surjective _ (ZMod.unitsMap_surjective hd)
    rw [ZMod.card_units_eq_totient] at hle
    simpa [n,Nat.totient_prime_pow_succ Nat.prime_two] using hle
  have hk₂ : k ≤ 2^k := by
    have hh := k.lt_two_pow_self
    omega
  refine ⟨n,hn,?_⟩
  have hb : ε⁻¹ < (Fintype.card (G n) : ℝ) :=
    hk.trans_le (by exact_mod_cast hk₂.trans hcard)
  have hi := inv_lt_inv₀ (lt_trans (inv_pos.mpr hε) hb) (inv_pos.mpr hε)
  simpa [crtScale] using hi.mpr hb

private theorem crtDist_eq_scale {u v : ProfiniteUnits} (hn : u ≠ v) :
    crtDist u v = crtScale (lastCommonLevel u v) := by simp [crtDist,crtScale,hn]

private theorem crtDist_nonneg (u v : ProfiniteUnits) : 0 ≤ crtDist u v := by
  by_cases h : u = v
  · simp [crtDist,h]
  · rw [crtDist_eq_scale h]
    exact (crtScale_pos _).le

private theorem crtDist_eq_zero_imp {u v : ProfiniteUnits} (h : crtDist u v = 0) : u = v := by
  by_contra! hn
  rw [crtDist_eq_scale hn] at h
  exact (crtScale_pos _).ne' h

private theorem crtDist_sym (u v : ProfiniteUnits) : crtDist u v = crtDist v u := by
  rw [crtDist,crtDist]
  by_cases h : u = v
  · simp [h]
  · simp [h,Ne.symm h,lastCommonLevel_comm u v]

private theorem crtDist_le_of_agreesAt {n : ℕ} {u v : ProfiniteUnits} (hn : 1 ≤ n)
    (he : agreesAt n u v) : crtDist u v ≤ crtScale n := by
  by_cases h : u = v
  · simp [crtDist,h,(crtScale_pos n).le]
  · rw [crtDist_eq_scale h]
    exact crtScale_anti (level_le_lastCommonLevel h hn he)

private theorem agreesAt_of_crtDist_lt {n : ℕ} {u v : ProfiniteUnits} (h : crtDist u v < crtScale n) :
    agreesAt n u v := by
  by_cases he : u = v
  · simp [agreesAt,he]
  · rw [crtDist_eq_scale he] at h
    have hn : n ≤ lastCommonLevel u v := by
      by_contra! hlt
      exact h.not_ge (crtScale_anti hlt.le)
    exact agreesAt_down hn (lastCommonLevel_mem he).2

/-- The strong triangle inequality for the manuscript's specific last-common-level distance. -/
theorem crtDist_ultrametric (u v w : ProfiniteUnits) :
    crtDist u w ≤ max (crtDist u v) (crtDist v w) := by
  by_cases h₁ : u = v
  · rw [h₁]
    exact le_max_right _ _
  by_cases h₂ : v = w
  · rw [← h₂]
    exact le_max_left _ _
  have huv : 1 ≤ lastCommonLevel u v ∧ agreesAt (lastCommonLevel u v) u v :=
    lastCommonLevel_mem h₁
  have hvw : 1 ≤ lastCommonLevel v w ∧ agreesAt (lastCommonLevel v w) v w :=
    lastCommonLevel_mem h₂
  rcases le_total (lastCommonLevel u v) (lastCommonLevel v w) with h | h
  · have hw : agreesAt (lastCommonLevel u v) v w := agreesAt_down h hvw.2
    have hh : agreesAt (lastCommonLevel u v) u w := Eq.trans huv.2 hw
    exact (crtDist_le_of_agreesAt huv.1 hh).trans
      ((crtDist_eq_scale h₁).ge.trans (le_max_left _ _))
  · have hu : agreesAt (lastCommonLevel v w) u v := agreesAt_down h huv.2
    have hh : agreesAt (lastCommonLevel v w) u w := Eq.trans hu hvw.2
    exact (crtDist_le_of_agreesAt hvw.1 hh).trans
      ((crtDist_eq_scale h₂).ge.trans (le_max_right _ _))

private def levelCylinder (n : ℕ) (x : G n) : Set ProfiniteUnits :=
  {u | u.val (depthLevel n) = x}

private theorem levelCylinder_open (n : ℕ) (x : G n) : IsOpen (levelCylinder n x) := by
  let d := depthLevel n
  letI : TopologicalSpace (UnitAt d) := unitAtTopology d
  letI : DiscreteTopology (UnitAt d) := ⟨rfl⟩
  have hc : Continuous (fun u : ProfiniteUnits => u.val d) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isOpen_discrete ({x} : Set (UnitAt d))).preimage hc

private theorem crtDist_compatible (s : Set ProfiniteUnits) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, crtDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨m,_,hm⟩ := cylinder_basis id ⟨rfl⟩ s hs x hx
    let n := m.val
    let hd : m.val ∣ (depthLevel n).val := witness_dvd_level m.property le_rfl
    refine ⟨crtScale n,crtScale_pos n,?_⟩
    intro y hy
    have he := congrArg (ZMod.unitsMap hd) (agreesAt_of_crtDist_lt hy)
    rw [x.property _ _ hd,y.property _ _ hd] at he
    exact hm y he.symm
  · intro hs
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨ε,hε,he⟩ := hs x hx
    obtain ⟨n,hn,hr⟩ := crtScale_small hε
    have hO := levelCylinder_open n (x.val (depthLevel n))
    have hN := hO.mem_nhds (show x ∈ levelCylinder n (x.val (depthLevel n)) from rfl)
    refine Filter.mem_of_superset hN ?_
    intro y hy
    exact he y ((crtDist_le_of_agreesAt hn hy.symm).trans_lt hr)

/-- The CRT ultrametric with the exact distance and the inherited profinite topology. -/
@[instance_reducible]
def crtMetric : MetricSpace ProfiniteUnits :=
  MetricSpace.ofDistTopology crtDist (fun _ => by simp [crtDist]) crtDist_sym
    (fun u v w => (crtDist_ultrametric u v w).trans (max_le
      (le_add_of_nonneg_right (crtDist_nonneg v w)) (le_add_of_nonneg_left (crtDist_nonneg u v))))
    crtDist_compatible (fun _ _ h => crtDist_eq_zero_imp h)

theorem crt_metric_exact :
    crtMetric.toPseudoMetricSpace.toDist.dist = crtDist ∧
      crtMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace ProfiniteUnits) := ⟨rfl,rfl⟩

def crtERadius (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (crtScale n)

theorem crtERadius_pos (n : ℕ) : 0 < crtERadius n :=
  ENNReal.ofReal_pos.mpr (crtScale_pos n)

theorem crtERadius_eq_card (n : ℕ) : crtERadius n = (Fintype.card (G n) : ℝ≥0∞)⁻¹ := by
  unfold crtERadius crtScale
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast (Fintype.card_pos (α := G n)))]
  simp

theorem crtERadius_tendsto : Tendsto crtERadius atTop (𝓝 0) := by
  apply (ENNReal.tendsto_atTop_zero_iff_le_of_antitone
    (fun _ _ h => ENNReal.ofReal_le_ofReal (crtScale_anti h))).mpr
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨1, by simp [he]⟩
  obtain ⟨n,_,hn⟩ := crtScale_small (ENNReal.toReal_pos hε.ne' he)
  refine ⟨n,?_⟩
  change ENNReal.ofReal (crtScale n) ≤ ε
  rw [← ENNReal.ofReal_toReal he]
  exact ENNReal.ofReal_le_ofReal hn.le

theorem crtCylinder_ediam_le {n : ℕ} (hn : 1 ≤ n) (x : G n) :
    letI : MetricSpace ProfiniteUnits := crtMetric
    Metric.ediam (levelCylinder n x) ≤ crtERadius n := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  apply Metric.ediam_le
  intro u hu v hv
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (crtDist_le_of_agreesAt hn (hu.trans hv.symm))

private theorem cylinder_cover (n : ℕ) : (⋃ x : G n, levelCylinder n x) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  exact ⟨u.val (depthLevel n),rfl⟩

/-- The actual CRT model has one-dimensional Hausdorff measure at most one;
the level covers use exactly as many sets as there are residue classes. -/
theorem crtAmbient_hausdorff_one_le :
    letI : MetricSpace ProfiniteUnits := crtMetric
    μH[1] (Set.univ : Set ProfiniteUnits) ≤ 1 := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  refine (Measure.hausdorffMeasure_le_liminf_sum 1 _ crtERadius crtERadius_tendsto levelCylinder
    ?_ ?_).trans ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact crtCylinder_ediam_le hn
  · exact Eventually.of_forall (fun n => (cylinder_cover n).ge)
  · refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    have hup : ∀ᶠ n in atTop, (∑ x : G n, Metric.ediam (levelCylinder n x) ^ (1 : ℝ)) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [ENNReal.rpow_one]
      calc
        _ ≤ ∑ x : G n, crtERadius n := Finset.sum_le_sum (fun x _ => crtCylinder_ediam_le hn x)
        _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, crtERadius_eq_card]
          exact ENNReal.mul_inv_cancel (by positivity) (by simp)
    obtain ⟨n,hn,hup⟩ := (hb.and hup).exists
    exact hn.trans hup

private theorem allCylinder_measure (μ : Measure ProfiniteUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val n) μ) (m : PosLevel) (x : UnitAt m) :
    μ {u | u.val m = x} = (Fintype.card (UnitAt m) : ℝ≥0∞)⁻¹ := by
  let f : ProfiniteUnits → UnitAt m := fun u => u.val m
  have hr : Set.range f = Set.univ := Set.range_eq_univ.mpr (evaluation_surjective m)
  have h := hμ.2 m x
  change μ {u | u.val m = x} =
    (if x ∈ Set.range f then ((Set.range f).toFinset.card : ℝ≥0∞)⁻¹ else 0) at h
  rw [hr] at h
  simpa only [Set.mem_univ,ite_true,Set.toFinset_univ,Finset.card_univ] using h

theorem crtCylinder_measure (μ : Measure ProfiniteUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val n) μ) (n : ℕ) (x : G n) :
    μ (levelCylinder n x) = crtERadius n := by
  rw [crtERadius_eq_card]
  exact allCylinder_measure μ hμ (depthLevel n) x

private theorem close_in_cylinder {s : Set ProfiniteUnits} (hs : s.Nonempty) {r : ℝ≥0∞}
    (hr : 0 < r) (hd : letI : MetricSpace ProfiniteUnits := crtMetric; Metric.ediam s ≤ r) :
    ∃ n x, 1 ≤ n ∧ crtERadius n ≤ r ∧ s ⊆ levelCylinder n x := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  have hex : ∃ n, 1 ≤ n ∧ crtERadius n ≤ r := by
    obtain ⟨n,hn⟩ := (ENNReal.tendsto_atTop_zero.mp crtERadius_tendsto) r hr
    exact ⟨max n 1,le_max_right _ _,hn _ (le_max_left _ _)⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  obtain ⟨u,hu⟩ := hs
  refine ⟨n,u.val (depthLevel n),hn.1,hn.2,?_⟩
  intro v hv
  have hdist := (Metric.edist_le_ediam_of_mem hu hv).trans hd
  change agreesAt n v u
  by_cases h : u = v
  · simp [agreesAt,h]
  have hl := (lastCommonLevel_mem h).1
  have hd' : crtERadius (lastCommonLevel u v) ≤ r := by
    rwa [edist_dist, show dist u v = crtDist u v from rfl,crtDist_eq_scale h] at hdist
  have hn' : n ≤ lastCommonLevel u v := Nat.find_min' hex ⟨hl,hd'⟩
  exact (agreesAt_down hn' (lastCommonLevel_mem h).2).symm

/-- Frostman domination with constant one for uniform Haar on the full group. -/
theorem crtHaar_measure_le_ediam (μ : Measure ProfiniteUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val n) μ) (s : Set ProfiniteUnits) :
    letI : MetricSpace ProfiniteUnits := crtMetric
    μ s ≤ Metric.ediam s := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  by_cases hs : s.Nonempty
  · by_cases hzero : Metric.ediam s = 0
    · rw [hzero]
      apply le_of_forall_gt_imp_ge_of_dense
      intro r hr
      obtain ⟨n,x,_,hn,hsub⟩ := close_in_cylinder hs hr (by rw [hzero]; exact zero_le)
      exact (measure_mono hsub).trans ((crtCylinder_measure μ hμ n x).le.trans hn)
    · obtain ⟨n,x,_,hn,hsub⟩ := close_in_cylinder hs (bot_lt_iff_ne_bot.mpr hzero) le_rfl
      exact (measure_mono hsub).trans ((crtCylinder_measure μ hμ n x).le.trans hn)
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

theorem crtAmbient_dimH :
    letI : MetricSpace ProfiniteUnits := crtMetric
    dimH (Set.univ : Set ProfiniteUnits) = 1 := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  obtain ⟨⟨μ,hμ⟩,_⟩ := uniform_haar_exists
  letI : IsProbabilityMeasure μ := hμ.1
  have hle : μ ≤ μH[1] :=
    Measure.le_hausdorffMeasure 1 μ 1 zero_lt_one
      (fun s _ => by simpa using crtHaar_measure_le_ediam μ hμ s)
  have hx : μH[1] (Set.univ : Set ProfiniteUnits) = 1 :=
    le_antisymm crtAmbient_hausdorff_one_le (by simpa using hle Set.univ)
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top (d := 1) (by simp [hx]) (by simp [hx])


/-- The progression subgroup with the same restricted CRT distance has full
ambient dimension. The finite modulus constraint contains a level-840
cylinder of positive mass for unrestricted Haar. -/
theorem crtProgression_dimH :
    letI : MetricSpace ProfiniteUnits := crtMetric
    dimH (Set.univ : Set ProgressionUnits) = 1 := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  let P : Set ProfiniteUnits := {u | u.val level840 = 1}
  have hIso : Isometry (Subtype.val : ProgressionUnits → ProfiniteUnits) :=
    fun _ _ => rfl
  have hIm : (Subtype.val : ProgressionUnits → ProfiniteUnits) '' Set.univ = P := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro h
      exact ⟨⟨x,h⟩,Set.mem_univ _,rfl⟩
  rw [← hIso.dimH_image, hIm]
  refine le_antisymm ((dimH_mono (Set.subset_univ P)).trans_eq crtAmbient_dimH) ?_
  obtain ⟨⟨μ,hμ⟩,_⟩ := uniform_haar_exists
  have hle : μ ≤ μH[1] :=
    Measure.le_hausdorffMeasure 1 μ 1 zero_lt_one
      (fun s _ => by simpa using crtHaar_measure_le_ediam μ hμ s)
  have hsub' (n : ℕ) (hn : 840 ≤ n) : levelCylinder n 1 ⊆ P := by
    intro u hu
    let hd : level840.val ∣ (depthLevel n).val := witness_dvd_level (by decide) hn
    change u.val (depthLevel n) = (1 : UnitAt (depthLevel n)) at hu
    have he : ZMod.unitsMap hd (u.val (depthLevel n)) =
        ZMod.unitsMap hd (1 : UnitAt (depthLevel n)) := congrArg (ZMod.unitsMap hd) hu
    change u.val level840 = 1
    rwa [u.property level840 (depthLevel n) hd,map_one] at he
  have hpos : 0 < μ P := (crtERadius_pos 840).trans_le <|
    (crtCylinder_measure μ hμ 840 1).ge.trans (measure_mono (hsub' 840 le_rfl))
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := 1) ((hpos.trans_le (hle P)).ne')


/-- A cylinder Frostman criterion for the exact CRT metric. A construction of
a measure with positive mass on K and a uniform bound at *all* levels
immediately yields the corresponding Hausdorff dimension lower bound. -/
theorem crt_dimH_ge_of_cylinder_bound (μ : Measure ProfiniteUnits)
    (K : Set ProfiniteUnits) (hK : μ K ≠ 0) {d : ℝ≥0} (hd : 0 < d)
    {C : ℝ≥0∞} (hC : C ≠ 0) (hC' : C ≠ ⊤)
    (hμ : ∀ n ≥ 1, ∀ x : G n, μ (levelCylinder n x) ≤ C * crtERadius n ^ (d : ℝ)) :
    letI : MetricSpace ProfiniteUnits := crtMetric
    (d : ℝ≥0∞) ≤ dimH K := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  let ν : Measure ProfiniteUnits := C⁻¹ • μ
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have hν (n : ℕ) (hn : 1 ≤ n) (x : G n) : ν (levelCylinder n x) ≤ crtERadius n ^ (d:ℝ) := by
    change (C⁻¹ • μ : Measure ProfiniteUnits) (levelCylinder n x) ≤ _
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ C⁻¹ * (C * crtERadius n ^ (d:ℝ)) := by gcongr; exact hμ n hn x
      _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel hC hC',one_mul]
  have hdia (s : Set ProfiniteUnits) : ν s ≤ Metric.ediam s ^ (d : ℝ) := by
    by_cases hs : s.Nonempty
    · have hbound (r : ℝ≥0∞) (hr : 0 < r) (hδ : Metric.ediam s ≤ r) :
          ν s ≤ r ^ (d:ℝ) := by
        obtain ⟨n,x,hn,hρ,hsub⟩ := close_in_cylinder hs hr hδ
        exact (measure_mono hsub).trans ((hν n hn x).trans (ENNReal.rpow_le_rpow hρ hD.le))
      by_cases hzero : Metric.ediam s = 0
      · rw [hzero, ENNReal.zero_rpow_of_pos hD]
        apply le_of_forall_gt_imp_ge_of_dense
        intro ε hε
        let r := ε ^ ((d:ℝ)⁻¹)
        have hr : 0 < r := ENNReal.rpow_pos_of_nonneg hε (inv_nonneg.mpr hD.le)
        have hle : Metric.ediam s ≤ r := hzero.symm ▸ zero_le
        simpa [r,ENNReal.rpow_inv_rpow hD.ne'] using hbound r hr hle
      · exact hbound _ (bot_lt_iff_ne_bot.mpr hzero) le_rfl
    · simp [Set.not_nonempty_iff_eq_empty.mp hs]
  have hm : ν ≤ μH[(d : ℝ)] := Measure.le_hausdorffMeasure _ ν 1 zero_lt_one (fun s _ => hdia s)
  have hnonzero : ν K ≠ 0 := by
    change (C⁻¹ • μ : Measure ProfiniteUnits) K ≠ 0
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hC') hK
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := d) (ne_of_gt ((pos_iff_ne_zero.mpr hnonzero).trans_le (hm K)))

/-- Square rather than identity constraints suffice on all prime coordinates.
The possibly vanishing (p)-coordinate is excluded by the witness equation
itself, without imposing a condition on its lifts. -/
theorem no_twisted_witness_of_local_squares (u : ProfiniteUnits) (p B : ℕ)
    (h : ∀ q : ℕ, ∀ hq : q.Prime, q ≤ B → q ≠ p →
      ∃ x : UnitAt ⟨q,hq.pos⟩, x.val^2 = (u.val ⟨q,hq.pos⟩).val*(p : ZMod q)) :
    ∀ R ≤ B, ¬ twistedWitness u p R := by
  rintro R hRB ⟨a,b,t,ha,hb,ht,hR,hRpos,hw⟩
  letI : NeZero R := ⟨hRpos.ne'⟩
  let r : PosLevel := ⟨R,hRpos⟩
  let w : ℕ := ((u.val r).val*(p : ZMod R)).val
  have hd : R ∣ w*t+a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    dsimp [w]
    rwa [ZMod.natCast_zmod_val]
  have hs (q : ℕ) (hqR : q ∣ R) (hq : q.Prime) :
      ∃ x : ℤ, IsCoprime x (q : ℤ) ∧ (q : ℤ) ∣ (w : ℤ)-x^2 := by
    letI : NeZero q := ⟨hq.ne_zero⟩
    let q₀ : PosLevel := ⟨q,hq.pos⟩
    have he := congrArg (ZMod.castHom hqR (ZMod q))
      (ZMod.natCast_zmod_val ((u.val r).val*(p : ZMod R)))
    simp only [map_natCast, map_mul] at he
    change (w : ZMod q) = ZMod.castHom hqR (ZMod q) (u.val r).val * (p : ZMod q) at he
    rw [reduce_unit u q₀ r hqR] at he
    by_cases hp : q = p
    · have hz : (w : ZMod q) = 0 := by rw [he, ← hp, ZMod.natCast_self, mul_zero]
      have hg := (ZMod.natCast_eq_zero_iff _ _).mpr (hqR.trans hd)
      push_cast at hg
      rw [hz, zero_mul, zero_add] at hg
      have hdA := (ZMod.natCast_eq_zero_iff _ _).mp hg
      have hdP : q ∣ 4*a*b*t := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdA 4) b).mul_right _
      rw [← hR] at hdP
      exact False.elim (hq.not_dvd_one ((Nat.dvd_add_iff_right hqR).mpr hdP))
    · have hqB : q ≤ B := (Nat.le_of_dvd hRpos hqR).trans hRB
      obtain ⟨c,hc⟩ := h q hq hqB hp
      let c₀ : ℕ := c.val.val
      have hcu : c₀.Coprime q := ZMod.val_coe_unit_coprime c
      have hcv : (c₀ : ZMod q) = c.val := ZMod.natCast_zmod_val _
      have hsq : (w : ZMod q) = ((c₀ : ℕ) : ZMod q)^2 := he.trans (by rw [hcv,hc])
      refine ⟨(c₀ : ℤ),Nat.isCoprime_iff_coprime.mpr hcu,?_⟩
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub ((c₀ : ℤ)^2) w q).mp (by exact_mod_cast hsq.symm)
  exact jacobi_obstruction_proved.2 R w hs ⟨a,b,t,ha,hb,ht,hR,by exact_mod_cast hd⟩

#print axioms crtDist_ultrametric
#print axioms crt_metric_exact
#print axioms crtAmbient_dimH
#print axioms crtProgression_dimH
#print axioms crt_dimH_ge_of_cylinder_bound
#print axioms no_twisted_witness_of_local_squares
end
end QuarterBarrier.Manuscript
