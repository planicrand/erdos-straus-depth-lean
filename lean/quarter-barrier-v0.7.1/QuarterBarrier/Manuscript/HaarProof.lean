import QuarterBarrier.Manuscript.TopologyProof
import Mathlib.MeasureTheory.Measure.Haar.Basic

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def compatibleGroup : Subgroup UnitProduct where
  carrier := {u | Compatible u}
  one_mem' := by intro m n h; exact map_one _
  mul_mem' := by
    intro a b ha hb m n h
    change ZMod.unitsMap h (a n*b n) = a m*b m
    rw [map_mul, ha m n h, hb m n h]
  inv_mem' := by
    intro a ha m n h
    change ZMod.unitsMap h ((a n)⁻¹) = (a m)⁻¹
    rw [map_inv, ha m n h]

instance : Group ProfiniteUnits := by
  change Group compatibleGroup
  infer_instance

def projection (n : PosLevel) : ProfiniteUnits →* UnitAt n where
  toFun u := u.val n
  map_one' := rfl
  map_mul' _ _ := rfl

def progressionGroup : Subgroup ProfiniteUnits := (projection level840).ker

instance : Group ProgressionUnits := by
  change Group progressionGroup
  infer_instance

def progProjection (n : PosLevel) : ProgressionUnits →* UnitAt n :=
  (projection n).comp progressionGroup.subtype

instance (n : PosLevel) : IsTopologicalGroup (UnitAt n) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance : IsTopologicalGroup ProfiniteUnits := by
  change IsTopologicalGroup compatibleGroup
  infer_instance

instance : IsTopologicalGroup ProgressionUnits := by
  change IsTopologicalGroup progressionGroup
  infer_instance

instance (n : PosLevel) : MeasurableSpace (UnitAt n) := borel _
instance (n : PosLevel) : BorelSpace (UnitAt n) := ⟨rfl⟩

instance : BorelSpace ProfiniteUnits := ⟨rfl⟩
instance : BorelSpace ProgressionUnits := ⟨rfl⟩

section FiniteImage

variable {U V : Type*} [Group U] [MeasurableSpace U]
  [Group V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For an invariant probability on a group, every fiber of a measurable
map onto a finite group has the exact uniform mass. -/
theorem fiber_uniform (μ : Measure U) [IsProbabilityMeasure μ] [MeasureTheory.Measure.IsMulLeftInvariant μ]
    [MeasurableMul U]
    (f : U →* V) (hf : Measurable f) (v : V) :
    μ {u | f u = v} = if v ∈ Set.range f then ((Set.range f).toFinset.card : ℝ≥0∞)⁻¹ else 0 := by
  let fiber := fun x : V => {u : U | f u = x}
  have hmeas : ∀ x, MeasurableSet (fiber x) := fun x => hf (measurableSet_singleton x)
  have hshift (x : V) (hx : x ∈ Set.range f) : μ (fiber x) = μ (fiber 1) := by
    obtain ⟨a,rfl⟩ := hx
    have he : fiber 1 = (fun u : U => a*u) ⁻¹' fiber (f a) := by
      ext u
      simp [fiber,map_mul]
    rw [he, ← Measure.map_apply (measurable_const_mul a) (hmeas _),
      MeasureTheory.Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  have hnone (x : V) (hx : x ∉ Set.range f) : fiber x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun u hu => hx ⟨u,hu⟩
  have hsum : (∑ x ∈ (Set.range f).toFinset, μ (fiber x)) = 1 := by
    have hd : (Set.range f).PairwiseDisjoint fiber := by
      intro a _ b _ hab
      exact Set.disjoint_left.mpr (fun _ ha hb => hab (ha.symm.trans hb))
    have hU : (⋃ x ∈ (Set.range f).toFinset, fiber x) = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_toFinset, Set.mem_univ, iff_true]
      exact ⟨f u,⟨u,rfl⟩,rfl⟩
    rw [← MeasureTheory.measure_biUnion_finset (fun i hi j hj hn =>
      hd (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj) hn) (fun i _ => hmeas i), hU]
    exact measure_univ
  have hC : ∑ x ∈ (Set.range f).toFinset, μ (fiber x) =
      ((Set.range f).toFinset.card : ℝ≥0∞)*μ (fiber 1) := by
    calc
      _ = ∑ _x ∈ (Set.range f).toFinset, μ (fiber 1) :=
        Finset.sum_congr rfl (fun x hx => hshift x (Set.mem_toFinset.mp hx))
      _ = _ := by simp [nsmul_eq_mul]
  have hcard : ((Set.range f).toFinset.card : ℝ≥0∞) ≠ 0 := by
    have h : (Set.range f).toFinset.Nonempty := ⟨f 1, Set.mem_toFinset.mpr ⟨1,rfl⟩⟩
    exact_mod_cast Finset.card_ne_zero.mpr h
  have hv₀ : μ (fiber 1) = ((Set.range f).toFinset.card : ℝ≥0∞)⁻¹ := by
    rw [hC] at hsum
    have hh := congrArg (fun z : ℝ≥0∞ => ((Set.range f).toFinset.card : ℝ≥0∞)⁻¹*z) hsum
    have hfinite : ((Set.range f).toFinset.card : ℝ≥0∞) ≠ ⊤ := by simp
    change _⁻¹ * (((Set.range f).toFinset.card : ℝ≥0∞) * μ (fiber 1)) = _ at hh
    rw [← mul_assoc, ENNReal.inv_mul_cancel hcard hfinite, one_mul, mul_one] at hh
    exact hh
  change μ (fiber v) = _
  split_ifs with hv
  · exact (hshift v hv).trans hv₀
  · rw [hnone v hv, measure_empty]

end FiniteImage

def compactHaar (U : Type*) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [T2Space U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] : Measure U :=
  MeasureTheory.Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

instance (U : Type*) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [T2Space U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    IsProbabilityMeasure (compactHaar U) :=
  ⟨MeasureTheory.Measure.haarMeasure_self⟩

instance (U : Type*) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [T2Space U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    MeasureTheory.Measure.IsMulLeftInvariant (compactHaar U) := by
  unfold compactHaar
  infer_instance

theorem uniform_haar_exists :
    (∃ ν : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) ν) ∧
    (∃ ν : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) ν) := by
  constructor
  · refine ⟨compactHaar ProfiniteUnits, inferInstance,?_⟩
    intro n v
    change (compactHaar ProfiniteUnits) {u | projection n u = v} = _
    exact fiber_uniform _ (projection n) ((continuous_apply n).comp continuous_subtype_val).measurable v
  · refine ⟨compactHaar ProgressionUnits,inferInstance,?_⟩
    intro n v
    change (compactHaar ProgressionUnits) {u | progProjection n u = v} = _
    exact fiber_uniform _ (progProjection n)
      (((continuous_apply n).comp continuous_subtype_val).comp continuous_subtype_val).measurable v

#print axioms uniform_haar_exists
end
end QuarterBarrier.Manuscript
