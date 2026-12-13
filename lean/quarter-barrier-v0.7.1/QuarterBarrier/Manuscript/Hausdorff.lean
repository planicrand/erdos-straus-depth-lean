import QuarterBarrier.Manuscript.Metric
import Mathlib.Topology.MetricSpace.HausdorffDimension

open scoped ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def depthLevel (n : ℕ) : PosLevel :=
  ⟨witnessLevel n, NeZero.pos _⟩

def lastCommonLevel (u v : ProfiniteUnits) : ℕ :=
  sSup {n : ℕ | 1 ≤ n ∧ u.val (depthLevel n) = v.val (depthLevel n)}

def crtDist (u v : ProfiniteUnits) : ℝ :=
  if u = v then 0 else ((Fintype.card (G (lastCommonLevel u v)) : ℝ))⁻¹

def beatsDepth (u : ProfiniteUnits) (g : ℕ → ℝ) (p : ℕ) : Prop :=
  match twistedDepth u p with
  | ⊤ => True
  | (R : ℕ) => g p < (R : ℝ)

def oftenBeats (u : ProfiniteUnits) (g : ℕ → ℝ) (progression : Bool) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (progression = true → p % 840 = 1) ∧ beatsDepth u g p

def FullDimensionalExceptionalSets : Prop :=
  ∃ metric : MetricSpace ProfiniteUnits,
    metric.toPseudoMetricSpace.toDist.dist = crtDist ∧
    metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ProfiniteUnits) ∧
    letI : MetricSpace ProfiniteUnits := metric
    (∀ g : ℕ → ℝ, (∀ p, p.Prime → 0 < g p) →
      dimH {u : ProfiniteUnits | oftenBeats u g false} = 1 ∧
      dimH {u : ProgressionUnits | oftenBeats u.val g true} = 1) ∧
    (let E : Set ProfiniteUnits := {u | critical u false = ⊤}
     E ∈ residual ProfiniteUnits ∧ dimH E = 1 ∧
      ∀ μ : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) μ → μ E = 0) ∧
    (let E : Set ProgressionUnits := {u | critical u.val true = ⊤}
     E ∈ residual ProgressionUnits ∧ dimH E = 1 ∧
      ∀ μ : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) μ → μ E = 0)

end
end QuarterBarrier.Manuscript
