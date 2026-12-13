import QuarterBarrier.Manuscript.Model
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.GDelta.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev PosLevel := {n : ℕ // 0 < n}

instance (n : PosLevel) : NeZero n.val := ⟨n.property.ne'⟩

abbrev UnitAt (n : PosLevel) := (ZMod n.val)ˣ

instance unitAtTopology (n : PosLevel) : TopologicalSpace (UnitAt n) := ⊥

def Compatible (u : ∀ n : PosLevel, UnitAt n) : Prop :=
  ∀ (m n : PosLevel) (h : m.val ∣ n.val), ZMod.unitsMap h (u n) = u m

abbrev ProfiniteUnits := {u : ∀ n : PosLevel, UnitAt n // Compatible u}

def level840 : PosLevel := ⟨840, by decide⟩

abbrev ProgressionUnits := {u : ProfiniteUnits // u.val level840 = 1}

instance : MeasurableSpace ProfiniteUnits := borel _
instance : MeasurableSpace ProgressionUnits := borel _

/-- The normalized Haar law, described by its finite cylinder probabilities.
For the restricted group the image omits residues not compatible with 1 mod 840. -/
def UniformCylinderLaw {U : Type*} [MeasurableSpace U]
    (proj : ∀ n : PosLevel, U → UnitAt n) (μ : Measure U) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (n : PosLevel) (x : UnitAt n),
    μ {u | proj n u = x} =
      if x ∈ Set.range (proj n) then ((Set.range (proj n)).toFinset.card : ℝ≥0∞)⁻¹ else 0

def twistedWitness (u : ProfiniteUnits) (p R : ℕ) : Prop :=
  ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ R+1 = 4*a*b*t ∧
    ∃ hR : 0 < R, (u.val ⟨R,hR⟩).val * (p : ZMod R) * (t : ZMod R) + (a : ZMod R) = 0

def twistedDepth (u : ProfiniteUnits) (p : ℕ) : WithTop ℕ :=
  sInf {R | ∃ n : ℕ, R = (n : WithTop ℕ) ∧ twistedWitness u p n}

def normalizedDepth (u : ProfiniteUnits) (p : ℕ) : EReal :=
  match twistedDepth u p with
  | ⊤ => ⊤
  | (R : ℕ) => ((Real.log (Real.log R) / Real.log (Real.log p) : ℝ) : EReal)

def primesTowardsInfinity (progression : Bool) : Filter ℕ :=
  atTop ⊓ Filter.principal {p | p.Prime ∧ (progression = true → p % 840 = 1)}

def critical (u : ProfiniteUnits) (progression : Bool) : EReal :=
  Filter.limsup (normalizedDepth u) (primesTowardsInfinity progression)

def MetricCriticalExponent : Prop :=
  (∃ ν : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) ν) ∧
  (∃ ν : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) ν) ∧
  (∀ ν : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) ν →
    ∀ᵐ u ∂ν, critical u false ≤ ((1/3 : ℝ) : EReal)) ∧
  (∀ ν : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) ν →
    ∀ᵐ u ∂ν, critical u.val true ≤ ((1/3 : ℝ) : EReal)) ∧
  (DirichletGRH →
    (∀ ν : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) ν →
      ∀ᵐ u ∂ν, critical u false = ((1/3 : ℝ) : EReal)) ∧
    (∀ ν : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) ν →
      ∀ᵐ u ∂ν, critical u.val true = ((1/3 : ℝ) : EReal)))

def TopologicalContrast : Prop :=
  (∃ S : Set ProfiniteUnits, Dense S ∧ IsGδ S ∧ ∀ u ∈ S, critical u false = ⊤) ∧
  (∃ S : Set ProgressionUnits, Dense S ∧ IsGδ S ∧ ∀ u ∈ S, critical u.val true = ⊤)

def UntwistedCriticalExponent : Prop := DirichletGRH →
  critical ⟨fun _ => 1, by intro m n h; exact map_one (ZMod.unitsMap h)⟩ true =
    ((1/3 : ℝ) : EReal)

end
end QuarterBarrier.Manuscript
