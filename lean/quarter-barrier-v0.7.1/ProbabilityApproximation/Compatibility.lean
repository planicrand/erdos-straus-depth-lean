import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic

open MeasureTheory
theorem MeasureTheory.Measure.isProbabilityMeasure_map {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (_hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) := inferInstance

