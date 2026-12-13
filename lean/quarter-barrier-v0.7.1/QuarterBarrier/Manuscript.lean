import QuarterBarrier.Manuscript.Sieve
import QuarterBarrier.Manuscript.Metric
import QuarterBarrier.Manuscript.Hausdorff
import QuarterBarrier.Manuscript.Approximation
import QuarterBarrier.Manuscript.Rates
import QuarterBarrier.Manuscript.Spectral
import QuarterBarrier.Manuscript.Jacobi
import QuarterBarrier.Manuscript.Bridges
import QuarterBarrier.Manuscript.ProductProof
import QuarterBarrier.Manuscript.CongruenceProof
import QuarterBarrier.Manuscript.LLLProof
import QuarterBarrier.Manuscript.RelativeProof
import QuarterBarrier.Manuscript.SpectralProof
import QuarterBarrier.Manuscript.NarrowProof
import QuarterBarrier.Manuscript.ScaleProof
import QuarterBarrier.Manuscript.RayleighProof
import QuarterBarrier.Manuscript.TopologyProof
import QuarterBarrier.Manuscript.HaarProof
import QuarterBarrier.Manuscript.CRTProof
import QuarterBarrier.Manuscript.ObstructionProof
import QuarterBarrier.Manuscript.ExceptionalSetProof
import QuarterBarrier.Manuscript.SquareClosure
import QuarterBarrier.Manuscript.DigitClosure
import QuarterBarrier.Manuscript.AdditiveClosure
import QuarterBarrier.Manuscript.NarrowAnalyticClosure
import QuarterBarrier.Manuscript.SpectralClosure
import QuarterBarrier.Manuscript.BudgetClosure
import QuarterBarrier.Manuscript.FourierCountClosure
import QuarterBarrier.Manuscript.SandwichClosure
import QuarterBarrier.Manuscript.DimensionClosure
import QuarterBarrier.Manuscript.WeightedClosure
import QuarterBarrier.Manuscript.GaussianClosure
import QuarterBarrier.Manuscript.SamplingClosure
import QuarterBarrier.Manuscript.MassClosure
import QuarterBarrier.Manuscript.EndpointClosure
import QuarterBarrier.Manuscript.PrimeInputClosure
import QuarterBarrier.Manuscript.NarrowInputClosure
import QuarterBarrier.Manuscript.TwoAdicClosure
import QuarterBarrier.Manuscript.TotientUpperClosure
import QuarterBarrier.Manuscript.LatticeSumClosure
import QuarterBarrier.Manuscript.PrimeDistributionClosure
import QuarterBarrier.Manuscript.AlphabetLiftClosure
import QuarterBarrier.Manuscript.CantorClosure
import QuarterBarrier.Manuscript.CubicClosure
import QuarterBarrier.Manuscript.WeightedFullClosure
import QuarterBarrier.Manuscript.ClassicalAPConsequences

namespace QuarterBarrier.Manuscript

/-- Once the independent mass, sharp CRT lower half and finite weighted
minorant are available, no extra Fourier or conductor input is needed
for the main obstruction and both sharp budgets. -/
theorem sharp_fourier_budgets_from_core_inputs
    (hm : UnconditionalIndependentMass)
    (hLow : ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
      Real.exp (-C*(logB B)^3) ≤ mass B ∧
      (∀ h : 840 ≤ B, Real.exp (-C*(logB B)^3) ≤ condMass B h))
    (hw : WeightedAlphabetMinorant) : SharpFourierBudgets :=
  sharp_budgets_from_sandwich (fourier_obstruction_from_narrow_mass hm)
    ⟨hLow,sharp_density_upper_from_narrow_mass hm⟩ (twoSided_from_weighted hw)

/-- The manuscript's 26 proof-bearing numbered items, in source order.
The conjecture has its own declaration and is not part of this type. -/
inductive Item
  | main | product | general | grhMass | uncondMass | additive | relative | jacobi
  | rough | exceptionalMoment | lll | sharp | sets | metric | category | hausdorff
  | twoSided | budgets | endpoint | rate | ratePrime | spectral | quantile | rayleigh
  | weighted | digit
  deriving DecidableEq, Repr

def items : List Item :=
  [.main,.product,.general,.grhMass,.uncondMass,.additive,.relative,.jacobi,
   .rough,.exceptionalMoment,.lll,.sharp,.sets,.metric,.category,.hausdorff,
   .twoSided,.budgets,.endpoint,.rate,.ratePrime,.spectral,.quantile,.rayleigh,
   .weighted,.digit]

def statement : Item → Prop
  | .main => FourierObstruction
  | .product => ProductDualMeasure
  | .general => GeneralCongruenceObstruction
  | .grhMass => UniformIndependentMass
  | .uncondMass => UnconditionalIndependentMass
  | .additive => AdditiveObstruction
  | .relative => RelativeObstruction
  | .jacobi => JacobiObstruction
  | .rough => RoughAffineMean
  | .exceptionalMoment => ExceptionalMoment
  | .lll => AsymmetricLLL
  | .sharp => SharpCRTExponent
  | .sets => ResidueSets
  | .metric => MetricCriticalExponent
  | .category => TopologicalContrast
  | .hausdorff => FullDimensionalExceptionalSets
  | .twoSided => TwoSidedApproximation
  | .budgets => SharpFourierBudgets
  | .endpoint => ConstantScaledQuarterRange
  | .rate => ExplicitIndependentRate
  | .ratePrime => ExplicitSubfamilyPrimeCounts
  | .spectral => ExactSpectralGaussian
  | .quantile => FixedErrorQuantiles
  | .rayleigh => ExactSquareThreshold
  | .weighted => WeightedAlphabetMinorant
  | .digit => CRTDigitCosts

/-- This is a ledger, not an assumption that any pending proposition is true. -/
def verified : Item → Bool
  | .jacobi | .product | .general | .lll | .category | .twoSided | .spectral | .quantile | .rayleigh | .weighted | .digit => true
  | _ => false

def pending : List Item := items.filter fun i => !verified i

theorem ledger_coverage : ∀ i : Item, i ∈ items := by
  intro i
  cases i <;> decide

theorem ledger_distinct : items.Nodup := by decide
theorem ledger_count : items.length = 26 := by decide
theorem pending_count : pending.length = 15 := by decide

/-- Every item marked fully verified has an actual proof of its target. -/
theorem checked (i : Item) (h : verified i = true) : statement i := by
  cases i
  all_goals try contradiction
  · exact product_dual_proved
  · exact general_congruence_proved
  · exact jacobi_obstruction_proved
  · exact asymmetric_lll_proved
  · exact topological_contrast_proved
  · exact twoSidedApproximation_proved
  · exact exact_spectral_gaussian_proved
  · exact fixed_error_quantiles_proved
  · exact exact_square_threshold_proved
  · exact weightedAlphabetMinorant_proved
  · exact crtDigitCosts_proved

#print axioms checked
#print axioms pending_count
end QuarterBarrier.Manuscript
