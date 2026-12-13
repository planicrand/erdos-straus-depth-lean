import QuarterBarrier.Manuscript

namespace QuarterBarrier.PaperV06
open QuarterBarrier.Manuscript

/-- New theorem labels in the manuscript dated 13 December 2026. -/
inductive Added
  | factorTwo | poisson | poissonDual | blockLift | metricUniform
  | weightedMass | independentConstant | fullConstant | spectralLDP
  deriving DecidableEq, Repr

inductive Entry
  | carried (i : Item)
  | added (i : Added)
  deriving DecidableEq, Repr

/-- The v0.6 source order. The untwisted conjecture is tracked separately. -/
def entries : List Entry :=
  [.added .factorTwo,.carried .main,.carried .product,.carried .general,
   .added .poisson,.added .poissonDual,.added .blockLift,.carried .grhMass,
   .carried .uncondMass,.carried .additive,.carried .relative,.carried .jacobi,
   .carried .rough,.carried .exceptionalMoment,.carried .lll,.carried .sharp,
   .carried .sets,.carried .metric,.added .metricUniform,.carried .category,
   .carried .hausdorff,.carried .twoSided,.carried .budgets,.carried .endpoint,
   .carried .rate,.carried .ratePrime,.carried .spectral,.carried .quantile,
   .carried .rayleigh,.added .weightedMass,.added .independentConstant,
   .added .fullConstant,.added .spectralLDP,.carried .weighted,.carried .digit]

def addedLabel : Added → String
  | .factorTwo => "thm:factor"
  | .poisson => "lem:poisson"
  | .poissonDual => "lem:poissondual"
  | .blockLift => "lem:blocklift"
  | .metricUniform => "thm:metricuniform"
  | .weightedMass => "lem:weightedmass"
  | .independentConstant => "thm:indconstant"
  | .fullConstant => "cor:fullconstant"
  | .spectralLDP => "thm:ldp"

def verifiedInCore : Entry → Bool
  | .carried i => verified i
  | .added .factorTwo | .added .poisson | .added .poissonDual | .added .blockLift => true
  | .added _ => false

/-- Status with the separately built and audited GRH extension. -/
def verifiedWithGRH : Entry → Bool
  | .carried .grhMass => true
  | i => verifiedInCore i

theorem entries_count : entries.length = 35 := by decide
theorem entries_nodup : entries.Nodup := by decide
theorem entries_complete (i : Entry) : i ∈ entries := by
  cases i with
  | carried o => cases o <;> decide
  | added n => cases n <;> decide

theorem verified_core_count : (entries.filter verifiedInCore).length = 15 := by decide
theorem verified_with_extension_count : (entries.filter verifiedWithGRH).length = 16 := by decide
theorem pending_with_extension_count : (entries.filter (fun i => !verifiedWithGRH i)).length = 19 := by decide

/-- The terms proved in the earlier build are retained, not assumed anew. -/
theorem carried_core (i : Item) (h : verifiedInCore (.carried i) = true) :
    statement i := checked i h

/-- The sole additional inherited theorem is supplied by the verified
GRH add-on, not by a postulate in the portable core. -/
theorem carried_extended (hw : UniformIndependentMass) (i : Item)
    (h : verifiedWithGRH (.carried i) = true) : statement i := by
  cases i <;> simp [verifiedWithGRH, verifiedInCore, verified] at h <;>
    first | exact hw | exact checked _ (by decide)

#print axioms carried_core
#print axioms carried_extended
end QuarterBarrier.PaperV06
