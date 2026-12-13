import QuarterBarrier.Main
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual Dirichlet GRH, not an axiom and not a replacement distribution estimate. -/
def DirichletGRH : Prop :=
  ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

instance (B : ℕ) : NeZero (witnessLevel B) :=
  ⟨by
    unfold witnessLevel
    apply Finset.lcm_ne_zero_iff.mpr
    intro R hR
    exact Nat.ne_of_gt (Finset.mem_Icc.mp hR).1⟩

abbrev RingResidue (B : ℕ) := ZMod (witnessLevel B)
abbrev G (B : ℕ) := (RingResidue B)ˣ
abbrev GChar (B : ℕ) := DirichletCharacter ℂ (witnessLevel B)

def H (B : ℕ) (h : 840 ≤ B) : Subgroup (G B) :=
  (ZMod.unitsMap (witness_dvd_level (by decide : 1 ≤ 840) h)).ker

noncomputable instance (B : ℕ) (h : 840 ≤ B) : Fintype (H B h) :=
  Fintype.ofFinite _

def weight {X : Type*} [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

def avg {X : Type*} [Fintype X] (f : X → ℝ) := integral weight f

def witnessAt (R : ℕ) (x : ℤ) : Prop :=
  ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ R + 1 = 4*a*b*t ∧ (R : ℤ) ∣ x*t+a

def witnessClasses (R : ℕ) : Finset ℕ :=
  (Finset.range R).filter fun x => witnessAt R x

def avoidance (B : ℕ) (x : RingResidue B) : ℝ :=
  if TypeIIWitness B x.val then 0 else 1

def addAvoidance (B : ℕ) (x : RingResidue B) : ℝ :=
  if IsUnit x then avoidance B x else 0

def F (B : ℕ) (progression : Bool) (x : G B) : ℝ :=
  if progression = true ∧ (x.val.val % 840 ≠ 1) then 0 else avoidance B x.val

def mass (B : ℕ) := avg (F B false)

def condMass (B : ℕ) (h : 840 ≤ B) := avg (fun x : H B h => F B false x.val)

def logB (B : ℕ) : ℝ := Real.log (B : ℝ)

def coefficient (B : ℕ) (P : G B → ℝ) := unitFourier P

def addCoefficient (B : ℕ) (P : RingResidue B → ℝ) (k : RingResidue B) : ℂ :=
  (witnessLevel B : ℂ)⁻¹ * ∑ x, (P x : ℂ) * ZMod.stdAddChar (-(k*x))

def addConductor (B : ℕ) (k : RingResidue B) : ℕ :=
  witnessLevel B / Nat.gcd k.val (witnessLevel B)

def logConductor (B : ℕ) (χ : GChar B) : ℝ := Real.log (χ.conductor : ℝ)

def fourierNorm (B : ℕ) (P : G B → ℝ) : ℝ := ∑ χ, ‖coefficient B P χ‖

def supportsCost (B : ℕ) (P : G B → ℝ) (D : ℝ) : Prop :=
  ∀ χ, coefficient B P χ ≠ 0 → logConductor B χ ≤ D

def minorant (B : ℕ) (progression : Bool) (P : G B → ℝ) : Prop :=
  (∀ x, P x ≤ F B progression x) ∧ 0 < avg P

def conductorBudget (B : ℕ) (progression : Bool) : ℝ :=
  sInf {D | ∃ P, minorant B progression P ∧ supportsCost B P D}

def normBudget (B : ℕ) (progression : Bool) : ℝ :=
  sInf {A | ∃ P, minorant B progression P ∧ fourierNorm B P / avg P = A}

def restrictedConductor (B : ℕ) (h : 840 ≤ B) (ψ : H B h →* ℂˣ) : ℕ :=
  sInf {d | ∃ χ : GChar B, χ.conductor = d ∧
    ∀ x : H B h, χ (x.val.val : RingResidue B) = (ψ x : ℂ)}

def cubeCutoff (X α : ℝ) : ℕ := ⌊Real.exp ((Real.log X) ^ α)⌋₊
def quarterCutoff (X κ : ℝ) : ℕ := ⌊Real.exp (κ * (Real.log X) ^ (1/4 : ℝ))⌋₊

def intervalPrimes (X : ℝ) (inProgression : Bool) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter fun p =>
    p.Prime ∧ X/2 < (p : ℝ) ∧ (inProgression = true → p % 840 = 1)

def primeAvoidance (B : ℕ) (progression : Bool) (p : ℕ) : ℝ :=
  if progression = true ∧ p % 840 ≠ 1 then 0 else if TypeIIWitness B p then 0 else 1

def primeMean (X : ℝ) (f : ℕ → ℝ) (inProgression : Bool := false) : ℝ :=
  (∑ p ∈ intervalPrimes X inProgression, f p) / (intervalPrimes X inProgression).card

def relativeLimit (f g : ℝ → ℝ) : Prop :=
  Tendsto (fun X => f X / g X) atTop (nhds 1)

def cubicSandwich (C c : ℝ) (B : ℕ) (x : ℝ) : Prop :=
  Real.exp (-C*(logB B)^3) ≤ x ∧ x ≤ Real.exp (-c*(logB B)^3)

end
end QuarterBarrier.Manuscript
