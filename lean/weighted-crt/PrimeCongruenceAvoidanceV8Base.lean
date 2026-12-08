import ESCDepthEndpointCore
import Mathlib.Data.Nat.Totient

/-! Statement-only module; this isolates the CRT producer audit from the
analytic proofs in the V8 main composition file. -/
open scoped BigOperators
noncomputable section
namespace PrimeCongruenceAvoidanceV8
open ESCDepthMain
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Family := (R : ℕ) → Finset (ZMod R)

def Avoids (W : Family) (B p : ℕ) : Prop :=
  ∀ R : ℕ, 2 ≤ R → R ≤ B → (p : ZMod R) ∉ W R

def goodPrimes (W : Family) (B X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X/2) X).filter (fun p => p.Prime ∧ Avoids W B p)

def JacobiBarrier (W : Family) : Prop :=
  (∀ R : ℕ, 2 ≤ R → Even R → W R = ∅) ∧
  (∀ R r : ℕ, 2 ≤ R → Odd R → r < R → (r : ZMod R) ∈ W R →
    r.Coprime R ∧ jacobiSym (r:ℤ) R = -1)

def density (W : Family) (c : ℝ) (B : ℕ) : ℝ :=
  ∑ R ∈ Finset.Icc 2 B,
    c ^ R.primeFactors.card * ((W R).card:ℝ) / (R.totient:ℝ)

def DensityBound (W : Family) (c K : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ B : ℕ, 2 ≤ B →
    density W c B ≤ D * (1 + Real.log (B:ℝ)) ^ K

end PrimeCongruenceAvoidanceV8
