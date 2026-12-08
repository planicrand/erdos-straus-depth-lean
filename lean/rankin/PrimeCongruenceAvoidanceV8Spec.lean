import ESCDepthStretched_v7

/-! Statement-only module; this isolates the CRT producer audit from the
analytic proofs in the V8 main composition file. -/
open scoped BigOperators
noncomputable section
namespace PrimeCongruenceAvoidanceV8
open ESCDepthStretched ESCDepthMain
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Family := (R : ℕ) → Finset (ZMod R)

def Avoids (W : Family) (B p : ℕ) : Prop :=
  ∀ R : ℕ, 2 ≤ R → R ≤ B → (p : ZMod R) ∉ W R

def goodPrimes (W : Family) (B X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X/2) X).filter (fun p => p.Prime ∧ Avoids W B p)

/-- Count only avoiding primes satisfying the retained progression predicate. -/
def goodPrimesOn (Q : ℕ → Prop) (W : Family) (B X : ℕ) : Finset ℕ :=
  (goodPrimes W B X).filter Q

theorem goodPrimesOn_true (W : Family) (B X : ℕ) :
    goodPrimesOn (fun _ => True) W B X = goodPrimes W B X := by
  ext p
  simp [goodPrimesOn]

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

def CountingConclusion (W : Family) (K α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (X:ℝ) * Real.exp (-C * (Real.log (X:ℝ)) ^ ((K+2)*α)) ≤
      ((goodPrimes W (ESCBudgetGrowth.bound α X) X).card:ℝ)

def CountingConclusionOn (Q : ℕ → Prop) (W : Family) (K α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (X:ℝ) * Real.exp (-C * (Real.log (X:ℝ)) ^ ((K+2)*α)) ≤
      ((goodPrimesOn Q W (ESCBudgetGrowth.bound α X) X).card:ℝ)

/-- Historical unrestricted Tal interface. Retained as a reference only;
    the width-sensitive V8 composition does not use or assume it. -/
def TalSandwich : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ (n t : ℕ) (F : CNF (Fin n × Fin t)) (H : ℝ),
    1 ≤ H → ∃ (k : ℕ) (P : FourierPoly (Fin n × Fin t)),
      (k:ℝ) ≤ T * Real.log ((F.length:ℝ)+2) *
        (Real.log ((F.length:ℝ)+2) + 10*H) ∧
      P.degreeLE k ∧ (∀ b, P.eval b ≤ cnfValue F b) ∧
      expect uniform (fun b => cnfValue F b-P.eval b) ≤ Real.exp (-10*H) ∧
      (∀ S ∈ P.support, |P.coeff S| ≤ 2)

/-- General finite CRT/encoding interface. The acceptance identity concerns
one residue tuple, not a lower bound for the number of primes. -/
structure GeneralEncoding (W : Family) (B : ℕ) (H : ℝ) where
  M : ℕ
  a : ℕ
  n : ℕ
  t : ℕ
  E : ESCMoment.BlockEncoding (Fin n) (Fin t)
  F : CNF (Fin n × Fin t)
  hwidth : ∀ cl ∈ F, (cl.length:ℝ) ≤ 400*(1+Real.log (B:ℝ))^2
  hM : 0 < M
  ha : a < M
  hcop : a.Coprime M
  hd : ∀ i, E.d i ≤ B
  hc : ∀ i, M.Coprime (E.d i)
  hpairs : Pairwise (fun i j => (E.d i).Coprime (E.d j))
  hratio : ∀ b, ESCMoment.model E b ≤ 2*uniform b
  hsurv : Real.exp (-4*H) ≤ expect (ESCMoment.model E) (cnfValue F)
  haccept : ∀ p : ℕ, p % M = a → (∀ i, p.Coprime (E.d i)) →
    expect (ESCMoment.liftWeight E p) (cnfValue F) = (if Avoids W B p then 1 else 0)

/-- The genuinely missing generalization of v7's CRT and balanced encoder.
No information about prime counts or GRH is assumed here. -/
def GeneralCRTProducer : Prop :=
  ∀ (W : Family) (c K : ℝ), 2 < c → 0 ≤ K → JacobiBarrier W → DensityBound W c K →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B → ∃ (H : ℝ) (g : GeneralEncoding W B H),
      1 ≤ H ∧ H ≤ A*(1+Real.log (B:ℝ))^K ∧
      Real.log (g.M:ℝ) ≤ A*(1+Real.log (B:ℝ))^(K+2) ∧
      Real.log ((g.F.length:ℝ)+2) ≤ A*(1+Real.log (B:ℝ))^2 ∧
      Real.log (((g.n*g.t:ℕ):ℝ)+1) ≤ A*(1+Real.log (B:ℝ))

/-- The CRT progression is entirely contained in the target set. -/
def GeneralCRTProducerOn (Q : ℕ → Prop) : Prop :=
  ∀ (W : Family) (c K : ℝ), 2 < c → 0 ≤ K → JacobiBarrier W → DensityBound W c K →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B → ∃ (H : ℝ) (g : GeneralEncoding W B H),
      1 ≤ H ∧ H ≤ A*(1+Real.log (B:ℝ))^K ∧
      Real.log (g.M:ℝ) ≤ A*(1+Real.log (B:ℝ))^(K+2) ∧
      Real.log ((g.F.length:ℝ)+2) ≤ A*(1+Real.log (B:ℝ))^2 ∧
      Real.log (((g.n*g.t:ℕ):ℝ)+1) ≤ A*(1+Real.log (B:ℝ)) ∧
      (∀ p : ℕ, p % g.M = g.a → Q p)

end PrimeCongruenceAvoidanceV8
