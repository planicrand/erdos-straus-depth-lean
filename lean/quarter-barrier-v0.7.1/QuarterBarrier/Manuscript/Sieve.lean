import QuarterBarrier.Manuscript.Finite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def omega (n : ℕ) := n.primeFactors.card
def tau (n : ℕ) := n.divisors.card

def affineValue (A : ℕ) (D : ℤ) (v : ℕ) : ℤ := A*v+D

def rough (y n : ℕ) : Prop := ∀ p ∈ n.primeFactors, y < p

def aWeight (c : ℝ) (r : ℕ) : ℝ := c^omega r / r.totient

def roughWeight (c : ℝ) (r : ℕ) : ℝ := aWeight c r * r

def RoughAffineMean : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
  ∀ (c : ℝ) (A U : ℕ) (D : ℤ), 1 ≤ c → c ≤ 2 → 0 < A → 4 ≤ U →
    IsCoprime (A : ℤ) D → (∀ v < U, 1 ≤ affineValue A D v ∧ affineValue A D v ≤ (U : ℤ)^6) →
    let f := fun v => roughWeight c (affineValue A D v).toNat
    let scale := (U : ℝ)*(1+logB U)^(c-1)
    (∑ v ∈ Finset.range U, f v) ≤ C*scale ∧
    ∀ y : ℕ, 3 ≤ y → K*logB y*(1+Real.log (logB y)) ≤ logB U →
      (∑ v ∈ (Finset.range U).filter (fun v => rough y (affineValue A D v).toNat), f v) ≤
      C*scale*∏ p ∈ (Finset.range (y+1)).filter (fun p => p.Prime ∧ ¬p ∣ A), (1-(p : ℝ)⁻¹)

def smoothPart (y R : ℕ) : ℕ := ∏ p ∈ R.primeFactors.filter (· ≤ y), p^(R.factorization p)
def roughPart (y R : ℕ) : ℕ := R / smoothPart y R

def fixedSquareClasses (M y : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun z => z.Coprime M ∧ z % 840 = 1 ∧
    ∀ p : ℕ, p.Prime → Odd p → p ≤ y → ∃ u : ℕ, u.Coprime p ∧ z ≡ u^2 [MOD p]

def finiteAvg {X : Type*} (S : Finset X) (f : X → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

def kernel (d : ℕ) : ℝ := 840*(2 : ℝ)^omega d / d.totient
def kernelMass (M j : ℕ) : ℝ := ∑ d ∈ M.divisors, kernel d*(tau d : ℝ)^j

def divMomentWeight (j R : ℕ) : ℝ := (tau R : ℝ)^(j+5)*((witnessClasses R).card : ℝ)^j

/-- The six bounds and two envelope implications of the unnamed lemma in §4.
Constants and exponents are kept outside the B,y,c and residue-subfamily quantifiers. -/
def ExceptionalMoment : Prop :=
  ∀ j : ℕ, j = 1 ∨ j = 6 →
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧
  ∀ (B y : ℕ) (c : ℝ), 3 ≤ y → y ≤ B → 1 ≤ c → c ≤ 2 →
    let M := smoothPart y (witnessLevel B)
    840 ∣ M →
    kernelMass M j ≤ C*(1+logB y)^K ∧
    (∀ (H₀ q s : ℕ), 2 ≤ H₀ → H₀ ≤ B → (q = 1 ∨ (q.Prime ∧ y < q)) →
      (∑ R ∈ (Finset.Icc 2 H₀).filter (fun R => smoothPart y R = s ∧ q ∣ roughPart y R),
        aWeight c (roughPart y R)) ≤ C*(q : ℝ)⁻¹*(1+logB H₀)^K) ∧
    (∀ (I : Finset ℕ) (V : ℕ → Finset ℕ),
      I ⊆ Finset.Icc 2 B → (∀ R ∈ I, V R ⊆ witnessClasses R) →
      let g := fun R => aWeight c (roughPart y R)
      let X := fun R z => g R * ((V R).filter (fun w => w ≡ z [MOD smoothPart y R])).card
      let rhs := ∑ d ∈ M.divisors, kernel d *
        (∑ R ∈ I.filter (fun R => smoothPart y R ∣ d), g R * (V R).card)^j
      let jterm := ∑ R ∈ I, (4 : ℝ)^omega (smoothPart y R) *
        (tau (smoothPart y R) : ℝ)^(j-1) / (smoothPart y R) * g R * ((V R).card : ℝ)^j
      finiteAvg (fixedSquareClasses M y) (fun z => (∑ R ∈ I, X R z)^j) ≤ rhs ∧
      (∀ U : ℝ, 0 ≤ U →
        (∀ s, (∑ R ∈ I.filter (fun R => smoothPart y R = s), g R*(V R).card) ≤ U) →
        rhs ≤ kernelMass M j*U^j) ∧
      (∀ V₀ : ℝ, 0 ≤ V₀ →
        (∀ s, (∑ R ∈ I.filter (fun R => smoothPart y R = s), g R) ≤ V₀) →
        rhs ≤ kernelMass M (j-1)*V₀^(j-1)*jterm) ∧
      jterm ≤ ∑ R ∈ I, divMomentWeight j R / R) ∧
    (∀ H₀ ℓ : ℕ, 2 ≤ H₀ → H₀ ≤ B → (ℓ = 1 ∨ ℓ = 2) →
      (∑ R ∈ Finset.Icc 2 H₀, (divMomentWeight j R)^ℓ / R) ≤ C*(1+logB H₀)^K) ∧
    (∀ (S θ : ℝ), 1 ≤ S → 0 < θ → θ ≤ 1/2 → θ*logB y ≤ 1 →
      (∑ R ∈ (Finset.Icc 1 B).filter (fun R => S < smoothPart y R), (R : ℝ)⁻¹) ≤
        C*logB B*S^(-θ)*(1+logB y)^12)

def eventProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Set Ω) : ℝ :=
  ∑ x, if x ∈ E then w x else 0

def outsideIndependent {I Ω : Type*} [DecidableEq I] [Fintype Ω]
    (w : Ω → ℝ) (E : I → Set Ω) (N : I → Finset I) : Prop :=
  ∀ i (S : Finset I), (∀ j ∈ S, j ≠ i ∧ j ∉ N i) →
    eventProb w (E i ∩ {x | ∀ j ∈ S, x ∈ E j}) =
    eventProb w (E i) * eventProb w {x | ∀ j ∈ S, x ∈ E j}

def AsymmetricLLL : Prop :=
  ∀ (I Ω : Type) [Fintype I] [DecidableEq I] [Fintype Ω]
    (w : Ω → ℝ) (E : I → Set Ω) (N : I → Finset I) (x : I → ℝ),
    probability w → (∀ i, i ∉ N i) → (∀ i j, j ∈ N i ↔ i ∈ N j) →
    outsideIndependent w E N →
    (∀ i, 0 ≤ x i ∧ x i < 1) →
    (∀ i, eventProb w (E i) ≤ x i * ∏ j ∈ N i, (1-x j)) →
    ∏ i, (1-x i) ≤ eventProb w {a | ∀ i, a ∉ E i}

def SharpCRTExponent : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
    Real.exp (-C*(logB B)^3) ≤ mass B ∧
    (∀ h : 840 ≤ B, Real.exp (-C*(logB B)^3) ≤ condMass B h)) ∧
  (∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
    mass B ≤ Real.exp (-c*(logB B)^3) ∧
    (∀ h : 840 ≤ B, condMass B h ≤ Real.exp (-c*(logB B)^3)))

def ResidueSets : Prop :=
  ∀ α : ℝ, 1/4 < α → α < 1/3 →
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    let B := cubeCutoff X α
    let n := ⌊X / Real.log X⌋₊
    ∃ P₀ P₁ : Finset (G B), P₀.card = n ∧ P₁.card = n ∧
      (∀ χ : GChar B, χ ≠ 1 →
        let T := C*Real.sqrt ((n : ℝ)*Real.log (2*X*χ.conductor))
        ‖∑ x ∈ P₀, χ x.val‖ ≤ T ∧ ‖∑ x ∈ P₁, χ x.val‖ ≤ T) ∧
      (∑ x ∈ P₀, F B false x) = 0 ∧
      |(∑ x ∈ P₁, F B false x) - n*mass B| ≤ ε*n*mass B

end
end QuarterBarrier.Manuscript
