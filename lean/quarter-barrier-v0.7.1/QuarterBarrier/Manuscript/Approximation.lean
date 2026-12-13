import QuarterBarrier.Manuscript.Finite
import Mathlib.Data.Nat.Log

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def AlphabetSupport {I : Type*} [Fintype I] [DecidableEq I] (X : I → Type*)
    (m : I → ℝ) (D : ℝ) (f : (∀ i, X i) → ℝ) : Prop :=
  ∃ a : Finset I → (∀ i, X i) → ℝ, (∀ x, f x = ∑ S : Finset I, a S x) ∧
    (∀ S, D < ∑ i ∈ S, m i → ∀ x, a S x = 0) ∧
    ∀ (S : Finset I) x y, (∀ i ∈ S, x i = y i) → a S x = a S y

def unionOfTests {I : Type*} [DecidableEq I] (X : I → Type*)
    {s : ℕ} (C : Fin s → Finset I) (A : Fin s → ∀ i, Set (X i))
    (x : ∀ i, X i) : ℝ :=
  if ∃ j, ∀ i ∈ C j, x i ∈ A j i then 1 else 0

def WeightedAlphabetMinorant : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X : I → Type) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (m : I → ℝ) (W ξ : ℝ) (s : ℕ)
    (C : Fin s → Finset I) (A : Fin s → ∀ i, Set (X i)),
    (∀ i, 0 ≤ m i) → 0 < W → 0 < ξ → ξ ≤ 1 → (∀ j, ∑ i ∈ C j, m i ≤ W) →
    let g := unionOfTests X C A
    ∃ P : (∀ i, X i) → ℝ, (∀ x, P x ≤ 1-g x) ∧ avg (fun x => 1-g x-P x) ≤ ξ ∧
      AlphabetSupport X m (C₀*W*(1+Real.log (s+2)+Real.log (1/ξ))) P

abbrev joint (B : ℕ) := witnessLevel B

def blockKeys (B : ℕ) : Finset (ℕ × ℕ) :=
  ((joint B).primeFactors ×ˢ Finset.Icc 1 (joint B)).filter fun ph =>
    ph.2 ≤ (joint B).factorization ph.1 ∧
    (∃ k : ℕ, ph.2 = 2^k) ∨
    ph.1 ∈ (joint B).primeFactors ∧ 1 ≤ ph.2 ∧ ph.2 = (joint B).factorization ph.1

abbrev Block (B : ℕ) := ↥(blockKeys B)

def loDigit {B : ℕ} (i : Block B) : ℕ :=
  if i.val.2 = 1 then 0 else 2^(Nat.log 2 (i.val.2-1))

def digitAlphabet {B : ℕ} (i : Block B) : Type :=
  Fin (if i.val.2 = 1 then i.val.1-1 else i.val.1^(i.val.2-loDigit i))

def digitCost {B : ℕ} (i : Block B) : ℝ := i.val.2 * Real.log (i.val.1 : ℝ)

def digitValue {B : ℕ} (i : Block B) (x : G B) : ℕ :=
  if i.val.2 = 1 then x.val.val % i.val.1 - 1
  else x.val.val / i.val.1^(loDigit i) % i.val.1^(i.val.2-loDigit i)

/-- Existence and properties of the exact dyadic CRT blocks, not of an
unspecified coordinate encoding. -/
def CRTDigitCosts : Prop :=
  ∀ B : ℕ, ∃ e : G B ≃ (∀ i : Block B, digitAlphabet i),
    (∀ i x, (e x i).val = digitValue i x) ∧
    (∀ i : Block B, 0 ≤ digitCost i ∧ digitCost i ≤ logB B) ∧
    (∀ (R r : ℕ), R ∣ joint B → r.Coprime R →
      ∃ (S : Finset (Block B)) (A : ∀ i : Block B, Set (digitAlphabet i)),
        (∑ i ∈ S, digitCost i) ≤ 4*logB R ∧
        ∀ x : G B, (x.val.val ≡ r [MOD R]) ↔ (∀ i ∈ S, e x i ∈ A i)) ∧
    ∀ (D : ℝ) (P : G B → ℝ),
      AlphabetSupport (fun i : Block B => digitAlphabet i) digitCost D (P ∘ e.symm) →
      supportsCost B P D

def TwoSidedApproximation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 840 ≤ B → ∀ (progress : Bool) (ξ : ℝ), 0 < ξ → ξ < 1 →
    ∃ (D : ℝ) (lower upper : G B → ℝ),
      0 ≤ D ∧ D ≤ C*(logB B)*(logB B+Real.log (1/ξ)) ∧
      (∀ x, lower x ≤ F B progress x ∧ F B progress x ≤ upper x) ∧
      avg (fun x => upper x-lower x) ≤ ξ ∧ supportsCost B lower D ∧ supportsCost B upper D ∧
      fourierNorm B lower ≤ C*Real.exp (2*D) ∧ fourierNorm B upper ≤ C*Real.exp (2*D)

def SharpFourierBudgets : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ progress : Bool,
    c*(logB B)^4 ≤ conductorBudget B progress ∧ conductorBudget B progress ≤ C*(logB B)^4 ∧
    c*(logB B)^4 ≤ Real.log (normBudget B progress) ∧
    Real.log (normBudget B progress) ≤ C*(logB B)^4

def ConstantScaledQuarterRange : Prop := DirichletGRH →
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    (∀ progress, relativeLimit
      (fun X => primeMean X (primeAvoidance (quarterCutoff X κ) progress))
      (fun X => avg (F (quarterCutoff X κ) progress))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let n := ∑ p ∈ intervalPrimes X true, primeAvoidance (quarterCutoff X κ) true p
      X*Real.exp (-C*(Real.log X)^(3/4 : ℝ)) ≤ n ∧
      n ≤ X*Real.exp (-c*(Real.log X)^(3/4 : ℝ)))

end
end QuarterBarrier.Manuscript
