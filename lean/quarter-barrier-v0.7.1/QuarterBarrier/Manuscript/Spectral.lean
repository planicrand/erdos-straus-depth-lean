import QuarterBarrier.Manuscript.Finite
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def bernoulliWeight {I : Type*} [Fintype I] (p : I → ℝ) (y : I → Bool) : ℝ :=
  ∏ i, if y i then p i else 1-p i

def bernoulliTail {I : Type*} [Fintype I]
    (p ℓ : I → ℝ) (D : ℝ) : ℝ :=
  ∑ y : I → Bool, if D < ∑ i, (if y i then ℓ i else 0) then bernoulliWeight p y else 0

def bernoulliMean {I : Type*} [Fintype I] (p ℓ : I → ℝ) : ℝ := ∑ i, ℓ i*p i
def bernoulliVar {I : Type*} [Fintype I] (p ℓ : I → ℝ) : ℝ := ∑ i, (ℓ i)^2*p i*(1-p i)

abbrev Pick (B : ℕ) := ↥(selected B)

instance {B : ℕ} (q : Pick B) : NeZero q.val :=
  ⟨(Finset.mem_filter.mp q.property).2.1.ne_zero⟩

abbrev FiberUnit {B : ℕ} (q : Pick B) := (ZMod q.val)ˣ
abbrev FiberPoint (B : ℕ) := ∀ q : Pick B, FiberUnit q
abbrev FiberChar (B : ℕ) := ∀ q : Pick B, DirichletCharacter ℂ q.val

def fiberF (δ : ℝ) (B z : ℕ) (x : FiberPoint B) : ℝ :=
  ∏ q : Pick B, if (x q).val.val ∈ narrowForbidden δ B q.val z then 0 else 1

def fiberCoefficient {B : ℕ} (P : FiberPoint B → ℝ) (χ : FiberChar B) : ℂ :=
  ∑ x, (weight x : ℂ) * (P x : ℂ) * star (∏ q : Pick B, χ q (x q).val)

def fiberCost {B : ℕ} (χ : FiberChar B) : ℝ :=
  ∑ q : Pick B, if χ q = 1 then 0 else logB q.val

def bestFiberError (δ : ℝ) (B z : ℕ) (D : ℝ) : ℝ :=
  sInf {e | ∃ P : FiberPoint B → ℝ,
    (∀ χ, fiberCoefficient P χ ≠ 0 → fiberCost χ ≤ D) ∧
    e = avg (fun x => (P x-fiberF δ B z x)^2) / avg (fun x => (fiberF δ B z x)^2)}

def fiberP (δ : ℝ) (B z : ℕ) (q : Pick B) : ℝ := narrowProb δ B q.val z
def fiberLog (B : ℕ) (q : Pick B) : ℝ := logB q.val

def normalCDF (t : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic t)).toReal

def normalQuantile (η : ℝ) : ℝ := sInf {t | η ≤ normalCDF t}
def fiberQuantile (δ : ℝ) (B z : ℕ) (ε : ℝ) : ℝ :=
  sInf {D | bestFiberError δ B z D ≤ ε}

def NarrowParameters (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1/100 ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ, z.Coprime (outsideLevel B) →
    c*(logB B)^3 ≤ ∑ q ∈ selected B, narrowProb δ B q z ∧
    (∑ q ∈ selected B, narrowProb δ B q z) ≤ C*(logB B)^3 ∧
    ∀ q ∈ selected B, narrowProb δ B q z ≤ C*(B : ℝ)^(2*δ-3/4)

def ExactSpectralGaussian : Prop :=
  ∀ δ : ℝ, NarrowParameters δ →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ,
    z.Coprime (outsideLevel B) →
    let p := fiberP δ B z
    let ℓ := fiberLog B
    let m := bernoulliMean p ℓ
    let v := bernoulliVar p ℓ
    (∀ D : ℝ, 0 ≤ D → bestFiberError δ B z D = bernoulliTail p ℓ D) ∧
    (∀ D : ℝ, D < 0 → bestFiberError δ B z D = 1) ∧
    c*(logB B)^4 ≤ m ∧ m ≤ C*(logB B)^4 ∧
    c*(logB B)^5 ≤ v ∧ v ≤ C*(logB B)^5 ∧
    ∀ t : ℝ, |bestFiberError δ B z (m+t*Real.sqrt v) - (1-normalCDF t)| ≤
      C*(logB B)^(-(3/2 : ℝ))

def FixedErrorQuantiles : Prop :=
  ∀ δ : ℝ, NarrowParameters δ → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ, z.Coprime (outsideLevel B) →
    let p := fiberP δ B z
    let ℓ := fiberLog B
    |fiberQuantile δ B z ε -
      (bernoulliMean p ℓ + Real.sqrt (bernoulliVar p ℓ) * normalQuantile (1-ε))| ≤ C*logB B

def degreeLE {n : ℕ} (k : ℕ) (Q : (Fin n → Bool) → ℝ) : Prop :=
  ∃ a : Finset (Fin n) → ℝ, ∀ y,
    Q y = ∑ J ∈ Finset.univ.powerset.filter (fun J : Finset (Fin n) => J.card ≤ k),
      a J * ∏ i ∈ J, (if y i then 1 else 0)

def Sval {n : ℕ} (y : Fin n → Bool) : ℝ := ∑ i, if y i then 1 else 0

def rho {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  sInf {r | ∃ Q : (Fin n → Bool) → ℝ, degreeLE k Q ∧
    0 < integral (bernoulliWeight p) (fun y => Q y^2) ∧
    r = integral (bernoulliWeight p) (fun y => Sval y * Q y^2) /
      integral (bernoulliWeight p) (fun y => Q y^2)}

def squareMinorant {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : Prop :=
  ∃ (c : ℝ) (Q : (Fin n → Bool) → ℝ), 0 < c ∧ degreeLE k Q ∧
    (∀ y, c*(1-Sval y)*Q y^2 ≤ if Sval y = 0 then (1:ℝ) else 0) ∧
    0 < integral (bernoulliWeight p) (fun y => c*(1-Sval y)*Q y^2)

def ExactSquareThreshold : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 < p i ∧ p i < 1) →
  let lam := ∑ i, p i
  (∀ k ≤ n, SignType.sign (rho p k - 1) = SignType.sign (lam - k - 1)) ∧
  IsLeast {k : ℕ | squareMinorant p k} ⌊lam⌋₊

/-- The exact algebra behind the positive test vector in the Rayleigh argument. -/
theorem square_row_identity (k j lam P : ℝ) :
    (k+1-j)*(lam+j-2*P-1)-(k+2-j)*(j-P)-(k-j)*(lam-P) = lam-k-1 := by ring

/-- Normalization of the exact weighted Bernoulli product used in §9. -/
theorem bernoulli_total {I : Type*} [Fintype I] (p : I → ℝ) :
    ∑ y : I → Bool, bernoulliWeight p y = 1 := by
  classical
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1-p i)]
  simp

#print axioms square_row_identity
#print axioms bernoulli_total
end
end QuarterBarrier.Manuscript
