import QuarterBarrier.Manuscript.Model

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def probability {X : Type*} [Fintype X] (ν : X → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x) = 1

def obstructionMeasure {Ω Ψ : Type*} [Fintype Ω]
    (F : Ω → ℝ) (χ : Ψ → Ω → ℂ) (cond : Ψ → ℕ) (T : ℝ) : Prop :=
  ∃ ν : Ω → ℝ, probability ν ∧ (∀ x, ν x ≤ 2*weight x) ∧ integral ν F = 0 ∧
    (∀ ψ, Real.log (cond ψ : ℝ) < T → moment ν (χ ψ) = moment weight (χ ψ)) ∧
    (∀ ψ, ‖moment (fun x => ν x - weight x) (χ ψ)‖ ≤ Real.exp (-T))

def FourierObstruction : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
    obstructionMeasure (F B false) (fun χ : GChar B => fun x : G B => χ x.val)
      (fun χ => χ.conductor) (c*(logB B)^4) ∧
    (∀ h : 840 ≤ B, obstructionMeasure (fun x : H B h => F B false x.val)
      (fun ψ : H B h →* ℂˣ => fun x => (ψ x : ℂ))
      (restrictedConductor B h) (c*(logB B)^4)) ∧
    (∀ progress P, minorant B progress P →
      (∃ χ, coefficient B P χ ≠ 0 ∧ c*(logB B)^4 ≤ logConductor B χ) ∧
      Real.exp (c*(logB B)^4)*avg P ≤ fourierNorm B P)

/-- Exact support size for the statement of the product-space lemma. -/
def dependsOn {I Z : Type*} (X : I → Type*) (S : Finset I)
    (f : Z × (∀ i, X i) → ℝ) : Prop :=
  ∀ z x y, (∀ i ∈ S, x i = y i) → f (z,x) = f (z,y)

/-- Product-space lemma including arbitrary coordinate-dependent functions.
Characters on each finite local group are genuine multiplicative homomorphisms. -/
def ProductDualMeasure : Prop :=
  ∀ (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] [Nonempty Z]
    (X : I → Type) [∀ i, CommGroup (X i)] [∀ i, Fintype (X i)]
    (bad : Z → ∀ i, X i → Bool) (h m : ℝ) (d : ℕ),
    0 ≤ h → h < 1/2 → 0 < d → (d : ℝ) ≤ m/2 →
    (∀ z i, localProb (fun _ => weight) (bad z) i ≤ h) →
    (∀ z, m ≤ ∑ i, localProb (fun _ => weight) (bad z) i) →
    ∃ D : Dual (weight : Z × (∀ i, X i) → ℝ)
        (fun x => Construction.allGood (bad x.1) x.2),
      (∀ (S : Finset I) (f : Z × (∀ i, X i) → ℝ),
        S.card < d → dependsOn X S f → integral D.sigma f = 0) ∧
      ∀ (φ : Z → ℂ) (_hφ : ∀ z, ‖φ z‖ ≤ 1) (χ : ∀ i, X i →* ℂˣ),
        let S := Finset.univ.filter fun i => χ i ≠ 1
        let w := h/(1-h)
        let a := moment D.sigma (fun x => φ x.1 * ∏ i, (χ i (x.2 i) : ℂ))
        ‖a‖ ≤ (if S.card < d then 0 else 2^d * (S.card.choose d : ℝ) * w^S.card) ∧
        ‖a‖ ≤ (2*w)^d/(1-w)^(d+1)

/-- Finite CRT version with an explicit support/divisibility certificate. The
certificate identifies the selected CRT coordinates and the support of each
actual Dirichlet character. -/
def GeneralCongruenceObstruction : Prop :=
  ∀ (B : ℕ) (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] [Nonempty Z]
    (X : I → Type) [∀ i, CommGroup (X i)] [∀ i, Fintype (X i)]
    (e : G B ≃ Z × (∀ i, X i)) (bad : Z → ∀ i, X i → Bool)
    (q : I ↪ ℕ) (Q : ℕ) (h : ℝ) (d : ℕ),
    1 ≤ Q → 0 ≤ h → h < 1/2 → 0 < d →
    (∀ i, (q i).Prime ∧ Q ≤ q i) →
    (∀ z i, localProb (fun _ => weight) (bad z) i ≤ h) →
    (∀ z, 2*(d : ℝ) ≤ ∑ i, localProb (fun _ => weight) (bad z) i) →
    (∀ ψ : GChar B, ∃ (φ : Z → ℂ) (χ : ∀ i, X i →* ℂˣ),
      (∀ z, ‖φ z‖ ≤ 1) ∧ (∀ i, χ i ≠ 1 → q i ∣ ψ.conductor) ∧
      ∀ x : G B, ψ x.val = φ (e x).1 * ∏ i, (χ i ((e x).2 i) : ℂ)) →
    ∀ F₀ P : G B → ℝ, (∀ x, F₀ x ≠ 0 → Construction.allGood (bad (e x).1) (e x).2 ≠ 0) →
    (∀ x, P x ≤ F₀ x) → 0 < avg P →
    (∃ ψ, coefficient B P ψ ≠ 0 ∧ Q^d ≤ ψ.conductor) ∧
    let w := h/(1-h)
    (1-w)^(d+1)*avg P ≤ (2*w)^d * fourierNorm B P

def rangePow (B k : ℕ) (lo hi : ℝ) : Prop :=
  (B : ℝ)^lo ≤ k ∧ (k : ℝ) ≤ (B : ℝ)^hi

def selected (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter fun q => q.Prime ∧ rangePow B q (3/4) (7/8)

def outsideLevel (B : ℕ) : ℕ := witnessLevel B / ∏ q ∈ selected B, q

def independentTriple (B q s a t : ℕ) : Prop :=
  q ∈ selected B ∧ 1 ≤ s ∧ (s : ℝ) ≤ (B : ℝ)^(1/64 : ℝ) ∧ Odd s ∧
  rangePow B a (1/16) (1/12) ∧ rangePow B t (1/16) (1/12) ∧ a.Coprime t ∧
  ∃ b : ℕ, 0 < b ∧ q*s + 1 = 4*a*b*t

def independentForbidden (B q z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, independentTriple B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a

def independentProb (B q z : ℕ) : ℝ := (independentForbidden B q z).card / (q-1 : ℕ)

def narrowTriple (δ : ℝ) (B q s a t : ℕ) : Prop :=
  q ∈ selected B ∧ 1 ≤ s ∧ (s : ℝ) ≤ (B : ℝ)^(δ/10) ∧ Odd s ∧
  rangePow B a (δ/2) δ ∧ rangePow B t (δ/2) δ ∧ a.Coprime t ∧
  ∃ b : ℕ, 0 < b ∧ q*s + 1 = 4*a*b*t

def narrowForbidden (δ : ℝ) (B q z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, narrowTriple δ B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a

def narrowProb (δ : ℝ) (B q z : ℕ) : ℝ := (narrowForbidden δ B q z).card / (q-1 : ℕ)

def UnconditionalIndependentMass : Prop :=
  ∃ δ c C : ℝ, 0 < δ ∧ δ < 1/100 ∧ 0 < c ∧ 0 < C ∧
  ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ, z.Coprime (outsideLevel B) →
    c*(logB B)^3 ≤ ∑ q ∈ selected B, narrowProb δ B q z ∧
    (∑ q ∈ selected B, narrowProb δ B q z) ≤ C*(logB B)^3 ∧
    ∀ q ∈ selected B, narrowProb δ B q z ≤ C*(B : ℝ)^(2*δ-3/4)

def UniformIndependentMass : Prop := DirichletGRH →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ,
    z.Coprime (outsideLevel B) →
    c*(logB B)^3 ≤ ∑ q ∈ selected B, independentProb B q z ∧
    ∀ q ∈ selected B, independentProb B q z ≤ C*(B : ℝ)^(-(7/12 : ℝ))

def AdditiveObstruction : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ P : RingResidue B → ℝ,
    (∀ x, P x ≤ addAvoidance B x) → 0 < avg P →
    (∃ k, addCoefficient B P k ≠ 0 ∧
      c*(logB B)^4 ≤ Real.log (addConductor B k : ℝ)) ∧
    Real.exp (c*(logB B)^4)*avg P ≤ ∑ k, ‖addCoefficient B P k‖

def RelativeObstruction : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ progress : Bool,
    let g := F B progress
    (∀ (P : G B → ℝ) (η : ℝ), 0 ≤ η → η < 1 →
      avg (fun x => |P x-g x|) ≤ η*avg g →
      (∃ χ, coefficient B P χ ≠ 0 ∧ c*(logB B)^4 ≤ logConductor B χ) ∧
      Real.exp (c*(logB B)^4)*((1-η)*avg g) ≤ fourierNorm B P) ∧
    (IsLeast {ε : ℝ | ∃ P : G B → ℝ,
      (∀ χ, coefficient B P χ ≠ 0 → logConductor B χ < c*(logB B)^4) ∧
      avg (fun x => |P x-g x|) = ε} (avg g))

def JacobiObstruction : Prop :=
  (∀ a b t R : ℕ, 0 < a → 0 < b → 0 < t → R+1 = 4*a*b*t →
    ∀ w : ℤ, (R : ℤ) ∣ w*t+a → jacobiSym w R = -1) ∧
  (∀ R : ℕ, ∀ w : ℤ, (∀ q : ℕ, q ∣ R → Nat.Prime q →
    ∃ u : ℤ, IsCoprime u (q : ℤ) ∧ (q : ℤ) ∣ w-u^2) → ¬witnessAt R w)

end
end QuarterBarrier.Manuscript
