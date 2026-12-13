import QuarterBarrier.Manuscript.Sieve
import Mathlib.NumberTheory.LSeries.RiemannZeta

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

structure Box where
  u₀ : ℝ
  u₁ : ℝ
  x₀ : ℝ
  x₁ : ℝ
  w₀ : ℝ
  w₁ : ℝ
  v₀ : ℝ
  v₁ : ℝ

def Box.valid (K : Box) : Prop :=
  1/2 < K.u₀ ∧ K.u₀ < K.u₁ ∧ K.u₁ < 1 ∧
  0 < K.x₀ ∧ K.x₀ < K.x₁ ∧ 0 < K.w₀ ∧ K.w₀ < K.w₁ ∧
  0 ≤ K.v₀ ∧ K.v₀ < K.v₁ ∧
  K.x₁+K.w₁ < K.u₀/2 ∧ 2*K.v₁ < min K.x₀ K.w₀ ∧ K.u₁+K.v₁ < 1

def Box.region (K : Box) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {u | u.1 ∈ Set.Ico K.u₀ K.u₁ ∧ u.2.1 ∈ Set.Ico K.x₀ K.x₁ ∧
    u.2.2.1 ∈ Set.Ico K.w₀ K.w₁ ∧ u.2.2.2 ∈ Set.Ico K.v₀ K.v₁}

def validUnion (K : Finset Box) : Prop :=
  (∀ b ∈ K, b.valid) ∧ (∀ b ∈ K, ∀ c ∈ K, b ≠ c → Disjoint b.region c.region)

def zetaThree : ℝ := (riemannZeta 3).re
def Box.rate (K : Box) : ℝ :=
  3*(K.x₁-K.x₀)*(K.w₁-K.w₀)*(K.v₁-K.v₀)*Real.log (K.u₁/K.u₀)/(14*zetaThree)

def unionRate (K : Finset Box) : ℝ := ∑ I ∈ K, I.rate

def explicitRateLower : ℝ := (512*Real.log (9/8)-1441/24)/(896*zetaThree)

def originalBox : Box :=
  ⟨3/4, 7/8, 1/16, 1/12, 1/16, 1/12, 0, 1/64⟩

def inBox (K : Box) (B q a t s : ℕ) : Prop :=
  (logB q/logB B, logB a/logB B, logB t/logB B, logB s/logB B) ∈ K.region

def boxSelected (K : Finset Box) (B : ℕ) : Finset ℕ :=
  (Finset.Icc 2 B).filter fun q => q.Prime ∧ ∃ b ∈ K, logB q/logB B ∈ Set.Ico b.u₀ b.u₁

def boxOutside (K : Finset Box) (B : ℕ) : ℕ := witnessLevel B / ∏ q ∈ boxSelected K B, q

def boxTriple (K : Finset Box) (B q s a t : ℕ) : Prop :=
  q.Prime ∧ 1 ≤ s ∧ Odd s ∧ 0 < a ∧ 0 < t ∧ a.Coprime t ∧ q*s ≤ B ∧
    (∃ k ∈ K, inBox k B q a t s) ∧ ∃ b : ℕ, 0 < b ∧ q*s+1 = 4*a*b*t

def boxLocalProb (K : Finset Box) (B q z : ℕ) : ℝ :=
  ((Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a).card / (q-1 : ℕ)

def boxFiberMass (K : Finset Box) (B z : ℕ) : ℝ :=
  ∏ q ∈ boxSelected K B, (1-boxLocalProb K B q z)

def boxAvoid (K : Finset Box) (B p : ℕ) : ℝ :=
  if ∃ q s a t, boxTriple K B q s a t ∧ q*s ∣ p*t+a then 0 else 1

def ExplicitIndependentRate : Prop := DirichletGRH →
  (∀ K, validUnion K → ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : ℕ,
    z.Coprime (boxOutside K B) →
    |(-Real.log (boxFiberMass K B z))/(logB B)^3-unionRate K| ≤ ε) ∧
  originalBox.rate = 3*Real.log (7/6)/(14*64*48^2*zetaThree) ∧
  explicitRateLower ≤ Filter.liminf (fun B : ℕ => -Real.log (mass B)/(logB B)^3) atTop ∧
  explicitRateLower ≤ Filter.liminf
    (fun B : ℕ => if h : 840 ≤ B then -Real.log (condMass B h)/(logB B)^3 else 0) atTop

def ExplicitSubfamilyPrimeCounts : Prop := DirichletGRH →
  (∀ K, validUnion K →
    let rate := fun cutoff : ℝ → ℕ => Tendsto
      (fun X => -Real.log (primeMean X (boxAvoid K (cutoff X)) true)/(logB (cutoff X))^3)
      atTop (nhds (unionRate K))
    (∀ α : ℝ, 0 < α → α < 1/4 → rate (fun X => cubeCutoff X α)) ∧
    (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → rate (fun X => quarterCutoff X κ))) ∧
  ∀ α : ℝ, 0 < α → α < 1/4 →
    explicitRateLower ≤ Filter.liminf (fun X : ℝ =>
      let B := cubeCutoff X α;
      -Real.log (primeMean X (primeAvoidance B false) true)/(logB B)^3) atTop

theorem original_rate_formula :
    originalBox.rate = 3*Real.log (7/6)/(14*64*48^2*zetaThree) := by
  unfold originalBox Box.rate
  ring_nf

#print axioms original_rate_formula
end
end QuarterBarrier.Manuscript
