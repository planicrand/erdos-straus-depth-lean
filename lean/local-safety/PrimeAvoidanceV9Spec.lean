import PrimeCongruenceAvoidanceV8Spec

/-! Stable interface for three independently formalized finite libraries.
No analytic or prime-counting conclusion is assumed in these interfaces. -/
namespace PrimeAvoidanceV9
open ESCDepthStretched
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Family := PrimeCongruenceAvoidanceV8.Family
abbrev Avoids := PrimeCongruenceAvoidanceV8.Avoids
abbrev goodPrimes := PrimeCongruenceAvoidanceV8.goodPrimes
abbrev density := PrimeCongruenceAvoidanceV8.density
abbrev DensityBound := PrimeCongruenceAvoidanceV8.DensityBound
abbrev SafetyFamily := ℕ → Finset ℕ

def logScale (B : ℕ) : ℝ := 1 + Real.log (B:ℝ)

def LocalSafety (S : SafetyFamily) (η : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime →
    (∀ r ∈ S q, r < q ∧ r.Coprime q) ∧
    η * ((q:ℝ)-1) ≤ ((S q).card:ℝ)

def SafetyBarrier (W : Family) (S : SafetyFamily) : Prop :=
  ∀ R r : ℕ, 2 ≤ R → r < R → (r:ZMod R) ∈ W R →
    r.Coprime R ∧ ∃ q : ℕ, q.Prime ∧ q ∣ R ∧ r % q ∉ S q

def CountingConclusion (W : Family) (K α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((K+1)*α)) ≤
      ((goodPrimes W (ESCBudgetGrowth.bound α X) X).card:ℝ)

/-- The unfixed blocks partition the remaining prime powers of lcm(1,...,B).
The chosen fixed residue a is a unit modulo M. -/
structure CRTState (B : ℕ) where
  M : ℕ
  a : ℕ
  n : ℕ
  q : Fin n → ℕ
  hM : 0 < M
  ha : a < M
  hcop : a.Coprime M
  hprime : ∀ i, (q i).Prime
  hqB : ∀ i, q i ≤ B
  hinj : Function.Injective q
  hprod : M * (∏ i, q i ^ Nat.log (q i) B) = Nat.lcmUpto B
  hcopBlock : ∀ i, M.Coprime (q i ^ Nat.log (q i) B)
  hpair : Pairwise (fun i j => (q i ^ Nat.log (q i) B).Coprime (q j ^ Nat.log (q j) B))

def CRTState.block {B : ℕ} (s : CRTState B) (i : Fin s.n) : ℕ :=
  s.q i ^ Nat.log (s.q i) B

def CRTState.support {B : ℕ} (s : CRTState B) (R : ℕ) : Finset (Fin s.n) :=
  Finset.univ.filter (fun i => s.q i ∣ R)

def CRTState.prob {B : ℕ} (s : CRTState B) (W : Family) (R : ℕ) : ℝ :=
  (((residueSpace B s.M s.a).filter (fun (r : ℕ) => (r:ZMod R) ∈ W R)).card:ℝ) /
    ((residueSpace B s.M s.a).card:ℝ)

def CRTState.weight {B : ℕ} (s : CRTState B) (W : Family) (c : ℝ) (R : ℕ) : ℝ :=
  c^(s.support R).card * s.prob W R

def CRTState.load {B : ℕ} (s : CRTState B) (W : Family) (c : ℝ) (i : Fin s.n) : ℝ :=
  ∑ R ∈ Finset.Icc 2 B, if i ∈ s.support R then s.weight W c R else 0

/-- Library 1: the actual terminal CRT state, not a black-box prime bound. -/
structure DescentResult (W : Family) (S : SafetyFamily) (B : ℕ)
    (c ell H C : ℝ) where
  state : CRTState B
  hspace : (residueSpace B state.M state.a).Nonempty
  hsafe : ∀ q : ℕ, q.Prime → q ∣ state.M → state.a % q ∈ S q
  hsum : (∑ R ∈ Finset.Icc 2 B, state.weight W c R) ≤ H
  hload : ∀ i, state.load W c i ≤ ell
  hzero : ∀ R ∈ Finset.Icc 2 B, state.support R = ∅ → state.prob W R = 0
  hlogM : Real.log (state.M:ℝ) ≤ C*H*logScale B

def WeightedLocalSafetyDescent : Prop :=
  ∀ (W : Family) (S : SafetyFamily) (η c ell : ℝ),
    0 < η → η ≤ 1 → 1 < c*η → 0 < ell →
    LocalSafety S η → SafetyBarrier W S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : ℕ) (H : ℝ), 840 ≤ B →
      1 ≤ H → density W c B ≤ H → Nonempty (DescentResult W S B c ell H C)

/-- Boolean indicator of avoiding a finite family of bad events. -/
def avoidValue {Ω : Type*} (I : Finset ℕ) (bad : ℕ → Ω → Prop) (b : Ω) : ℝ :=
  if ∀ R ∈ I, ¬ bad R b then 1 else 0

def eventMass {Ω : Type*} [Fintype Ω] (bad : Ω → Prop) : ℝ :=
  expect uniform (fun b => if bad b then 1 else 0)

/-- Library 2: an explicit block decoder with outer approximations and a CNF.
All bounds are linear in logScale B; the bit budget is separate from clause width.
`hsound` is one-sided: rejection of extra residues is permitted. -/
structure CompressedEncoding (W : Family) (B : ℕ) (s : CRTState B) (β C : ℝ) where
  t : ℕ
  E : ESCMoment.BlockEncoding (Fin s.n) (Fin t)
  F : CNF (Fin s.n × Fin t)
  w : ℕ
  bad : ℕ → Bits (Fin s.n × Fin t) → Prop
  hblocks : ∀ i, E.d i = s.block i
  hd : ∀ i, E.d i ≤ B
  hwidth : ∀ cl ∈ F, cl.length ≤ w
  hw : (w:ℝ) ≤ C*logScale B
  hsize : Real.log ((F.length:ℝ)+2) ≤ C*logScale B
  hbits : Real.log (((s.n*t:ℕ):ℝ)+1) ≤ C*logScale B
  hratioLo : ∀ b, uniform b/2 ≤ ESCMoment.model E b
  hratioHi : ∀ b, ESCMoment.model E b ≤ 2*uniform b
  hdepends : ∀ R ∈ Finset.Icc 2 B, ∀ b b',
    (∀ i ∈ s.support R, ∀ j, b (i,j) = b' (i,j)) → (bad R b ↔ bad R b')
  hinflate : ∀ R ∈ Finset.Icc 2 B,
    eventMass (bad R) ≤ β^(s.support R).card * s.prob W R
  hcnf : ∀ b, cnfValue F b = avoidValue (Finset.Icc 2 B) bad b
  hsound : ∀ p b, p % s.M = s.a →
    (∀ i, E.g i (fun j => b (i,j)) = p % E.d i) →
    cnfValue F b ≤ (if Avoids W B p then 1 else 0)

def NestedCRTIntervalEncoding : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (W : Family) (B : ℕ) (s : CRTState B), 840 ≤ B →
      (residueSpace B s.M s.a).Nonempty → Nonempty (CompressedEncoding W B s β C)

/-- Library 3: weighted asymmetric LLL for inflated events on a Boolean
product space. This is independent of CRT, GRH, and all asymptotics. -/
def InflatedEventWeightedLLL : Prop :=
  ∀ (n t : ℕ) (I : Finset ℕ) (supp : ℕ → Finset (Fin n))
    (bad : ℕ → Bits (Fin n × Fin t) → Prop) (u : ℕ → ℝ) (c β ell H : ℝ),
    1 < β → 0 < ell → ell ≤ 1/4 → β*Real.exp (2*ell) ≤ c →
    (∀ R ∈ I, 0 ≤ u R) →
    (∀ R ∈ I, supp R = ∅ → u R = 0) →
    (∀ R ∈ I, ∀ b b', (∀ i ∈ supp R, ∀ j, b (i,j)=b' (i,j)) →
      (bad R b ↔ bad R b')) →
    (∀ R ∈ I, eventMass (bad R) ≤ β^(supp R).card*u R) →
    (∀ i, (∑ R ∈ I, if i ∈ supp R then c^(supp R).card*u R else 0) ≤ ell) →
    (∑ R ∈ I, c^(supp R).card*u R) ≤ H →
    Real.exp (-2*H) ≤ expect uniform (avoidValue I bad)

/-- Package the three interfaces, so a downstream library adapter only has
three theorem fields to discharge. -/
structure Libraries : Prop where
  descent : WeightedLocalSafetyDescent
  encoding : NestedCRTIntervalEncoding
  lll : InflatedEventWeightedLLL

/-- Analytic-side interface derived from the three libraries. -/
structure GeneralEncoding (W : Family) (B : ℕ) (H : ℝ) where
  M : ℕ
  a : ℕ
  n : ℕ
  t : ℕ
  E : ESCMoment.BlockEncoding (Fin n) (Fin t)
  F : CNF (Fin n × Fin t)
  w : ℕ
  hwidth : ∀ cl ∈ F, cl.length ≤ w
  hM : 0 < M
  ha : a < M
  hcop : a.Coprime M
  hd : ∀ i, E.d i ≤ B
  hc : ∀ i, M.Coprime (E.d i)
  hpairs : Pairwise (fun i j => (E.d i).Coprime (E.d j))
  hratio : ∀ b, ESCMoment.model E b ≤ 2*uniform b
  hsurv : Real.exp (-4*H) ≤ expect (ESCMoment.model E) (cnfValue F)
  haccept : ∀ p : ℕ, p % M = a → (∀ i, p.Coprime (E.d i)) →
    expect (ESCMoment.liftWeight E p) (cnfValue F) ≤ (if Avoids W B p then 1 else 0)

def GeneralCRTProducer : Prop :=
  ∀ (W : Family) (S : SafetyFamily) (η c K : ℝ),
    0 < η → η ≤ 1 → 1 < c*η → 0 ≤ K → LocalSafety S η → SafetyBarrier W S →
    DensityBound W c K → ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B →
      ∃ (H : ℝ) (g : GeneralEncoding W B H),
        1 ≤ H ∧ H ≤ A*logScale B^K ∧
        Real.log (g.M:ℝ) ≤ A*logScale B^(K+1) ∧
        Real.log ((g.F.length:ℝ)+2) ≤ A*logScale B ∧
        Real.log (((g.n*g.t:ℕ):ℝ)+1) ≤ A*logScale B ∧
        (g.w:ℝ) ≤ A*logScale B

end
end PrimeAvoidanceV9
