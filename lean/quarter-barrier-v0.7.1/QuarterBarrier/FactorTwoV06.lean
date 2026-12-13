import QuarterBarrier.Manuscript.Approximation

open scoped BigOperators Topology
open Filter
namespace QuarterBarrier.PaperV06
open QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One finite full-support product from the new main theorem.
The local probability and cost conditions are hypotheses of the theorem. -/
structure Stage where
  I : Type
  finiteI : Fintype I
  decidableI : DecidableEq I
  Ω : I → Type
  finiteΩ : ∀ i, Fintype (Ω i)
  localWeight : ∀ i, Ω i → ℝ
  forbidden : ∀ i, Ω i → Bool
  cost : I → ℝ
  scale : ℝ

def Stage.Assignment (S : Stage) := ∀ i, S.Ω i

instance (S : Stage) : Fintype S.I := S.finiteI
instance (S : Stage) : DecidableEq S.I := S.decidableI
instance (S : Stage) (i : S.I) : Fintype (S.Ω i) := S.finiteΩ i

def Stage.Valid (S : Stage) (a : ℝ) : Prop :=
  0 < S.scale ∧
    (∀ i, a*S.scale ≤ S.cost i ∧ S.cost i ≤ S.scale) ∧
    (∀ i, ∑ x, S.localWeight i x = 1) ∧
    ∀ i x, 0 < S.localWeight i x

def Stage.p (S : Stage) (i : S.I) : ℝ :=
  ∑ x, if S.forbidden i x then S.localWeight i x else 0

def Stage.intensity (S : Stage) : ℝ := ∑ i, S.p i

def Stage.costIntensity (S : Stage) : ℝ := ∑ i, S.cost i * S.p i

def Stage.expected (S : Stage) (f : S.Assignment → ℝ) : ℝ :=
  ∑ x : (∀ i, S.Ω i), (∏ i, S.localWeight i (x i)) * f x

def Stage.allGood (S : Stage) (x : S.Assignment) : ℝ :=
  if ∀ i, S.forbidden i (x i) = false then 1 else 0

def Stage.mean (S : Stage) : ℝ := S.expected S.allGood

def Stage.SupportBudget (S : Stage) (D : ℝ) (f : S.Assignment → ℝ) :=
  AlphabetSupport S.Ω S.cost D f

def Stage.minorantBudget (S : Stage) : ℝ :=
  sInf {D : ℝ | 0 ≤ D ∧ ∃ f : S.Assignment → ℝ,
    S.SupportBudget D f ∧ (∀ x, f x ≤ S.allGood x) ∧ 0 < S.expected f}

def Stage.errorBudget (S : Stage) (k : ℕ) (η : ℝ) : ℝ :=
  sInf {D : ℝ | 0 ≤ D ∧ ∃ f : S.Assignment → ℝ, S.SupportBudget D f ∧
    S.expected (fun x => |f x-S.allGood x|^k) ≤ η*S.mean}

/-- The four clauses of the sharp factor-two theorem, at the original
hypotheses. This declaration is a proposition, not a proof of it. -/
def SharpFactorTwo : Prop :=
  ∀ (S : ℕ → Stage) (a : ℝ), 0 < a → (∀ n, (S n).Valid a) →
    Tendsto (fun n => (S n).intensity) atTop atTop →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (S n).p i < ε) →
    Tendsto (fun n => (S n).minorantBudget/(S n).costIntensity) atTop (nhds 2) ∧
    (∃ (D : ℕ → ℝ) (f : ∀ n, (S n).Assignment → ℝ),
      (∀ᶠ n in atTop, 0 ≤ D n ∧ (S n).SupportBudget (D n) (f n) ∧
        (∀ x, f n x ≤ (S n).allGood x) ∧ 0 < (S n).expected (f n)) ∧
      Tendsto (fun n => D n/(S n).costIntensity) atTop (nhds 2) ∧
      Tendsto (fun n => (S n).expected (f n)/(S n).mean) atTop (nhds 1)) ∧
    (∀ η : ℝ, 0 < η → η < 1 →
      Tendsto (fun n => (S n).errorBudget 1 η/(S n).costIntensity) atTop (nhds 2)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n => (S n).errorBudget 2 ε/(S n).costIntensity) atTop (nhds 1))

end
end QuarterBarrier.PaperV06
