import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite-cube tools for the Bazzi–Razborov theorem

This module proves the deterministic prefix-OR reduction suggested by Wigderson
after Theorem 7 of Razborov, *A simple proof of Bazzi's theorem*.
It does not assume or prove the Linial–Mansour–Nisan approximation theorem.
-/

open scoped BigOperators
noncomputable section
namespace BazziRazborov
abbrev Cube (n : ℕ) := Fin n → Bool

def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  classical
  unfold ind
  split <;> norm_num

def monomial (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, ind (x i = true)

private theorem monomial_eq_ind (S : Finset (Fin n)) (x : Cube n) :
    monomial S x = ind (∀ i ∈ S, x i = true) := by
  classical
  unfold monomial
  by_cases h : ∀ i ∈ S, x i = true
  · rw [show ind (∀ i ∈ S, x i = true) = 1 by unfold ind; exact ite_eq_left h]
    exact Finset.prod_eq_one fun i hi => by simp [ind, h i hi]
  · rw [show ind (∀ i ∈ S, x i = true) = 0 by unfold ind; exact ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hx⟩ := h
    exact Finset.prod_eq_zero hi (by simp [ind, hx])

private theorem monomial_mul (S T : Finset (Fin n)) (x : Cube n) :
    monomial S x * monomial T x = monomial (S ∪ T) x := by
  classical
  simp only [monomial_eq_ind, Finset.mem_union, or_imp, forall_and]
  unfold ind
  by_cases hS : ∀ i ∈ S, x i = true <;>
    by_cases hT : ∀ i ∈ T, x i = true
  · rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left (And.intro hS hT), one_mul]
  · rw [ite_eq_left hS, ite_eq_right hT, ite_eq_right (fun h => hT h.2), mul_zero]
  · rw [ite_eq_right hS, ite_eq_left hT, ite_eq_right (fun h => hS h.1), zero_mul]
  · rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (fun h => hS h.1), zero_mul]

/-- Functions represented by a real multilinear polynomial of degree at most k. -/
inductive DegreeLE (n k : ℕ) : (Cube n → ℝ) → Prop
  | const (a : ℝ) : DegreeLE n k (fun _ => a)
  | mono (s : Finset (Fin n)) (hs : s.card ≤ k) : DegreeLE n k (monomial s)
  | add {f g} : DegreeLE n k f → DegreeLE n k g → DegreeLE n k (fun x => f x + g x)
  | smul (a : ℝ) {f} : DegreeLE n k f → DegreeLE n k (fun x => a * f x)

theorem DegreeLE.weaken (h : DegreeLE n k f) (hkl : k ≤ l) : DegreeLE n l f := by
  induction h with
  | const a => exact .const a
  | mono s hs => exact .mono s (hs.trans hkl)
  | add _ _ hf hg => exact .add hf hg
  | smul a _ hf => exact .smul a hf

theorem DegreeLE.sub (hf : DegreeLE n k f) (hg : DegreeLE n k g) :
    DegreeLE n k (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (.smul (-1) hg)

theorem DegreeLE.mul (hf : DegreeLE n k f) (hg : DegreeLE n l g) :
    DegreeLE n (k+l) (fun x => f x * g x) := by
  induction hf with
  | const a => exact .smul a (hg.weaken (Nat.le_add_left _ _))
  | mono s hs =>
      induction hg with
      | const b =>
          simpa only [mul_comm] using
            (DegreeLE.smul b (DegreeLE.mono s (hs.trans (Nat.le_add_right k l))))
      | mono t ht =>
          simpa only [monomial_mul] using
            (DegreeLE.mono (s ∪ t) ((Finset.card_union_le s t).trans (Nat.add_le_add hs ht)))
      | add _ _ hf hg => simpa only [mul_add] using hf.add hg
      | smul b _ h => simpa only [mul_left_comm] using DegreeLE.smul b h
  | add _ _ hf hg => simpa only [add_mul] using hf.add hg
  | smul a _ h => simpa only [mul_assoc] using DegreeLE.smul a h

theorem DegreeLE.sum {ι : Type*} (S : Finset ι) (f : ι → Cube n → ℝ)
    (h : ∀ i ∈ S, DegreeLE n k (f i)) : DegreeLE n k (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (DegreeLE.const (n := n) (k := k) 0)
  | @insert a S ha ih =>
      have hS := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a S)).add hS

def expect [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ x * f x

/-- A finite distribution given by a mass function. -/
structure Distribution (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

/-- Real moments through degree k agree. For the uniform law these are the
all-ones cylinder probabilities; all other patterns follow by expansion. -/
def MomentMatch (k : ℕ) (μ ν : Distribution (Cube n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    expect μ.mass (monomial S) = expect ν.mass (monomial S)

theorem expect_eq_of_degree (μ ν : Distribution (Cube n))
    (hm : MomentMatch k μ ν) (h : DegreeLE n k f) :
    expect μ.mass f = expect ν.mass f := by
  induction h with
  | const a => simp only [expect, ← Finset.sum_mul, μ.total, ν.total]
  | mono S hS => exact hm S hS
  | add _ _ hf hg =>
      simp only [expect, mul_add, Finset.sum_add_distrib] at hf hg ⊢
      rw [hf, hg]
  | smul a _ hf =>
      simp only [expect, mul_left_comm _ a, ← Finset.mul_sum] at hf ⊢
      rw [hf]

def dnf (A : Fin m → Cube n → Prop) (x : Cube n) : ℝ :=
  ind (∃ i, A i x)

/-- Prefix OR used by the deterministic version of the reduction. -/
def prefixOR (A : Fin m → Cube n → Prop) (i : Fin m) (x : Cube n) : ℝ :=
  ind (∃ j : Fin m, j < i ∧ A j x)

theorem first_hit (A : Fin m → Cube n → Prop) (x : Cube n) :
    dnf A x = ∑ i, ind (A i x) * (1 - prefixOR A i x) := by
  classical
  by_cases h : ∃ i, A i x
  · let S : Finset (Fin m) := Finset.univ.filter (fun i => A i x)
    have hn : S.Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := S.min' hn
    have hi : A i x := (Finset.mem_filter.mp (S.min'_mem hn)).2
    have hmin : ∀ j, A j x → i ≤ j := fun j hj =>
      S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [Finset.sum_eq_single i]
    · have hp : ¬ ∃ j : Fin m, j < i ∧ A j x :=
        fun ⟨j,hji,hj⟩ => (not_lt_of_ge (hmin j hj)) hji
      simp [dnf, ind, prefixOR, h, hi, hp]
    · intro j _ hji
      by_cases hj : A j x
      · have hij : i < j := lt_of_le_of_ne (hmin j hj) (Ne.symm hji)
        have hp : ∃ a : Fin m, a < j ∧ A a x := ⟨i, hij, hi⟩
        simp [ind, prefixOR, hp]
      · simp [ind, hj]
    · simp
  · have hz : ∀ i, ¬ A i x := fun i hi => h ⟨i, hi⟩
    simp [dnf, ind, hz]

/-- Constructive form of the zero-energy reduction (Razborov, Theorem 7).
The explicit prefix approximants stand in place of an infimum. -/
theorem prefix_zero_approximation (μ : Distribution (Cube n))
    (A : Fin m → Cube n → Prop) (g : Fin m → Cube n → ℝ) (s d : ℕ) (ε : ℝ)
    (hA : ∀ i, DegreeLE n s (fun x => ind (A i x)))
    (hg : ∀ i, DegreeLE n d (g i))
    (he : ∀ i, expect μ.mass (fun x => (prefixOR A i x - g i x)^2) ≤ ε) :
    ∃ P : Cube n → ℝ, DegreeLE n (s+d) P ∧
      (∀ x, dnf A x = 0 → P x = 0) ∧
      expect μ.mass (fun x => (dnf A x - P x)^2) ≤ (m : ℝ)^2 * ε := by
  classical
  let P : Cube n → ℝ := fun x => ∑ i, ind (A i x) * (1-g i x)
  let err : Fin m → Cube n → ℝ := fun i x => prefixOR A i x - g i x
  refine ⟨P, DegreeLE.sum Finset.univ _ (fun i _ =>
    (hA i).mul ((DegreeLE.const 1).sub (hg i))), ?_, ?_⟩
  · intro x hx
    have hn : ¬ ∃ i, A i x := by
      intro hh
      simp [dnf, ind, hh] at hx
    have hz : ∀ i, ¬ A i x := fun i hi => hn ⟨i,hi⟩
    simp [P, ind, hz]
  · have hpt (x : Cube n) : (dnf A x - P x)^2 ≤ (m : ℝ) * ∑ i, (err i x)^2 := by
      have hdiff : dnf A x - P x = ∑ i, ind (A i x) * (-err i x) := by
        rw [first_hit A x]
        unfold P
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by dsimp [err]; ring)
      rw [hdiff]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
        (Finset.univ : Finset (Fin m)) (fun i => ind (A i x)) (fun i => -err i x)
      have ha : (∑ i, ind (A i x)^2) ≤ (m : ℝ) := by
        calc
          _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
            by_cases h : A i x <;> simp [ind, h])
          _ = _ := by simp
      rw [show (∑ i, (-err i x)^2) = ∑ i, (err i x)^2 by simp] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc
      _ ≤ ∑ x, μ.mass x * ((m : ℝ) * ∑ i, (err i x)^2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (μ.nonneg x)
      _ = (m : ℝ) * ∑ i, expect μ.mass (fun x => (err i x)^2) := by
        unfold expect
        simp only [mul_left_comm _ (m : ℝ), Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ (m : ℝ) * ∑ _i : Fin m, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => he i) (by positivity)
      _ = _ := by simp [pow_two, mul_assoc]


/-- Equality of cylinder probabilities for every pattern on at most k coordinates. -/
def MarginalMatch (k : ℕ) (μ ν : Distribution (Cube n)) : Prop :=
  ∀ (S : Finset (Fin n)) (b : Fin n → Bool), S.card ≤ k →
    expect μ.mass (fun x => ind (∀ i ∈ S, x i = b i)) =
      expect ν.mass (fun x => ind (∀ i ∈ S, x i = b i))

theorem MarginalMatch.momentMatch (h : MarginalMatch k μ ν) : MomentMatch k μ ν := by
  intro S hS
  rw [show monomial S = (fun x => ind (∀ i ∈ S, x i = true)) from funext (monomial_eq_ind S)]
  exact h S (fun _ => true) hS

theorem expect_mono [Fintype Ω] (μ : Distribution Ω) (h : ∀ x, f x ≤ g x) :
    expect μ.mass f ≤ expect μ.mass g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem expect_sub [Fintype Ω] (μ : Ω → ℝ) (f g : Ω → ℝ) :
    expect μ (fun x => f x - g x) = expect μ f - expect μ g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_sum [Fintype Ω] (μ : Ω → ℝ) (s : Finset ι) (f : ι → Ω → ℝ) :
    expect μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect μ (f i) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The bias bound from a zero-constrained approximant, in the form of Lemma 6.
The signed lower polynomial is g(2-g); its upper partner adds the sum of
the squared errors weighted by active terms. -/
theorem bias_of_zero_approximation (μ ν : Distribution (Cube n))
    (A : Fin m → Cube n → Prop) (g : Cube n → ℝ) (s d k : ℕ) (ε : ℝ)
    (hA : ∀ i, DegreeLE n s (fun x => ind (A i x)))
    (hg : DegreeLE n d g) (hk : s + (d+d) ≤ k) (hm : MomentMatch k μ ν)
    (hz : ∀ x, dnf A x = 0 → g x = 0)
    (he : expect ν.mass (fun x => (dnf A x - g x)^2) ≤ ε) :
    |expect μ.mass (dnf A) - expect ν.mass (dnf A)| ≤ (m : ℝ) * ε := by
  classical
  let low : Cube n → ℝ := fun x => g x * (2-g x)
  let err : Cube n → ℝ := fun x => (1-g x)^2
  let gap : Cube n → ℝ := fun x => ∑ i, ind (A i x) * err x
  let high : Cube n → ℝ := fun x => low x + gap x
  have hl : DegreeLE n k low := (hg.mul ((DegreeLE.const 2).sub hg)).weaken (by omega)
  have herr : DegreeLE n (d+d) err := by
    simpa only [err, pow_two] using (((DegreeLE.const 1).sub hg).mul ((DegreeLE.const 1).sub hg))
  have hh : DegreeLE n k high :=
    hl.add ((DegreeLE.sum Finset.univ _ (fun i _ => (hA i).mul herr)).weaken hk)
  have hbound (x : Cube n) : low x ≤ dnf A x ∧ dnf A x ≤ high x := by
    by_cases h : ∃ i, A i x
    · have hf : dnf A x = 1 := by unfold dnf ind; exact ite_eq_left h
      obtain ⟨i,hi⟩ := h
      have hle : err x ≤ gap x := by
        have hb : ind (A i x) = 1 := by unfold ind; exact ite_eq_left hi
        simpa only [hb, one_mul] using
          (Finset.single_le_sum (f := fun j => ind (A j x) * err x)
            (fun j _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      rw [hf]
      dsimp [low,high,err] at *
      constructor <;> nlinarith [sq_nonneg (1 - g x)]
    · have hf : dnf A x = 0 := by unfold dnf ind; exact ite_eq_right h
      have hng := hz x hf
      have hn : ∀ i, ¬ A i x := fun i hi => h ⟨i,hi⟩
      simp [hf, high, low, gap, ind, hng, hn]
  have hpt (x : Cube n) : gap x ≤ (m : ℝ) * (dnf A x - g x)^2 := by
    by_cases h : ∃ i, A i x
    · have hf : dnf A x = 1 := by unfold dnf ind; exact ite_eq_left h
      unfold gap
      calc
        _ ≤ ∑ _i : Fin m, err x := Finset.sum_le_sum (fun i _ => by
          by_cases hi : A i x <;> simp [ind, hi, err, sq_nonneg])
        _ = _ := by simp [err, hf]
    · have hn : ∀ i, ¬ A i x := fun i hi => h ⟨i,hi⟩
      have he' : (0:ℝ) ≤ (m : ℝ) * (dnf A x - g x)^2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      simpa [gap, ind, hn] using he'
  have hgap : expect ν.mass gap ≤ (m : ℝ) * ε := by
    calc
      _ ≤ expect ν.mass (fun x => (m : ℝ) * (dnf A x - g x)^2) := expect_mono ν hpt
      _ = (m : ℝ) * expect ν.mass (fun x => (dnf A x - g x)^2) := by
        simp only [expect, mul_left_comm _ (m : ℝ), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  have hlμ := expect_mono μ (fun x => (hbound x).1)
  have hlν := expect_mono ν (fun x => (hbound x).1)
  have hhμ := expect_mono μ (fun x => (hbound x).2)
  have hhν := expect_mono ν (fun x => (hbound x).2)
  rw [expect_eq_of_degree μ ν hm hl] at hlμ
  rw [expect_eq_of_degree μ ν hm hh] at hhμ
  have hsum : expect ν.mass high = expect ν.mass low + expect ν.mass gap := by
    simp only [high, expect, mul_add, Finset.sum_add_distrib]
  rw [hsum] at hhμ hhν
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Bundles the prefix reduction and bias estimate. The remaining input is
the approximation of the prefix DNFs (e.g. via LMN). -/
theorem bias_of_prefix_approximation (μ ν : Distribution (Cube n))
    (A : Fin m → Cube n → Prop) (g : Fin m → Cube n → ℝ) (s d k : ℕ) (ε : ℝ)
    (hA : ∀ i, DegreeLE n s (fun x => ind (A i x)))
    (hg : ∀ i, DegreeLE n d (g i))
    (he : ∀ i, expect ν.mass (fun x => (prefixOR A i x - g i x)^2) ≤ ε)
    (hk : s + ((s+d)+(s+d)) ≤ k) (hm : MarginalMatch k μ ν) :
    |expect μ.mass (dnf A) - expect ν.mass (dnf A)| ≤ (m : ℝ)^3 * ε := by
  obtain ⟨P, hp, hz, he'⟩ := prefix_zero_approximation ν A g s d ε hA hg he
  have h := bias_of_zero_approximation μ ν A P s (s+d) k
    ((m : ℝ)^2 * ε) hA hp hk hm.momentMatch hz he'
  convert h using 1; ring


/-- A conjunction specifies a bit on each variable in its finite support.
Repeated or contradictory literals are normalized before using this type. -/
structure Term (n : ℕ) where
  support : Finset (Fin n)
  bits : Fin n → Bool

def Term.holds (A : Term n) (x : Cube n) : Prop :=
  ∀ i ∈ A.support, x i = A.bits i

private theorem literal_degree (i : Fin n) (b : Bool) :
    DegreeLE n 1 (fun x => ind (x i = b)) := by
  have h : DegreeLE n 1 (monomial {i}) := .mono {i} (by simp)
  cases b
  · have h' : (fun x : Cube n => ind (x i = false)) =
        (fun x => 1 - monomial {i} x) := by
      funext x
      cases hbit : x i <;> simp [monomial, ind, hbit]
    rw [h']
    exact (DegreeLE.const 1).sub h
  · have eq : monomial ({i} : Finset (Fin n)) = (fun x => ind (x i = true)) := by
      funext x
      simp only [monomial, Finset.prod_singleton]
    exact eq ▸ h

theorem Term.ind_degree (A : Term n) :
    DegreeLE n A.support.card (fun x => ind (A.holds x)) := by
  classical
  rcases A with ⟨s,b⟩
  change DegreeLE n s.card (fun x => ind (∀ i ∈ s, x i = b i))
  induction s using Finset.induction_on with
  | empty => simpa [ind] using (DegreeLE.const (n := n) (k := 0) 1)
  | @insert i s hi ih =>
      have he : (fun x : Cube n => ind (∀ j ∈ insert i s, x j = b j)) =
        (fun x => ind (x i = b i) * ind (∀ j ∈ s, x j = b j)) := by
        funext x
        have hh : (∀ j ∈ insert i s, x j = b j) ↔
            (x i = b i) ∧ (∀ j ∈ s, x j = b j) := by
          simp only [Finset.mem_insert, or_imp, forall_and, forall_eq]
        rw [propext hh]
        unfold ind
        by_cases h1 : x i = b i <;> by_cases h2 : ∀ j ∈ s, x j = b j
        · rw [ite_eq_left (And.intro h1 h2), ite_eq_left h1, ite_eq_left h2, one_mul]
        · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_left h2, zero_mul]
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right h2, zero_mul]
      rw [he, Finset.card_insert_of_notMem hi, Nat.add_comm]
      exact (literal_degree i (b i)).mul ih

/-- Fair k-wise independence stated directly on cylinders. -/
def KWiseFair (k : ℕ) (μ : Distribution (Cube n)) : Prop :=
  ∀ (S : Finset (Fin n)) (b : Fin n → Bool), S.card ≤ k →
    expect μ.mass (fun x => ind (∀ i ∈ S, x i = b i)) = (1/2 : ℝ)^S.card

theorem KWiseFair.marginalMatch (hμ : KWiseFair k μ) (hν : KWiseFair k ν) :
    MarginalMatch k μ ν := fun S b hS => (hμ S b hS).trans (hν S b hS).symm

/-- Delete terms wider than s, keeping their original indices. -/
def truncate (A : Fin m → Term n) (s : ℕ) (i : Fin m) (x : Cube n) : Prop :=
  (A i).support.card ≤ s ∧ (A i).holds x

theorem truncate_degree (A : Fin m → Term n) (s : ℕ) (i : Fin m) :
    DegreeLE n s (fun x => ind (truncate A s i x)) := by
  classical
  by_cases h : (A i).support.card ≤ s
  · simpa [truncate, h] using (A i).ind_degree.weaken h
  · have hz : (fun x => ind (truncate A s i x)) = (fun _ => (0 : ℝ)) := by
      funext x
      simp [truncate, ind, h]
    rw [hz]
    exact .const 0

/-- Width reduction, in the form of Lemma 2 of Razborov's note.
Both laws must have fair marginals up to the cutoff. -/
theorem bias_truncate_le (μ ν : Distribution (Cube n)) (A : Fin m → Term n)
    (s k : ℕ) (hs : s ≤ k) (hμ : KWiseFair k μ) (hν : KWiseFair k ν) :
    |expect μ.mass (dnf fun i => (A i).holds) -
        expect ν.mass (dnf fun i => (A i).holds)| ≤
    |expect μ.mass (dnf (truncate A s)) - expect ν.mass (dnf (truncate A s))| +
       (m : ℝ) * (1/2 : ℝ)^s := by
  classical
  let F := dnf fun i => (A i).holds
  let G := dnf (truncate A s)
  let q (i : Fin m) (x : Cube n) := ind (s < (A i).support.card ∧ (A i).holds x)
  have each (σ : Distribution (Cube n)) (hσ : KWiseFair k σ) (i : Fin m) :
      expect σ.mass (q i) ≤ (1/2 : ℝ)^s := by
    by_cases h : s < (A i).support.card
    · obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq (show s ≤ (A i).support.card from h.le)
      calc
        _ ≤ expect σ.mass (fun x => ind (∀ j ∈ S, x j = (A i).bits j)) := by
          apply expect_mono
          intro x
          by_cases hx : q i x = 0
          · rw [hx]; exact ind_nonneg _
          · have ha : (A i).holds x := by
              by_contra hn
              exact hx (by simp [q, ind, hn])
            have hb : ∀ j ∈ S, x j = (A i).bits j := fun j hj => ha j (hS hj)
            have hq : q i x = 1 := by unfold q ind; exact ite_eq_left ⟨h,ha⟩
            rw [hq, show ind (∀ j ∈ S, x j = (A i).bits j) = 1 by unfold ind; exact ite_eq_left hb]
        _ = _ := by rw [hσ S (A i).bits (hSc ▸ hs), hSc]
    · have hz : ∀ x, q i x = 0 := fun x => by simp [q, ind, h]
      simp only [expect, hz, mul_zero, Finset.sum_const_zero]
      positivity
  have pt (x : Cube n) : 0 ≤ F x - G x ∧ F x - G x ≤ ∑ i, q i x := by
    by_cases hg : ∃ i, truncate A s i x
    · obtain ⟨i,hi⟩ := show ∃ i, truncate A s i x from hg
      have hf : ∃ i, (A i).holds x := ⟨i,hi.2⟩
      have hz : F x - G x = 0 := by simp [F, G, dnf, ind, hf, hg]
      rw [hz]
      exact ⟨le_rfl, Finset.sum_nonneg fun _ _ => ind_nonneg _⟩
    · by_cases hf : ∃ i, (A i).holds x
      · obtain ⟨i,hi⟩ := show ∃ i, (A i).holds x from hf
        have hl : s < (A i).support.card := Nat.lt_of_not_ge (fun h => hg ⟨i,h,hi⟩)
        have hq : q i x = 1 := by unfold q ind; exact ite_eq_left ⟨hl,hi⟩
        have hb : (1 : ℝ) ≤ ∑ j, q j x := by
          rw [← hq]
          exact Finset.single_le_sum (fun j _ => ind_nonneg _) (Finset.mem_univ i)
        simp [F,G,dnf,ind,hf,hg,hb]
      · have hz : F x - G x = 0 := by simp [F,G,dnf,ind,hf,hg]
        rw [hz]
        exact ⟨le_rfl,Finset.sum_nonneg fun _ _ => ind_nonneg _⟩
  have bounds (σ : Distribution (Cube n)) (hσ : KWiseFair k σ) :
      0 ≤ expect σ.mass F - expect σ.mass G ∧
      expect σ.mass F - expect σ.mass G ≤ (m : ℝ) * (1/2 : ℝ)^s := by
    rw [← expect_sub]
    constructor
    · exact Finset.sum_nonneg (fun x _ => mul_nonneg (σ.nonneg x) (pt x).1)
    · calc
        _ ≤ expect σ.mass (fun x => ∑ i, q i x) := expect_mono σ (fun x => (pt x).2)
        _ = ∑ i, expect σ.mass (q i) := expect_sum σ.mass Finset.univ q
        _ ≤ ∑ _ : Fin m, (1/2 : ℝ)^s := Finset.sum_le_sum (fun i _ => each σ hσ i)
        _ = _ := by simp
  have h₁ := bounds μ hμ
  have h₂ := bounds ν hν
  have h₃ := le_abs_self (expect μ.mass G - expect ν.mass G)
  have h₄ := neg_abs_le (expect μ.mass G - expect ν.mass G)
  change |expect μ.mass F - expect ν.mass F| ≤ _
  apply abs_le.mpr
  change -( |expect μ.mass G - expect ν.mass G| + _) ≤ _ ∧
    _ ≤ |expect μ.mass G - expect ν.mass G| + _
  exact ⟨by linarith, by linarith⟩

/-- The finite Bazzi–Razborov reduction from prefix approximation to DNF bias.
The low-degree approximation bound is an explicit input, not an added axiom. -/
theorem dnf_bias_of_truncated_prefix_approximation
    (μ ν : Distribution (Cube n)) (A : Fin m → Term n)
    (g : Fin m → Cube n → ℝ) (s d k : ℕ) (ε : ℝ)
    (hk : s + ((s+d)+(s+d)) ≤ k)
    (hμ : KWiseFair k μ) (hν : KWiseFair k ν)
    (hg : ∀ i, DegreeLE n d (g i))
    (he : ∀ i, expect ν.mass (fun x => (prefixOR (truncate A s) i x - g i x)^2) ≤ ε) :
    |expect μ.mass (dnf fun i => (A i).holds) -
        expect ν.mass (dnf fun i => (A i).holds)| ≤
      (m : ℝ)^3 * ε + (m : ℝ) * (1/2 : ℝ)^s := by
  have h := bias_truncate_le μ ν A s k (by omega) hμ hν
  have hb := bias_of_prefix_approximation μ ν (truncate A s) g s d k ε
    (truncate_degree A s) hg he hk (hμ.marginalMatch hν)
  exact h.trans (add_le_add hb le_rfl)

#print axioms Term.ind_degree
#print axioms bias_truncate_le
#print axioms expect_eq_of_degree
#print axioms first_hit
#print axioms prefix_zero_approximation
#print axioms bias_of_zero_approximation
#print axioms bias_of_prefix_approximation
#print axioms dnf_bias_of_truncated_prefix_approximation
end BazziRazborov
