import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Nonuniform restriction mass and the weighted encoding argument.
The generic code-tree estimate is independent of a particular DNF encoder. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

def localMass (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

def restrictionMass {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (r : ι → Option Bool) : ℝ := ∏ i, localMass (p i) (r i)

def odds (p : ℝ) : ℝ := 2*p/(1-p)

theorem localMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (r : Option Bool) :
    0 ≤ localMass p r := by cases r <;> simp [localMass] <;> linarith

theorem localMass_total (p : ℝ) : (∑ r : Option Bool, localMass p r) = 1 := by
  simp [Fintype.sum_option, Fintype.sum_bool, localMass] <;> ring

theorem restrictionMass_total {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (∑ r : ι → Option Bool, restrictionMass p r) = 1 := by
  classical
  unfold restrictionMass
  -- Factor the sum using the finite dependent-product identity.
  calc
    _ = ∏ i, ∑ v : Option Bool, localMass (p i) v := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = 1 := by simp only [localMass_total, Finset.prod_const_one]

theorem restrictionMass_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (r : ι → Option Bool) :
    0 ≤ restrictionMass p r :=
  Finset.prod_nonneg (fun i _ => localMass_nonneg (hp i) (hp' i) (r i))

theorem odds_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) : 0 ≤ odds p :=
  div_nonneg (mul_nonneg (by norm_num) hp) (by linarith)

theorem odds_le_four {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/100) : odds p ≤ 4*p := by
  unfold odds
  apply (div_le_iff₀ (by linarith : 0 < 1-p)).2
  nlinarith [mul_nonneg hp (show 0 ≤ 1-2*p by linarith)]

/-- Exact mass ratio in multiplicative form (also valid when other factors vanish). -/
theorem restrictionMass_fix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, p i < 1) (r s : ι → Option Bool) (U : Finset ι)
    (hU : ∀ i ∈ U, r i = none ∧ ∃ b, s i = some b)
    (hrest : ∀ i ∉ U, r i = s i) :
    restrictionMass p r = restrictionMass p s * ∏ i ∈ U, odds (p i) := by
  classical
  have hfactor (i : ι) : localMass (p i) (r i) =
      localMass (p i) (s i) * (if i ∈ U then odds (p i) else 1) := by
    by_cases hi : i ∈ U
    · obtain ⟨hr,b,hs⟩ := hU i hi
      rw [hr,hs,if_pos hi]
      simp only [localMass, odds]
      field_simp [show 1-p i ≠ 0 by linarith [hp i]] <;> ring
    · simp [hi,hrest i hi]
  unfold restrictionMass
  rw [Finset.prod_congr rfl (fun i _ => hfactor i), Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  simp

/-- A positive product over all nonempty subsets is the local encoding cost.
The factor 4 accounts for branch directions and an exponential tail marker. -/
def subsetCost {ι : Type*} (p : ι → ℝ) (U : Finset ι) : ℝ :=
  ∏ i ∈ U, (4*odds (p i))

theorem subsetCost_bound {ι : Type*} [DecidableEq ι] (C : Finset ι)
    (p : ι → ℝ) (hp : ∀ i ∈ C, 0 ≤ p i)
    (hp' : ∀ i ∈ C, p i ≤ 1/100) (hs : (∑ i ∈ C, p i) ≤ 1/100) :
    (∑ U ∈ C.powerset.erase ∅, subsetCost p U) ≤ 1/2 := by
  classical
  have hem : (∅ : Finset ι) ∈ C.powerset := by simp
  have hsum := Finset.sum_erase_add C.powerset (subsetCost p) hem
  have hprod : (∑ U ∈ C.powerset, subsetCost p U) = ∏ i ∈ C, (1+4*odds (p i)) := by
    unfold subsetCost
    rw [Finset.prod_one_add]
  have hle : (∏ i ∈ C, (1+4*odds (p i))) ≤ Real.exp (16/100) := by
    calc
      _ ≤ ∏ i ∈ C, Real.exp (16*p i) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          have hn := odds_nonneg (hp i hi) (show p i < 1 by linarith [hp' i hi])
          linarith
        · intro i hi
          have ho := odds_le_four (hp i hi) (hp' i hi)
          linarith [Real.add_one_le_exp (16*p i)]
      _ = Real.exp (16*(∑ i ∈ C, p i)) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hlog : (16:ℝ)/100 ≤ Real.log (3/2) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)/3)
    rw [show (2:ℝ)/3 = (3/2)⁻¹ by norm_num, Real.log_inv] at hh
    linarith
  have hlast : Real.exp (16/100) ≤ 3/2 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<3/2)]
    exact Real.exp_le_exp.mpr hlog
  rw [hprod, show subsetCost p (∅ : Finset ι) = 1 by simp [subsetCost]] at hsum
  linarith

/-- An arbitrary adaptive code tree, allowing the next term to depend on all
previous code blocks. The proof does not replace adaptive choices by a fixed term. -/
def codeMass {A State : Type*} (choices : State → Finset A)
    (step : State → A → State) (cost : State → A → ℝ) : ℕ → State → ℝ
  | 0, _ => 1
  | n+1, s => ∑ a ∈ choices s, cost s a * codeMass choices step cost n (step s a)

theorem codeMass_le {A State : Type*} (choices : State → Finset A)
    (step : State → A → State) (cost : State → A → ℝ)
    (hc : ∀ s a, a ∈ choices s → 0 ≤ cost s a)
    (hs : ∀ s, (∑ a ∈ choices s, cost s a) ≤ 1/2) (n : ℕ) (s : State) :
    codeMass choices step cost n s ≤ (1/2:ℝ)^n := by
  induction n generalizing s with
  | zero => simp [codeMass]
  | succ n ih =>
    simp only [codeMass, pow_succ]
    calc
      _ ≤ ∑ a ∈ choices s, cost s a * (1/2:ℝ)^n :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih _) (hc s a ha)
      _ = (∑ a ∈ choices s, cost s a)*(1/2:ℝ)^n := by rw [Finset.sum_mul]
      _ ≤ (1/2:ℝ)*(1/2:ℝ)^n := mul_le_mul_of_nonneg_right (hs s) (by positivity)
      _ = _ := mul_comm _ _

theorem geometric_half_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/2:ℝ)^(j+1)) ≤ 1 := by
  have h : (∑ j ∈ Finset.range n, (1/2:ℝ)^(j+1)) + (1/2:ℝ)^n = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  linarith [show 0 ≤ (1/2:ℝ)^n by positivity]

/-- The final mass argument: if each encoded fiber has tilted mass at most
one, and every bad restriction records at least t queries, the bad mass is
at most 2^{-t}. The encoder-specific fiber inequality is explicit. -/
theorem switching_of_fibers {R : Type*} [Fintype R] [DecidableEq R]
    (bad : Finset R) (encode : R → R) (mass tilt : R → ℝ) (t : ℕ)
    (hm : ∀ r, 0 ≤ mass r) (ht : ∀ r ∈ bad, (2:ℝ)^t * mass r ≤ tilt r)
    (hf : ∀ s, (∑ r ∈ bad.filter (fun r => encode r = s), tilt r) ≤ mass s)
    (hn : (∑ r, mass r) = 1) : (∑ r ∈ bad, mass r) ≤ (1/2:ℝ)^t := by
  classical
  have h : (2:ℝ)^t * (∑ r ∈ bad, mass r) ≤ 1 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ r ∈ bad, tilt r := Finset.sum_le_sum ht
      _ = ∑ s, ∑ r ∈ bad.filter (fun r => encode r = s), tilt r := by
        symm
        rw [Finset.sum_fiberwise_eq_sum_filter]
        simp
      _ ≤ ∑ s, mass s := Finset.sum_le_sum fun s _ => hf s
      _ = 1 := hn
  calc
    _ ≤ 1/(2:ℝ)^t := (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
    _ = _ := by rw [div_pow, one_pow]

end
end WeightedCRT
