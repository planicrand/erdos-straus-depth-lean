import WeightedCRT.WeightedSwitchingLemma
import TCSlib.BooleanAnalysis.Switching

/-! Direct adaptive decoding by sets of queried variables. The branch bits
are subsets of the queried set. The term at the next node is computed from
the current restriction, never encoded as an arbitrary term number. -/
namespace WeightedCRT.DirectSwitching
open scoped BigOperators
open SwitchingLemma
noncomputable section
set_option maxHeartbeats 600000
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev R (n : ℕ) := Restriction n
abbrev S (n : ℕ) := Finset (Fin n)

def termVars {n : ℕ} (C : Term n) : S n := (C.map Literal.var).toFinset

def firstTerm {n : ℕ} (F : DNF n) (r : R n) : Option (Term n) :=
  F.terms.find? (fun C => decide (¬Term.killedBy C r))

def firstVars {n : ℕ} (F : DNF n) (r : R n) : S n :=
  ((firstTerm F r).map termVars).getD ∅

def write {n : ℕ} (U : S n) (a : Fin n → Bool) (r : R n) : R n :=
  fun i => if i ∈ U then some (a i) else r i

def branch {n : ℕ} (U V : S n) (r : R n) : R n :=
  write U (fun i => decide (i ∈ V)) r

def clear {n : ℕ} (U : S n) (r : R n) : R n :=
  fun i => if i ∈ U then none else r i

/-- The support-set decoder, allowing an arbitrary valid branch assignment.
Only disjoint supports are combined. Finite unions discard duplicate codes;
this can only decrease total nonnegative mass. -/
def codes {n : ℕ} (F : DNF n) : ℕ → R n → Finset (S n)
  | 0, _ => {∅}
  | k+1, r => ((firstVars F r).powerset.erase ∅).biUnion fun U =>
      U.powerset.biUnion fun V =>
        ((codes F k (branch U V r)).filter (fun T => Disjoint U T)).image (fun T => U ∪ T)

theorem mem_codes_succ {n : ℕ} (F : DNF n) (k : ℕ) (r : R n)
    (U V T : S n) (hU : U ⊆ firstVars F r) (hne : U ≠ ∅)
    (hV : V ⊆ U) (hT : T ∈ codes F k (branch U V r)) (hd : Disjoint U T) :
    U ∪ T ∈ codes F (k+1) r := by
  simp only [codes, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset,
    Finset.mem_image, Finset.mem_filter]
  exact ⟨U,⟨hne,hU⟩,V,hV,T,⟨hT,hd⟩,rfl⟩

def tiltWeight {n : ℕ} (p : Fin n → ℝ) (U : S n) : ℝ :=
  ∏ i ∈ U, (2 * odds (p i))

theorem tilt_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100)
    (U : S n) : 0 ≤ tiltWeight p U := by
  apply Finset.prod_nonneg
  intro i hi
  exact mul_nonneg (by norm_num) (odds_nonneg (hp i).1 (by linarith [(hp i).2]))

theorem tilt_union {n : ℕ} (p : Fin n → ℝ) (U T : S n) (hd : Disjoint U T) :
    tiltWeight p (U ∪ T) = tiltWeight p U * tiltWeight p T := by
  simp [tiltWeight, Finset.prod_union hd]

/-- Elementary finite-union bound. Kept local to avoid depending on the
orientation of library lemmas about sums over overlapping finite unions. -/
theorem sum_union_le' {A : Type*} [DecidableEq A] (a b : Finset A) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ a ∪ b, f x) ≤ (∑ x ∈ a, f x)+(∑ x ∈ b, f x) := by
  have he : a ∪ b = a ∪ (b \ a) := by ext x; simp
  rw [he,Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx))]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)) _

theorem sum_biUnion_le' {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (g : A → Finset B) (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion g, f x) ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le' (g a) (s.biUnion g) f hf).trans (add_le_add_right ih _)

/-- An image may identify codes, so use an inequality rather than an
unjustified injectivity assumption. -/
theorem sum_image_le' {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (g : A → B) (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.image g, f x) ≤ ∑ a ∈ s, f (g a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem h]; linarith [hf (g a)]
    · rw [Finset.sum_insert h]; exact add_le_add_right ih _

theorem sum_filter_le' {A : Type*} [DecidableEq A] (s : Finset A) (P : A → Prop) [DecidablePred P]
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.filter P, f x) ≤ ∑ x ∈ s, f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hf x)

theorem firstVars_mass {n : ℕ} (F : DNF n) (p : Fin n → ℝ)
    (hwidth : ∀ C ∈ F.terms, (∑ i ∈ termVars C, p i) ≤ 1/100) (r : R n) :
    (∑ i ∈ firstVars F r, p i) ≤ 1/100 := by
  unfold firstVars firstTerm
  cases he : F.terms.find? (fun C => decide (¬Term.killedBy C r)) with
  | none => norm_num [he]
  | some C =>
    simpa [he] using hwidth C (List.mem_of_find?_eq_some he)

/-- Each adaptive decoder level costs at most 1/2. No encoder-fiber
estimate is assumed. -/
theorem codes_mass {n : ℕ} (F : DNF n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100)
    (hwidth : ∀ C ∈ F.terms, (∑ i ∈ termVars C, p i) ≤ 1/100)
    (k : ℕ) (r : R n) : (∑ U ∈ codes F k r, tiltWeight p U) ≤ (1/2:ℝ)^k := by
  induction k generalizing r with
  | zero => simp [codes,tiltWeight]
  | succ k ih =>
    let A := (firstVars F r).powerset.erase ∅
    let g := fun (U V : S n) => ((codes F k (branch U V r)).filter (fun T => Disjoint U T)).image (fun T => U ∪ T)
    have hlocal (U V : S n) : (∑ T ∈ g U V, tiltWeight p T) ≤ tiltWeight p U * (1/2:ℝ)^k := by
      dsimp [g]
      calc
        _ ≤ ∑ T ∈ (codes F k (branch U V r)).filter (fun T => Disjoint U T), tiltWeight p (U ∪ T) :=
          sum_image_le' _ _ _ (tilt_nonneg p hp)
        _ = ∑ T ∈ (codes F k (branch U V r)).filter (fun T => Disjoint U T), tiltWeight p U * tiltWeight p T := by
          apply Finset.sum_congr rfl
          intro T hT
          exact tilt_union p U T (Finset.mem_filter.mp hT).2
        _ ≤ tiltWeight p U * (1/2:ℝ)^k := by
          rw [← Finset.mul_sum]
          have hfilter :
              (∑ T ∈ (codes F k (branch U V r)).filter (fun T => Disjoint U T), tiltWeight p T) ≤
                ∑ T ∈ codes F k (branch U V r), tiltWeight p T :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun T _ _ => tilt_nonneg p hp T)
          exact mul_le_mul_of_nonneg_left (hfilter.trans (ih (branch U V r))) (tilt_nonneg p hp U)
    have hfactor (U : S n) : (2:ℝ)^U.card * tiltWeight p U = subsetCost p U := by
      calc
        _ = (∏ i ∈ U, (2:ℝ)) * (∏ i ∈ U, 2 * odds (p i)) := by
          rw [Finset.prod_const, tiltWeight]
        _ = _ := by
          unfold subsetCost
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i hi; ring
    calc
      _ ≤ ∑ U ∈ A, ∑ T ∈ U.powerset.biUnion (g U), tiltWeight p T := by
        simp only [codes]
        exact sum_biUnion_le' A (fun U => U.powerset.biUnion (g U)) (tiltWeight p) (tilt_nonneg p hp)
      _ ≤ ∑ U ∈ A, ∑ V ∈ U.powerset, ∑ T ∈ g U V, tiltWeight p T := by
        exact Finset.sum_le_sum (fun U _ => sum_biUnion_le' _ _ _ (tilt_nonneg p hp))
      _ ≤ ∑ U ∈ A, ∑ V ∈ U.powerset, tiltWeight p U * (1/2:ℝ)^k := by
        exact Finset.sum_le_sum (fun U _ => Finset.sum_le_sum (fun V _ => hlocal U V))
      _ = ∑ U ∈ A, subsetCost p U * (1/2:ℝ)^k := by
        apply Finset.sum_congr rfl
        intro U hU
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, hfactor]
      _ = (∑ U ∈ A, subsetCost p U) * (1/2:ℝ)^k := by rw [Finset.sum_mul]
      _ ≤ (1/2:ℝ)*(1/2:ℝ)^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact subsetCost_bound _ p (fun i _ => (hp i).1) (fun i _ => (hp i).2) (firstVars_mass F p hwidth r)
      _ = _ := by rw [pow_succ, mul_comm]

end
end WeightedCRT.DirectSwitching
