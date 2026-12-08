import V11ArithmeticSpec
import V11KernelCover

/-! Reduction of arbitrary simultaneous congruences to one congruence.
    The sole probabilistic input here is the mass of ONE residue class;
    there is no assumption of joint independence of forbidden classes. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8
noncomputable section

private theorem sum_on_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i : S, f i.val) = ∑ i ∈ S, f i := by
  classical
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

theorem avg_on_fixing (B y : ℕ) (f : ℕ → ℝ) :
    avg (fun z : fixingResidues B y => f z.val) = rawMean B y f := by
  classical
  unfold avg rawMean
  rw [sum_on_finset]
  simp

def atom (m a z : ℕ) : ℝ := if z % m = a % m then 1 else 0

theorem atom_nonneg (m a z : ℕ) : 0 ≤ atom m a z := by
  unfold atom
  split_ifs <;> norm_num

theorem tuple_modEq {k : ℕ} (s : Fin k → ℕ) (a b : ℕ)
    (h : ∀ j, a % s j = b % s j) : a % tupleLCM s = b % tupleLCM s := by
  classical
  rcases le_total a b with hab | hba
  · apply (Nat.modEq_iff_dvd' hab).mpr
    unfold tupleLCM
    exact Finset.lcm_dvd (fun j _ => (Nat.modEq_iff_dvd' hab).mp (h j))
  · symm
    apply (Nat.modEq_iff_dvd' hba).mpr
    unfold tupleLCM
    exact Finset.lcm_dvd (fun j _ => (Nat.modEq_iff_dvd' hba).mp (h j).symm)

theorem divisor_tupleLCM {k : ℕ} (s : Fin k → ℕ) (j : Fin k) :
    s j ∣ tupleLCM s := by
  classical
  exact Finset.dvd_lcm (f := s) (Finset.mem_univ j)

theorem tupleLCM_dvd {k M : ℕ} (s : Fin k → ℕ) (hs : ∀ j, s j ∣ M) :
    tupleLCM s ∣ M := by
  classical
  exact Finset.lcm_dvd (fun j _ => hs j)

theorem prod_atom_eq {k : ℕ} (s a : Fin k → ℕ) (z : ℕ) :
    (∏ j, atom (s j) (a j) z) =
      if ∀ j, z % s j = a j % s j then 1 else 0 := by
  classical
  by_cases h : ∀ j, z % s j = a j % s j
  · rw [if_pos h]
    simp [atom,h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [atom,hj])

/-- Every consistent tuple of congruences defines exactly one residue
    modulo the least common multiple. Inconsistent tuples contribute 0. -/
theorem prod_atom_of_witness {k : ℕ} (s a : Fin k → ℕ) (z₀ : ℕ)
    (hz₀ : ∀ j, z₀ % s j = a j % s j) (z : ℕ) :
    (∏ j, atom (s j) (a j) z) = atom (tupleLCM s) z₀ z := by
  classical
  rw [prod_atom_eq]
  unfold atom
  have he : (∀ j, z % s j = a j % s j) ↔ z % tupleLCM s = z₀ % tupleLCM s := by
    constructor
    · intro h
      exact tuple_modEq s z z₀ (fun j => (h j).trans (hz₀ j).symm)
    · intro h j
      have hh : Nat.ModEq (tupleLCM s) z z₀ := h
      exact (Nat.ModEq.of_dvd (divisor_tupleLCM s j) hh).trans (hz₀ j)
  by_cases h : z % tupleLCM s = z₀ % tupleLCM s
  · simp [h, he.mpr h]
  · have hn : ¬ (∀ j, z % s j = a j % s j) := fun hh => h (he.mp hh)
    rw [if_neg hn, if_neg h]

/-- A fixed-class mass bound suffices for all correlations of residue atoms.
    `C` may incorporate conditioning on the base progression. -/
theorem joint_atom_of_fiber {Z : Type*} [Fintype Z] (zval : Z → ℕ)
    {k : ℕ} (s a : Fin k → ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hfiber : ∀ b, avg (fun z => atom (tupleLCM s) b (zval z)) ≤ C) :
    avg (fun z => ∏ j, atom (s j) (a j) (zval z)) ≤ C := by
  classical
  by_cases h : ∃ z₀ : Z, ∀ j, zval z₀ % s j = a j % s j
  · obtain ⟨z₀,hz₀⟩ := h
    simp_rw [prod_atom_of_witness s a (zval z₀) hz₀]
    exact hfiber (zval z₀)
  · have hz (z : Z) : (∏ j, atom (s j) (a j) (zval z)) = 0 := by
      rw [prod_atom_eq, if_neg (fun hh => h ⟨z,hh⟩)]
    simp_rw [hz]
    simpa [avg] using hC

theorem avg_mul_const {Z : Type*} [Fintype Z] (f : Z → ℝ) (b : ℝ) :
    avg (fun z => b * f z) = b * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

/-- Each term is a nonnegative weighted sum of atoms. Expand the product,
    apply the preceding joint-atom lemma term by term and sum. This handles
    the multiplicities of projected forbidden classes, including repeats. -/
theorem joint_weighted_atoms {Z : Type*} [Fintype Z] (zval : Z → ℕ)
    {k : ℕ} (s : Fin k → ℕ) (A : Fin k → Type*) [∀ j, Fintype (A j)]
    (res : ∀ j, A j → ℕ) (w : ∀ j, A j → ℝ) (hw : ∀ j a, 0 ≤ w j a)
    (C : ℝ) (hC : 0 ≤ C)
    (hfiber : ∀ b, avg (fun z => atom (tupleLCM s) b (zval z)) ≤ C) :
    avg (fun z => ∏ j, ∑ a : A j, w j a * atom (s j) (res j a) (zval z)) ≤
      C * ∏ j, ∑ a : A j, w j a := by
  classical
  have he (z : Z) :
      (∏ j, ∑ a : A j, w j a * atom (s j) (res j a) (zval z)) =
        ∑ t : (j : Fin k) → A j,
          (∏ j, w j (t j)) * ∏ j, atom (s j) (res j (t j)) (zval z) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_mul_distrib]
  simp_rw [he]
  rw [avg_sum]
  calc
    _ ≤ ∑ t : (j : Fin k) → A j, (∏ j, w j (t j)) * C := by
      apply Finset.sum_le_sum
      intro t _
      rw [avg_mul_const]
      exact mul_le_mul_of_nonneg_left
        (joint_atom_of_fiber zval s (fun j => res j (t j)) C hC hfiber)
        (Finset.prod_nonneg (fun j _ => hw j (t j)))
    _ = _ := by
      rw [← Finset.sum_mul, ← Fintype.prod_sum]
      ring

/-- This is the exact remaining QR counting premise, reduced from all
    tuples to a single residue of a divisor of the fixed modulus. -/
def FixingFiberBound (B y : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ fixedMod B y → ∀ b : ℕ,
    rawMean B y (atom d b) ≤ 840 * (2:ℝ)^d.primeFactors.card / (d.totient:ℝ)

def rawBase (y : ℕ) (c : ℝ) (R : ℕ) : ℝ :=
  c ^ (roughPart y R).primeFactors.card / ((roughPart y R).totient : ℝ)

def rawEnvelope (W : Family) (y : ℕ) (c : ℝ) (R : ℕ) : ℝ :=
  rawBase y c R * (W R).card

def fiberKernel (d : ℕ) : ℝ :=
  840 * (2:ℝ)^d.primeFactors.card / (d.totient:ℝ)

theorem fiberKernel_nonneg (d : ℕ) : 0 ≤ fiberKernel d := by
  unfold fiberKernel
  positivity

theorem rawBase_nonneg (y : ℕ) (c : ℝ) (hc : 0 ≤ c) (R : ℕ) :
    0 ≤ rawBase y c R := by
  unfold rawBase
  positivity

theorem rawEnvelope_nonneg (W : Family) (y : ℕ) (c : ℝ) (hc : 0 ≤ c) (R : ℕ) :
    0 ≤ rawEnvelope W y c R := by
  unfold rawEnvelope
  exact mul_nonneg (rawBase_nonneg y c hc R) (by positivity)

theorem rawWeight_eq_atoms (W : Family) (y : ℕ) (c : ℝ) (R z : ℕ) :
    rawWeight W y c R z =
      ∑ u : W R, rawBase y c R * atom (smallPart y R) u.val.val z := by
  classical
  rw [← Finset.mul_sum, sum_on_finset (W R) (fun u => atom (smallPart y R) u.val z)]
  have he : (∑ u ∈ W R, atom (smallPart y R) u.val z) = ((compatible W y R z).card:ℝ) := by
    calc
      _ = ∑ u ∈ compatible W y R z, (1:ℝ) := by
        unfold atom compatible
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : z % smallPart y R = u.val % smallPart y R <;> simp [h, eq_comm]
      _ = _ := by simp
  rw [he]
  unfold rawWeight rawBase
  ring

/-- The concrete raw weights are weighted congruence atoms. Only the
    one-class CRT count and divisibility of the small parts are required. -/
theorem joint_raw_of_fiber (W : Family) (B y : ℕ) (c : ℝ) (hc : 0 ≤ c)
    {k : ℕ} (R : Fin k → ℕ)
    (hsmall : ∀ j, smallPart y (R j) ∣ fixedMod B y)
    (hfiber : FixingFiberBound B y) :
    avg (fun z : fixingResidues B y => ∏ j, rawWeight W y c (R j) z.val) ≤
      fiberKernel (tupleLCM (fun j => smallPart y (R j))) *
        ∏ j, rawEnvelope W y c (R j) := by
  classical
  let s : Fin k → ℕ := fun j => smallPart y (R j)
  have hdvd : tupleLCM s ∣ fixedMod B y := tupleLCM_dvd s hsmall
  have hf (b : ℕ) : avg (fun z : fixingResidues B y => atom (tupleLCM s) b z.val) ≤
      fiberKernel (tupleLCM s) := by
    rw [avg_on_fixing]
    exact hfiber _ hdvd b
  have h := joint_weighted_atoms (fun z : fixingResidues B y => z.val) s
    (fun j => (W (R j) : Type))
    (fun _ u => u.val.val) (fun j _ => rawBase y c (R j))
    (fun j _ => rawBase_nonneg y c hc (R j))
    (fiberKernel (tupleLCM s)) (fiberKernel_nonneg _) hf
  change avg (fun z : fixingResidues B y => ∏ j, ∑ u : W (R j),
    rawBase y c (R j) * atom (smallPart y (R j)) u.val.val z.val) ≤ _ at h
  simp_rw [← rawWeight_eq_atoms] at h
  have he (j : Fin k) : (∑ _u : W (R j), rawBase y c (R j)) = rawEnvelope W y c (R j) := by
    simp [rawEnvelope, mul_comm]
  simp_rw [he] at h
  exact h

/-- Deterministic divisor-cover sum; the only dependence on z is gone. -/
def coveredEnvelope (W : Family) (y : ℕ) (c : ℝ) (I : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ R ∈ I, if smallPart y R ∣ d then rawEnvelope W y c R else 0

def deterministicMoment (W : Family) (B y : ℕ) (c : ℝ) (I : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ d ∈ (fixedMod B y).divisors, fiberKernel d * (coveredEnvelope W y c I d)^k

theorem raw_moment_le_deterministic (W : Family) (B y : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (I : Finset ℕ) (k : ℕ)
    (hsmall : ∀ R ∈ I, smallPart y R ∣ fixedMod B y)
    (hfiber : FixingFiberBound B y) :
    rawMean B y (fun z => (∑ R ∈ I, rawWeight W y c R z)^k) ≤
      deterministicMoment W B y c I k := by
  classical
  let M := fixedMod B y
  let D := M.divisors
  have hM : M ≠ 0 := (smallPart_pos y (Nat.lcmUpto B)).ne'
  let pick (t : Fin k → I) : D :=
    ⟨tupleLCM (fun j => smallPart y (t j).val), Nat.mem_divisors.mpr
      ⟨tupleLCM_dvd _ (fun j => hsmall (t j).val (t j).property), hM⟩⟩
  have h := moment_of_selected_cover k
    (fun (z : fixingResidues B y) (R : I) => rawWeight W y c R.val z.val)
    (fun (d : D) (R : I) => smallPart y R.val ∣ d.val)
    (fun R => rawEnvelope W y c R.val) (fun d => fiberKernel d.val)
    (fun R => rawEnvelope_nonneg W y c hc R.val) (fun d => fiberKernel_nonneg d.val)
    pick (fun t j => divisor_tupleLCM (fun j => smallPart y (t j).val) j)
    (fun t => joint_raw_of_fiber W B y c hc (fun j => (t j).val)
      (fun j => hsmall (t j).val (t j).property) hfiber)
  have he (d : D) :
      (∑ R : I, masked (fun (d : D) (R : I) => smallPart y R.val ∣ d.val)
        (fun R => rawEnvelope W y c R.val) d R) = coveredEnvelope W y c I d.val := by
    unfold coveredEnvelope
    rw [← sum_on_finset I (fun R => if smallPart y R ∣ d.val then rawEnvelope W y c R else 0)]
    apply Finset.sum_congr rfl
    intro R _
    by_cases hR : smallPart y R.val ∣ d.val <;> simp [masked, hR]
  simp_rw [he] at h
  simp_rw [fun z : fixingResidues B y => sum_on_finset I (fun R => rawWeight W y c R z.val)] at h
  rw [avg_on_fixing B y (fun z => (∑ R ∈ I, rawWeight W y c R z)^k),
    sum_on_finset D (fun d => fiberKernel d * (coveredEnvelope W y c I d)^k)] at h
  exact h

/-- Scaling is exact, including empty finite sums. -/
theorem rawMean_scaled_pow (B y k : ℕ) (f : ℕ → ℝ) (lam : ℝ) :
    rawMean B y (fun z => (f z / lam)^k) = rawMean B y (fun z => (f z)^k) / lam^k := by
  unfold rawMean
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  ring


end
end PrimeAvoidanceV11
