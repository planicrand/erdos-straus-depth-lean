import V11ArithmeticReduction
import V13AffineMean

/-! Finite deterministic moment bounds via weighted Jensen and the
smooth-part marginal. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def kernelBudget (y k : ℕ) : ℝ :=
  840*(Real.exp 6*(1+Real.log (y:ℝ)))^(eulerExponent k)

def marginalWeight (k s : ℕ) : ℝ :=
  (4:ℝ)^s.primeFactors.card*(s.divisors.card:ℝ)^k/(s:ℝ)

theorem kernelBudget_nonneg (y k : ℕ) (hy : 2 ≤ y) : 0 ≤ kernelBudget y k := by
  have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hl := Real.log_nonneg hy1
  unfold kernelBudget
  positivity

theorem smallPart_dvd_fixedMod {B y R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    smallPart y R ∣ fixedMod B y := by
  have hr := Finset.mem_Icc.mp hR
  have hr0 : R ≠ 0 := by omega
  have hd : R ∣ Nat.lcmUpto B := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, hr.2⟩)
  have hle := (Nat.factorization_le_iff_dvd hr0 (Nat.lcmUpto_ne_zero B)).mpr hd
  apply (Nat.factorization_le_iff_dvd (smallPart_pos y R).ne'
    (smallPart_pos y (Nat.lcmUpto B)).ne').mp
  intro p
  rw [smallPart_factorization,smallPart_factorization]
  by_cases hp : p ∈ R.primeFactors ∧ p ≤ y
  · have hpL : p ∈ (Nat.lcmUpto B).primeFactors :=
      primeFactors_subset_of_dvd' hd (Nat.lcmUpto_ne_zero B) hp.1
    rw [if_pos hp,if_pos ⟨hpL,hp.2⟩]
    exact hle p
  · rw [if_neg hp]
    exact Nat.zero_le _

theorem fixing_nonempty_of_bounds {B y : ℕ} (hB : 840 ≤ B) (hy : 7 ≤ y) :
    (fixingResidues B y).Nonempty := by
  apply fixingResidues_nonempty
  have h : 840 ≤ fixedMod B y := Nat.le_of_dvd (smallPart_pos y (Nat.lcmUpto B)) (fixedMod_840_dvd B y hB hy)
  omega

/-- Group by the actual small part of R, not by all divisors of R.
This identity does not need smoothness or primality. -/
theorem group_by_smallPart (y : ℕ) (I : Finset ℕ) (d : ℕ) (hd : d ≠ 0) (f : ℕ → ℝ) :
    (∑ R ∈ I, if smallPart y R ∣ d then f R else 0) =
      ∑ s ∈ d.divisors, ∑ R ∈ I, if smallPart y R = s then f R else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R _
  by_cases hs : smallPart y R ∣ d
  · rw [if_pos hs,Finset.sum_eq_single (smallPart y R)]
    · simp
    · intro s _ hne; simp [Ne.symm hne]
    · intro hn; exact (hn (Nat.mem_divisors.mpr ⟨hs,hd⟩)).elim
  · rw [if_neg hs]
    symm
    apply Finset.sum_eq_zero
    intro s hsm
    have hne : smallPart y R ≠ s := fun he => hs (he ▸ Nat.dvd_of_mem_divisors hsm)
    simp [hne]

theorem coveredEnvelope_nonneg (W : Family) (y : ℕ) (c : ℝ) (I : Finset ℕ) (d : ℕ)
    (hc : 0 ≤ c) : 0 ≤ coveredEnvelope W y c I d := by
  unfold coveredEnvelope
  apply Finset.sum_nonneg
  intro R _
  split_ifs <;> first | exact rawEnvelope_nonneg W y c hc R | positivity

/-- The actual deterministic moment is controlled by the per-small-part
sums and the existing Euler bound. -/
theorem deterministic_regular_bound (W : Family) (B y k : ℕ) (c U : ℝ)
    (I : Finset ℕ) (hy : 2 ≤ y) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (h : ∀ s ∈ (fixedMod B y).divisors,
      (∑ R ∈ I, if smallPart y R = s then rawEnvelope W y c R else 0) ≤ U) :
    deterministicMoment W B y c I k ≤ kernelBudget y k * U^k := by
  classical
  let M := fixedMod B y
  have hM : M ≠ 0 := (smallPart_pos y _).ne'
  have hcover (d : ℕ) (hd : d ∈ M.divisors) :
      coveredEnvelope W y c I d ≤ (d.divisors.card:ℝ)*U := by
    unfold coveredEnvelope
    rw [group_by_smallPart y I d (Nat.pos_of_mem_divisors hd).ne']
    calc
      _ ≤ ∑ s ∈ d.divisors, U := by
        apply Finset.sum_le_sum
        intro s hs
        exact h s (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hs).trans (Nat.dvd_of_mem_divisors hd),hM⟩)
      _ = _ := by simp [nsmul_eq_mul]
  unfold deterministicMoment
  calc
    _ ≤ ∑ d ∈ M.divisors, fiberKernel d*((d.divisors.card:ℝ)*U)^k := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coveredEnvelope_nonneg W y c I d hc) (hcover d hd) _) (fiberKernel_nonneg d)
    _ = (∑ d ∈ M.divisors, fiberKernel d*(d.divisors.card:ℝ)^k)*U^k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fiberKernel_euler_bound B y k hy) (pow_nonneg hU _)

/-- Finite weighted Jensen on a Finset. -/
theorem weighted_power_bound_finset (I : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (a f : ℕ → ℝ) (ha : ∀ R ∈ I, 0 ≤ a R) (hf : ∀ R ∈ I, 0 ≤ f R) :
    (∑ R ∈ I, a R*f R)^k ≤ (∑ R ∈ I,a R)^(k-1)*(∑ R ∈ I,a R*(f R)^k) := by
  classical
  have h := weighted_power_bound k hk (fun R : I => a R.val) (fun R : I => f R.val)
    (fun R => ha R.val R.property) (fun R => hf R.val R.property)
  have hs (g : ℕ → ℝ) : (∑ R : I,g R.val) = ∑ R ∈ I,g R := by
    exact (Finset.sum_subtype I (fun _ => Iff.rfl) g).symm
  rw [hs (fun R => a R*f R),hs a,hs (fun R => a R*(f R)^k)] at h
  exact h

/-- Crude bound retaining just k-1 powers of the per-s harmonic bound;
this is the useful form for large q and the short/exceptional ranges. -/
theorem deterministic_crude_bound (W : Family) (B y k : ℕ) (c U : ℝ)
    (I : Finset ℕ) (hy : 2 ≤ y) (hk : 0 < k) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (h : ∀ s ∈ (fixedMod B y).divisors,
      (∑ R ∈ I, if smallPart y R = s then rawBase y c R else 0) ≤ U) :
    deterministicMoment W B y c I k ≤
      kernelBudget y (k-1)*U^(k-1)*
        (∑ R ∈ I, marginalWeight (k-1) (smallPart y R)*rawBase y c R*((W R).card:ℝ)^k) := by
  classical
  let M := fixedMod B y
  let a (d R : ℕ) : ℝ := if smallPart y R ∣ d then rawBase y c R else 0
  let f (R : ℕ) : ℝ := (W R).card
  have hM : M ≠ 0 := (smallPart_pos y _).ne'
  have ha (d R : ℕ) : 0 ≤ a d R := by
    dsimp [a]; split_ifs <;> first | exact rawBase_nonneg y c hc R | positivity
  have hA (d : ℕ) (hd : d ∈ M.divisors) : (∑ R ∈ I,a d R) ≤ (d.divisors.card:ℝ)*U := by
    dsimp [a]
    rw [group_by_smallPart y I d (Nat.pos_of_mem_divisors hd).ne']
    calc
      _ ≤ ∑ s ∈ d.divisors,U := by
        apply Finset.sum_le_sum
        intro s hs
        exact h s (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hs).trans (Nat.dvd_of_mem_divisors hd),hM⟩)
      _ = _ := by simp [nsmul_eq_mul]
  have he (d : ℕ) : coveredEnvelope W y c I d = ∑ R ∈ I,a d R*f R := by
    unfold coveredEnvelope
    apply Finset.sum_congr rfl
    intro R _
    by_cases h : smallPart y R ∣ d <;> simp [a,f,rawEnvelope,h]
  have hmarg (R : ℕ) :
      (∑ d ∈ M.divisors, if smallPart y R ∣ d then fiberKernel d*(d.divisors.card:ℝ)^(k-1) else 0) ≤
        kernelBudget y (k-1)*marginalWeight (k-1) (smallPart y R) := by
    rw [← Finset.sum_filter]
    have hb := fiberKernel_marginal_bound B y (k-1) (smallPart y R) hy (smallPart_pos y R).ne'
    unfold kernelBudget marginalWeight
    convert hb using 1 <;> ring
  unfold deterministicMoment
  calc
    _ ≤ ∑ d ∈ M.divisors, fiberKernel d*((d.divisors.card:ℝ)*U)^(k-1)*
        (∑ R ∈ I,a d R*(f R)^k) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [he]
      have hj := weighted_power_bound_finset I k hk (a d) f (fun R _ => ha d R) (fun R _ => by positivity)
      have hp := pow_le_pow_left₀ (Finset.sum_nonneg (fun R _ => ha d R)) (hA d hd) (k-1)
      have hs : 0 ≤ ∑ R ∈ I,a d R*(f R)^k := Finset.sum_nonneg (fun R _ => mul_nonneg (ha d R) (by positivity))
      calc
        _ ≤ fiberKernel d*((∑ R ∈ I,a d R)^(k-1)*(∑ R ∈ I,a d R*(f R)^k)) :=
          mul_le_mul_of_nonneg_left hj (fiberKernel_nonneg d)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hs) (fiberKernel_nonneg d)
          simpa only [mul_assoc] using hh
    _ = U^(k-1)*∑ R ∈ I, (∑ d ∈ M.divisors,
          if smallPart y R ∣ d then fiberKernel d*(d.divisors.card:ℝ)^(k-1) else 0)*rawBase y c R*(f R)^k := by
      simp only [mul_pow, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := M.divisors) (t := I)]
      apply Finset.sum_congr rfl
      intro R _
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : smallPart y R ∣ d <;> simp [a,h] <;> ring
    _ ≤ U^(k-1)*∑ R ∈ I, (kernelBudget y (k-1)*marginalWeight (k-1) (smallPart y R))*rawBase y c R*(f R)^k := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hU _)
      apply Finset.sum_le_sum
      intro R _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmarg R) (rawBase_nonneg y c hc R)) (by positivity)
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R _
      dsimp [f]; ring

end
end PrimeAvoidanceV11
