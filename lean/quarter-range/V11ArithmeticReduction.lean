import V12EulerKernel
import V11Quarter

/-! Deterministic divisor sums control the arithmetic moments over fixed
    residues. The single-class counting bound is supplied by V12FixingFiber. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8
noncomputable section

def loadModuli (B y q : ℕ) : Finset ℕ :=
  (Finset.Icc 2 B).filter (fun R => q ∣ roughPart y R)

/-- Explicit deterministic arithmetic input. The two inequalities are finite divisor sums and do not refer to
    a random fixing or survival mass. -/
def DeterministicArithmeticBounds (W : Family) (K : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B →
    ∃ (y k : ℕ) (c H lam : ℝ),
      7 ≤ y ∧ 0 < k ∧ 1 < c ∧ 1 ≤ H ∧ 0 < lam ∧ lam ≤ 1/4 ∧
      2*lam ≤ Real.log c ∧ H ≤ A*(PrimeAvoidanceV10.logScale B)^K ∧
      Real.log (fixedMod B y : ℝ) ≤ A*(PrimeAvoidanceV10.logScale B)^(K+1) ∧
      (fixingResidues B y).Nonempty ∧
      (∀ R ∈ Finset.Icc 2 B, smallPart y R ∣ fixedMod B y) ∧
      deterministicMoment W B y c (Finset.Icc 2 B) 1 ≤ H/4 ∧
      (∑ q ∈ freePrimes B y,
        deterministicMoment W B y c (loadModuli B y q) k / lam^k) ≤ 1/4

/-- Complete finite reduction of ArithmeticBounds to the deterministic input. -/
theorem arithmeticBounds_of_deterministic {W : Family} {K : ℝ}
    (h : DeterministicArithmeticBounds W K) : ArithmeticBounds W K := by
  classical
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨A,hA,?_⟩
  intro B hB0
  obtain ⟨y,k,c,H,lam,hy,hk,hc,hH,hlam,hlam4,hlamc,hHK,hM,hne,hsmall,ht,hm⟩ := hB B hB0
  have hfiber : FixingFiberBound B y := fixingFiberBound_proved B y hB0 hy
  have hc0 : 0 ≤ c := by linarith
  refine ⟨y,k,c,H,lam,hy,hk,hc,hH,hlam,hlam4,hlamc,hHK,hM,hne,?_,?_⟩
  · have h0 := raw_moment_le_deterministic W B y c hc0 (Finset.Icc 2 B) 1 hsmall hfiber
    simp only [pow_one] at h0
    exact h0.trans ht
  · apply le_trans _ hm
    apply Finset.sum_le_sum
    intro q _
    rw [rawMean_scaled_pow]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hlam.le k)
    exact raw_moment_le_deterministic W B y c hc0 (loadModuli B y q) k
      (fun R hR => hsmall R (Finset.mem_filter.mp hR).1) hfiber

open ESCDepthStretched ESCDepthMain ESCDensityK7 ESCDensityShifted

/-- Quarter theorem after eliminating the high-moment probability premise.
    This still explicitly needs the deterministic arithmetic and CRT inputs. -/
theorem es_counting_one_quarter_mod840_of_deterministic
    (hGRH : DirichletGRH)
    (hDet : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      DeterministicArithmeticBounds (with840 esFamily) (3+ε))
    (hCRT : CRTRealization (with840 esFamily))
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
        (((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card : ℝ) :=
  es_counting_one_quarter_mod840_of_inputs hGRH
    (fun ε he he1 => arithmeticBounds_of_deterministic (hDet ε he he1)) hCRT α hα hα'

end
end PrimeAvoidanceV11
