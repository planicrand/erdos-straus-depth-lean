import QuarterBarrier.V06Wave4HarmonicRows
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators
namespace QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve

/-- Sum the discrepancy first over the disjoint residue classes. This avoids
multiplying two worst-case pointwise errors on short progressions. -/
theorem product_error {ι : Type} [Fintype ι] (U V : ι → ℝ)
    {L D E s u v : ℝ} (hL : 1 ≤ L) (_hD : 0 ≤ D) (_hE : 0 ≤ E)
    (hs : 0 < s) (hcard : (Fintype.card ι : ℝ) ≤ s)
    (hu : 0 ≤ u) (hu' : u ≤ L/s) (hV : ∀ i, 0 ≤ V i)
    (hVsum : ∑ i, V i ≤ 2*L)
    (hU : ∀ i, |U i-u| ≤ 3*Real.sqrt L*D/s)
    (hV' : ∀ i, |V i-v| ≤ 3*Real.sqrt L*E/s) :
    |(∑ i, U i*V i)/2 - (Fintype.card ι : ℝ)*u*v/2| ≤
      3*Real.sqrt L*L*(D+E)/s := by
  let a := 3*Real.sqrt L*D/s
  let b := 3*Real.sqrt L*E/s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hLa : |∑ i, (U i-u)*V i| ≤ a*(2*L) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, a*V i := Finset.sum_le_sum fun i _ => by
         rw [abs_mul, abs_of_nonneg (hV i)]
         exact mul_le_mul_of_nonneg_right (hU i) (hV i)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hVsum ha
  have hLb : |∑ i, u*(V i-v)| ≤ L*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : ι, u*b := Finset.sum_le_sum fun i _ => by
         rw [abs_mul, abs_of_nonneg hu]
         exact mul_le_mul_of_nonneg_left (hV' i) hu
      _ = (Fintype.card ι : ℝ)*u*b := by simp [nsmul_eq_mul,mul_assoc]
      _ ≤ (s*u)*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hu) hb
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa [mul_comm] using (le_div_iff₀ hs).mp hu') hb
  have he : (∑ i, U i*V i) - (Fintype.card ι : ℝ)*u*v =
      (∑ i, (U i-u)*V i) + (∑ i, u*(V i-v)) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ i, (U i-u)*V i+u*(V i-v)=U i*V i-u*v from fun i => by ring]
    simp [Finset.sum_sub_distrib,nsmul_eq_mul,mul_assoc]
  rw [← sub_div,he,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hLa hLb))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change (3*Real.sqrt L*D/s*(2*L)+L*(3*Real.sqrt L*E/s))/2 ≤ _
  have hE₀ : 0 ≤ 3*Real.sqrt L*L*E/s := by positivity
  calc
    _ = 3*Real.sqrt L*L*D/s + (3*Real.sqrt L*L*E/s)/2 := by ring
    _ ≤ 3*Real.sqrt L*L*D/s + 3*Real.sqrt L*L*E/s := by linarith only [hE₀]
    _ = _ := by ring
#print axioms product_error
end QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
