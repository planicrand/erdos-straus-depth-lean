import QuarterBarrier.Manuscript.PrimeDistributionClosure
import Mathlib.NumberTheory.Chebyshev

open scoped BigOperators
open Finset ArithmeticFunction
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The normalized smoothed von Mangoldt count, in one residue class. -/
def normalizedMangoldtAP (m r x : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range x).filter (fun q => q ≡ r [MOD m]),
    (Λ q : ℝ)*(1-(q:ℝ)/x)

def NormalizedMangoldtAPBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m r x : ℕ, 0 < m → r.Coprime m → 144 ≤ x →
    |normalizedMangoldtAP m r x - (x:ℝ)/(2*(m.totient:ℝ))| ≤
      C*Real.sqrt x*(Real.log ((x:ℝ)*(m:ℝ)))^2

private theorem weight_mem_interval {q x : ℕ} (hq : q < x) :
    0 ≤ (1-(q:ℝ)/x) ∧ (1-(q:ℝ)/x) ≤ 1 := by
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hq' : (q:ℝ) ≤ x := by exact_mod_cast hq.le
  exact ⟨sub_nonneg.mpr ((div_le_one hx).mpr hq'),by
    have h : 0 ≤ (q:ℝ)/x := by positivity
    linarith⟩

theorem mangoldt_ne_prime_remainder {m r x : ℕ} (hx : 1 ≤ x) :
    0 ≤ normalizedMangoldtAP m r x - apRamp m r x/(x:ℝ) ∧
    normalizedMangoldtAP m r x - apRamp m r x/(x:ℝ) ≤
      2*Real.sqrt x*Real.log x := by
  classical
  let R := (Finset.range x).filter (fun q => q ≡ r [MOD m])
  let F := fun q : ℕ => (Λ q : ℝ)*(1-(q:ℝ)/x)
  have hx₀ : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have he : apRamp m r x/(x:ℝ) = ∑ q ∈ R.filter Nat.Prime, F q := by
    rw [apRamp,Finset.sum_div]
    have e : (Finset.range x).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) =
      R.filter Nat.Prime := by ext q; simp [R]; tauto
    rw [e]
    apply Finset.sum_congr rfl
    intro q hq
    dsimp [F]
    rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
    field_simp [hx₀.ne'] <;> ring
  change 0 ≤ (∑ q ∈ R,F q) - _ ∧ (∑ q ∈ R,F q) - _ ≤ _
  rw [he]
  have hdecomp := Finset.sum_filter_add_sum_filter_not R Nat.Prime F
  have hz : (∑ q ∈ R,F q) - (∑ q ∈ R.filter Nat.Prime,F q) =
      ∑ q ∈ R.filter (fun q => ¬q.Prime), F q := by linarith only [hdecomp]
  rw [hz]
  constructor
  · apply Finset.sum_nonneg
    intro q hq
    have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    exact mul_nonneg vonMangoldt_nonneg (weight_mem_interval hr).1
  · calc
      _ ≤ ∑ q ∈ R.filter (fun q => ¬q.Prime), (Λ q : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact mul_le_of_le_one_right vonMangoldt_nonneg (weight_mem_interval hr).2
      _ ≤ ∑ q ∈ (Finset.range x).filter (fun q => ¬q.Prime), (Λ q : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => vonMangoldt_nonneg)
        intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1,
          (Finset.mem_filter.mp hq).2⟩
      _ ≤ Chebyshev.psi (x:ℝ) - Chebyshev.theta (x:ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
        have hconc : (∑ q ∈ (Finset.range x).filter (fun q => ¬q.Prime), (Λ q : ℝ)) =
          ∑ q ∈ ((Finset.range x).filter (fun q => ¬q.Prime)).erase 0, (Λ q : ℝ) := by
          by_cases h : 0 ∈ (Finset.range x).filter (fun q => ¬q.Prime)
          · rw [← Finset.sum_erase_add _ _ h, ArithmeticFunction.map_zero, add_zero]
          · rw [Finset.erase_eq_of_notMem h]
        rw [hconc]
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => vonMangoldt_nonneg)
        intro q hq
        obtain ⟨h0,hq⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqx,hp⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,(Finset.mem_range.mp hqx).le⟩,hp⟩
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hx)

theorem log_product_one_le {m x : ℕ} (hm : 0 < m) (hx : 144 ≤ x) :
    1 ≤ Real.log ((x:ℝ)*(m:ℝ)) := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hxR : (144:ℝ) ≤ x := by exact_mod_cast hx
  have hh : (144:ℝ) ≤ (x:ℝ)*(m:ℝ) := hxR.trans (le_mul_of_one_le_right (by positivity) hmR)
  exact (Real.le_log_iff_exp_le (by positivity)).mpr
    ((show Real.exp 1 ≤ 144 by linarith [Real.exp_one_lt_d9]).trans hh)

theorem smoothed_prime_AP_of_normalized_mangoldt (h : NormalizedMangoldtAPBound) :
    SmoothedPrimeAPInput := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+2,by positivity,?_⟩
  intro m r x hm hr hx
  let L := Real.log ((x:ℝ)*(m:ℝ))
  have hx₀ : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hℓ : 1 ≤ L := log_product_one_le hm hx
  have hlog : Real.log (x:ℝ) ≤ L := Real.log_le_log hx₀
    (le_mul_of_one_le_right hx₀.le (by exact_mod_cast hm))
  have hℓsq : Real.log (x:ℝ) ≤ L^2 := hlog.trans (by nlinarith only [hℓ,sq_nonneg (L-1)])
  obtain ⟨hr₀,hrp⟩ := mangoldt_ne_prime_remainder (m:=m) (r:=r) (x:=x) (by omega)
  have hrp' : |normalizedMangoldtAP m r x - apRamp m r x/(x:ℝ)| ≤ 2*Real.sqrt x*L^2 := by
    rw [abs_of_nonneg hr₀]
    exact hrp.trans (mul_le_mul_of_nonneg_left hℓsq (by positivity))
  have hb := h m r x hm hr hx
  have he : |apRamp m r x/(x:ℝ) - (x:ℝ)/(2*(m.totient:ℝ))| ≤
      (C+2)*Real.sqrt x*L^2 := by
    calc
      _ ≤ |apRamp m r x/(x:ℝ) - normalizedMangoldtAP m r x|+
            |normalizedMangoldtAP m r x - (x:ℝ)/(2*(m.totient:ℝ))| := abs_sub_le _ _ _
      _ ≤ 2*Real.sqrt x*L^2+C*Real.sqrt x*L^2 :=
        add_le_add (by rwa [abs_sub_comm]) hb
      _ = _ := by ring
  calc
    _ = |(apRamp m r x/(x:ℝ) - (x:ℝ)/(2*(m.totient:ℝ)))*(x:ℝ)| := by
      congr 1
      field_simp [hx₀.ne',hφ.ne'] <;> ring
    _ = |apRamp m r x/(x:ℝ) - (x:ℝ)/(2*(m.totient:ℝ))| *(x:ℝ) := by
      rw [abs_mul,abs_of_pos hx₀]
    _ ≤ ((C+2)*Real.sqrt x*L^2)*(x:ℝ) := mul_le_mul_of_nonneg_right he hx₀.le
    _ = _ := by dsimp [L]; ring

#print axioms smoothed_prime_AP_of_normalized_mangoldt
end
end QuarterBarrier.Manuscript
