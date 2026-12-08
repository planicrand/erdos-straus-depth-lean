import PrimeAvoidanceV9EncoderArithmetic
import CRTNoncover.NestedCRTIntervalEncoding

namespace PrimeAvoidanceV9
namespace Encoder
open CRTNoncover.NestedCRTIntervalEncoding BigOperators
open scoped BigOperators
noncomputable section
variable {B : ℕ} (s : CRTState B)

def depth (β : ℝ) (R : ℕ) (i : Fin s.n) : ℕ :=
  if i ∈ s.support R then coverDepth (coarse s R i).totient β else 0

def bits (β : ℝ) (B : ℕ) : ℕ := Nat.clog 2 (16*B^2) + coverDepth 1 β

theorem bits_pow (β : ℝ) (B : ℕ) : 16*B^2 ≤ 2^(bits β B) := by
  apply (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem depth_le_bits {β : ℝ} (hβ : 1 < β) {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (i : Fin s.n) : depth s β R i ≤ bits β B := by
  classical
  by_cases hi : i ∈ s.support R
  · rw [depth,ite_eq_left hi]
    apply coverDepth_le_clog_add hβ |>.trans
    apply Nat.add_le_add_right
    apply Nat.clog_mono_right
    have hB : 0 < B := by
      have := (Finset.mem_Icc.mp hR).1
      have := (Finset.mem_Icc.mp hR).2
      omega
    exact (Nat.totient_le _).trans ((Nat.le_of_dvd (block_pos s i) (coarse_dvd_block s hR i)).trans
      ((block_le s i).trans (by nlinarith)))
  · simp [depth,hi]

private theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

private theorem clog_bound (N : ℕ) (hn : 0 < N) :
    ((Nat.clog 2 N:ℕ):ℝ) ≤ 2*Real.log (N:ℝ)+1 := by
  let d := Nat.clog 2 N
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hd : d = 0
  · change (d:ℝ) ≤ _
    rw [hd, Nat.cast_zero]
    linarith
  · have hi : d-1 < Nat.clog 2 N := by change d-1 < d; omega
    have hp := (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2:ℕ))).mp hi
    have hp' : (2:ℝ)^(d-1) < (N:ℝ) := by exact_mod_cast hp
    have hl := Real.log_lt_log (by positivity : 0 < (2:ℝ)^(d-1)) hp'
    rw [Real.log_pow] at hl
    have hz : (0:ℝ) ≤ ((d-1:ℕ):ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left log_two_half hz
    have hr : ((d-1:ℕ):ℝ) + 1 = (d:ℝ) := by exact_mod_cast (show d-1+1=d by omega)
    change (d:ℝ) ≤ _
    linarith only [hm,hl,hr]

theorem coarse_log_sum {R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    (∑ i ∈ s.support R, Real.log (coarse s R i : ℝ)) ≤ Real.log (R:ℝ) := by
  have he : (∑ i ∈ s.support R, Real.log (coarse s R i:ℝ)) =
      ∑ i, Real.log (coarse s R i:ℝ) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [coarse_eq_one_of_not_support s hi, Nat.cast_one, Real.log_one]
  rw [he, ← Real.log_prod (fun i _ => by exact_mod_cast (coarse_pos s R i).ne')]
  have hco : (coarseProduct s R : ℝ) = ∏ i, (coarse s R i:ℝ) := by simp [coarseProduct]
  rw [← hco]
  have hRpos : 0 < R := by have := (Finset.mem_Icc.mp hR).1; omega
  apply Real.log_le_log (by exact_mod_cast Finset.prod_pos (fun i _ => coarse_pos s R i))
  exact_mod_cast Nat.le_of_dvd hRpos (coarseProduct_dvd s hR)

theorem support_card_log {R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    ((s.support R).card:ℝ) ≤ 2*Real.log (R:ℝ) := by
  have hf : (∑ _i ∈ s.support R, (1:ℝ)/2) ≤
      ∑ i ∈ s.support R, Real.log (coarse s R i:ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    exact_mod_cast ((s.hprime i).two_le.trans
      ((Nat.le_pow (order_pos_of_support s hR hi))))
  simp only [Finset.sum_const, nsmul_eq_mul] at hf
  linarith [coarse_log_sum s hR]

theorem depth_sum_le {β : ℝ} (hβ : 1 < β) {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) :
    ((∑ i, depth s β R i : ℕ):ℝ) ≤
      (2*(coverDepth 1 β:ℝ)+4)*logScale B := by
  classical
  have he : (∑ i ∈ s.support R, depth s β R i) = ∑ i, depth s β R i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [depth,hi]
  rw [← he, Nat.cast_sum]
  let k : ℝ := coverDepth 1 β
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hstep : (∑ i ∈ s.support R, (depth s β R i:ℝ)) ≤
      ∑ i ∈ s.support R, (2*Real.log (coarse s R i:ℝ)+1+k) := by
    apply Finset.sum_le_sum
    intro i hi
    have hadd := coverDepth_le_clog_add (N := (coarse s R i).totient) hβ
    have hmono := Nat.clog_mono_right (b:=2) (Nat.totient_le (coarse s R i))
    rw [depth,ite_eq_left hi]
    have h₁ := hadd.trans (Nat.add_le_add_right hmono _)
    have h₂ : (coverDepth (coarse s R i).totient β : ℝ) ≤
        (Nat.clog 2 (coarse s R i):ℝ)+k := by dsimp [k]; exact_mod_cast h₁
    linarith [clog_bound _ (coarse_pos s R i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hstep
  have hcard : ((s.support R).card:ℝ) ≤ 2*Real.log R := support_card_log s hR
  have hprod := mul_le_mul_of_nonneg_right hcard hk
  have hRL : Real.log (R:ℝ) ≤ Real.log (B:ℝ) := Real.log_le_log (by have := (Finset.mem_Icc.mp hR).1; exact_mod_cast (show 0 < R by omega))
    (by exact_mod_cast (Finset.mem_Icc.mp hR).2)
  have hpos : 0 ≤ (2*k+4:ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hRL hpos
  change _ ≤ (2*k+4)*(1+Real.log (B:ℝ))
  nlinarith only [hstep,hcard,hprod,coarse_log_sum s hR, hm, hpos]

theorem bits_linear (β : ℝ) (hB : 1 ≤ B) :
    (bits β B:ℝ) ≤ ((coverDepth 1 β:ℝ)+9)*logScale B := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hlog0 := Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)
  have h := clog_bound (16*B^2) (by positivity)
  push_cast at h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at h
  have h4 : Real.log 2 ≤ 1 := log_two_le_one
  have hp : 0 ≤ (coverDepth 1 β:ℝ)*Real.log B := mul_nonneg (by positivity) hlog0
  unfold bits logScale
  push_cast
  norm_num at h
  nlinarith only [h,h4,hlog0,hp]

theorem bits_log_linear (β : ℝ) (hB : 1 ≤ B) (hn : s.n ≤ B) :
    Real.log (((s.n*bits β B:ℕ):ℝ)+1) ≤ ((coverDepth 1 β:ℝ)+10)*logScale B := by
  let t : ℝ := bits β B
  let n : ℝ := s.n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hnr : n ≤ B := by dsimp only [n]; exact_mod_cast hn
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hnB : n+1 ≤ (2:ℝ)*B := by linarith
  have hmt : n*t+1 ≤ (n+1)*(t+1) := by nlinarith only [hn0, ht]
  have hf := Real.log_le_log (by positivity : 0 < n*t+1) hmt
  rw [Real.log_mul (by positivity) (by positivity)] at hf
  have hf' := Real.log_le_log (by positivity : 0 < n+1) hnB
  rw [Real.log_mul (by norm_num) (by linarith : (B:ℝ) ≠ 0)] at hf'
  have hv := Real.log_le_sub_one_of_pos (by positivity : 0 < t+1)
  have ht' : t ≤ ((coverDepth 1 β:ℝ)+9)*logScale B := bits_linear β hB
  push_cast
  change Real.log (n*t+1) ≤ _
  unfold logScale at *
  linarith only [hf,hf',hv,ht',log_two_le_one]

theorem length_log_le {w k : ℕ} {l : ℕ} (hB : 1 ≤ B)
    (hlen : l ≤ (B+1)^2 * 2^w)
    (hw : (w:ℝ) ≤ (2*(k:ℝ)+4)*logScale B) :
    Real.log ((l:ℝ)+2) ≤ (2*(k:ℝ)+8)*logScale B := by
  let P : ℝ := ((B:ℝ)+1)^2 * (2:ℝ)^w
  have hP : 1 ≤ P := by
    change 1 ≤ ((B:ℝ)+1)^2 * (2:ℝ)^w
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [show (0:ℝ) ≤ B by positivity] : 1 ≤ (B:ℝ)+1)) (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))
  have hL : (l:ℝ) ≤ P := by dsimp only [P]; exact_mod_cast hlen
  have hh := Real.log_le_log (by positivity : 0 < (l:ℝ)+2) (by linarith : (l:ℝ)+2 ≤ 3*P)
  rw [Real.log_mul (by norm_num) (by linarith)] at hh
  have hPlog : Real.log P = 2*Real.log ((B:ℝ)+1) +(w:ℝ)*Real.log 2 := by
    rw [show P = ((B:ℝ)+1)^2 * (2:ℝ)^w from rfl, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
  rw [hPlog] at hh
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hf := Real.log_le_log (by positivity : 0 < (B:ℝ)+1) (by linarith : (B:ℝ)+1 ≤ 2*B)
  rw [Real.log_mul (by norm_num) (by linarith : (B:ℝ) ≠ 0)] at hf
  have hl3 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))
  have hlB := Real.log_nonneg hB'
  have hm := mul_le_mul_of_nonneg_left log_two_le_one (by positivity : (0:ℝ) ≤ w)
  rw [mul_one] at hm
  unfold logScale at *
  linarith only [hh,hf,hl3,hlB,hm,hw,log_two_le_one]

end
end Encoder
end PrimeAvoidanceV9
