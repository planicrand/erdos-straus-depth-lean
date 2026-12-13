import QuarterBarrier.V06Wave4Harmonic
/-! Sharp harmonic discrepancy on one residue class and exact rounded
logarithmic windows. No asymptotic or distributional hypotheses. -/
open QuarterBarrier.Manuscript Finset
namespace QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
noncomputable section
set_option maxHeartbeats 500000

private def phase (m r n : ℕ) := (n+(m-r-1)) % m

private lemma phase_step {m r : ℕ} (hm : 0 < m) (hr : r < m) (n : ℕ) :
    phase m r (n+1) + (if n%m = r then m else 0) = phase m r n + 1 := by
  have he : phase m r (n+1) = (phase m r n + 1) % m := by
    unfold phase
    rw [Nat.add_right_comm n 1 _,Nat.mod_add_mod]
  have hn := Nat.mod_lt n hm
  have hs : phase m r n = (n % m + (m-r-1)) % m := by
    unfold phase
    rw [Nat.mod_add_mod]
  rw [he,hs]
  by_cases heq : n%m = r
  · rw [ite_eq_left heq,show n%m + (m-r-1) = m-1 by omega,
      Nat.mod_eq_of_lt (by omega : m-1 < m),Nat.sub_add_cancel hm,Nat.mod_self,zero_add]
  rw [ite_eq_right heq,add_zero]
  apply Nat.mod_eq_of_lt
  by_cases hh : n%m + (m-r-1) < m
  · rw [Nat.mod_eq_of_lt hh]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ n%m + (m-r-1)),
      Nat.mod_eq_of_lt (by omega : n%m+(m-r-1)-m < m)]
    omega

/-- Discrete summation by parts with a bounded prefix discrepancy and
a decreasing, nonnegative weight. -/
private lemma partial_bound {A H : ℕ} (hAH : A ≤ H) (E f : ℕ → ℝ)
    (hE : E A = 0) (hE' : ∀ n, |E n| ≤ 1)
    (hf : ∀ n ≥ A, 0 ≤ f n ∧ f (n+1) ≤ f n) :
    |∑ n ∈ Ico A H, f n * (E (n+1) - E n)| ≤ f A := by
  have h (k : ℕ) (hk : A ≤ k) :
      |(∑ n ∈ Ico A k, f n * (E (n+1) - E n)) - f k * E k| ≤ f A - f k := by
    induction k,hk using Nat.le_induction with
    | base => simp [hE]
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk,show (∑ n ∈ Ico A k, f n * (E (n+1)-E n)) +
          f k*(E (k+1)-E k) - f (k+1)*E (k+1) =
          ((∑ n ∈ Ico A k, f n * (E (n+1)-E n)) - f k*E k) +
            (f k-f (k+1))*E (k+1) by ring]
      apply (abs_add_le _ _).trans
      have hn := sub_nonneg.mpr (hf k hk).2
      rw [abs_mul,abs_of_nonneg hn]
      exact (add_le_add ih (mul_le_of_le_one_right hn (hE' _))).trans_eq (by ring)
  have h' := abs_add_le ((∑ n ∈ Ico A H, f n*(E (n+1)-E n)) - f H*E H) (f H*E H)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (hf H hAH).1] at h'
  exact h'.trans ((add_le_add (h H hAH) (mul_le_of_le_one_right
    (hf H hAH).1 (hE' H))).trans_eq (sub_add_cancel _ _))

/-- The discrepancy is at most the first harmonic weight, uniformly in
the modulus, class and both endpoints, including the empty interval. -/
lemma ap_bound {A H m r : ℕ} (hm : 0 < m) (hr : r < m) (hA : 0 < A) :
    |(∑ n ∈ Finset.Ico A H, if n % m = r then (n:ℝ)⁻¹ else 0) -
      (∑ n ∈ Finset.Ico A H, (n:ℝ)⁻¹)/(m:ℝ)| ≤ 1 / (A:ℝ) := by
  by_cases hAH : A ≤ H
  swap
  · rw [Ico_eq_empty_of_le (by omega : H ≤ A),sum_empty,sum_empty,zero_div,sub_zero,abs_zero]
    positivity
  let E (n : ℕ) := ((phase m r A:ℝ) - phase m r n)/m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hphase (n : ℕ) : (phase m r n:ℝ) ≤ m := by
    exact_mod_cast (show phase m r n ≤ m from (Nat.mod_lt _ hm).le)
  have he (n : ℕ) : |E n| ≤ 1 := by
    unfold E
    rw [abs_div,abs_of_pos hm',div_le_iff₀ hm',one_mul]
    exact abs_le.mpr ⟨by linarith [hphase n,Nat.cast_nonneg (α:=ℝ) (phase m r A)],
      by linarith [hphase A,Nat.cast_nonneg (α:=ℝ) (phase m r n)]⟩
  have hf (n : ℕ) (hn : A ≤ n) : 0 ≤ (n:ℝ)⁻¹ ∧ ((n+1:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ :=
    ⟨by positivity,inv_anti₀ (by exact_mod_cast hA.trans_le hn) (by exact_mod_cast Nat.le_succ n)⟩
  rw [Finset.sum_div, ← Finset.sum_sub_distrib,one_div]
  apply le_trans (le_of_eq _) (partial_bound hAH E (fun n => (n:ℝ)⁻¹) (by simp [E]) he hf)
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have hs := congrArg (Nat.cast (R:=ℝ)) (phase_step hm hr n)
  push_cast at hs
  unfold E
  by_cases hh : n%m = r
  · simp only [hh,ite_true] at hs ⊢
    rw [show ((phase m r A:ℝ)-phase m r (n+1))/m-((phase m r A:ℝ)-phase m r n)/m =
      1 - 1/m by field_simp; linarith only [hs]]
    ring
  · simp only [ite_eq_right hh,add_zero] at hs ⊢
    rw [show ((phase m r A:ℝ)-phase m r (n+1))/m-((phase m r A:ℝ)-phase m r n)/m =
      -(1/m) by field_simp; linarith only [hs]]
    ring

lemma harmonic_window {x y : ℝ} {B : ℕ} (hB : 2 ≤ B) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |(∑ n ∈ Finset.Ico (cut B x + 1) (cut B y + 1), (n:ℝ)⁻¹) - (y-x)*logB B| ≤ 1 := by
  have hL : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have hcut : cut B x ≤ cut B y := (cut_iff B _ y).mpr
    (((cut_iff B _ x).mp le_rfl).trans_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hL)))
  have he : Finset.Ico (cut B x+1) (cut B y+1) = Icc 1 (cut B y) \ Icc 1 (cut B x) := by
    ext n
    simp only [mem_Ico,mem_sdiff,mem_Icc]
    omega
  rw [he,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hcut),← harmonic_eq_sum_Icc_real,
    ← harmonic_eq_sum_Icc_real]
  have hl := cut_harmonic hB hx
  have hu := cut_harmonic hB (hx.trans hxy)
  exact abs_le.mpr ⟨by linarith [hl.2,hu.1],by linarith [hl.1,hu.2]⟩

#print axioms ap_bound
#print axioms harmonic_window
end
end QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
