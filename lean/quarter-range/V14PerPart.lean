import V14Assembly

/-! Reindex the crude harmonic sum by the quotient after fixing the small
part and extracting a prime q. q=1 is allowed for the total first moment. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

theorem rawBase_extract (y R q : ℕ) (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (hq : q = 1 ∨ q.Prime) (hd : q ∣ roughPart y R) :
    rawBase y c R ≤ (6/(q:ℝ))*
      ((roughPart y R/q).divisors.card:ℝ)^4/((roughPart y R/q:ℕ):ℝ) := by
  let n := roughPart y R/q
  have hr := roughPart_pos y R
  have hq0 : 0 < q := hq.elim (fun h => by omega) Nat.Prime.pos
  have hnprod : q*n = roughPart y R := Nat.mul_div_cancel' hd
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    rw [hz,mul_zero] at hnprod
    exact hr.ne' hnprod.symm
  have hf := ESCAffineRankin.firstWeight_le_divisor_four c hc hc3 n hn.ne'
  have hfd : ESCAffineRankin.firstWeight c n/(n:ℝ) ≤ (n.divisors.card:ℝ)^4/(n:ℝ) :=
    div_le_div_of_nonneg_right hf (by positivity)
  have hfac : 0 ≤ 6/(q:ℝ) := by positivity
  change rawBase y c R ≤ (6/(q:ℝ))*(n.divisors.card:ℝ)^4/(n:ℝ)
  unfold rawBase
  rw [← hnprod]
  rcases hq with rfl|hqprime
  · simp only [one_mul,Nat.cast_one,div_one]
    rw [← ESCAffineRankin.firstWeight_div c n hn]
    have h0 : 0 ≤ (n.divisors.card:ℝ)^4/(n:ℝ) := by positivity
    calc
      _ ≤ (n.divisors.card:ℝ)^4/(n:ℝ) := hfd
      _ ≤ _ := by
        rw [mul_div_assoc]
        linarith only [h0]
  · have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hqprime.two_le
    have hq1 : 0 < (q:ℝ)-1 := by linarith
    have hqR : (0:ℝ)<q := by linarith
    have hcmp : c/((q:ℝ)-1) ≤ 6/(q:ℝ) := by
      apply (div_le_div_iff₀ hq1 hqR).mpr
      nlinarith [mul_nonneg (show 0 ≤ 3-c by linarith) hqR.le]
    calc
      _ ≤ (c/((q:ℝ)-1))*(ESCAffineRankin.firstWeight c n/(n:ℝ)) :=
        ESCAffineRankin.remove_prime_weight c hc hc3 q n hqprime hn
      _ ≤ (6/(q:ℝ))*((n.divisors.card:ℝ)^4/(n:ℝ)) :=
        mul_le_mul hcmp hfd (div_nonneg (ESCAffineRankin.firstWeight_nonneg c (by linarith) n) (by positivity)) hfac
      _ = _ := by ring

/-- All crude per-small-part sums satisfy the same polylogarithmic bound,
with one full factor q^{-1}. The sum on the left may have arbitrary filters. -/
theorem perPart_rawBase_bound (y T q s : ℕ) (c : ℝ) (I : Finset ℕ)
    (hT : 2 ≤ T) (hc : 1 < c) (hc3 : c ≤ 3) (hq : q = 1 ∨ q.Prime)
    (hI : ∀ R ∈ I, 0 < R ∧ R ≤ T ∧ q ∣ roughPart y R) :
    (∑ R ∈ I, if smallPart y R = s then rawBase y c R else 0) ≤
      (6/(q:ℝ))*(Real.exp 6*(1+Real.log (T:ℝ)))^(eulerExponent 4) := by
  classical
  let J := I.filter (fun R => smallPart y R = s)
  let n (R : ℕ) := roughPart y R/q
  have hprod (R : ℕ) (hR : R ∈ J) : s*(q*n R)=R := by
    obtain ⟨hRI,hs⟩ := Finset.mem_filter.mp hR
    have h := hI R hRI
    dsimp [n]
    rw [Nat.mul_div_cancel' h.2.2,← hs,smallPart_mul_roughPart y R h.1.ne']
  have hinj : Set.InjOn n ↑J := by
    intro R hR V hV he
    have h := hprod R hR
    rw [he,hprod V hV] at h
    exact h.symm
  have hsub : J.image n ⊆ Finset.Ioc 0 T := by
    intro a ha
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp ha
    have h := hI R (Finset.mem_filter.mp hR).1
    have hnp : 0 < n R := by
      by_contra! hn
      have he := hprod R hR
      rw [show n R=0 by omega,mul_zero,mul_zero] at he
      omega
    have hd : n R ∣ R := ⟨s*q,calc
      R = s*(q*n R) := (hprod R hR).symm
      _ = n R*(s*q) := by ring⟩
    exact Finset.mem_Ioc.mpr ⟨hnp,(Nat.le_of_dvd h.1 hd).trans h.2.1⟩
  rw [← Finset.sum_filter]
  change (∑ R ∈ J,rawBase y c R) ≤ _
  calc
    _ ≤ ∑ R ∈ J,(6/(q:ℝ))*((n R).divisors.card:ℝ)^4/(n R:ℝ) := by
      apply Finset.sum_le_sum
      intro R hR
      exact rawBase_extract y R q c hc hc3 hq (hI R (Finset.mem_filter.mp hR).1).2.2
    _ = (6/(q:ℝ))*∑ a ∈ J.image n,(a.divisors.card:ℝ)^4/(a:ℝ) := by
      rw [Finset.mul_sum,Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro R _; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (divisor_power_harmonic 4 T hT)

/-- The original witness-class estimate; adding 840 only creates a single
bounded outlier. -/
theorem esFamily_card_le_tau (R : ℕ) : (esFamily R).card ≤ tau 3 ((R+1)/4) := by
  classical
  exact Finset.card_image_le.trans (witness_card_tau_three R)

theorem with840_card_le (R : ℕ) : (with840 esFamily R).card ≤ tau 3 ((R+1)/4)+840 := by
  classical
  by_cases hR : R=840
  · rw [with840,if_pos hR]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (esFamily_card_le_tau R) ?_)
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  · rw [with840,if_neg hR]
    exact (esFamily_card_le_tau R).trans (Nat.le_add_right _ _)

theorem with840_card_le_divisor (R : ℕ) (hR : 3 ≤ R) :
    ((with840 esFamily R).card:ℝ) ≤ 841*(((R+1)/4).divisors.card:ℝ)^2 := by
  let n := (R+1)/4
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hτ : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩⟩
  have hτ2 : (1:ℝ) ≤ (n.divisors.card:ℝ)^2 := one_le_pow₀ hτ
  have h := ESCAffineRankin.secondWeight_le_divisor_two n hn
  change (tau 3 n:ℝ) ≤ (n.divisors.card:ℝ)^2 at h
  have hb : ((with840 esFamily R).card:ℝ) ≤ (tau 3 n:ℝ)+840 := by
    exact_mod_cast with840_card_le R
  linarith

end
end PrimeAvoidanceV11
