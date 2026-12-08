import V13AffineMean

namespace ESCAffineRankin
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem four_h_unit_or_prime_dyadic_bound (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T h j b q : ℕ), 0 < h → 1 ≤ j → j ≤ 3 →
      4*b=h*j+1 → 4*h*h ≤ T → (q=1 ∨ q.Prime) →
      (∑ v ∈ dyadicIndices T h j (2*T/h+1),
        (c^(q*(4*v+j)).primeFactors.card/((q*(4*v+j)).totient:ℝ))*secondWeight (h*v+b)) ≤
        K/(q:ℝ)*(1+Real.log (T:ℝ))^(c+1) := by
  classical
  obtain ⟨K,hK,hm⟩ := four_h_dyadic_harmonic c hc hc3
  refine ⟨1458*K,by positivity,?_⟩
  intro T h j b q hh hj hj3 hdet hsize hq
  let N := 2*T/h+1
  obtain ⟨hN,hNT,hN3,_⟩ := dyadic_prefix_bounds T h j hh hsize
  have hT : 0 < T := (by positivity : 0 < 4*h*h).trans_le hsize
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hq0 : (0:ℝ) < q := by
    exact_mod_cast (hq.elim (fun h => by omega) Nat.Prime.pos)
  have hremove (n : ℕ) (hn : 0<n) : c^(q*n).primeFactors.card/((q*n).totient:ℝ) ≤
      (6/(q:ℝ))*(firstWeight c n/(n:ℝ)) := by
    rcases hq with rfl|hp
    · simp only [one_mul,Nat.cast_one,div_one,← firstWeight_div c n hn]
      have hnon : 0 ≤ firstWeight c n/(n:ℝ) := div_nonneg (firstWeight_nonneg c (by linarith) n) (by positivity)
      linarith
    · have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
      have hq1 : 0 < (q:ℝ)-1 := by linarith
      have hfac : c/((q:ℝ)-1) ≤ 6/(q:ℝ) := by
        apply (div_le_div_iff₀ hq1 hq0).mpr
        nlinarith [mul_nonneg (show 0≤3-c by linarith) hq0.le]
      exact (remove_prime_weight c hc hc3 q n hp hn).trans (mul_le_mul_of_nonneg_right hfac
        (div_nonneg (firstWeight_nonneg c (by linarith) n) (by positivity)))
  have hratio : (h:ℝ)*(N:ℝ)/(T:ℝ) ≤ 3 := by
    apply (div_le_iff₀ hT0).mpr
    exact_mod_cast hNT
  have hlog : 1+Real.log (N:ℝ) ≤ 3*(1+Real.log (T:ℝ)) := by
    have hlogN := Real.log_le_log (show (0:ℝ)<N by exact_mod_cast (show 0<N by dsimp [N]; omega))
      (show (N:ℝ) ≤ 3*(T:ℝ) by exact_mod_cast hN3)
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hT0.ne'] at hlogN
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      Real.log_nonneg (show (1:ℝ)≤T by exact_mod_cast (show 1≤T by omega))]
  have hL0 : 0 ≤ 1+Real.log (T:ℝ) := by
    linarith [Real.log_nonneg (show (1:ℝ)≤T by exact_mod_cast (show 1≤T by omega))]
  have hNlog : 0 ≤ 1+Real.log (N:ℝ) := by
    linarith [Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by dsimp [N]; omega))]
  have hpow : (1+Real.log (N:ℝ))^(c+1) ≤ 81*(1+Real.log (T:ℝ))^(c+1) := by
    calc
      _ ≤ (3*(1+Real.log (T:ℝ)))^(c+1) := Real.rpow_le_rpow hNlog hlog (by linarith)
      _ = (3:ℝ)^(c+1)*(1+Real.log (T:ℝ))^(c+1) := Real.mul_rpow (by norm_num) hL0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0 _)
        calc
          _ ≤ (3:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 81 := by
            rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
            norm_num
  have hsum := hm T h j b N hT hh hj hj3 hdet hN
  have hmain : (∑ v ∈ dyadicIndices T h j N,
        firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) ≤
        (243*K)*(1+Real.log (T:ℝ))^(c+1) := by
    apply hsum.trans
    calc
      _ ≤ K*3*(81*(1+Real.log (T:ℝ))^(c+1)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hratio hK.le
        · exact hpow
        · exact Real.rpow_nonneg hNlog _
        · positivity
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ dyadicIndices T h j N, (6/(q:ℝ))*
        (firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro v hv
      have hh' := mul_le_mul_of_nonneg_right (hremove (4*v+j) (by omega)) (secondWeight_nonneg (h*v+b))
      exact hh'.trans_eq (by ring)
    _ = (6/(q:ℝ))*(∑ v ∈ dyadicIndices T h j N,
        firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (6/(q:ℝ))*((243*K)*(1+Real.log (T:ℝ))^(c+1)) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

end
end ESCAffineRankin
