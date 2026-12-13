import QuarterBarrier.V06Wave5Euler

open scoped BigOperators
namespace QuarterBarrier.Manuscript.WaveExtract
open WaveEuler
noncomputable section

theorem roughWeight_prod (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    roughWeight c n = ∏ p ∈ n.primeFactors, factor c p := by
  classical
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have ht : (n.totient:ℝ) = (n:ℝ)*∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  have hp : (∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹)) ≠ 0 := by
    apply (Finset.prod_pos fun p hp => ?_).ne'
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr h)
  unfold roughWeight aWeight omega factor
  rw [ht,Finset.prod_div_distrib,Finset.prod_const]
  field_simp

theorem factor_range {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2) {p : ℕ} (hp : p.Prime) :
    1 ≤ factor c p ∧ factor c p ≤ 4 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hinv : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
  have hd : 0 < 1-(p:ℝ)⁻¹ := by linarith
  have hpi : 0 ≤ (p:ℝ)⁻¹ := by positivity
  constructor
  · exact (le_div_iff₀ hd).mpr (by linarith)
  · exact (div_le_iff₀ hd).mpr (by linarith)

private def short (P : Finset ℕ) (U : ℕ) := P.filter fun p => p^4 ≤ U

private theorem cross_or_all (P : Finset ℕ) {U : ℕ} (hU : 4 ≤ U) :
    (∏ q ∈ short P U, q)^4 ≤ U ∨
    ∃ p ∈ short P U,
      let S := (short P U).filter (fun q => q ≤ p)
      U < (∏ q ∈ S, q)^4 ∧ (∏ q ∈ S, q)^2 ≤ U := by
  classical
  let T := short P U
  by_cases h : (∏ q ∈ T, q)^4 ≤ U
  · exact Or.inl h
  right
  have ht : T.Nonempty := by
    by_contra ht
    have ht' := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [ht'] at h
    omega
  let V := T.filter fun p => U < (∏ q ∈ T.filter (fun q => q ≤ p), q)^4
  have hv : V.Nonempty := by
    refine ⟨T.max' ht,Finset.mem_filter.mpr ⟨Finset.max'_mem T ht,?_⟩⟩
    rw [Finset.filter_true_of_mem fun q hq => Finset.le_max' T q hq]
    exact lt_of_not_ge h
  let p := V.min' hv
  have hp := Finset.mem_filter.mp (Finset.min'_mem V hv)
  have hpow : p^4 ≤ U := (Finset.mem_filter.mp hp.1).2
  let F := T.filter (fun q => q < p)
  have hF : (∏ q ∈ F, q)^4 ≤ U := by
    by_contra! hF
    have hf : F.Nonempty := by
      by_contra! hh
      simp [hh] at hF
      omega
    let q := F.max' hf
    have hq := Finset.mem_filter.mp (Finset.max'_mem F hf)
    have heq : T.filter (fun r => r ≤ q) = F := by
      ext r
      simp only [Finset.mem_filter,F]
      exact ⟨fun ⟨hr,h⟩ => ⟨hr,h.trans_lt hq.2⟩,
        fun hr => ⟨hr.1,Finset.le_max' F r (Finset.mem_filter.mpr hr)⟩⟩
    have hqV : q ∈ V := Finset.mem_filter.mpr ⟨hq.1,by rw [heq]; exact hF⟩
    exact (not_le_of_gt hq.2) (Finset.min'_le V q hqV)
  have he : T.filter (fun q => q ≤ p) = insert p F := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_insert,F]
    constructor
    · intro hh
      rcases lt_or_eq_of_le hh.2 with h | h
      · exact Or.inr ⟨hh.1,h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hq,hqp⟩)
      · exact ⟨hp.1,le_rfl⟩
      · exact ⟨hq,hqp.le⟩
  refine ⟨p,hp.1,hp.2,?_⟩
  change (∏ q ∈ T.filter (fun q => q ≤ p), q)^2 ≤ U
  rw [he,Finset.prod_insert (by simp [F])]
  have hh : (p*(∏ q ∈ F, q))^4 ≤ U^2 := by rw [mul_pow,pow_two]; exact Nat.mul_le_mul hpow hF
  have hh' : ((p*(∏ q ∈ F, q))^2)^2 ≤ U^2 := by simpa only [← pow_mul] using hh
  by_contra! h
  have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  exact (not_lt_of_ge hh') this

private theorem log_sum_le_size {U n : ℕ} (hn : 0 < n) (hnu : n ≤ U^6)
    (R : Finset ℕ) (hR : R ⊆ n.primeFactors) :
    (∑ p ∈ R, Real.log p) ≤ 6*logB U := by
  have hpR (p : ℕ) (hp : p ∈ R) : Nat.Prime p := Nat.prime_of_mem_primeFactors (hR hp)
  have h0 : 0 < ∏ p ∈ R, p := Finset.prod_pos fun p hp => (hpR p hp).pos
  have hd : (∏ p ∈ R, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset R n.primeFactors id hR).trans (Nat.prod_primeFactors_dvd n)
  have hh := Real.log_le_log (by exact_mod_cast h0 : 0 < ((∏ p ∈ R, p : ℕ):ℝ))
    (by exact_mod_cast (Nat.le_of_dvd hn hd).trans hnu : ((∏ p ∈ R, p : ℕ):ℝ) ≤ (U:ℝ)^6)
  rw [Nat.cast_prod, Real.log_prod, Real.log_pow] at hh
  · exact hh
  · intro p hp
    exact_mod_cast (hpR p hp).ne_zero

private theorem tilt_product (S : Finset ℕ) (c r : ℝ) :
    (∏ p ∈ S, (1+delta c r p)) =
      (∏ p ∈ S, factor c p)*Real.exp (r*∑ p ∈ S, Real.log p) := by
  simp_rw [delta,add_sub_cancel,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]

private theorem exp_two_ge_four : 4 ≤ Real.exp (2:ℝ) := by
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_two]

private theorem exp_residual_le (R : Finset ℕ) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2)
    (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, factor c p) ≤ Real.exp (2*(R.card:ℝ)) := by
  calc
    _ ≤ ∏ _ ∈ R, Real.exp 2 := Finset.prod_le_prod₀
      (fun p hp => zero_le_one.trans (factor_range hc hc' (hR p hp)).1)
      (fun p hp => (factor_range hc hc' (hR p hp)).2.trans exp_two_ge_four)
    _ = _ := by rw [← Real.exp_sum]; simp [mul_comm,nsmul_eq_mul]

/-- A squarefree short-divisor certificate with geometrically summable
coefficients. The crossing prime is included at most once. -/
theorem short_extraction {U n:ℕ} {c:ℝ} (hU : 4 ≤ U) (hn : 0<n) (hnu : n ≤ U^6)
    (hc : 1≤c) (hc' : c≤2) :
    ∃ (i:ℕ) (S : Finset ℕ), i ≤ 10*U ∧ S ⊆ n.primeFactors ∧
      (∏ p ∈ S,p)^2 ≤ U ∧
      (∀ p∈S,p ≤ U ∧ (100*(i:ℝ)/logB U)*Real.log p ≤ 100) ∧
      roughWeight c n ≤ Real.exp 100*Real.exp (-(i:ℝ)) *
        ∏ p ∈ S, (1+delta c (100*(i:ℝ)/logB U) p) := by
  classical
  let P := n.primeFactors
  let T := short P U
  let L := logB U
  have hU0 : (0:ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have hU1 : (1:ℝ) < U := by exact_mod_cast (by omega : 1 < U)
  have hL : 0 < L := Real.log_pos hU1
  have h' (q : ℕ) (hq : q ∈ T) : q ∈ P ∧ q^4 ≤ U := Finset.mem_filter.mp hq
  have hpT (q : ℕ) (hq : q ∈ T) : q ≤ U := by
    have hp := (Nat.prime_of_mem_primeFactors (h' q hq).1).pos
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) q).trans (h' q hq).2
  rcases cross_or_all P hU with hall | ⟨p,hp,hcross,hshort⟩
  · let R := P \ T
    refine ⟨0,T,by omega,Finset.filter_subset _ _,?_,?_,?_⟩
    · have hD : (∏ p ∈ T, p)^2 ≤ U := by
        have h1 : (∏ p ∈ T, p)^2 ≤ ((∏ p ∈ T, p)^2)^2 := Nat.le_self_pow (by decide) _
        exact h1.trans (by simpa only [← pow_mul] using hall)
      exact hD
    · intro q hq
      exact ⟨hpT q hq,by simp⟩
    · have ht (q : ℕ) (hq : q ∈ R) : L ≤ 4*Real.log q := by
        have hq4 : U < q^4 := by
          by_contra! h
          exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,h⟩)
        have hh := Real.log_le_log hU0 (by exact_mod_cast hq4.le : (U:ℝ) ≤ (q:ℝ)^4)
        rw [Real.log_pow] at hh
        exact hh
      have hs := Finset.sum_le_sum (s := R) ht
      rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
      have hh := log_sum_le_size hn hnu R (Finset.sdiff_subset)
      have hrc : (R.card:ℝ) ≤ 24 := by
        apply le_of_mul_le_mul_right _ hL
        linarith [mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4)]
      have hres := (exp_residual_le R hc hc' (fun q hq =>
        Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)).trans
        (Real.exp_le_exp.mpr (show 2*(R.card:ℝ) ≤ 100 by linarith))
      rw [roughWeight_prod c hn.ne',tilt_product]
      norm_num
      have he : (∏ p ∈ P, factor c p) = (∏ p ∈ T, factor c p)*(∏ p ∈ R, factor c p) := by
        rw [mul_comm]; exact (Finset.prod_sdiff (Finset.filter_subset _ _) ).symm
      rw [he,mul_comm (Real.exp 100)]
      exact mul_le_mul_of_nonneg_left hres (Finset.prod_nonneg fun q hq =>
        zero_le_one.trans (factor_range hc hc' (Nat.prime_of_mem_primeFactors (h' q hq).1)).1)
  · let S := T.filter fun q => q ≤ p
    let R := P \ S
    let i := ⌊L/Real.log p⌋₊
    have hpP := (h' p hp).1
    have hpprime := Nat.prime_of_mem_primeFactors hpP
    have hpl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpprime.one_lt)
    have hS : S ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hpi : (i:ℝ)*Real.log p ≤ L :=
      (le_div_iff₀ hpl).mp (Nat.floor_le (by positivity))
    have hip : L < ((i:ℝ)+1)*Real.log p :=
      (div_lt_iff₀ hpl).mp (Nat.lt_floor_add_one _)
    have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
      rw [Real.log_inv] at hl
      norm_num at hl
      linarith
    have hiB : i ≤ 10*U := by
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpprime.two_le
      have hhalf : (1/2:ℝ) ≤ Real.log p := hlog2.trans (Real.log_le_log (by norm_num) hp2)
      have hi := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg i)
      have hL' := Real.log_le_sub_one_of_pos hU0
      exact_mod_cast (show (i:ℝ) ≤ 10*(U:ℝ) by unfold L logB at hpi; linarith)
    refine ⟨i,S,hiB,hS,hshort,?_,?_⟩
    · intro q hq
      have hqp := Finset.mem_filter.mp hq
      have hq1 : (0:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (h' q hqp.1).1).pos
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_log hq1 (by exact_mod_cast hqp.2 : (q:ℝ) ≤ p))
        (show 0 ≤ 100*(i:ℝ)/L by positivity)
      refine ⟨hpT q hqp.1,hh.trans ?_⟩
      rw [div_mul_eq_mul_div,div_le_iff₀ hL]
      nlinarith only [hpi]
    · have ht (q : ℕ) (hq : q ∈ R) : Real.log p ≤ Real.log q := by
        have hq' := Finset.mem_sdiff.mp hq
        have hqp : p ≤ q := by
          by_contra! hqp
          have hqpow : q^4 ≤ U := (Nat.pow_le_pow_left hqp.le 4).trans (h' p hp).2
          exact hq'.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq'.1,hqpow⟩,hqp.le⟩)
        exact Real.log_le_log (by exact_mod_cast hpprime.pos) (by exact_mod_cast hqp)
      have hs := Finset.sum_le_sum (s := R) ht
      rw [Finset.sum_const,nsmul_eq_mul] at hs
      have hh := log_sum_le_size hn hnu R Finset.sdiff_subset
      have hrc : (R.card:ℝ) ≤ 6*((i:ℝ)+1) := by
        apply le_of_mul_le_mul_right _ hpl
        nlinarith only [hs,hh,hip]
      have hres := exp_residual_le R hc hc'
        (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
      let D := ∏ q ∈ S, q
      have hD : 0 < D := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hS hq)).pos
      have hlD : L < 4*Real.log D := by
        have hh := Real.log_lt_log hU0 (by exact_mod_cast hcross : (U:ℝ)<(D:ℝ)^4)
        rw [Real.log_pow] at hh
        exact hh
      have heD : Real.log D = ∑ q ∈ S, Real.log q := by
        unfold D
        rw [Nat.cast_prod,Real.log_prod]
        intro q hq; exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hq)).ne_zero
      have hTilt : 25*(i:ℝ) ≤ (100*(i:ℝ)/L)*Real.log D := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hL]
        have h := mul_le_mul_of_nonneg_left hlD.le (show 0 ≤ (i:ℝ) by positivity)
        nlinarith only [h]
      have hres' : (∏ p ∈ R, factor c p) ≤ Real.exp 100*Real.exp (-(i:ℝ)) *
          Real.exp ((100*(i:ℝ)/L)*Real.log D) := by
        refine hres.trans ?_
        rw [← Real.exp_add,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [hrc,hTilt,Nat.cast_nonneg (α := ℝ) i]
      rw [roughWeight_prod c hn.ne',tilt_product,← heD]
      have he : (∏ p ∈ P, factor c p) = (∏ p ∈ S, factor c p)*(∏ p ∈ R, factor c p) := by
        rw [mul_comm]; exact (Finset.prod_sdiff hS).symm
      rw [he]
      calc
        _ ≤ (∏ p ∈ S, factor c p) * _ := mul_le_mul_of_nonneg_left hres'
          (Finset.prod_nonneg fun q hq => zero_le_one.trans
            (factor_range hc hc' (Nat.prime_of_mem_primeFactors (hS hq))).1)
        _ = _ := by ring

#print axioms short_extraction

#print axioms roughWeight_prod
#print axioms factor_range
end
end QuarterBarrier.Manuscript.WaveExtract
