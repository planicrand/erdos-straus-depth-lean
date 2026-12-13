import QuarterBarrier.Manuscript.TotientUpperClosure

/-! Uniform dyadic progression bounds and an elementary upper Mertens
inequality with an arbitrary set of modulus primes removed. -/

open Real
namespace QuarterBarrier.Manuscript.LowerCRT
noncomputable section
attribute [local instance] Classical.propDecidable

theorem dyadic_reciprocal_log (V s a : ℕ) (hV : 0 < V) (hs : 0 < s) (ha : a.Coprime s) :
    (∑ n ∈ (Finset.Ico V (2*V)).filter (fun n => n ≡ a [MOD s]), (n.totient:ℝ)⁻¹) ≤
      exp 1 * ((s:ℝ)⁻¹ + (1+log (2*(V:ℝ)))/V) := by
  rw [two_mul]
  refine (dyadic_ap_totient_bound V s a hV hs ha).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg V)) _) (exp_pos _).le)
  simpa only [Nat.cast_add,two_mul] using harmonic_le_one_add_log (V+V)

theorem dyadic_reciprocal : ∃ C : ℝ, 0 < C ∧ ∀ V s a : ℕ, 0 < s → s^2 ≤ V → a.Coprime s →
    (∑ n ∈ (Finset.Ico V (2*V)).filter (fun n => n ≡ a [MOD s]), (n.totient:ℝ)⁻¹) ≤
      C / (s:ℝ) := by
  refine ⟨3*exp 1,by positivity,?_⟩
  intro V s a hs hV ha
  have hV₀ : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hV' : 0 < (V:ℝ) := by exact_mod_cast hV₀
  have h₁ : 1 + log (2*(V:ℝ)) ≤ 2 * √(V:ℝ) := by
    rw [log_mul (by norm_num) hV'.ne']
    have hh := log_sqrt hV'.le
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by positivity : 0 < √(V:ℝ))]
  have h₂ : (1 + log (2*(V:ℝ)))/V ≤ 2/(s:ℝ) := by
    rw [div_le_div_iff₀ hV' (by positivity)]
    refine (mul_le_mul h₁ (le_sqrt_of_sq_le (show (s:ℝ)^2 ≤ V by exact_mod_cast hV))
      (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc,Real.mul_self_sqrt hV'.le]
  refine (dyadic_reciprocal_log _ _ _ hV₀ hs ha).trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right h₂ _) (exp_pos 1).le).trans_eq ?_)
  ring

#print axioms dyadic_reciprocal

private def sift (y : ℕ) (P : Finset ℕ) :=
  (Finset.Icc 1 y).filter fun n => ∀ p ∈ P, ¬p ∣ n

private lemma sift_step (y : ℕ) (P : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    (1 - (p:ℝ)⁻¹) * (∑ n ∈ sift y P, (n:ℝ)⁻¹) ≤
      ∑ n ∈ sift y (insert p P), (n:ℝ)⁻¹ := by
  let T := (sift y P).filter (fun n => p ∣ n)
  let g := fun n : ℕ => n / p
  have hs : T.image g ⊆ sift y P := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi,h₁⟩ := Finset.mem_filter.mp hi
    obtain ⟨hu,hv⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hu hd) hp,(Nat.div_le_self n p).trans hv⟩,
      fun q hq h => h₁ q hq (dvd_trans h (Nat.div_dvd_of_dvd hd))⟩
  have hinj : Set.InjOn g (T : Set ℕ) := by
    intro n hn m hm he
    have hn' := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    have hm' := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    exact hn'.symm.trans ((congrArg (fun t => p*t) he).trans hm')
  have hr : (∑ n ∈ T, (n:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * ∑ n ∈ sift y P, (n:ℝ)⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity))
      (by positivity : 0 ≤ (p:ℝ)⁻¹))
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => le_of_eq ?_
    rw [← mul_inv, ← Nat.cast_mul]
    exact congrArg (fun m : ℕ => (m:ℝ)⁻¹) (Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2).symm
  have h₀ : sift y (insert p P) = (sift y P).filter (fun n => ¬p ∣ n) := by
    ext n
    simp [sift,and_assoc,and_comm,and_left_comm]
  rw [h₀,sub_mul,one_mul]
  have he := Finset.sum_filter_add_sum_filter_not (sift y P) (fun n => p ∣ n) (fun n => (n:ℝ)⁻¹)
  unfold T at hr
  linarith only [hr,he]

private lemma sift_mertens (y : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) * (harmonic y : ℝ) ≤ ∑ n ∈ sift y P, (n:ℝ)⁻¹ := by
  induction P using Finset.induction_on with
  | empty => simp [sift,harmonic_eq_sum_Icc_real]
  | @insert p P hn ih =>
    have hp := hP p (Finset.mem_insert_self p P)
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [Finset.prod_insert hn,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp'))).trans (sift_step y P p hp.pos)

theorem mertens_upper (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ (Finset.range (y+1)).filter (fun p => p.Prime), (1 - (p:ℝ)⁻¹)) ≤
      1 / logB y := by
  let P := (Finset.range (y+1)).filter (fun p => p.Prime)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hs : sift y P ⊆ {1} := by
    intro n hn
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    rw [Finset.mem_singleton]
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    exact hn p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd h₁ hd).trans h₂)),hp⟩) hd
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  rw [le_div_iff₀ (show 0 < logB y from log_pos hy')]
  have hh : logB y ≤ (harmonic y:ℝ) := (Real.log_le_log (by positivity : 0 < (y:ℝ))
    (by exact_mod_cast Nat.le_succ y : (y:ℝ) ≤ ((y+1:ℕ):ℝ))).trans (log_add_one_le_harmonic y)
  have hn : 0 ≤ ∏ p ∈ P, (1 - (p:ℝ)⁻¹) := Finset.prod_nonneg fun p hp =>
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hP p hp).one_lt.le))
  refine (mul_le_mul_of_nonneg_left hh hn).trans ((sift_mertens y P hP).trans ?_)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity)).trans (by simp)
#print axioms mertens_upper

theorem mertens_totient (y m : ℕ) (hy : 2 ≤ y) (hm : 0 < m) :
    (∏ p ∈ (Finset.range (y+1)).filter (fun p => p.Prime ∧ ¬p ∣ 4*m), (1-(p:ℝ)⁻¹)) ≤
      2*(m:ℝ)/m.totient / logB y := by
  let F := fun p : ℕ => (1-(p:ℝ)⁻¹)
  let P := (Finset.range (y+1)).filter (fun p => p.Prime)
  have hf (p : ℕ) (hp : p.Prime) : 0 ≤ F p :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le))
  have hsub : P.filter (fun p => p ∣ 4*m) ⊆ insert 2 m.primeFactors := by
    intro p hp
    obtain ⟨hP,hd⟩ := Finset.mem_filter.mp hp
    have h := (Finset.mem_filter.mp hP).2
    rcases h.dvd_mul.mp hd with h₁ | h₂
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp
        (h.dvd_of_dvd_pow (show p ∣ 2^2 from h₁))))
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨h,h₂,hm.ne'⟩)
  have hprod : (m.totient:ℝ) / (2*m) ≤ ∏ p ∈ P.filter (fun p => p ∣ 4*m), F p := by
    refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_le_one₀ hsub ?_
      (fun p _ _ => sub_le_self _ (by positivity)))
    · have he : (m.totient:ℝ) = m * ∏ p ∈ m.primeFactors, F p := by
        have h := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors m)
        simpa only [map_mul,map_prod,map_sub,map_one,map_inv₀,map_natCast] using h
      rw [he]
      by_cases h₂ : 2 ∈ m.primeFactors
      · rw [Finset.insert_eq_of_mem h₂]
        have hn : 0 ≤ ∏ p ∈ m.primeFactors, F p := Finset.prod_nonneg fun p hp =>
          hf p (Nat.mem_primeFactors.mp hp).1
        field_simp
        linarith
      · rw [Finset.prod_insert h₂,show F 2 = 1/2 by norm_num [F]]
        exact le_of_eq (by field_simp)
    · intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · subst p; exact hf _ Nat.prime_two
      · exact hf _ (Nat.mem_primeFactors.mp h).1
  have hs := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ 4*m) F
  have h₁ := mul_le_mul_of_nonneg_right hprod (show 0 ≤ ∏ p ∈ P.filter (fun p => ¬p ∣ 4*m), F p from
    Finset.prod_nonneg fun p hp => hf _ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  rw [hs] at h₁
  have hm' : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have h₂ := (le_div_iff₀' (by positivity : 0 < (m.totient:ℝ)/(2*m))).mpr
    (h₁.trans (mertens_upper y hy))
  unfold P at h₂
  rw [Finset.filter_filter] at h₂
  refine h₂.trans_eq ?_
  rw [div_div_eq_mul_div]
  ring
#print axioms mertens_totient
end
end QuarterBarrier.Manuscript.LowerCRT
