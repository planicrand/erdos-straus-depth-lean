import QuarterBarrier.Manuscript.PrimeInputClosure
import Mathlib.Data.Nat.Squarefree

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem totient_eq_prod_real (n : ℕ) :
    (n.totient:ℝ) = n * ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
  have h := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_mul,map_prod,map_sub,map_one,map_inv₀,map_natCast] using h

theorem totient_factor_powerset {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/(n.totient:ℝ) =
      ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, ((p:ℝ)-1)⁻¹ := by
  rw [totient_eq_prod_real, div_mul_eq_div_div, div_self (by exact_mod_cast hn.ne'),
    one_div, ← Finset.prod_inv_distrib, ← Finset.prod_add_one]
  apply Finset.prod_congr rfl
  intro p hp
  have h₂ : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast h₂
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  have hpi : 1-(p:ℝ)⁻¹ ≠ 0 := by
    intro hz
    have hh : (p:ℝ)⁻¹ = 1 := by linarith
    have hm := congrArg (fun x : ℝ => (p:ℝ)*x) hh
    rw [mul_inv_cancel₀ hp0,mul_one] at hm
    linarith
  field_simp
  <;> ring

/-- Weight of a finite set of prime divisors in the Euler-product
expansion of n / φ(n). -/
def primeSubsetWeight (S : Finset ℕ) : ℝ := ∏ p ∈ S, ((p:ℝ)-1)⁻¹

theorem primeSubsetWeight_nonneg (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) :
    0 ≤ primeSubsetWeight S :=
  Finset.prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (h p hp).one_lt.le))

theorem primes_prod_injective (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (h : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  have help (U : Finset ℕ) (hu : ∀ p ∈ U, p.Prime) (q : ℕ) (hq : q.Prime) :
      q ∣ (∏ p ∈ U,p) ↔ q ∈ U := by
    constructor
    · intro hd
      induction U using Finset.induction_on with
      | empty => exact (hq.not_dvd_one (by simpa using hd)).elim
      | insert p U hp ih =>
        rw [Finset.prod_insert hp] at hd
        rcases hq.dvd_mul.mp hd with hd' | hd'
        · exact Finset.mem_insert.mpr (Or.inl (((hu p (Finset.mem_insert_self p U)).dvd_iff_eq hq.ne_one).mp hd').symm)
        · exact Finset.mem_insert.mpr (Or.inr (ih (fun r hr => hu r (Finset.mem_insert_of_mem hr)) hd'))
    · exact Finset.dvd_prod_of_mem id
  ext q
  constructor
  · intro hq
    exact (help T hT q (hS q hq)).mp (h ▸ (help S hS q (hS q hq)).mpr hq)
  · intro hq
    exact (help S hS q (hT q hq)).mp (h.symm ▸ (help T hT q (hT q hq)).mpr hq)

theorem primeSubset_div_product_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ S ∈ P.powerset, primeSubsetWeight S / ((∏ p ∈ S,p : ℕ):ℝ)) ≤
      Real.exp (∑ p ∈ P, ((p:ℝ)*((p:ℝ)-1))⁻¹) := by
  have h (S : Finset ℕ) : primeSubsetWeight S / ((∏ p ∈ S,p : ℕ):ℝ) =
      ∏ p ∈ S, ((p:ℝ)*((p:ℝ)-1))⁻¹ := by
    rw [Nat.cast_prod,primeSubsetWeight,← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun p _ => by rw [mul_inv,div_eq_mul_inv,mul_comm])
  simp_rw [h]
  rw [← Finset.prod_add_one,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p hpm => by
    have hh : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (hp p hpm).one_lt.le)
    positivity) (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (((p:ℝ)*((p:ℝ)-1))⁻¹))

theorem prime_inverse_pred_sum_le_one (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, ((p:ℝ)*((p:ℝ)-1))⁻¹) ≤ 1 := by
  let N := P.sup id
  have hsub : P ⊆ Finset.Icc 2 N :=
    fun p hpm => Finset.mem_Icc.mpr ⟨(hp p hpm).two_le, Finset.le_sup (f:=id) hpm⟩
  have hP := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p : ℕ => ((p:ℝ)*((p:ℝ)-1))⁻¹) fun p hpm _ => by
      have hh : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hpm).1
      exact inv_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
  refine hP.trans ?_
  have hs : (∑ p ∈ Finset.Icc 2 N, ((p:ℝ)*((p:ℝ)-1))⁻¹) ≤
      ∑ i ∈ Finset.range N, (((i:ℝ)+1)⁻¹-((i:ℝ)+2)⁻¹) := by
    refine Finset.sum_le_sum_of_injOn (fun p : ℕ => p-2) ?_ ?_ ?_ ?_
    · intro a ha b hb he
      have ha0 := (Finset.mem_Icc.mp ha).1
      have hb0 := (Finset.mem_Icc.mp hb).1
      change a-2 = b-2 at he
      omega
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      have hh := Finset.mem_Icc.mp hp
      exact Finset.mem_range.mpr (by omega)
    · intro p hp
      have hh := (Finset.mem_Icc.mp hp).1
      rw [Nat.cast_sub hh,Nat.cast_ofNat]
      have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hh
      have he : (p:ℝ)-2+1 = (p:ℝ)-1 := by ring
      rw [he,sub_add_cancel]
      have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
      have h₀ : (p:ℝ) ≠ 0 := by linarith
      apply le_of_eq
      field_simp [h₁,h₀]
      <;> ring
    · intro i hi _
      apply sub_nonneg.mpr
      exact inv_anti₀ (by positivity) (by linarith)
  refine hs.trans ?_
  have hh : ∀ i : ℕ, ((i:ℝ)+1)⁻¹-((i:ℝ)+2)⁻¹ =
      (fun k : ℕ => -((k:ℝ)+1)⁻¹) (i+1)-(fun k : ℕ => -((k:ℝ)+1)⁻¹) i := by
    intro i
    push_cast
    rw [show (i:ℝ)+1+1 = (i:ℝ)+2 by ring]
    ring
  let f := fun k : ℕ => -((k:ℝ)+1)⁻¹
  have he : (∑ i ∈ Finset.range N, (((i:ℝ)+1)⁻¹-((i:ℝ)+2)⁻¹)) =
      ∑ i ∈ Finset.range N, (f (i+1)-f i) := Finset.sum_congr rfl (fun i _ => hh i)
  rw [he, Finset.sum_range_sub]
  unfold f
  simp only [Nat.cast_zero,zero_add,inv_one]
  linarith [show 0 ≤ ((N:ℝ)+1)⁻¹ by positivity]

theorem primeSubset_div_product_uniform (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ S ∈ P.powerset, primeSubsetWeight S / ((∏ p ∈ S,p : ℕ):ℝ)) ≤ Real.exp 1 :=
  (primeSubset_div_product_bound P hp).trans
    (Real.exp_le_exp.mpr (prime_inverse_pred_sum_le_one P hp))


def primesUpTo (N : ℕ) : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime

theorem primeFactors_subset_primesUpTo {n N : ℕ} (h : n ≤ N) :
    n.primeFactors ⊆ primesUpTo N := by
  intro p hp
  have hP := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hP.1.two_le,(Nat.le_of_dvd (Nat.pos_of_ne_zero hP.2.2) hP.2.1).trans h⟩,hP.1⟩

theorem primeSubset_prod_pos {N : ℕ} {S : Finset ℕ} (h : S ∈ (primesUpTo N).powerset) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos (fun p hp => ((Finset.mem_filter.mp ((Finset.mem_powerset.mp h) hp)).2).pos)

theorem reciprocal_totient_majorant {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (n.totient:ℝ)⁻¹ ≤
      ∑ S ∈ (primesUpTo N).powerset,
        if (∏ p ∈ S,p) ∣ n then (n:ℝ)⁻¹*primeSubsetWeight S else 0 := by
  have h := totient_factor_powerset hn
  have h' := congrArg (fun x : ℝ => (n:ℝ)⁻¹*x) h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn',one_mul,Finset.mul_sum] at h'
  rw [h']
  calc
    _ = ∑ S ∈ n.primeFactors.powerset,
        if (∏ p ∈ S,p) ∣ n then (n:ℝ)⁻¹*primeSubsetWeight S else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hd : (∏ p ∈ S,p) ∣ n :=
        (Finset.prod_dvd_prod_of_subset S n.primeFactors id (Finset.mem_powerset.mp hS)).trans (Nat.prod_primeFactors_dvd n)
      simp only [if_pos hd,primeSubsetWeight]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powerset_mono.mpr (primeFactors_subset_primesUpTo hN))
      intro S hS _
      split_ifs
      · exact mul_nonneg (by positivity)
          (primeSubsetWeight_nonneg S (fun p hp => (Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hp)).2))
      · rfl

theorem harmonic_multiples_bound (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), (n:ℝ)⁻¹) ≤
      (d:ℝ)⁻¹ * (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc_real,Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun n => n/d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro n hn m hm hm'
    change n/d = m/d at hm'
    exact (Nat.div_mul_cancel (Finset.mem_filter.mp hn).2).symm.trans
      ((congrArg (fun j => j*d) hm').trans (Nat.div_mul_cancel (Finset.mem_filter.mp hm).2))
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hmem,hdiv⟩ := Finset.mem_filter.mp hn
    have hn₀ := (Finset.mem_Icc.mp hmem).1
    have hn₁ := (Finset.mem_Icc.mp hmem).2
    refine Finset.mem_Icc.mpr ⟨?_,(Nat.div_le_self n d).trans hn₁⟩
    have hmul := Nat.div_mul_cancel hdiv
    by_contra! hz
    have he : n/d = 0 := Nat.lt_one_iff.mp hz
    simp [he] at hmul
    omega
  · intro n hn
    have hn := (Finset.mem_filter.mp hn).2
    calc
      (n:ℝ)⁻¹ = (((n/d:ℕ):ℝ)*(d:ℝ))⁻¹ := by rw [← Nat.cast_mul,Nat.div_mul_cancel hn]
      _ ≤ _ := by rw [mul_inv,mul_comm]

theorem sum_reciprocal_totient_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.totient:ℝ)⁻¹) ≤ Real.exp 1 * (harmonic N : ℝ) := by
  let P := primesUpTo N
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ S ∈ P.powerset,
        if (∏ p ∈ S,p) ∣ n then (n:ℝ)⁻¹*primeSubsetWeight S else 0 :=
      Finset.sum_le_sum (fun n hn => reciprocal_totient_majorant (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
    _ ≤ ∑ S ∈ P.powerset, (primeSubsetWeight S / ((∏ p ∈ S,p : ℕ):ℝ)) * (harmonic N:ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro S hS
      rw [← Finset.sum_filter,← Finset.sum_mul]
      have hp := primeSubset_prod_pos hS
      have hn := primeSubsetWeight_nonneg S (fun p hp => hP p ((Finset.mem_powerset.mp hS) hp))
      have h := mul_le_mul_of_nonneg_right (harmonic_multiples_bound N _ hp) hn
      exact h.trans_eq (by rw [div_eq_mul_inv]; ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (primeSubset_div_product_uniform P hP) ?_
      rw [harmonic_eq_sum_Icc_real]
      positivity


theorem primeSubsetWeight_eq_totient (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    primeSubsetWeight S = ((∏ p ∈ S,p : ℕ).totient:ℝ)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primeSubsetWeight]
  | @insert p S hpS ih =>
    have h := hp p (Finset.mem_insert_self p S)
    have hS := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S,q) := Nat.Coprime.prod_right (fun q hq =>
      h.coprime_iff_not_dvd.mpr (fun hd =>
        hpS ((((hS q hq).dvd_iff_eq h.ne_one).mp hd) ▸ hq)))
    rw [primeSubsetWeight,Finset.prod_insert hpS,Finset.prod_insert hpS,
      Nat.totient_mul hc,Nat.cast_mul,mul_inv,Nat.totient_prime h,
      Nat.cast_sub h.one_lt.le,Nat.cast_one,← ih hS]
    rfl

theorem primeSubset_sum_weight_le (N : ℕ) :
    (∑ S ∈ (primesUpTo N).powerset.filter (fun S => (∏ p ∈ S,p) ≤ N), primeSubsetWeight S) ≤
      Real.exp 1 * (harmonic N:ℝ) := by
  let K := (primesUpTo N).powerset.filter (fun S => (∏ p ∈ S,p) ≤ N)
  let prod : Finset ℕ → ℕ := fun S => ∏ p ∈ S,p
  have hp (S : Finset ℕ) (hS : S ∈ K) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hp)).2
  have h := sum_reciprocal_totient_le N
  refine le_trans ?_ h
  change (∑ S ∈ K, primeSubsetWeight S) ≤ _
  refine Finset.sum_le_sum_of_injOn prod
    (fun S hS T hT he => primes_prod_injective S T (hp S hS) (hp T hT) he)
    ?_ (fun S hS => (primeSubsetWeight_eq_totient S (hp S hS)).le)
    (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_Icc.mpr ⟨primeSubset_prod_pos (Finset.mem_filter.mp hS).1,(Finset.mem_filter.mp hS).2⟩

theorem ap_and_multiple_card_upper (A U s d r : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hr : r.Coprime s) :
    (((Finset.Ico A (A+U)).filter (fun n => n ≡ r [MOD s] ∧ d ∣ n)).card : ℝ) ≤
      (U:ℝ) / ((s:ℝ)*d) + 1 := by
  classical
  let T := (Finset.Ico A (A+U)).filter (fun n => n ≡ r [MOD s] ∧ d ∣ n)
  have hzero (h : ¬ s.Coprime d) : T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have hh := (Finset.mem_filter.mp hn).2
    have hn' : n.Coprime s := by unfold Nat.Coprime at *; rwa [hh.1.gcd_eq]
    exact h (hn'.of_dvd_left hh.2).symm
  by_cases h : s.Coprime d
  · let y := Nat.chineseRemainder h r 0
    have hsub : T ⊆ (Finset.Ico A (A+U)).filter (fun n => n ≡ y.val [MOD (s*d)]) := by
      intro n hn
      have hh := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hh.1,Nat.chineseRemainder_modEq_unique h hh.2.1
        (Nat.modEq_zero_iff_dvd.mpr hh.2.2)⟩
    have hle := ((abs_le.mp (ap_interval_card_estimate A U (s*d) y.val (Nat.mul_pos hs hd))).2)
    have hcast : (T.card:ℝ) ≤ (((Finset.Ico A (A+U)).filter
        (fun n => n ≡ y.val [MOD (s*d)])).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    change (T.card:ℝ) ≤ _
    rw [← Nat.cast_mul]
    linarith
  · change (T.card:ℝ) ≤ _
    rw [hzero h,Finset.card_empty,Nat.cast_zero]
    positivity

theorem dyadic_ap_totient_bound (A s r : ℕ) (hA : 0 < A) (hs : 0 < s) (hr : r.Coprime s) :
    (∑ n ∈ (Finset.Ico A (A+A)).filter (fun n => n ≡ r [MOD s]), (n.totient:ℝ)⁻¹) ≤
      Real.exp 1 * ((s:ℝ)⁻¹ + (harmonic (A+A) : ℝ)/A) := by
  classical
  let T := (Finset.Ico A (A+A)).filter (fun n => n ≡ r [MOD s])
  let K := (primesUpTo (A+A)).powerset.filter (fun S => (∏ p ∈ S,p) ≤ A+A)
  let w := primeSubsetWeight
  let d := fun S : Finset ℕ => ∏ p ∈ S,p
  have hA₀ : (0:ℝ) < A := by exact_mod_cast hA
  have hp (S : Finset ℕ) (hS : S ∈ K) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hp)).2
  have hw (S : Finset ℕ) (hS : S ∈ K) : 0 ≤ w S := primeSubsetWeight_nonneg S (hp S hS)
  have hd (S : Finset ℕ) (hS : S ∈ K) : 0 < d S := primeSubset_prod_pos (Finset.mem_filter.mp hS).1
  have h₁ (n : ℕ) (hn : n ∈ T) : (n.totient:ℝ)⁻¹ ≤
      ∑ S ∈ K, if d S ∣ n then (A:ℝ)⁻¹*w S else 0 := by
    have hbox := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have he := reciprocal_totient_majorant (hA.trans_le hbox.1) hbox.2.le
    refine he.trans ?_
    unfold K
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro S hS
    by_cases hv : d S ∣ n
    · have hDN : d S ≤ A+A := (Nat.le_of_dvd (hA.trans_le hbox.1) hv).trans hbox.2.le
      rw [if_pos hv, if_pos hDN, if_pos hv]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hA₀ (by exact_mod_cast hbox.1)) (hw S (Finset.mem_filter.mpr ⟨hS,hDN⟩))
    · by_cases hz : d S ≤ A+A <;> simp [d] at hv hz ⊢ <;> simp [hv,hz]
  calc
    _ ≤ ∑ n ∈ T, ∑ S ∈ K, if d S ∣ n then (A:ℝ)⁻¹*w S else 0 :=
      Finset.sum_le_sum h₁
    _ ≤ ∑ S ∈ K, ((s:ℝ)⁻¹*(w S/(d S:ℝ))+(A:ℝ)⁻¹*w S) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro S hS
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have he : (T.filter (fun n => d S ∣ n)) =
          (Finset.Ico A (A+A)).filter (fun n => n ≡ r [MOD s] ∧ d S ∣ n) := by
        ext n
        simp [T,and_assoc]
      rw [he]
      have hi := ap_and_multiple_card_upper A A s (d S) r hs (hd S hS) hr
      have hx := mul_le_mul_of_nonneg_right hi (mul_nonneg (inv_nonneg.mpr hA₀.le) (hw S hS))
      refine hx.trans_eq ?_
      field_simp [hA₀.ne',show (s:ℝ) ≠ 0 by exact_mod_cast hs.ne',
        show (d S:ℝ) ≠ 0 by exact_mod_cast (hd S hS).ne']
      <;> ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mul_add]
      have hx : (∑ S ∈ K, w S/(d S:ℝ)) ≤ Real.exp 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S hS _ =>
          div_nonneg (primeSubsetWeight_nonneg S (fun p hp =>
            (Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hp)).2)) (by positivity))).trans
          (primeSubset_div_product_uniform (primesUpTo (A+A)) (fun _ hp => (Finset.mem_filter.mp hp).2))
      have hy := primeSubset_sum_weight_le (A+A)
      rw [div_eq_mul_inv]
      have hz := add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (s:ℝ)⁻¹))
        (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (A:ℝ)⁻¹))
      exact hz.trans_eq (by ring)

#print axioms dyadic_ap_totient_bound
#print axioms sum_reciprocal_totient_le
#print axioms totient_factor_powerset
#print axioms primeSubset_div_product_uniform
end
end QuarterBarrier.Manuscript

namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem upper_row_modEq {s z t : ℕ} (hs : 0 < s) (a : ℕ) :
    s ∣ z*t+a ↔ a ≡ s-(z*t)%s [MOD s] := by
  let r := s-(z*t)%s
  have hr : r + z*t ≡ 0 [MOD s] := by
    have h' : (z*t)%s + r = s := by
      dsimp [r]; have := Nat.mod_lt (z*t) hs; omega
    unfold Nat.ModEq
    rw [add_comm,← Nat.mod_add_mod,h',Nat.mod_self,Nat.zero_mod]
  rw [← Nat.modEq_zero_iff_dvd,add_comm (z*t) a]
  exact ⟨fun h => (h.trans hr.symm).add_right_cancel' _, fun h => (h.add_right _).trans hr⟩

/-- Each actual primitive compatibility rectangle has the required
upper bound. The arithmetic error is kept explicit for large moduli. -/
theorem primitive_rectangle_totient_upper (A T s z : ℕ) (hA : 0 < A) (hT : 0 < T)
    (hs : 0 < s) (hz : z.Coprime s) :
    (∑ v ∈ primitiveLatticePairs A T s z, ((4*v.1*v.2).totient:ℝ)⁻¹) ≤
      (Real.exp 1)^2 * ((s:ℝ)⁻¹+(harmonic (A+A):ℝ)/A) *
        (1+(harmonic (T+T):ℝ)/T) := by
  classical
  let U := Finset.Ico A (A+A)
  let V := Finset.Ico T (T+T)
  let P := primitiveLatticePairs A T s z
  let k := Real.exp 1 * ((s:ℝ)⁻¹+(harmonic (A+A):ℝ)/A)
  let R := fun t : ℕ => U.filter (fun a => (a,t) ∈ P)
  have hnarm (N : ℕ) : 0 ≤ (harmonic N:ℝ) := by rw [harmonic_eq_sum_Icc_real]; positivity
  have hk : 0 ≤ k := by
    dsimp [k]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg (hnarm _) (by positivity)))
  have hsub : P ⊆ U ×ˢ V := by
    intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have hrow (t : ℕ) : (∑ a ∈ R t, (a.totient:ℝ)⁻¹) ≤ k := by
    by_cases h : (R t).Nonempty
    · obtain ⟨a,ha⟩ := h
      let r := s-(z*t)%s
      have had := (Finset.mem_filter.mp ha).2
      have hc := (Finset.mem_filter.mp had).2
      have hcompat := (Finset.mem_filter.mp (Finset.mem_filter.mp had).1).2.2.1
      have hred := (primitive_lattice_coprime hz hc hcompat).1
      have hmod := (upper_row_modEq hs a).mp hcompat
      have hr : r.Coprime s := by
        change r.gcd s = 1
        rw [← hmod.gcd_eq]
        exact hred
      have hsR : R t ⊆ U.filter (fun a => a ≡ r [MOD s]) := by
        intro a ha'
        obtain ⟨haU,haP⟩ := Finset.mem_filter.mp ha'
        have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp haP).1).2.2.1
        exact Finset.mem_filter.mpr ⟨haU,(upper_row_modEq hs a).mp hp⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsR (fun _ _ _ => by positivity)).trans
        (dyadic_ap_totient_bound A s r hA hs hr)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]; exact hk
  have hvt (t : ℕ) : (0:ℝ) ≤ (t.totient:ℝ)⁻¹ := by positivity
  have hsum : (∑ v ∈ P, ((4*v.1*v.2).totient:ℝ)⁻¹) ≤
      ∑ t ∈ V, (∑ a ∈ R t,(a.totient:ℝ)⁻¹)*(t.totient:ℝ)⁻¹ := by
    have he : P = ((V ×ˢ U).filter (fun u => u.swap ∈ P)).map
        (Equiv.prodComm ℕ ℕ).toEmbedding := by
      ext v
      constructor
      · intro hv
        have hm := Finset.mem_product.mp (hsub hv)
        exact Finset.mem_map.mpr ⟨v.swap,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2,hm.1⟩,hv⟩,rfl⟩
      · intro hv
        obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hv
        rw [← he]
        exact (Finset.mem_filter.mp hu).2
    conv_lhs => rw [he,Finset.sum_map,Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_le_sum
    intro t ht
    unfold R
    rw [Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro a ha
    by_cases hp : (a,t) ∈ P
    · simp only [Function.Embedding.coeFn_mk, Equiv.prodComm_apply,Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap,
        if_pos hp]
      have ha₀ : 0 < a := hA.trans_le (Finset.mem_Ico.mp ha).1
      have ht₀ : 0 < t := hT.trans_le (Finset.mem_Ico.mp ht).1
      have hφ := Nat.totient_super_multiplicative (4*a) t
      have hφ' := Nat.totient_super_multiplicative 4 a
      have h4 : Nat.totient 4 = 2 := by decide
      rw [h4] at hφ'
      have hden : (a.totient:ℝ)*(t.totient:ℝ) ≤ ((4*a*t).totient:ℝ) := by
        exact_mod_cast (show a.totient*t.totient ≤ (4*a*t).totient from
          (Nat.mul_le_mul_right _ (by omega : a.totient ≤ (4*a).totient)).trans hφ)
      rw [← mul_inv]
      exact inv_anti₀ (by
        have := Nat.totient_pos.mpr ha₀
        have := Nat.totient_pos.mpr ht₀
        positivity) hden
    · simp [hp]
  have hV : (∑ t ∈ V, (t.totient:ℝ)⁻¹) ≤
      Real.exp 1 * (1+(harmonic (T+T):ℝ)/T) := by
    have ht := dyadic_ap_totient_bound T 1 0 hT (by decide) (by decide)
    simpa [V,Nat.modEq_one] using ht
  refine hsum.trans ?_
  have he := Finset.sum_le_sum (s:=V) (fun t _ => mul_le_mul_of_nonneg_right (hrow t) (hvt t))
  rw [← Finset.mul_sum] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hV hk).trans_eq ?_)
  dsimp [k]
  ring

#print axioms primitive_rectangle_totient_upper
end
end QuarterBarrier.Manuscript

namespace QuarterBarrier.Manuscript
noncomputable section
open Filter

/-- Quantitative simplification of the actual upper rectangle estimate
in the exponent range of the manuscript. The term `log A / A` is
uniformly absorbed by `1/s`. -/
theorem primitive_rectangle_totient_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, ∀ (A T s z : ℕ), 0 < A → 0 < T → 0 < s →
      A ≤ B → T ≤ B → z.Coprime s → (s:ℝ) ≤ (B:ℝ)^(δ/10) →
      (B:ℝ)^(δ/2) ≤ (2:ℝ)*A → (B:ℝ)^(δ/2) ≤ (2:ℝ)*T →
      (∑ v ∈ primitiveLatticePairs A T s z, ((4*v.1*v.2).totient:ℝ)⁻¹) ≤
        4*(Real.exp 1)^2/(s:ℝ) := by
  let κ : ℝ := 2*δ/5
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hsmall : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1/4:ℝ)*‖x^κ‖ :=
    (isLittleO_log_rpow_atTop hκ).bound (by norm_num)
  have hconst : ∀ᶠ x : ℝ in atTop, 4*(1+Real.log 2) ≤ x^κ :=
    (tendsto_rpow_atTop hκ).eventually_ge_atTop _
  have hdiv : ∀ᶠ B : ℕ in atTop, 1+Real.log (2*(B:ℝ)) ≤ (B:ℝ)^κ/2 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hconst,eventually_ge_atTop (2:ℕ)]
      with B h₁ h₂ hB
    have hB₁ : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
    have hB₀ : (0:ℝ) < B := by positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hB₁),
      abs_of_nonneg (Real.rpow_nonneg hB₀.le _)] at h₁
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hB₀.ne']
    linarith only [h₁,h₂]
  filter_upwards [hdiv,eventually_ge_atTop (2:ℕ)] with B hH hB A T s z hA hT hs hAB hTB hz hsB hAδ hTδ
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hpow : (B:ℝ)^(δ/10)*(B:ℝ)^κ = (B:ℝ)^(δ/2) := by
    rw [← Real.rpow_add hB₀]
    congr 1
    dsimp [κ]
    ring
  have bounds (a : ℕ) (ha : 0 < a) (haB : a ≤ B) (h : (B:ℝ)^(δ/2) ≤ (2:ℝ)*a) :
      (harmonic (a+a):ℝ)/a ≤ (s:ℝ)⁻¹ := by
    have h₀ : (0:ℝ) < a := by exact_mod_cast ha
    have h₁ : (harmonic (a+a):ℝ) ≤ (B:ℝ)^κ/2 := by
      have hh := harmonic_le_one_add_log (a+a)
      have hlog : Real.log ((a+a:ℕ):ℝ) ≤ Real.log (2*(B:ℝ)) := by
        apply Real.log_le_log (by positivity)
        push_cast
        exact (by exact_mod_cast haB : (a:ℝ) ≤ B) |> fun h => by linarith
      exact (hh.trans (by linarith [hlog])).trans hH
    have hm := mul_le_mul hsB h₁
      (by rw [harmonic_eq_sum_Icc_real]; positivity) (by positivity : 0 ≤ (B:ℝ)^(δ/10))
    have hx : (s:ℝ)*(harmonic (a+a):ℝ) ≤ (a:ℝ) := by
      rw [← mul_div_assoc,hpow] at hm
      linarith only [hm,h]
    apply (div_le_iff₀ h₀).mpr
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hs₀).mpr (by linarith only [show (harmonic (a+a):ℝ)*s ≤ (a:ℝ) by simpa [mul_comm] using hx])
  have hA' := bounds A hA hAB hAδ
  have hT' := bounds T hT hTB hTδ
  have hF : 1+(harmonic (T+T):ℝ)/T ≤ 2 := by
    have hInv := inv_le_one_of_one_le₀ hs₁
    linarith only [hT',hInv]
  refine (primitive_rectangle_totient_upper A T s z hA hT hs hz).trans ?_
  calc
    _ ≤ (Real.exp 1)^2 * (2*(s:ℝ)⁻¹) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith only [hA']) (by positivity)
      · exact hF
      · exact add_nonneg zero_le_one (div_nonneg (by rw [harmonic_eq_sum_Icc_real]; positivity) (by positivity))
      · positivity
    _ = _ := by rw [div_eq_mul_inv]; ring

#print axioms primitive_rectangle_totient_eventually
end
end QuarterBarrier.Manuscript
