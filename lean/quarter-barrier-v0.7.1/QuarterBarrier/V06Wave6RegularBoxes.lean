import QuarterBarrier.V06Wave6FiberCutoffs
import QuarterBarrier.V06Wave6ExceptionalBoxes
import QuarterBarrier.V06Wave6TotientAP
import QuarterBarrier.V06Wave6WitnessBoxes
import QuarterBarrier.V06Wave5FiberLoads
import QuarterBarrier.V06Wave5DyadicProgression
import QuarterBarrier.V06Wave5BoxClasses

/-! Regular boxes in the cubic CRT estimate. -/
namespace QuarterBarrier.Manuscript.LowerCRT.RegularBoxes
open FiberLoads
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma sf_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hd : n ∣ m) (y : ℕ) :
    smoothPart y n ∣ smoothPart y m := by
  have hmono := (Nat.factorization_le_iff_dvd hn hm).mpr hd
  unfold smoothPart
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter (fun p => p ≤ y) (Nat.primeFactors_mono hd hm)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p (hmono p)

private lemma sf_prod {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma sf_self {n : ℕ} (hn : n ≠ 0) (y : ℕ) : smoothPart y n ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset (fun p => p ≤ y) n.primeFactors)).trans (sf_prod hn).dvd

private lemma sf_bound {p n y : ℕ} (hp : p.Prime) (hd : p ∣ smoothPart y n) : p ≤ y := by
  by_contra h
  apply hp.coprime_iff_not_dvd.mp _ hd
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq,hqy⟩ := Finset.mem_filter.mp hq
  exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr
    (by omega)).pow_right _

private lemma rf_bound {p n y : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ roughPart y n) :
    y < p := by
  have hn' : roughPart y n =
      ∏ q ∈ n.primeFactors.filter (fun q => ¬q ≤ y), q ^ n.factorization q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn (sf_self hn y)))
    rw [show smoothPart y n * roughPart y n = n from Nat.mul_div_cancel' (sf_self hn y),
      smoothPart, Finset.prod_filter_mul_prod_filter_not, sf_prod hn]
  rw [hn'] at hd
  by_contra h
  apply hp.coprime_iff_not_dvd.mp _ hd
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq,hqy⟩ := Finset.mem_filter.mp hq
  exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr
    (by omega)).pow_right _

private lemma quotient_data {m s v q y : ℕ} (hn : 4*m*v-1 ≠ 0)
    (hs : smoothPart y (4*m*v-1) = s) (hq : q ∣ roughPart y (4*m*v-1)) :
    s*q ∣ 4*m*v-1 ∧ rough y (Progression.quotient m (s*q) v) := by
  subst s
  refine ⟨(Nat.mul_dvd_mul_left _ hq).trans (Nat.mul_div_cancel' (sf_self hn y)).dvd,?_⟩
  rw [Progression.quotient,← Nat.div_div_eq_div_mul]
  intro p hp
  exact rf_bound hn (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hq))

private lemma log_lower {y : ℕ} (hy : 3 ≤ y) : 1 ≤ logB y :=
  (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < y) : (0:ℝ) < y)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hy))

/-- The smooth harmonic loss cancels the logarithmic saving in the rough affine estimate. -/
theorem sum_over_s {B y q z : ℕ} {A c : ℝ} (hy : 3 ≤ y) (hA : 0 ≤ A)
    (d : Cut B y)
    (h : ∀ s : ℕ, 0 < s → (s:ℝ) ≤ d.S →
      partialLoad y c ((middle d q).filter (fun R => smoothPart y R = s)) (regular d) z ≤
        A / ((q:ℝ)*s*logB y)) :
    partialLoad y c (middle d q) (regular d) z ≤ 192*Real.exp 48*A/q := by
  let T := (middle d q).image (smoothPart y)
  have hM : M B y ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne _) (sf_self (NeZero.ne _) y)
  have hsub : T ⊆ (M B y).divisors := by
    intro s hs
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
    exact Nat.mem_divisors.mpr ⟨sf_dvd (by omega) (NeZero.ne _)
      (witness_dvd_level (by omega) hu) y,hM⟩
  have hP : ∀ p ∈ (M B y).primeFactors, p.Prime ∧ p ≤ y :=
    fun _ hp => ⟨Nat.prime_of_mem_primeFactors hp,
      sf_bound (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hb : ∑ s ∈ T, (s:ℝ)⁻¹ ≤ 192*Real.exp 48*logB y := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have hw := wave_smooth_harmonic hy hP (θ := 0) le_rfl (by norm_num) (by simp)
    simp only [Real.rpow_zero,one_div] at hw
    refine hw.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (log_lower hy) (Real.exp_pos 48).le]
  have hy0 : 0 < logB y := lt_of_lt_of_le zero_lt_one (log_lower hy)
  calc
    _ = ∑ s ∈ T, partialLoad y c ((middle d q).filter
        (fun R => smoothPart y R = s)) (regular d) z := by
      unfold partialLoad
      exact (Finset.sum_fiberwise_of_maps_to (g := smoothPart y) (t := T)
        (fun _ h => Finset.mem_image_of_mem _ h) _).symm
    _ ≤ ∑ s ∈ T, A / ((q:ℝ)*logB y) * (s:ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hS : (s:ℝ) ≤ d.S := by
        obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_filter.mp hR).2.2
      refine (h s (Nat.pos_of_mem_divisors (hsub hs)) hS).trans_eq ?_
      simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    _ ≤ A / ((q:ℝ)*logB y) * (192*Real.exp 48*logB y) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [div_mul_eq_div_div,div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ hy0.ne']
      ring

/-- One free outer variable and one in a single unit residue class. -/
private def APBound (P : ℝ) : Prop :=
  ∀ V s a : ℕ, 0 < s → s^2 ≤ V → a.Coprime s →
    (∑ n ∈ (Finset.Ico V (2*V)).filter (fun n => n ≡ a [MOD s]), (n.totient:ℝ)⁻¹) ≤ P / (s:ℝ)

private lemma totient_rectangle {s X V : ℕ} {C P : ℝ} (hC : 0 ≤ C) (hP : 0 < P)
    (hp : APBound P) (hs : 0 < s) (hX : 0 < X) (hV : s^2 ≤ V)
    (w : ℕ → ℕ → ℝ)
    (h : ∀ x ∈ Finset.Ico X (2*X), ∃ a : ℕ, a.Coprime s ∧
      ∀ n ∈ Finset.Ico V (2*V), w x n ≤
      if n ≡ a [MOD s] then C / ((x*n).totient:ℝ) else 0) :
    (∑ x ∈ Finset.Ico X (2*X), ∑ n ∈ Finset.Ico V (2*V), w x n) ≤ C * P^2 / s := by
  have hfull : (∑ x ∈ Finset.Ico X (2*X), (x.totient:ℝ)⁻¹) ≤ P := by
    simpa [Nat.ModEq,Nat.mod_one] using hp X 1 1 (by decide) (by simpa) (Nat.coprime_one_right 1)
  calc
    _ ≤ ∑ x ∈ Finset.Ico X (2*X), C * (P / s) * (x.totient:ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨a,ha,hx'⟩ := h x hx
      refine (Finset.sum_le_sum hx').trans ?_
      rw [← Finset.sum_filter]
      have hx0 : 0 < x := hX.trans_le (Finset.mem_Ico.mp hx).1
      calc
        _ ≤ ∑ n ∈ (Finset.Ico V (2*V)).filter (fun n => n ≡ a [MOD s]),
            (C*(x.totient:ℝ)⁻¹)*(n.totient:ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 := (pow_pos hs 2).trans_le (hV.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
          have hx1 : 0 < (x.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hx0
          have hn1 : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn0
          rw [mul_assoc,← mul_inv,← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hC (by positivity)
            (by exact_mod_cast Nat.totient_super_multiplicative x n)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left (hp V s a hs hV ha) (by positivity)).trans_eq ?_
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hfull (by positivity)).trans_eq ?_
      ring

#print axioms sum_over_s
#print axioms totient_rectangle

open Progression WitnessBoxes

private def RowBound (A K δ : ℝ) : Prop :=
  ∀ N m y s q : ℕ, ∀ c : ℝ, 64 ≤ N → 0 < m → m ≤ 4*N^2 → 3 ≤ y → 0 < s →
    (q = 1 ∨ (q.Prime ∧ y < q)) → (s*q)^3 ≤ N → 1 ≤ c → c ≤ 2 →
    K*logB y*(1+Real.log (logB y)) ≤ logB (Progression.length N (s*q)) →
    (1+logB (Progression.length N (s*q)))^(c-1) ≤ δ →
    ∀ I : Finset ℕ, (∀ v ∈ I, N ≤ v ∧ v < 2*N ∧ smoothPart y (4*m*v-1) = s ∧
      q ∣ roughPart y (4*m*v-1)) →
      (∑ v ∈ I, g y c (4*m*v-1)) ≤ A/((q:ℝ)*logB y) / m.totient

private lemma row_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ RowBound A K δ := by
  obtain ⟨C,K,hC,hK,h⟩ := Progression.dyadic_mean
  refine ⟨16*C*δ,K,by positivity,hK,?_⟩
  intro N m y s q c hN hm hm' hy hs hq hh hc hc' hsize hδ' I hi
  have hq0 : 0 < q := hq.elim (fun e => by omega) (fun h => h.1.pos)
  have hdata (v : ℕ) (hv : v ∈ I) : s*q ∣ 4*m*v-1 ∧ rough y (quotient m (s*q) v) := by
    obtain ⟨hv₁,_,h₁,h₂⟩ := hi v hv
    have hm1 : 1 ≤ m*v := Nat.mul_pos hm (by omega)
    exact quotient_data (by rw [mul_assoc]; omega) h₁ h₂
  have hrow := (h N m (s*q) c hN hm hm' (by positivity) hh hc hc' I
    (fun v hv => ⟨(hi v hv).1,(hi v hv).2.1,(hdata v hv).1⟩)).2 y hy hsize
  rw [Finset.filter_eq_self.mpr (fun v hv => (hdata v hv).2)] at hrow
  have hy0 : 0 < logB y := lt_of_lt_of_le zero_lt_one (log_lower hy)
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  let E := C*δ*(2*(m:ℝ)/m.totient / logB y)
  refine (ExcBoxes.aWeight_row hc hc' hq hN hm hs hh (show 0 ≤ E by unfold E; positivity)
    I (fun v hv => ⟨(hi v hv).1,(hi v hv).2.2⟩) (hrow.trans ?_)).trans_eq ?_
  · have hprod : 0 ≤ ∏ p ∈ (Finset.range (y+1)).filter
        (fun p => p.Prime ∧ ¬p ∣ 4*m), (1-(p:ℝ)⁻¹) := by
      refine Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_)
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg (Progression.length N (s*q)))) hC.le)
      (mertens_totient y m (by omega) hm) hprod (by positivity)).trans_eq ?_
    unfold E
    ring
  · unfold E
    field_simp
    ring

private lemma single_class {s : ℕ} (x : ℕ) (I : ℕ → Finset ℕ)
    (hcop : ∀ n : ℕ, ∀ v ∈ I n, (4:ZMod s)*x*n*v=1)
    (huniq : ∀ n n' : ℕ, ∀ v ∈ I n, ∀ v' ∈ I n', (n:ZMod s)=n') :
    ∃ a : ℕ, a.Coprime s ∧ ∀ n, (I n).Nonempty → n ≡ a [MOD s] := by
  by_cases h : ∃ a, (I a).Nonempty
  · obtain ⟨a,v,hv⟩ := h
    refine ⟨a, (ZMod.isUnit_iff_coprime a s).mp (IsUnit.of_mul_eq_one ((4:ZMod s)*x*v) ?_),?_⟩
    · rw [show (a:ZMod s) * (4*x*v) = 4*x*a*v by ring]
      exact hcop a v hv
    · rintro n ⟨u,hu⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (huniq n a u hu v hv)
  · exact ⟨1,Nat.coprime_one_left _,fun n hn => (h ⟨n,hn⟩).elim⟩

#print axioms row_bound
#print axioms single_class


private lemma coprime_data {s z x n v : ℕ} {i : Fin 3}
    (h : coherent s z ((orient i).symm (x,n,v))) : (4:ZMod s)*x*n*v=1 := by
  have h' := h.2
  fin_cases i
  · change (4:ZMod s)*v*n*x=1 at h'
    convert h' using 1
    ring
  · change (4:ZMod s)*n*v*x=1 at h'
    convert h' using 1
    ring
  · exact h'

private lemma uniq_data {s z x n v n' v' : ℕ} {i : Fin 3}
    (h : coherent s z ((orient i).symm (x,n,v)))
    (h' : coherent s z ((orient i).symm (x,n',v'))) : (n:ZMod s)=n' := by
  fin_cases i
  · exact BoxClasses.fixed_t_determines_b (a := (v:ZMod s)) (a' := (v':ZMod s))
      (z := (z:ZMod s)) (t := (x:ZMod s)) h.1 h'.1 h.2 h'.2
  · exact BoxClasses.fixed_t_determines_a (z := (z:ZMod s)) (t := (x:ZMod s)) h.1 h'.1
  · exact BoxClasses.fixed_a_determines_b (a := (x:ZMod s)) (z := (z:ZMod s)) (t := (v:ZMod s))
      (t' := (v':ZMod s)) h.1 h'.1 h.2 h'.2

private lemma box_bound {s q y N X V z : ℕ} {A K δ c P : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hp : APBound P) (hrow : RowBound A K δ)
    (hX : 0 < X) (hV : s^2 ≤ V)
    (hy : 3 ≤ y) (hs : 0 < s) (hq : q = 1 ∨ (q.Prime ∧ y < q))
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hN : 64 ≤ N) (hh : (s*q)^3 ≤ N)
    (hsize : K*logB y*(1+Real.log (logB y)) ≤ logB (Progression.length N (s*q)))
    (hδ' : (1+logB (Progression.length N (s*q)))^(c-1) ≤ δ)
    (i : Fin 3) (I : ℕ → ℕ → Finset ℕ)
    (hi : ∀ x n, ∀ v ∈ I x n, N ≤ v ∧ v < 2*N ∧ x ≤ v ∧ n ≤ v ∧
      smoothPart y (4*(x*n)*v-1) = s ∧ q ∣ roughPart y (4*(x*n)*v-1) ∧
      coherent s z ((orient i).symm (x,n,v))) :
    (∑ x ∈ Finset.Ico X (2*X), ∑ n ∈ Finset.Ico V (2*V),
      ∑ v ∈ I x n, g y c (4*(x*n)*v-1)) ≤ A*P^2/((q:ℝ)*s*logB y) := by
  have hy0 : 0 < logB y := lt_of_lt_of_le zero_lt_one (log_lower hy)
  refine le_trans (totient_rectangle (C := A / ((q:ℝ)*logB y))
    (by positivity) hP hp hs hX hV (fun x n => ∑ v ∈ I x n, g y c (4*(x*n)*v-1)) ?_)
    (le_of_eq (by ring))
  intro x hx
  have cc (n : ℕ) (v : ℕ) (hv : v ∈ I x n) := (hi x n v hv).2.2.2.2.2.2
  obtain ⟨a,ha,ha'⟩ := single_class (s := s) x (I x)
    (fun n v hv => coprime_data (cc n v hv))
    (fun n n' v hv v' hv' => uniq_data (cc n v hv) (cc n' v' hv'))
  refine ⟨a,ha,?_⟩
  intro n hn
  have hx0 := hX.trans_le (Finset.mem_Ico.mp hx).1
  have hn0 := (pow_pos hs 2).trans_le (hV.trans (Finset.mem_Ico.mp hn).1)
  rcases (I x n).eq_empty_or_nonempty with he|hne
  · rw [he,Finset.sum_empty]; split <;> positivity
  rw [ite_eq_left (ha' n hne)]
  obtain ⟨v,hv⟩ := hne
  obtain ⟨_,hv',hxv,hnv,_⟩ := hi x n v hv
  have hm : x*n ≤ 4*N^2 := by
    refine (Nat.mul_le_mul (hxv.trans hv'.le) (hnv.trans hv'.le)).trans_eq ?_
    ring
  exact hrow N (x*n) y s q c hN (by positivity) hm hy hs hq hh hc hc' hsize hδ' _ (by
    intro u hu
    obtain ⟨hl,hu',_,_,hf,hd,_⟩ := hi x n u hu
    exact ⟨hl,hu',hf,hd⟩)

#print axioms box_bound

private def blocks (B T s z : ℕ) (I : Finset ℕ) (j : Fin 3) (l x n : ℕ) :=
  (dyadicBlock l).filter (fun v => x ≤ v ∧ n ≤ v ∧ T < n ∧ v ≤ B ∧
    4*(x*n)*v-1 ∈ I ∧ coherent s z (permute j x n v))

private def Scales {B y : ℕ} (d : Cut B y) (s q : ℕ) (c K δ : ℝ) : Prop :=
  ∀ N : ℕ, N ≤ B → d.H < 32*N^3 →
    64 ≤ N ∧ (s*q)^3 ≤ N ∧
    K*logB y*(1+Real.log (logB y)) ≤ logB (Progression.length N (s*q)) ∧
    (1+logB (Progression.length N (s*q)))^(c-1) ≤ δ

private lemma block_bound {B y s q : ℕ} {A K δ c P : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hp : APBound P) (hrow : RowBound A K δ)
    (d : Cut B y) (hy : 3 ≤ y) (hs : 0 < s) (hs' : (s:ℝ) ≤ d.S)
    (hq : q = 1 ∨ (q.Prime ∧ y < q)) (hq' : q ≤ d.Q)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hsize : Scales d s q c K δ)
    (z : ℕ) (j : Fin 3) (i k l : ℕ) :
    let I := (middle d q).filter (fun R => smoothPart y R = s)
    (∑ x ∈ dyadicBlock i, ∑ n ∈ dyadicBlock k,
      ∑ v ∈ blocks B ⌈2*d.S^2⌉₊ s z I j l x n, g y c (4*(x*n)*v-1)) ≤
        A*P^2/((q:ℝ)*s*logB y) := by
  intro I
  let F := blocks B ⌈2*d.S^2⌉₊ s z I j l
  let N := dyadicLo l
  have hy0 : 0 < logB y := lt_of_lt_of_le zero_lt_one (log_lower hy)
  by_cases h : ∃ x n, n ∈ dyadicBlock k ∧ (F x n).Nonempty
  · obtain ⟨x,n,hn,v,hv⟩ := h
    obtain ⟨hvl,hxv,hnv,ht,hvB,hR,_⟩ := Finset.mem_filter.mp hv
    obtain ⟨hN,hN'⟩ := Finset.mem_Ico.mp hvl
    have hh : d.H < 4*(x*n)*v-1 := by
      have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2.1
      rwa [shortH,ite_eq_left hq'] at he
    have h32 : d.H < 32*N^3 := by
      refine hh.trans_le ((Nat.sub_le _ _).trans ?_)
      calc
        _ ≤ 4*((2*N)*(2*N))*(2*N) := Nat.mul_le_mul (Nat.mul_le_mul_left 4
          (Nat.mul_le_mul (hxv.trans hN'.le) (hnv.trans hN'.le))) hN'.le
        _ = 32*N^3 := by ring
    obtain ⟨hN64,hpow,hk,hδ⟩ := hsize N (hN.trans hvB) h32
    have hV : s^2 ≤ dyadicLo k := by
      have hn' : n < 2 * dyadicLo k := (Finset.mem_Ico.mp hn).2
      have h' : 2 * s^2 ≤ ⌈2*d.S^2⌉₊ := by
        exact_mod_cast (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hs' 2) (by norm_num : (0:ℝ) ≤ 2)).trans (Nat.le_ceil _)
      omega
    refine box_bound (X := dyadicLo i) (V := dyadicLo k) (z := z) hA hP hp hrow
      (by unfold dyadicLo; positivity) hV hy hs hq hc hc' hN64 hpow hk hδ j F ?_
    intro x' n' v' hv'
    obtain ⟨hv',hx',hn',_,_,hR',hco⟩ := Finset.mem_filter.mp hv'
    obtain ⟨hm',hsf⟩ := Finset.mem_filter.mp hR'
    exact ⟨(Finset.mem_Ico.mp hv').1,(Finset.mem_Ico.mp hv').2,hx',hn',hsf,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2,hco⟩
  · have he (x n : ℕ) (hn : n ∈ dyadicBlock k) : F x n = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun hne => h ⟨x,n,hn,hne⟩)
    refine le_trans (le_of_eq ?_) (by positivity : (0:ℝ) ≤ _)
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun n hn => by
      change (∑ v ∈ F x n, _) = _
      rw [he x n hn,Finset.sum_empty]

private lemma regular_classes {B y s q z : ℕ} (d : Cut B y)
    (hV : d.V = ExcBoxes.V ⌈2*d.S^2⌉₊)
    (R : ℕ) (hR : R ∈ (middle d q).filter (fun R => smoothPart y R = s))
    (w : ℕ) (hw : w ∈ (regular d R).filter (fun w => w ≡ z [MOD smoothPart y R])) :
    w < R ∧ ∃ t : Triple, realizes R w t ∧ ⌈2*d.S^2⌉₊ < t.1 ∧
      ⌈2*d.S^2⌉₊ < t.2.1 ∧ ⌈2*d.S^2⌉₊ < t.2.2 ∧ coherent s z t := by
  obtain ⟨hm,hRs⟩ := Finset.mem_filter.mp hR
  have hR' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
  obtain ⟨hw,hwz⟩ := Finset.mem_filter.mp hw
  obtain ⟨hw,hno⟩ := Finset.mem_sdiff.mp hw
  rw [hV] at hno
  obtain ⟨hl,ha⟩ := Finset.mem_filter.mp hw
  obtain ⟨t,ht⟩ := of_witnessAt ha
  have h : ¬ (t.1 ≤ ⌈2*d.S^2⌉₊ ∨ t.2.1 ≤ ⌈2*d.S^2⌉₊ ∨ t.2.2 ≤ ⌈2*d.S^2⌉₊) := by
    intro hsmall
    exact hno (Finset.mem_filter.mpr ⟨hw,t.1,t.2.1,t.2.2,ht.1,ht.2.1,ht.2.2.1,
      ht.2.2.2.1,ht.2.2.2.2,hsmall⟩)
  subst s
  exact ⟨Finset.mem_range.mp hl,t,ht,by omega,by omega,by omega,
    compatible_mod ht (sf_self (by omega) y) hwz⟩

#print axioms block_bound
#print axioms regular_classes

private lemma regular_slice {B y s q : ℕ} {A K δ c P : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hp : APBound P) (hrow : RowBound A K δ)
    (d : Cut B y) (hV : d.V = ExcBoxes.V ⌈2*d.S^2⌉₊)
    (hy : 3 ≤ y) (hs : 0 < s) (hs' : (s:ℝ) ≤ d.S)
    (hq : q = 1 ∨ (q.Prime ∧ y < q)) (hq' : q ≤ d.Q)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hsize : Scales d s q c K δ)
    (hcard : ((Nat.log 2 B + 1 : ℕ):ℝ)^3 ≤ 125 * (logB B)^3) (z : ℕ) :
    partialLoad y c ((middle d q).filter (fun R => smoothPart y R = s)) (regular d) z ≤
      (375*(A*P^2)*(logB B)^3) / ((q:ℝ)*s*logB y) := by
  let I := (middle d q).filter (fun R => smoothPart y R = s)
  let F (R : ℕ) := (regular d R).filter (fun w => w ≡ z [MOD smoothPart y R])
  have hI (R : ℕ) (hR : R ∈ I) : R ≤ B :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).1).2
  have hnn (R : ℕ) : 0 ≤ g y c R := by unfold g aWeight; positivity
  refine (regular_overcount I hI F (g y c) hnn (regular_classes (s := s) (z := z) d hV)).trans ?_
  let U := A*P^2/((q:ℝ)*s*logB y)
  have hy0 : 0 < logB y := lt_of_lt_of_le zero_lt_one (log_lower hy)
  have hU : 0 ≤ U := by unfold U; positivity
  calc
    _ ≤ ∑ _j : Fin 3, ∑ _i ∈ Finset.range (Nat.log 2 B+1), ∑ _k ∈ Finset.range (Nat.log 2 B+1),
        ∑ _l ∈ Finset.range (Nat.log 2 B+1), U := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          block_bound hA hP hp hrow d hy hs hs' hq hq' hc hc' hsize z j i k l
    _ = 3 * ((Nat.log 2 B + 1 : ℕ):ℝ)^3 * U := by
      simp only [Finset.sum_const,Finset.card_range,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    _ ≤ 3*(125*(logB B)^3)*U := by gcongr
    _ = _ := by unfold U; ring

open Filter

/-- Uniform regular-box contribution on the actual witness classes after deleting
all classes with a small-variable witness. -/
theorem regular {ρ : ℝ} (hr : 0 < ρ) (D : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℕ in atTop, ∀ y : ℕ,
      (logB B)^3 ≤ (y:ℝ) → (y:ℝ) ≤ (logB B)^5 → ∀ d : Cut B y,
      d.V = ExcBoxes.V ⌈2*d.S^2⌉₊ → d.H = ⌊Real.exp ((logB B)^ρ)⌋₊ →
      d.Q = ⌈(logB B)^D⌉₊ → d.S = Real.exp ((logB B)^ρ/10) →
      d.A = A*(logB B)^3 → ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) →
      q ≤ d.Q → ∀ z ∈ Ω B y,
      partialLoad y (1+1/Real.log (logB B)) (middle d q) (FiberLoads.regular d) z ≤ d.A / q := by
  obtain ⟨δ,hδ,hsizes⟩ := dyadic_sizes ρ hr D
  obtain ⟨A,K,hA,hK,hrow⟩ := row_bound hδ
  obtain ⟨P,hP,hp⟩ := dyadic_reciprocal
  refine ⟨192*Real.exp 48*(375*(A*P^2)),by positivity,?_⟩
  have ht : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsizes K hK,dyadic_card,ht.eventually (eventually_ge_atTop 3)] with B hs hcard hL
  intro y hy hy' d hV hH hQ hS hA' q hq hq' z _
  have hy0 : 3 ≤ y := by
    have h3 : (3:ℝ) ≤ (logB B)^3 := hL.trans (le_self_pow₀ (by linarith) (by decide))
    exact_mod_cast h3.trans hy
  have hl : 1 ≤ Real.log (logB B) := (Real.le_log_iff_exp_le (by linarith : 0 < logB B)).mpr
    (Real.exp_one_lt_three.le.trans hL)
  have hc : 1 ≤ 1+1/Real.log (logB B) := by
    exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))
  have hc' : 1+1/Real.log (logB B) ≤ 2 := by
    linarith [one_div_le_one_div_of_le zero_lt_one hl]
  have hq0 : 0 < q := hq.elim (fun e => by omega) (fun h => h.1.pos)
  rw [hA',mul_assoc (192*Real.exp 48)]
  apply sum_over_s hy0 (by positivity)
  intro s hs0 hS'
  refine regular_slice hA hP hp hrow d hV hy0 hs0 hS' hq hq' hc hc' ?_ hcard z
  intro N hNB hN
  exact hs y hy hy' s q N hs0 hq0 (by rwa [← hS]) (by rwa [← hQ]) hNB (by rwa [← hH])

#print axioms regular

end
end QuarterBarrier.Manuscript.LowerCRT.RegularBoxes
