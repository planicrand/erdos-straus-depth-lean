import QuarterBarrier.V06Wave5Narrow

/-! A maximal globally-centered von Mangoldt estimate suffices, without
quantitative prime number theorem for the centering term. -/
open Filter Finset ArithmeticFunction Real
namespace QuarterBarrier.Manuscript.Averaged
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X T B m n r : ℕ}

def apPsi (X m r : ℕ) := ∑ n ∈ (Finset.Ioc 0 X).filter (fun n => n ≡ r [MOD m]), (Λ n : ℝ)

def MaximalPsiBV : Prop :=
  ∀ᶠ T : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
    (logB T)^18 * (∑ m ∈ Icc 1 ⌊(T:ℝ)^(1/4:ℝ)⌋₊, E m) ≤ (T:ℝ) ∧
    ∀ m r : ℕ, 0 < m → (m:ℝ) ≤ (T:ℝ)^(1/4:ℝ) → r.Coprime m →
      ∀ X : ℕ, 1 ≤ X → X ≤ T →
        |apPsi X m r - Chebyshev.psi X / (m.totient:ℝ)| ≤ E m

def MaximalThetaBV : Prop :=
  ∀ᶠ T : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
    (logB T)^18 * (∑ m ∈ Icc 1 ⌊(T:ℝ)^(1/4:ℝ)⌋₊, E m) ≤ (T:ℝ) ∧
    ∀ m r : ℕ, 0 < m → (m:ℝ) ≤ (T:ℝ)^(1/4:ℝ) → r.Coprime m →
      ∀ X : ℕ, 2 ≤ X → X ≤ T →
        |globalAPTheta X m r - (X:ℝ) / (m.totient:ℝ)| ≤ E m

lemma apPsi_error (m r : ℕ) (hX : 1 ≤ X) :
    |apPsi X m r - globalAPTheta X m r| ≤ 2 * √(X:ℝ) * Real.log X := by
  let S := (Finset.Ioc 0 X).filter fun n => n ≡ r [MOD m]
  have he : globalAPTheta X m r = ∑ n ∈ S.filter Nat.Prime, (Λ n : ℝ) := by
    rw [globalAPTheta, show Icc 1 X = Ioc 0 X from Icc_succ_left_eq_Ioc _ _]
    have hp : S.filter Nat.Prime =
        (Ioc 0 X).filter (fun n => n.Prime ∧ n ≡ r [MOD m]) := by
      ext n; simp [S,and_assoc,and_comm,and_left_comm]
    rw [hp]
    exact sum_congr rfl fun n hn => (vonMangoldt_apply_prime (mem_filter.mp hn).2.1).symm
  rw [he,apPsi,← sum_filter_add_sum_filter_not S Nat.Prime (fun n => (Λ n:ℝ)),
    add_sub_cancel_left,abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hX : 1 ≤ (X:ℝ)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
    (fun _ _ _ => vonMangoldt_nonneg)

lemma global_centering :
    ∀ᶠ X : ℕ in atTop, ∀ m r : ℕ, 0 < m → (m:ℝ) ≤ (X:ℝ)^(1/4:ℝ) →
      |globalAPTheta X m r - (X:ℝ)/m.totient| ≤
        |apPsi X m r - Chebyshev.psi X / (m.totient:ℝ)| + (X:ℝ)/(8*(m.totient:ℝ)) := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
    (by norm_num : (0:ℝ) < 1/32)
  have hp := Metric.tendsto_nhds.mp Chebyshev.tendsto_psi_div_atTop (1/16) (by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hp,eventually_ge_atTop 1]
    with X hlog hpsi hX m r hm hmX
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hφ' : (m.totient:ℝ) ≤ (X:ℝ)^(1/4:ℝ) :=
    le_trans (by exact_mod_cast Nat.totient_le m : (m.totient:ℝ) ≤ m) hmX
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  change ‖log (X:ℝ)‖ ≤ (1/32:ℝ) * ‖(X:ℝ)^(1/4:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hX'),
    abs_of_nonneg (by positivity)] at hlog
  rw [Real.dist_eq,div_sub_one (by positivity : (X:ℝ) ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (X:ℝ)),
    div_lt_iff₀ (by positivity)] at hpsi
  have h1 : 2 * √(X:ℝ) * Real.log X ≤ (X:ℝ)/(16*(m.totient:ℝ)) := by
    rw [le_div_iff₀ (by positivity),sqrt_eq_rpow]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity))
      (mul_le_mul_of_nonneg_left hφ' (by norm_num : (0:ℝ) ≤ 16))
      (by positivity) (by positivity)).trans_eq ?_
    ring_nf
    rw [sq,← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    norm_num
  have h2 : |Chebyshev.psi X / (m.totient:ℝ) - (X:ℝ)/m.totient| ≤
      (X:ℝ)/(16*(m.totient:ℝ)) := by
    rw [← sub_div,abs_div,abs_of_pos hφ]
    exact (div_le_div_of_nonneg_right hpsi.le hφ.le).trans_eq (by ring)
  have h3 := (abs_sub_le (globalAPTheta X m r) (apPsi X m r) ((X:ℝ)/m.totient)).trans
    (add_le_add ((abs_sub_comm _ _).le.trans ((apPsi_error m r hX).trans h1))
      ((abs_sub_le _ (Chebyshev.psi X/(m.totient:ℝ)) _).trans (add_le_add le_rfl h2)))
  exact h3.trans_eq (by ring)
#print axioms global_centering

def scale (j : ℕ) : ℕ := 2^(j+1)

def bands (B : ℕ) :=
  (range (Nat.log 2 (2*B)+1)).filter fun j => (B:ℝ)^(3/4:ℝ) ≤ scale j

lemma bands_card (hB : 2 ≤ B) (hL : 1 ≤ logB B) : ((bands B).card:ℝ) ≤ 6 * logB B := by
  have hb : 0 < 2*B := by omega
  have h := Nat.pow_log_le_self 2 hb.ne'
  have h' : (2:ℝ)^Nat.log 2 (2*B) ≤ 2*B := by exact_mod_cast h
  have hg := Real.log_le_log (by positivity) h'
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hg
  have hc := card_le_card (filter_subset (fun j => (B:ℝ)^(3/4:ℝ) ≤ scale j)
    (range (Nat.log 2 (2*B)+1)))
  rw [card_range] at hc
  have hc' : ((bands B).card:ℝ) ≤ (Nat.log 2 (2*B):ℝ)+1 := by exact_mod_cast hc
  have hpos : 0 ≤ (Nat.log 2 (2*B):ℝ) := by positivity
  unfold logB at *
  nlinarith only [hpos,hg,hc',hL,Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma band_of_X (hx : (B:ℝ)^(3/4:ℝ) ≤ X) (hx' : X ≤ 2*B) (hX : 0 < X) :
    ∃ j ∈ bands B, X ≤ scale j ∧ scale j ≤ 2*X := by
  have h₁ := Nat.pow_log_le_self 2 hX.ne'
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  refine ⟨Nat.log 2 X,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_log_of_pow_le (by decide) (h₁.trans hx'))),hx.trans (by exact_mod_cast h₂.le)⟩,h₂.le,?_⟩
  rw [scale,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ h₁

lemma fourth_cutoff {δ : ℝ} (hδ : δ < 1/100) :
    ∀ᶠ B : ℕ in atTop, ∀ n X : ℕ, (n:ℝ) ≤ (B:ℝ)^(2*δ) → (B:ℝ)^(3/4:ℝ) ≤ X →
      ((4*n:ℕ):ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
  have ht := (tendsto_rpow_atTop (by linarith : (0:ℝ)< 3/4*(1/4) - 2*δ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 4,eventually_ge_atTop (1:ℕ)] with B h hB n X hn hx
  have h' : 4 ≤ (B:ℝ)^(3/4*(1/4) - 2*δ) := h
  push_cast
  refine (mul_le_mul h' hn (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hx (by norm_num)

lemma log_band (hB : 2 ≤ B) (ht : (B:ℝ)^(3/4:ℝ) ≤ T) :
    logB B / 2 ≤ logB T := by
  have hp := Real.log_le_log (by positivity) ht
  rw [Real.log_rpow (by positivity)] at hp
  unfold logB
  linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega) : (1:ℝ) ≤ B)]

#print axioms fourth_cutoff

def BVprofile (F : ℕ → ℕ → ℕ → ℝ) (T : ℕ) (E : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ E m) ∧
  (logB T)^18 * (∑ m ∈ Icc 1 ⌊(T:ℝ)^(1/4:ℝ)⌋₊, E m) ≤ (T:ℝ) ∧
  ∀ m r : ℕ, 0 < m → (m:ℝ) ≤ (T:ℝ)^(1/4:ℝ) → r.Coprime m →
    ∀ X : ℕ, 2 ≤ X → X ≤ T → F X m r ≤ E m

def NormalizedProfile (δ : ℝ) (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
    32 * (2*logB B)^16 * (∑ n ∈ Icc 1 B, e n) ≤ 1 ∧
    ∀ n r : ℕ, 0 < n → (n:ℝ) ≤ (B:ℝ)^(2*δ) → r.Coprime (4*n) →
      ∀ X : ℕ, (B:ℝ)^(3/4:ℝ) ≤ X → X ≤ 2*B → F X (4*n) r ≤ (X:ℝ)*e n

def scaled (T : ℕ) (E : ℕ → ℝ) (n : ℕ) :=
  if ((4*n:ℕ):ℝ) ≤ (T:ℝ)^(1/4:ℝ) then 2*E (4*n)/T else 0

lemma scaled_sum {F : ℕ → ℕ → ℕ → ℝ} {E : ℕ → ℝ} (h : BVprofile F T E)
    (hB : 2 ≤ B) (ht : (B:ℝ)^(3/4:ℝ) ≤ T) :
    ∑ n ∈ Icc 1 B, scaled T E n ≤ 2 / (logB B / 2)^18 := by
  let J := (Icc 1 B).filter (fun n => ((4*n:ℕ):ℝ) ≤ (T:ℝ)^(1/4:ℝ))
  have hpos : 0 < (T:ℝ) := lt_of_lt_of_le (by positivity) ht
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have h₁ : J.image (fun n => 4*n) ⊆ Icc 1 ⌊(T:ℝ)^(1/4:ℝ)⌋₊ := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,ht'⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,Nat.le_floor ht'⟩
  have hj : (∑ n ∈ J, E (4*n)) ≤ ∑ m ∈ Icc 1 ⌊(T:ℝ)^(1/4:ℝ)⌋₊, E m := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₁ (fun i _ _ => h.1 i))
    rw [sum_image (show Set.InjOn (fun n : ℕ => 4*n) (J:Set ℕ) by intro a _ b _ he; dsimp at he; omega)]
  have hm := (mul_le_mul (pow_le_pow_left₀ (by positivity) (log_band hB ht) 18) hj
    (sum_nonneg fun n _ => h.1 _) (by positivity)).trans h.2.1
  unfold scaled
  rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum, div_le_div_iff₀ hpos (by positivity)]
  change 2 * (∑ n ∈ J, E (4*n)) * _ ≤ _
  linarith only [hm]

lemma total_log_cost {L : ℝ} (hL : 2^44 ≤ L) :
    32 * (2*L)^16 * (6*L * (2 / (L/2)^18)) ≤ 1 := by
  have hp : 0 < L := by linarith
  field_simp
  linarith

theorem normalized_of_profile {δ : ℝ} {F : ℕ → ℕ → ℕ → ℝ} (hδ : δ < 1/100)
    (h : ∀ᶠ T : ℕ in atTop, ∃ E, BVprofile F T E) : NormalizedProfile δ F := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have H (T : ℕ) : ∃ E, N ≤ T → BVprofile F T E := by
    by_cases ht : N ≤ T
    · obtain ⟨E,he⟩ := hN T ht
      exact ⟨E,fun _ => he⟩
    · exact ⟨fun _ => 0,fun h' => (ht h').elim⟩
  choose E hE using H
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hpow.eventually_ge_atTop (max N 2:ℕ),
    hl.eventually_ge_atTop (2^44),fourth_cutoff hδ] with B hB hb hL hcut
  have hsmall {T : ℕ} (ht : (B:ℝ)^(3/4:ℝ) ≤ T) : N ≤ T ∧ 2 ≤ T := by
    have hle : max N 2 ≤ T := by exact_mod_cast hb.trans ht
    exact max_le_iff.mp hle
  let f := fun j => scaled (scale j) (E (scale j))
  have hn (n j : ℕ) (hj : j ∈ bands B) : 0 ≤ f j n := by
    have he := (hE _ (hsmall (mem_filter.mp hj).2).1).1 (4*n)
    unfold f scaled
    split <;> positivity
  refine ⟨fun n => ∑ j ∈ bands B, f j n,fun n => sum_nonneg (hn n),?_,?_⟩
  · rw [sum_comm]
    have hl' : 1 ≤ logB B := by linarith
    have hu : ∑ j ∈ bands B, ∑ n ∈ Icc 1 B, f j n ≤
        ∑ _ ∈ bands B, 2 / (logB B / 2)^18 := by
      apply sum_le_sum
      intro j hj
      have ht := (mem_filter.mp hj).2
      exact scaled_sum (hE _ (hsmall ht).1) hB ht
    rw [sum_const,nsmul_eq_mul] at hu
    exact (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right (bands_card hB hl') (by positivity)))
      (by positivity)).trans (total_log_cost hL)
  · intro n r hn' hnb hr X hx hx'
    have hX := (hsmall hx).2
    obtain ⟨j,hj,hlo,hhi⟩ := band_of_X hx hx' (by omega)
    have hp := hE _ (hsmall (mem_filter.mp hj).2).1
    have hm := hcut n (scale j) hnb (mem_filter.mp hj).2
    refine (hp.2.2 _ _ (by positivity) hm hr X hX hlo).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (single_le_sum (hn n) hj) (Nat.cast_nonneg X)))
    unfold f scaled
    rw [ite_eq_left hm, ← mul_div_assoc,le_div_iff₀
      (by unfold scale; positivity : 0 < (scale j:ℝ))]
    have hu : (scale j:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hhi
    exact (mul_le_mul_of_nonneg_left hu (hp.1 _)).trans_eq (by ring)
#print axioms normalized_of_profile

theorem meanTheta_of_maximal {δ : ℝ} (hδ : δ < 1/100) (h : MaximalThetaBV) :
    MeanTheta δ := by
  let F := fun X m r : ℕ => |globalAPTheta X m r - (X:ℝ)/m.totient|
  filter_upwards [normalized_of_profile (F:=F) hδ h] with B hb
  obtain ⟨e,he,hsmall,ht⟩ := hb
  refine ⟨e,he,?_,ht⟩
  have hn : 0 ≤ (2*logB B)^16 * (∑ n ∈ Icc 1 B, e n) :=
    mul_nonneg (by positivity) (sum_nonneg fun n _ => he n)
  linarith only [hn,hsmall]

theorem sparse_of_maximalPsi {δ : ℝ} (hδ : δ < 1/100) (h : MaximalPsiBV) :
    SparseExceptions δ := by
  let F := fun X m r : ℕ => |apPsi X m r - Chebyshev.psi X / (m.totient:ℝ)|
  have hf : ∀ᶠ T : ℕ in atTop, ∃ E, BVprofile F T E := by
    filter_upwards [h] with T ht
    obtain ⟨E,hE,hsmall,he⟩ := ht
    exact ⟨E,hE,hsmall,fun m r hm hmq hr X hX => he m r hm hmq hr X (by omega)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp global_centering
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [normalized_of_profile (F:=F) hδ hf, eventually_ge_atTop (2:ℕ),
    fourth_cutoff hδ,hpow.eventually_ge_atTop (N:ℝ)] with B hh hB hcut hBn
  obtain ⟨e,he,hsmall,ht⟩ := hh
  let D := (Icc 1 B).filter fun n : ℕ => (n:ℝ)⁻¹ ≤ 32*e n
  refine ⟨D,?_,?_⟩
  · have hd : (∑ n ∈ D, (n:ℝ)⁻¹) ≤ 32*(∑ n ∈ Icc 1 B, e n) := by
      rw [mul_sum]
      exact (sum_le_sum (fun n (hn : n ∈ D) => (mem_filter.mp hn).2)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ =>
          mul_nonneg (by norm_num) (he n)))
    apply (mul_le_mul_of_nonneg_left hd (show 0 ≤ (2*logB B)^16 by positivity)).trans
    rw [←mul_assoc,mul_comm _ (32:ℝ)]
    exact hsmall
  · intro n r hn hn' hd hr X hx hx'
    have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
    have hle : n ≤ B := by
      exact_mod_cast hn'.trans (Real.rpow_le_self_of_one_le hB1 (by linarith))
    have hn32 : 32*e n ≤ (n:ℝ)⁻¹ :=
      (not_le.mp fun h => hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hle⟩,h⟩)).le
    have hm : (0:ℝ) < (4*n).totient :=
      by exact_mod_cast Nat.totient_pos.mpr (by positivity : 0 < 4*n)
    have hφ : ((4*n).totient:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast Nat.totient_le (4*n)
    have ha := inv_anti₀ hm hφ
    have hne : e n ≤ 1/(8*((4*n).totient:ℝ)) := by
      rw [mul_inv] at ha
      rw [one_div,mul_inv]
      linarith
    have hnx : N ≤ X := by exact_mod_cast hBn.trans hx
    refine (hN X hnx (4*n) r (by positivity) (hcut _ _ hn' hx)).trans ?_
    refine (add_le_add ((ht n r hn hn' hr X hx hx').trans
      (mul_le_mul_of_nonneg_left hne (Nat.cast_nonneg X))) le_rfl).trans_eq ?_
    ring

theorem five_from_maximalPsi (h : MaximalPsiBV) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets :=
  five_from_mean (δ := 1/128) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (mean_of_sparse (by norm_num) (sparse_of_maximalPsi (by norm_num) h))

theorem five_from_maximalTheta (h : MaximalThetaBV) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets :=
  five_from_meanTheta (δ := 1/128) (by norm_num) (by norm_num)
    (meanTheta_of_maximal (by norm_num) h)

#print axioms meanTheta_of_maximal
#print axioms sparse_of_maximalPsi
#print axioms five_from_maximalPsi
#print axioms five_from_maximalTheta
end
end QuarterBarrier.Manuscript.Averaged
