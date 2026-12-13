import QuarterBarrier.Manuscript.TotientUpperClosure
import QuarterBarrier.Manuscript.NarrowInputClosure

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def excludedPrimitivePairs (A T s z ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (primitiveLatticePairs A T s z).filter fun v => ¬ℓ ∣ v.1*v.2

theorem excluded_of_prime_dvd_multiplier {A T s z ℓ : ℕ}
    (hp : ℓ.Prime) (hd : ℓ ∣ s) (hz : z.Coprime s) :
    excludedPrimitivePairs A T s z ℓ = primitiveLatticePairs A T s z := by
  unfold excludedPrimitivePairs
  apply Finset.filter_true_of_mem
  intro v hv
  obtain ⟨hraw,hprim⟩ := Finset.mem_filter.mp hv
  have hcon := (Finset.mem_filter.mp hraw).2.2.1
  obtain ⟨ha,ht⟩ := primitive_lattice_coprime hz hprim hcon
  have ha' := hp.coprime_iff_not_dvd.mp (ha.symm.coprime_dvd_left hd)
  have ht' := hp.coprime_iff_not_dvd.mp (ht.symm.coprime_dvd_left hd)
  exact fun h => (hp.dvd_mul.mp h).elim ha' ht'

theorem extended_multiplier_pairs_subset {A T s z ℓ : ℕ} (hp : ℓ.Prime)
    (hcop : s.Coprime ℓ) (hz : z.Coprime s) :
    let z' := (Nat.chineseRemainder hcop z 1).val
    primitiveLatticePairs A T (s*ℓ) z' ⊆ excludedPrimitivePairs A T s z ℓ := by
  dsimp only
  let q := Nat.chineseRemainder hcop z 1
  rintro ⟨a,t⟩ hp'
  obtain ⟨hraw,hprim⟩ := Finset.mem_filter.mp hp'
  obtain ⟨hbox,hcopT,hcon,_,_⟩ := Finset.mem_filter.mp hraw
  have hs : s ∣ s*ℓ := dvd_mul_right _ _
  have hℓ : ℓ ∣ s*ℓ := dvd_mul_left _ _
  have hmod : q.val*t+a ≡ z*t+a [MOD s] := (q.property.1.mul_right t).add_right a
  have hnew : s ∣ z*t+a :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hs.trans hcon)))
  have hqS : q.val.Coprime s := by
    change q.val.gcd s = 1
    rw [q.property.1.gcd_eq]
    exact hz
  have hqℓ : q.val.Coprime ℓ := by
    change q.val.gcd ℓ = 1
    rw [q.property.2.gcd_eq,Nat.gcd_one_left]
  obtain ⟨ha,ht⟩ := primitive_lattice_coprime (hqS.mul_right hqℓ) hprim hcon
  have ha' := hp.coprime_iff_not_dvd.mp (ha.symm.coprime_dvd_left hℓ)
  have ht' := hp.coprime_iff_not_dvd.mp (ht.symm.coprime_dvd_left hℓ)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hbox,hcopT.coprime_dvd_left hs,hnew,one_dvd _,one_dvd _⟩,hprim⟩,
    fun h => (hp.dvd_mul.mp h).elim ha' ht'⟩

private def avoidDivRows (A T s z d e : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico A (A+A)) ×ˢ (Finset.Ico T (T+T))).filter
    fun at' => s.Coprime at'.2 ∧ s ∣ z*at'.2+at'.1 ∧ d ∣ at'.1 ∧ e ∣ at'.2

private theorem avoidDivRows_card (A T s z d e : ℕ)
    (hs : 0 < s) (hd : 0 < d) (he : 0 < e) (hds : s.Coprime d) (hes : s.Coprime e) :
    ((avoidDivRows A T s z d e).card:ℝ) ≤
      (s.totient:ℝ)*((A:ℝ)/(s*d:ℕ)+1)*((T:ℝ)/(s*e:ℕ)+1) := by
  have heq : (avoidDivRows A T s z d e).card =
      ∑ t ∈ latticeTRows T T s e, (latticeARows A A s z t d).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun v _ => ⟨v.2,v.1⟩) (fun w _ => (w.2,w.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a,t⟩ hm
      obtain ⟨hdom,hct,hst,hdA,hdT⟩ := Finset.mem_filter.mp hm
      obtain ⟨ha,ht⟩ := Finset.mem_product.mp hdom
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨ht,hct,hdT⟩,
        Finset.mem_filter.mpr ⟨ha,hst,hdA⟩⟩
    · rintro ⟨t,a⟩ hm
      obtain ⟨ht,ha⟩ := Finset.mem_sigma.mp hm
      obtain ⟨ht,hct,hdT⟩ := Finset.mem_filter.mp ht
      obtain ⟨ha,hst,hdA⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,ht⟩,hct,hst,hdA,hdT⟩
    · rintro ⟨a,t⟩ _
      rfl
    · rintro ⟨t,a⟩ _
      rfl
  rw [heq,Nat.cast_sum]
  have hm : (latticeTRows T T s e).card ≤ (s.totient:ℝ)*((T:ℝ)/(s*e:ℕ)+1) := by
    have h := (abs_le.mp (latticeTRows_card_estimate T T s e hs he hes)).2
    linarith
  calc
    _ ≤ ∑ _t ∈ latticeTRows T T s e, ((A:ℝ)/(s*d:ℕ)+1) := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      have h := (abs_le.mp (latticeARows_card_estimate A A s z t d hs hd hds)).2
      linarith
    _ = ((latticeTRows T T s e).card:ℝ)*((A:ℝ)/(s*d:ℕ)+1) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by simpa only [mul_right_comm] using
      mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (A:ℝ)/(s*d:ℕ)+1)

theorem excluded_rect_large_prime {A T s z ℓ : ℕ} (hp : ℓ.Prime)
    (hs : 0 < s) (hℓ : 128 ≤ ℓ) (hc : s.Coprime ℓ)
    (hA : 128 ≤ (A:ℝ)/s) (hT : 128 ≤ (T:ℝ)/s)
    (hbase : (1/8:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2) ≤ (primitiveLatticePairs A T s z).card) :
    (1/16:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2) ≤ (excludedPrimitivePairs A T s z ℓ).card := by
  classical
  let x := (A:ℝ)/s
  let y := (T:ℝ)/s
  let f := (s.totient:ℝ)
  let P := primitiveLatticePairs A T s z
  let P' := excludedPrimitivePairs A T s z ℓ
  let E := avoidDivRows A T s z ℓ 1
  let H := avoidDivRows A T s z 1 ℓ
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hf : 0 ≤ f := by unfold f; positivity
  have hl : (128:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hs₀ : (0:ℝ) < ℓ := by positivity
  have hsub : P ⊆ P' ∪ (E ∪ H) := by
    rintro ⟨a,t⟩ h
    apply Finset.mem_union.mpr
    by_cases hp' : ℓ ∣ a*t
    · apply Or.inr
      apply Finset.mem_union.mpr
      obtain ⟨hbox,hct,hcon,_,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
      rcases hp.dvd_mul.mp hp' with ha | ht
      · exact Or.inl (Finset.mem_filter.mpr ⟨hbox,hct,hcon,ha,one_dvd _⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hbox,hct,hcon,one_dvd _,ht⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,hp'⟩)
  have hcard : (P.card:ℝ) ≤ P'.card+E.card+H.card := by
    have hh := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast (by simpa [Nat.add_assoc] using hh : P.card ≤ P'.card+E.card+H.card)
  have hE : (E.card:ℝ) ≤ f*(x/(ℓ:ℝ)+1)*(y+1) := by
    simpa [E,f,x,y,div_div,Nat.cast_mul] using
      avoidDivRows_card A T s z ℓ 1 hs hp.pos (by decide) hc (Nat.coprime_one_right _)
  have hH : (H.card:ℝ) ≤ f*(x+1)*(y/(ℓ:ℝ)+1) := by
    simpa [H,f,x,y,div_div,Nat.cast_mul] using
      avoidDivRows_card A T s z 1 ℓ hs (by decide) hp.pos (Nat.coprime_one_right _) hc
  have hsmall (u : ℝ) (hu : 128 ≤ u) : u/(ℓ:ℝ)+1 ≤ u/64 := by
    have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ u) (by norm_num : (0:ℝ) < 128) hl
    linarith
  have hE' := mul_le_mul (hsmall x hA) (show y+1 ≤ 2*y by linarith only [hT])
    (show 0 ≤ y+1 by linarith) (by positivity : 0 ≤ x/64)
  have hH' := mul_le_mul (show x+1 ≤ 2*x by linarith only [hA]) (hsmall y hT)
    (by positivity : 0 ≤ y/(ℓ:ℝ)+1) (by positivity : 0 ≤ 2*x)
  have hE'' : (E.card:ℝ) ≤ f*x*y/32 := hE.trans (by
    have hh := mul_le_mul_of_nonneg_left hE' hf
    linarith only [show f*(x/(ℓ:ℝ)+1)*(y+1) = f*((x/(ℓ:ℝ)+1)*(y+1)) by ring,
      show f*(x/64*(2*y)) = f*x*y/32 by ring,hh])
  have hH'' : (H.card:ℝ) ≤ f*x*y/32 := hH.trans (by
    have hh := mul_le_mul_of_nonneg_left hH' hf
    linarith only [show f*(x+1)*(y/(ℓ:ℝ)+1) = f*((x+1)*(y/(ℓ:ℝ)+1)) by ring,
      show f*(2*x*(y/64)) = f*x*y/32 by ring,hh])
  have he : (A:ℝ)*T*((s.totient:ℝ)/(s:ℝ)^2) = f*x*y := by
    dsimp [f,x,y]
    field_simp
    <;> ring
  rw [show (1/8:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2) =
    (1/8:ℝ)*((A:ℝ)*T*((s.totient:ℝ)/(s:ℝ)^2)) by ring,he] at hbase
  rw [show (1/16:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2) =
    (1/16:ℝ)*((A:ℝ)*T*((s.totient:ℝ)/(s:ℝ)^2)) by ring,he]
  change (1/16:ℝ)*(f*x*y) ≤ (P'.card:ℝ)
  linarith only [hcard,hE'',hH'',hbase]


/-- Excluding one possible exceptional prime preserves the primitive
rectangle lower bound with an absolute constant, uniformly even when
the excluded prime grows with B. -/
theorem excluded_primitive_rect_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, ∀ A T s z ℓ : ℕ, ℓ.Prime → 0 < s → z.Coprime s →
      (s:ℝ) ≤ (B:ℝ)^(δ/10) →
      (B:ℝ)^(δ/2) ≤ A → (B:ℝ)^(δ/2) ≤ T →
      (A:ℝ) ≤ (B:ℝ)^δ → (T:ℝ) ≤ (B:ℝ)^δ →
      (1/2048:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2) ≤
        (excludedPrimitivePairs A T s z ℓ).card := by
  have hsmall := primitive_lattice_rect_eventually (σ:=δ/8) (μ:=δ/2) (ν:=δ)
    (by positivity) (by linarith) hδ.le
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have he := ((tendsto_rpow_atTop (by linarith : 0 < δ/40)).comp hnat).eventually_ge_atTop (128:ℝ)
  have he' := ((tendsto_rpow_atTop (by linarith : 0 < 2*δ/5)).comp hnat).eventually_ge_atTop (128:ℝ)
  filter_upwards [hsmall,he,he',eventually_ge_atTop (2:ℕ)] with B hrect hBsm hBl hB A T s z ℓ hp hs hz hsB hA hT hAB hTB
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB₁ : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hℓ' : (0:ℝ) < ℓ := by exact_mod_cast hp.pos
  change (128:ℝ) ≤ (B:ℝ)^(δ/40) at hBsm
  change (128:ℝ) ≤ (B:ℝ)^(2*δ/5) at hBl
  have hs8 : (s:ℝ) ≤ (B:ℝ)^(δ/8) := hsB.trans
    (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith))
  have hbase := hrect A T s z hs hs8 hA hT hAB hTB
  have hprod : (0:ℝ) ≤ A*T*((s.totient:ℝ)/(s:ℝ)^2) := by positivity
  by_cases hls : ℓ ∣ s
  · rw [excluded_of_prime_dvd_multiplier hp hls hz]
    nlinarith only [hbase,hprod]
  · have hc : s.Coprime ℓ := (hp.coprime_iff_not_dvd.mpr hls).symm
    by_cases hl : 128 ≤ ℓ
    · have hratio (u : ℕ) (hu : (B:ℝ)^(δ/2) ≤ u) : 128 ≤ (u:ℝ)/s := by
        apply (le_div_iff₀ hs').mpr
        have he := mul_le_mul hBl hsB hs'.le (Real.rpow_nonneg hB₀.le _)
        rw [← Real.rpow_add hB₀, show (2*δ/5+δ/10:ℝ)=δ/2 by ring] at he
        exact he.trans hu
      have hlarge := excluded_rect_large_prime hp hs hl hc (hratio A hA) (hratio T hT) hbase
      nlinarith only [hlarge,hprod]
    · let z' := (Nat.chineseRemainder hc z 1).val
      have hm : 0 < s*ℓ := Nat.mul_pos hs hp.pos
      have hmB : ((s*ℓ:ℕ):ℝ) ≤ (B:ℝ)^(δ/8) := by
        rw [Nat.cast_mul]
        have hl' : (ℓ:ℝ) ≤ 128 := by exact_mod_cast (by omega : ℓ ≤ 128)
        have he := mul_le_mul hsB (hl'.trans hBsm) (by positivity : 0 ≤ (ℓ:ℝ))
          (by positivity : 0 ≤ (B:ℝ)^(δ/10))
        rw [← Real.rpow_add hB₀, show (δ/10+δ/40 : ℝ) = δ/8 by ring] at he
        exact he
      have hh := hrect A T (s*ℓ) z' hm hmB hA hT hAB hTB
      have hc' : (primitiveLatticePairs A T (s*ℓ) z').card ≤
          (excludedPrimitivePairs A T s z ℓ).card :=
        Finset.card_le_card (extended_multiplier_pairs_subset hp hc hz)
      have hℓ₂ : (2:ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
      have hℓ₁₂₈ : (ℓ:ℝ) ≤ 128 := by exact_mod_cast (by omega : ℓ ≤ 128)
      have hweight : (1/256:ℝ) ≤ ((ℓ:ℝ)-1)/(ℓ:ℝ)^2 := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<(ℓ:ℝ)^2)).mpr
        have ht := mul_le_mul_of_nonneg_right hℓ₁₂₈ hℓ'.le
        nlinarith only [ht,hℓ₂]
      have hφ : ((s*ℓ).totient:ℝ)/((s*ℓ:ℕ):ℝ)^2 =
          ((s.totient:ℝ)/(s:ℝ)^2)*(((ℓ:ℝ)-1)/(ℓ:ℝ)^2) := by
        rw [Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_mul,
          Nat.cast_sub hp.one_lt.le,Nat.cast_one]
        ring
      rw [hφ] at hh
      have hx := mul_le_mul_of_nonneg_left hweight
        (show 0 ≤ (1/8:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2) by positivity)
      have hreal : ((primitiveLatticePairs A T (s*ℓ) z').card:ℝ) ≤
          (excludedPrimitivePairs A T s z ℓ).card := by exact_mod_cast hc'
      calc
        _ = ((1/8:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2))*(1/256:ℝ) := by ring
        _ ≤ _ := (hx.trans_eq (by ring :
          ((1/8:ℝ)*A*T*((s.totient:ℝ)/(s:ℝ)^2))*(((ℓ:ℝ)-1)/(ℓ:ℝ)^2) =
          (1/8:ℝ)*A*T*(((s.totient:ℝ)/(s:ℝ)^2)*(((ℓ:ℝ)-1)/(ℓ:ℝ)^2)))).trans (hh.trans hreal)

private theorem dyadic_index_unique {i j n : ℕ}
    (hi : n ∈ Finset.Ico (2^i) (2^i + 2^i))
    (hj : n ∈ Finset.Ico (2^j) (2^j + 2^j)) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  rcases lt_trichotomy i j with h | h | h
  · have hle := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ, Nat.mul_two] at hle
    omega
  · exact h
  · have hle := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ, Nat.mul_two] at hle
    omega

private def excludedBoxWithMultiplier (z ℓ : ℕ) (i : (ℕ × ℕ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (excludedPrimitivePairs (2^i.1.1) (2^i.1.2) i.2 z ℓ).map
    ⟨fun p : ℕ × ℕ => (p.1,p.2,i.2),fun _ _ h => Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ => p.1) h)
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h)⟩

set_option maxHeartbeats 900000 in
theorem excluded_narrow_lattice_harmonic_eventually {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, ∀ z ℓ : ℕ, z.Coprime (outsideLevel B) → ℓ.Prime → Odd ℓ →
      c*(logB B)^3 ≤ ∑ v ∈ retainedNarrowLattice δ B z (some ℓ), ((4*v.1*v.2.1).totient:ℝ)⁻¹ := by
  let σ := δ/10
  let μ := δ/2
  let ν := δ
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hμν : μ < ν := by dsimp [μ,ν]; linarith
  have hν : ν ≤ 1 := by dsimp [ν]; linarith
  let c := (ν-μ)/(2*Real.log 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos (sub_pos.mpr hμν) (by positivity)
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hν₀ : 0 ≤ ν := hδ.le
  refine ⟨c^2*σ/131072,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    dyadic_indices_card_eventually hμ hμν,
    excluded_primitive_rect_eventually hδ] with B hB hJ hP z ℓ hz hp hoddprime
  let J := dyadicIndices B μ ν
  let O := oddRange ⌊(B:ℝ)^σ⌋₊
  let I := (J ×ˢ J) ×ˢ O
  let F := excludedBoxWithMultiplier z ℓ
  let w := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
  let h := fun s : ℕ => (s.totient:ℝ)/(s:ℝ)^2
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hB0 : (0:ℝ) < B := by linarith
  have hL : 0 ≤ logB B := Real.log_nonneg hB1
  have hLattice (i : (ℕ × ℕ) × ℕ) (hi : i ∈ I) (v : ℕ × ℕ × ℕ) (hv : v ∈ F i) :
      v ∈ retainedNarrowLattice δ B z (some ℓ) ∧
      v.1 ∈ Finset.Ico (2^i.1.1) (2^i.1.1+2^i.1.1) ∧
      v.2.1 ∈ Finset.Ico (2^i.1.2) (2^i.1.2+2^i.1.2) ∧ v.2.2 = i.2 := by
    obtain ⟨hij,hio⟩ := Finset.mem_product.mp hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hij
    obtain ⟨hig,hodd⟩ := Finset.mem_filter.mp hio
    obtain ⟨hs₀,hs₁⟩ := Finset.mem_Icc.mp hig
    have hsB : (i.2:ℝ) ≤ (B:ℝ)^σ :=
      (by exact_mod_cast hs₁ : (i.2:ℝ) ≤ (⌊(B:ℝ)^σ⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
    have hsBoundR : (i.2:ℝ) ≤ (B:ℝ) := hsB.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hB1 (show σ ≤ (1:ℝ) by dsimp [σ]; linarith))
    have hsBound : i.2 ≤ B := by exact_mod_cast hsBoundR
    dsimp only [F,excludedBoxWithMultiplier] at hv
    obtain ⟨⟨a,t⟩,hat,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hat,hexcl⟩ := Finset.mem_filter.mp hat
    obtain ⟨hat,hcop⟩ := Finset.mem_filter.mp hat
    obtain ⟨hab,_,hcon,_,_⟩ := Finset.mem_filter.mp hat
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hab
    have ha₁ := (Finset.mem_Ico.mp ha).1
    have ha₂ := (Finset.mem_Ico.mp ha).2
    have ht₁ := (Finset.mem_Ico.mp ht).1
    have ht₂ := (Finset.mem_Ico.mp ht).2
    have hh1 := dyadic_index_bounds hB hν₀ hi1
    have hh2 := dyadic_index_bounds hB hν₀ hi2
    have hR1 : rangePow B a μ ν := by
      refine ⟨hh1.1.trans (by exact_mod_cast ha₁), ?_⟩
      apply le_trans ?_ hh1.2
      exact_mod_cast (show a ≤ 2^(i.1.1+1) from by rw [pow_succ, Nat.mul_two]; exact ha₂.le)
    have hR2 : rangePow B t μ ν := by
      refine ⟨hh2.1.trans (by exact_mod_cast ht₁), ?_⟩
      apply le_trans ?_ hh2.2
      exact_mod_cast (show t ≤ 2^(i.1.2+1) from by rw [pow_succ, Nat.mul_two]; exact ht₂.le)
    have hN : (B:ℝ)^ν ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 hν
    have haB : a ≤ B := by exact_mod_cast hR1.2.trans hN
    have htB : t ≤ B := by exact_mod_cast hR2.2.trans hN
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha₁
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht₁
    have hp2 : ℓ ≠ 2 := by intro h; subst ℓ; exact (by decide : ¬Odd (2:ℕ)) hoddprime
    have hnot4 : ¬ ℓ ∣ 4 := by
      rw [show (4:ℕ) = 2*2 by decide]
      intro hd
      rcases hp.dvd_mul.mp hd with hd | hd
      all_goals exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
    have hn : ¬ ℓ ∣ 4*a*t := by
      rw [mul_assoc]
      exact fun h => (hp.dvd_mul.mp h).elim hnot4 hexcl
    have hlat : (a,t,i.2) ∈ narrowLattice δ B z := by
      refine Finset.mem_filter.mpr ⟨?_,hsB,hodd,hR1,hR2,hcop,hcon⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha0,haB⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht0,htB⟩,Finset.mem_Icc.mpr ⟨hs₀,hsBound⟩⟩⟩
    refine ⟨mem_retainedNarrowLattice.mpr ⟨hlat,?_⟩,ha,ht,rfl⟩
    intro d hd
    have he : ℓ = d := by simpa using hd
    subst d
    exact hn
  have hdisj : (↑I : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨_,ha,ht,hs⟩ := hLattice i hi v hvi
    obtain ⟨_,ha',ht',hs'⟩ := hLattice j hj v hvj
    exact hij (Prod.ext (Prod.ext (dyadic_index_unique ha ha') (dyadic_index_unique ht ht'))
      (hs.symm.trans hs'))
  have hsub : I.biUnion F ⊆ retainedNarrowLattice δ B z (some ℓ) := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact (hLattice i hi v hv).1
  have hbox (i : (ℕ × ℕ) × ℕ) (hi : i ∈ I) :
      h i.2 / 32768 ≤ ∑ v ∈ F i, w v := by
    obtain ⟨hiJ,hiO⟩ := Finset.mem_product.mp hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hiJ
    obtain ⟨hiO,_⟩ := Finset.mem_filter.mp hiO
    obtain ⟨hiO₀,hiO₁⟩ := Finset.mem_Icc.mp hiO
    have hsB : (i.2:ℝ) ≤ (B:ℝ)^σ :=
      (by exact_mod_cast hiO₁ : (i.2:ℝ) ≤ (⌊(B:ℝ)^σ⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
    let A := (2:ℕ)^i.1.1
    let T := (2:ℕ)^i.1.2
    have hA : 0 < A := by dsimp [A]; positivity
    have hT : 0 < T := by dsimp [T]; positivity
    have hiA := dyadic_index_bounds hB hν₀ hi1
    have hiT := dyadic_index_bounds hB hν₀ hi2
    have hAν : (A:ℝ) ≤ (B:ℝ)^ν := (by
      exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.le_succ i.1.1)) :
        (A:ℝ) ≤ ((2:ℕ)^(i.1.1+1):ℕ)).trans hiA.2
    have hTν : (T:ℝ) ≤ (B:ℝ)^ν := (by
      exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.le_succ i.1.2)) :
        (T:ℝ) ≤ ((2:ℕ)^(i.1.2+1):ℕ)).trans hiT.2
    have hsBW : i.2 ≤ B := by
      have h' : (B:ℝ)^σ ≤ B := by
        simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by dsimp [σ]; linarith : σ ≤ 1)
      exact_mod_cast (hsB.trans h')
    have hsq (q : ℕ) (hq : q ∈ selected B) : i.2 < q := by
      have hh := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < B by exact_mod_cast (by omega : 1 < B))
        (by dsimp [σ]; linarith : σ < (3/4:ℝ))
      exact_mod_cast (hsB.trans_lt (hh.trans_le (Finset.mem_filter.mp hq).2.2.1))
    have hzs := hz.coprime_dvd_right (small_dvd_outside hiO₀ hsBW hsq)
    have hpc := hP A T i.2 z ℓ hp hiO₀ hzs hsB hiA.1 hiT.1 hAν hTν
    have hwall := narrow_rectangle_weight hA hT (S := F i) (fun v hv => by
      obtain ⟨_,ha,ht,_⟩ := hLattice i hi v hv
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Ico.mp ha
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_Ico.mp ht
      refine ⟨ha₁,?_,ht₁,?_⟩
      · simpa [A, two_mul] using ha₂
      · simpa [T, two_mul] using ht₂)
    refine le_trans ?_ hwall
    rw [show (F i).card = (excludedPrimitivePairs A T i.2 z ℓ).card by
      simp only [F, excludedBoxWithMultiplier, Finset.card_map, A,T]]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<16*(A:ℝ)*(T:ℝ))).mpr
    change ((h i.2)/32768)*(16*(A:ℝ)*(T:ℝ)) ≤ _
    convert hpc using 1
    dsimp [h]
    ring
  have hh := Finset.sum_le_sum (s := I) hbox
  rw [← Finset.sum_biUnion hdisj] at hh
  refine le_trans ?_ (hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)))
  have hsSum : σ/4*logB B ≤ ∑ s ∈ O, h s := by
    have hσ10 := narrow_multiplier_totient_lower (by omega : 0 < B) (10*σ)
    have he : 10*σ/10 = σ := by ring
    rw [he] at hσ10
    convert hσ10 using 1
    ring
  have hhK : (c*logB B)^2 ≤ ((J ×ˢ J).card:ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
    have he := mul_le_mul hJ hJ (show 0 ≤ c*logB B by positivity) (by positivity : 0 ≤ (J.card:ℝ))
    simpa [pow_two] using he
  dsimp only [I]
  rw [Finset.sum_product]
  change _ ≤ ∑ _i ∈ J ×ˢ J, ∑ y ∈ O, h y / 32768
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  have hM := mul_le_mul hhK (div_le_div_of_nonneg_right hsSum (by norm_num : (0:ℝ)≤32768))
    (by positivity : 0 ≤ σ/4*logB B /32768) (by positivity)
  convert hM using 1
  ring

#print axioms excluded_narrow_lattice_harmonic_eventually
#print axioms excluded_primitive_rect_eventually
#print axioms extended_multiplier_pairs_subset
#print axioms excluded_rect_large_prime
end
end QuarterBarrier.Manuscript

namespace QuarterBarrier.Manuscript
noncomputable section
open Filter

/-- The whole narrow harmonic lower bound remains valid if no prime is
excluded, or if an arbitrary odd prime is excluded at each cutoff. -/
theorem narrow_retained_harmonic_eventually {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (ex : ℕ → Option ℕ)
    (hex : ∀ B ℓ : ℕ, ℓ ∈ ex B → ℓ.Prime ∧ Odd ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
      c*(logB B)^3 ≤ ∑ v ∈ retainedNarrowLattice δ B z (ex B),
        ((4*v.1*v.2.1).totient:ℝ)⁻¹ := by
  obtain ⟨c,hc,hc'⟩ := excluded_narrow_lattice_harmonic_eventually hδ hδ'
  obtain ⟨d,hd,hd'⟩ := exponent_lattice_harmonic_eventually
    (σ:=δ/10) (μ:=δ/2) (ν:=δ) (by positivity) (by linarith) (by linarith) (by linarith)
  refine ⟨min c d,lt_min hc hd,?_⟩
  filter_upwards [hc',hd',eventually_ge_atTop (2:ℕ)] with B hco hdo hB z hz
  have hL : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  cases he : ex B with
  | none =>
    rw [show retainedNarrowLattice δ B z none = narrowLattice δ B z by
      unfold retainedNarrowLattice; simp]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hL _)).trans (hdo z)
  | some ℓ =>
    have h := hex B ℓ (by simp [he])
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hL _)).trans
      (hco z ℓ hz h.1 h.2)

theorem narrow_lower_mass_from_exceptional_prime_AP_only
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (ex : ℕ → Option ℕ) (hex : ∀ B ℓ : ℕ, ℓ ∈ ex B → ℓ.Prime ∧ Odd ℓ)
    (hAP : ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop, ∀ (m r : ℕ),
      0 < m → (m:ℝ) ≤ 4*(B:ℝ)^(2*δ) → r.Coprime m →
      (∀ ℓ ∈ ex B, ¬ ℓ ∣ m) →
        η*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r) :
    NarrowLowerMass := by
  obtain ⟨η,hη,hAP⟩ := hAP
  obtain ⟨c,hc,hLat⟩ := narrow_retained_harmonic_eventually hδ hδ' ex hex
  obtain ⟨B₀,h₀⟩ := eventually_atTop.mp (hAP.and (hLat.and (eventually_ge_atTop (2:ℕ))))
  refine ⟨δ,η*c,hδ,hδ',mul_pos hη hc,B₀,?_⟩
  intro B hB z hz
  obtain ⟨hAP,hLat,hB2⟩ := h₀ B hB
  let Good := retainedNarrowLattice δ B z (ex B)
  let w := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
  rw [narrow_mass_double_count hB2 hδ (by linarith)]
  calc
    _ = η*(c*(logB B)^3) := by ring
    _ ≤ η*(∑ v ∈ Good,w v) := mul_le_mul_of_nonneg_left (hLat z hz) hη.le
    _ ≤ ∑ v ∈ Good,primeFiberWeight δ B z v := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      rintro ⟨a,t,s⟩ hG
      obtain ⟨hv,hx⟩ := mem_retainedNarrowLattice.mp hG
      obtain ⟨hm,hbound⟩ := narrow_lattice_modulus_le hB2 hv
      have hred := narrow_lattice_reduced hB2 hδ' hz hv
      rw [prime_fiber_weight_eq_ap hv hred]
      exact hAP _ _ hm hbound (narrowAPResidue_coprime hred) hx
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        have hv' := (mem_retainedNarrowLattice.mp hv).1
        classical
        exact (Finset.mem_filter.mp hv').1
      · intro v _ _
        unfold primeFiberWeight
        exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

#print axioms narrow_retained_harmonic_eventually
#print axioms narrow_lower_mass_from_exceptional_prime_AP_only
end
end QuarterBarrier.Manuscript
