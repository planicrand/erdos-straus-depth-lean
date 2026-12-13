import QuarterBarrier.V06NarrowTZBridge
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# What is left of uniformity in the narrow prime-distribution problem?

The weak PNT in AP suffices for every *fixed* modulus and gives a genuine
finite least good exponent at each modulus.  We isolate precisely what
does not follow from applying the fixed-modulus theorem one modulus at a
time.  In particular no uniform prime-distribution bound is postulated.
-/
open Filter Finset
open scoped Topology
namespace QuarterBarrier.Manuscript.Bias
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The ordinary prime number theorem in AP in the normalization of the manuscript. -/
theorem global_theta_limit {m r : ℕ} [NeZero m] (hr : r.Coprime m) :
    Tendsto (fun X : ℕ => globalAPTheta X m r / (X : ℝ)) atTop
      (𝓝 (m.totient : ℝ)⁻¹) := by
  have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro X
  simp only [Function.comp_apply, Nat.floor_natCast, globalAPTheta,
    show Finset.Icc 1 X = Finset.Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _]

private theorem theta_individual {m r : ℕ} [NeZero m] (hr : r.Coprime m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |globalAPTheta X m r - (X:ℝ)/m.totient| ≤ ε*((X:ℝ)/m.totient) := by
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have h := (Metric.tendsto_nhds.mp (global_theta_limit hr)) (ε / m.totient) (by positivity)
  filter_upwards [h,eventually_gt_atTop 0] with X hh hX
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  rw [Real.dist_eq] at hh
  calc
    _ = |globalAPTheta X m r / (X:ℝ) - (m.totient:ℝ)⁻¹| * (X:ℝ) := by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
      congr 1
      field_simp
    _ ≤ ε/(m.totient:ℝ) * (X:ℝ) := mul_le_mul_of_nonneg_right hh.le hp.le
    _ = _ := by ring

/-- For a fixed modulus one threshold works for *all* reduced classes, even
with no exceptional correction and an arbitrarily small fixed tolerance. -/
theorem theta_fixed_modulus {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, r.Coprime m →
      |globalAPTheta X m r - (X:ℝ)/m.totient| ≤ ε*((X:ℝ)/m.totient) := by
  let _ : NeZero m := ⟨by omega⟩
  have h : ∀ᶠ X : ℕ in atTop, ∀ r ∈ range m, r.Coprime m →
      |globalAPTheta X m r - (X:ℝ)/m.totient| ≤ ε*((X:ℝ)/m.totient) := by
    apply (eventually_all_finset _).mpr
    intro r _
    by_cases hr : r.Coprime m
    · exact (theta_individual hr hε).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hr h).elim
  filter_upwards [h] with X hX
  intro r hr
  have he : globalAPTheta X m r = globalAPTheta X m (r%m) := by
    unfold globalAPTheta
    congr 1
    ext q
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Nat.ModEq, Nat.mod_mod]
  rw [he]
  exact hX (r%m) (mem_range.mpr (Nat.mod_lt _ (by omega)))
    ((ZMod.coprime_mod_iff_coprime _ _).mpr hr)

/-- All moduli in any prescribed finite range simultaneously satisfy
the exact `Fits` predicate, with no exceptional correction. -/
theorem finite_coarse_fit (M : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ M → Fits X m none := by
  have h : ∀ᶠ X : ℕ in atTop, ∀ m ∈ Icc 1 M, Fits X m none := by
    apply (eventually_all_finset _).mpr
    intro m hm
    simpa only [Fits,globalModulusMultiplier,one_mul] using
      theta_fixed_modulus (mem_Icc.mp hm).1 (by norm_num : (0:ℝ)<1/8)
  exact h.mono fun _ hx m hm hm' => hx m (mem_Icc.mpr ⟨hm,hm'⟩)

/-- Uniformity from the beginning of the selected shell through the whole tail. -/
def TailFits (B M : ℕ) : Prop :=
  ∀ X : ℕ, (B:ℝ)^(3/4:ℝ) ≤ X → ∀ m : ℕ, 0 < m → m ≤ M → Fits X m none

/-- The maximal uncorrected range, capped at the parameter B. -/
def uncorrectedRange (B : ℕ) : ℕ := Nat.findGreatest (TailFits B) B

theorem uncorrectedRange_spec (B : ℕ) : TailFits B (uncorrectedRange B) := by
  apply Nat.findGreatest_spec (Nat.zero_le B)
  intro _ _ m hm hm'
  omega

theorem uncorrectedRange_mono : Monotone uncorrectedRange := by
  intro A B hAB
  apply Nat.findGreatest_mono _ hAB
  intro M hM X hX
  exact hM X ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hAB)
    (by norm_num : (0:ℝ) ≤ 3/4)).trans hX)

theorem uncorrectedRange_tendsto : Tendsto uncorrectedRange atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (finite_coarse_fit M)
  have hg : Tendsto (fun B : ℕ => (B:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M, hg.eventually_ge_atTop N] with B hB hBN
  apply Nat.le_findGreatest hB
  intro X hX
  exact hN X (by exact_mod_cast hBN.trans hX)

/-- Both reciprocal bounds hold unconditionally, without dropping any prime,
for a simultaneous, increasing and divergent range of moduli.  This does
not assert that the range contains a positive power of B. -/
theorem narrow_reciprocal_growing_range :
    ∀ᶠ B : ℕ in atTop, ∀ m r : ℕ, 0 < m → m ≤ uncorrectedRange B → r.Coprime m →
      (1/(128*Real.log 2))/(m.totient:ℝ) ≤ narrowReciprocalAP B m r ∧
      narrowReciprocalAP B m r ≤ (18/Real.log 2)/(m.totient:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    dyadic_indices_card_eventually (μ:=3/4) (ν:=7/8) (by norm_num) (by norm_num)]
      with B hB hcard
  intro m r hm hmB hr
  have H (X : ℕ) (hX : (B:ℝ)^(3/4:ℝ) ≤ X) :
      |globalAPTheta X m r - (X:ℝ)/m.totient| ≤ (1/8:ℝ)*((X:ℝ)/m.totient) := by
    simpa only [globalModulusMultiplier,one_mul] using uncorrectedRange_spec B X hX m hm hmB r hr
  constructor
  · apply narrow_ap_lower_from_global hB hm hcard
    intro X hl _
    calc
      _ ≤ (1/8:ℝ)*((X:ℝ)/m.totient) := H X hl
      _ ≤ (1/4:ℝ)*((X:ℝ)/m.totient) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · have h := narrow_ap_upper_from_global hB hm (r:=r) (K:=9/8) (by norm_num) (by
      intro X hl _
      refine (sub_le_iff_le_add.mp (abs_le.mp (H X hl)).2).trans_eq ?_
      ring)
    rwa [show (16:ℝ)*(9/8) = 18 by norm_num] at h

#print axioms uncorrectedRange_tendsto
#print axioms narrow_reciprocal_growing_range

/-- A good exponent uses a single character for the entire tail of a modulus. -/
def GoodExponent (m k : ℕ) : Prop :=
  2 ≤ m → ∃ d : Option (ModulusExceptionalZero m), ∀ X : ℕ, m^k ≤ X → Fits X m d

theorem goodExponent_exists (m : ℕ) : ∃ k, GoodExponent m k := by
  by_cases hm : 2 ≤ m
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (finite_coarse_fit m)
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt N (show 1 < m by omega)
    exact ⟨k,fun _ => ⟨none,fun X hX => hN X (hk.le.trans hX) m (by omega) le_rfl⟩⟩
  · exact ⟨0,fun h => (hm h).elim⟩

def leastGoodExponent (m : ℕ) : ℕ := Nat.find (goodExponent_exists m)

theorem leastGoodExponent_spec (m : ℕ) : GoodExponent m (leastGoodExponent m) :=
  Nat.find_spec (goodExponent_exists m)

theorem leastGoodExponent_le_iff (m k : ℕ) :
    leastGoodExponent m ≤ k ↔ GoodExponent m k := by
  refine ⟨?_, Nat.find_min' (goodExponent_exists m)⟩
  intro hk hm
  obtain ⟨d,hd⟩ := leastGoodExponent_spec m hm
  exact ⟨d,fun X hX => hd X ((Nat.pow_le_pow_right (by omega : 0 < m) hk).trans hX)⟩

/-- `CoarseInput` is equivalent to uniform boundedness of the actual least
exponents. In the reverse direction the characters need not vary with Q. -/
theorem coarse_iff_leastGoodExponent_bounded :
    CoarseInput ↔ ∃ k : ℕ, ∀ m, leastGoodExponent m ≤ k := by
  constructor
  · rintro ⟨K,Q₀,hK,hQ₀,D,hfits⟩
    refine ⟨max ⌈K⌉₊ ((range ⌈Q₀⌉₊).sup leastGoodExponent),?_⟩
    intro m
    by_cases h : m < ⌈Q₀⌉₊
    · exact (Finset.le_sup (f:=leastGoodExponent) (mem_range.mpr h)).trans (le_max_right _ _)
    have hm : Q₀ ≤ (m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (not_lt.mp h))
    have hm1 : (1:ℝ) ≤ m := by linarith
    apply le_trans _ (le_max_left _ _)
    apply (leastGoodExponent_le_iff _ _).mpr
    intro hm2
    refine ⟨D m m,?_⟩
    intro X hX
    have hx : (m:ℝ)^K ≤ (X:ℝ) := by
      apply (Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil K)).trans
      rw [Real.rpow_natCast]
      exact_mod_cast hX
    exact hfits m hm X hx m hm2 (by nlinarith)
  · rintro ⟨k,hk⟩
    have hall : ∀ m, ∃ d : Option (ModulusExceptionalZero m),
        2 ≤ m → ∀ X : ℕ, m^k ≤ X → Fits X m d := by
      intro m
      by_cases hm : 2 ≤ m
      · obtain ⟨d,hd⟩ := (leastGoodExponent_le_iff m k).mp (hk m) hm
        exact ⟨d,fun _ => hd⟩
      · exact ⟨none,fun h => (hm h).elim⟩
    choose D hD using hall
    refine ⟨↑(2*k+1),2,by exact_mod_cast (show 1 ≤ 2*k+1 by omega),le_rfl,fun _ => D,?_⟩
    intro Q hQ X hX m hm hmq
    apply hD m hm X
    have h : (m:ℝ)^k ≤ (X:ℝ) := by
      rw [Real.rpow_natCast] at hX
      apply le_trans _ hX
      calc
        _ ≤ (Q^2)^k := pow_le_pow_left₀ (by positivity) hmq _
        _ = Q^(2*k) := (pow_mul Q 2 k).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ Q) (by omega)
    exact_mod_cast h

/-- Failure of the missing estimate would need counterexamples outside
*every* finite modulus range, with every prescribed power of the modulus. -/
theorem escaping_obstructions (h : ¬ CoarseInput) (M k : ℕ) :
    ∃ m : ℕ, M < m ∧ 2 ≤ m ∧ ∀ d : Option (ModulusExceptionalZero m),
      ∃ X : ℕ, m^k ≤ X ∧ ¬ Fits X m d := by
  rw [coarse_iff_leastGoodExponent_bounded] at h
  push Not at h
  obtain ⟨m,hm⟩ := h (max k ((range (M+1)).sup leastGoodExponent))
  have hm' : M < m := by
    by_contra! he
    have hsup := Finset.le_sup (f:=leastGoodExponent) (mem_range.mpr (show m < M+1 by omega))
    exact (not_le.mpr hm) (hsup.trans (le_max_right _ _))
  have hbad : ¬ GoodExponent m k := (leastGoodExponent_le_iff m k).not.mp
    (not_le.mpr ((le_max_left _ _).trans_lt hm))
  unfold GoodExponent at hbad
  push Not at hbad
  exact ⟨m,hm',hbad⟩

/-- Finite lattices dilate exactly when the logarithmic width stays fixed. -/
private theorem dilate_lattice {A B z : ℕ} {α δ : ℝ}
    (hA : 2 ≤ A) (hAB : A ≤ B) (he : logB B*δ = logB A*α) :
    narrowLattice α A z ⊆ narrowLattice δ B z := by
  have ha : (0:ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hb : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have powers (u : ℝ) : (B:ℝ)^(δ/u) = (A:ℝ)^(α/u) := by
    rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha, ← mul_div_assoc,
      ← mul_div_assoc, show Real.log B * δ = Real.log A * α from he]
  have hδ : (B:ℝ)^δ = (A:ℝ)^α := by simpa using powers 1
  rintro ⟨a,t,s⟩ h
  obtain ⟨hbox,hs,ho,har,htr,hc,hd⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr
  constructor
  · simp only [witnessBox,mem_product,mem_Icc] at hbox ⊢
    omega
  · simp only [rangePow,powers,hδ]
    exact ⟨hs,ho,har,htr,hc,hd⟩

set_option maxHeartbeats 1000000 in
/-- No GRH or uniform PNT assumption: the actual narrow mass exceeds any
fixed bound, uniformly in the exterior coordinate, if the width may
depend on B. This is not the fixed-width cubic estimate. -/
theorem narrow_mass_diverges_variable_width (T : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧
      ∀ z : ℕ, z.Coprime (outsideLevel B) →
        T ≤ ∑ q ∈ selected B, narrowProb δ B q z := by
  let α : ℝ := 1/200
  let η : ℝ := 1/(128*Real.log 2)
  have ha : 0 < α := by norm_num [α]
  have ha' : α < 1/100 := by norm_num [α]
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨c,hc,hlo⟩ := narrow_retained_harmonic_eventually ha ha' (fun _ => none) (by simp)
  have hlog : Tendsto (fun A : ℕ => logB A) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun A : ℕ => η*c*(logB A)^3) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hlog).const_mul_atTop (mul_pos hη hc)
  obtain ⟨A,hA,hT,hloA⟩ := ((eventually_ge_atTop (2:ℕ)).and
      ((ht.eventually_ge_atTop T).and hlo)).exists
  have hpow : Tendsto (fun B : ℕ => (B:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop A, hpow.eventually_gt_atTop (A:ℝ),
    uncorrectedRange_tendsto.eventually_ge_atTop (4*A*A), narrow_reciprocal_growing_range]
    with B hAB hgap hM hAP
  have hB := hA.trans hAB
  have hLA : 0 < logB A := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hLB : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hL : logB A ≤ logB B :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
  let δ := logB A*α/logB B
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ < 1/100 := by
    apply lt_of_le_of_lt _ ha'
    exact (div_le_iff₀ hLB).mpr (by rw [mul_comm α]; exact mul_le_mul_of_nonneg_right hL ha.le)
  have he : logB B * δ = logB A * α := by dsimp [δ]; field_simp
  refine ⟨δ,hδ,hδ',?_⟩
  intro z hz
  have hd : witnessLevel A ∣ outsideLevel B := by
    unfold witnessLevel
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨h1,h2⟩ := mem_Icc.mp hs
    apply small_dvd_outside h1 (h2.trans hAB)
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2.2.1
    exact h2.trans_lt (by exact_mod_cast hgap.trans_le hq')
  have hzA := hz.of_dvd_right ((outside_dvd_level A).trans hd)
  rw [narrow_mass_double_count hB hδ (by linarith)]
  let S := retainedNarrowLattice α A z none
  calc
    T ≤ η*(c*(logB A)^3) := hT.trans_eq (by ring)
    _ ≤ η*(∑ v ∈ S, ((4*v.1*v.2.1).totient:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (hloA z hzA) hη.le
    _ ≤ ∑ v ∈ S, primeFiberWeight δ B z v := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      rintro ⟨a,t,s⟩ hv
      have hvA := (mem_retainedNarrowLattice.mp hv).1
      have hvB := dilate_lattice hA hAB he hvA
      have hcop := narrow_lattice_reduced hB hδ' hz hvB
      obtain ⟨hm,_⟩ := narrow_lattice_modulus_le hA hvA
      have hbox := (Finset.mem_filter.mp hvA).1
      simp only [witnessBox,mem_product,mem_Icc] at hbox
      have hm' : 4*a*t ≤ uncorrectedRange B :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hbox.1.2) hbox.2.1.2).trans hM
      rw [prime_fiber_weight_eq_ap hvB hcop]
      simpa only [η,div_eq_mul_inv] using (hAP _ _ hm hm' (narrowAPResidue_coprime hcop)).1
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        exact (Finset.mem_filter.mp
          (dilate_lattice hA hAB he (mem_retainedNarrowLattice.mp hv).1)).1
      · intro v _ _
        unfold primeFiberWeight
        exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

#print axioms narrow_mass_diverges_variable_width

#print axioms theta_fixed_modulus
#print axioms finite_coarse_fit
#print axioms leastGoodExponent_spec
#print axioms coarse_iff_leastGoodExponent_bounded
#print axioms escaping_obstructions
end
end QuarterBarrier.Manuscript.Bias
