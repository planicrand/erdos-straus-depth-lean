import QuarterBarrier.Manuscript.PrimeInputClosure
import Mathlib.NumberTheory.LSeries.Nonvanishing

open scoped BigOperators
open Filter Asymptotics
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The GRH range used in Bach–Sorenson follows from the manuscript's critical
strip formulation: mathlib handles the whole remaining half-plane. -/
theorem dirichlet_grh_nonvanishing_right_half (hGRH : DirichletGRH)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ)
    (h : 1/2 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 := by
  by_cases h₁ : s.re < 1
  · intro hz
    have hr := hGRH m χ s (by linarith) h₁ hz
    linarith
  · exact χ.LFunction_ne_zero_of_one_le_re hχs (le_of_not_gt h₁)

/-- The unnormalised first Cesàro prime sum. Its asymptotic main term is
x²/(2 φ(m)); multiplying an x-normalised weighted estimate by x produces
exactly this statement. -/
def apRamp (m r x : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range x).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
    Real.log q *((x:ℝ)-q)

def SmoothedPrimeAPInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m r x : ℕ, 0 < m → r.Coprime m → 144 ≤ x →
    |apRamp m r x - (x:ℝ)^2/(2*(m.totient:ℝ))| ≤
      C*(x:ℝ)*Real.sqrt x*(Real.log ((x:ℝ)*(m:ℝ)))^2

theorem apRamp_expand {m r x y : ℕ} (hxy : x ≤ y) :
    apRamp m r x =
      ∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
        Real.log q * max ((x:ℝ)-q) 0 := by
  unfold apRamp
  have hsub :
      (Finset.range x).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) ⊆
        (Finset.range y).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) := by
    intro q hq
    obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hq).trans_le hxy),h⟩
  trans ∑ q ∈ (Finset.range x).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
    Real.log q * max ((x:ℝ)-q) 0
  · apply Finset.sum_congr rfl
    intro q hq
    rw [max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hq).1).le)
  · refine Finset.sum_subset hsub (fun q hq hn => ?_)
    obtain ⟨_,hp⟩ := Finset.mem_filter.mp hq
    have hqx : x ≤ q := le_of_not_gt (fun hx => hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,hp⟩))
    rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast hqx)), mul_zero]


private theorem two_ramps_snd_diff_le (q h : ℕ) :
    max (((4*h:ℕ):ℝ)-q) 0 - 2*max (((3*h:ℕ):ℝ)-q) 0 + max (((2*h:ℕ):ℝ)-q) 0 ≤
      if 2*h ≤ q ∧ q < 4*h then (h:ℝ) else 0 := by
  have hn : (0:ℝ) ≤ h := by positivity
  push_cast
  by_cases h₁ : q < 2*h
  · have hr : (q:ℝ) ≤ 2*h := by exact_mod_cast h₁.le
    rw [if_neg (fun hx => (not_le_of_gt h₁) hx.1)]
    rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    linarith
  have h₁' : 2*h ≤ q := by omega
  have h₁r : (2:ℝ)*h ≤ q := by exact_mod_cast h₁'
  by_cases h₂ : q < 3*h
  · have hr : (q:ℝ) ≤ 3*h := by exact_mod_cast h₂.le
    have h₄ : q < 4*h := by omega
    rw [if_pos ⟨h₁',h₄⟩]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  have h₂r : (3:ℝ)*h ≤ q := by exact_mod_cast (show 3*h ≤ q by omega)
  by_cases h₃ : q < 4*h
  · have hr : (q:ℝ) ≤ 4*h := by exact_mod_cast h₃.le
    rw [if_pos ⟨h₁',h₃⟩]
    rw [max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    linarith
  have hr : (4:ℝ)*h ≤ q := by exact_mod_cast (show 4*h ≤ q by omega)
  rw [if_neg (fun hx => h₃ hx.2)]
  rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
  norm_num

/-- The second difference of linear weights is a nonnegative triangular
window supported inside the dyadic interval [2h,4h). -/
theorem apRamp_second_difference_le (m r h : ℕ) :
    apRamp m r (4*h) - 2*apRamp m r (3*h) + apRamp m r (2*h) ≤
      (h:ℝ) * ∑ q ∈ (Finset.Ico (2*h) (4*h)).filter
        (fun q => q.Prime ∧ q ≡ r [MOD m]), Real.log q := by
  rw [apRamp_expand (le_refl (4*h)), apRamp_expand (by omega : 3*h ≤ 4*h),
    apRamp_expand (by omega : 2*h ≤ 4*h), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have he :
      (Finset.Ico (2*h) (4*h)).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) =
        ((Finset.range (4*h)).filter (fun q => q.Prime ∧ q ≡ r [MOD m])).filter
          (fun q => 2*h ≤ q ∧ q < 4*h) := by
    ext q
    simp only [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range]
    tauto
  rw [he]
  simp only [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro q hq
  by_cases hq' : q.Prime ∧ q ≡ r [MOD m]
  · simp only [if_pos hq']
    have hp : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq'.1.one_lt.le)
    have hpoint := mul_le_mul_of_nonneg_left (two_ramps_snd_diff_le q h) hp
    rw [mul_ite,mul_zero] at hpoint
    convert hpoint using 1
    · ring
    · split_ifs <;> ring
  · simp [hq']

/-- Exact elementary extraction from three smoothed estimates. Taking
relative error 1/100 at 2h, 3h, 4h leaves a positive 1/2 lower margin. -/
theorem ap_log_mass_from_three_ramps {m r h : ℕ} (hm : 0 < m) (hh : 0 < h)
    (herr : ∀ k ∈ ({2,3,4} : Finset ℕ),
      |apRamp m r (k*h) - ((k*h:ℕ):ℝ)^2/(2*(m.totient:ℝ))| ≤
        ((k*h:ℕ):ℝ)^2/(100*(m.totient:ℝ))) :
    (h:ℝ)/(2*(m.totient:ℝ)) ≤
      ∑ q ∈ (Finset.Ico (2*h) (4*h)).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
        Real.log q := by
  have hmφ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have he2 := (abs_le.mp (herr 2 (by decide))).1
  have he3 := (abs_le.mp (herr 3 (by decide))).2
  have he4 := (abs_le.mp (herr 4 (by decide))).1
  have hs := apRamp_second_difference_le m r h
  have hscale :
      (h:ℝ)^2/(2*(m.totient:ℝ)) ≤
        (h:ℝ) * ∑ q ∈ (Finset.Ico (2*h) (4*h)).filter (fun q => q.Prime ∧ q ≡ r [MOD m]),
          Real.log q := by
    push_cast at he2 he3 he4
    let a := (h:ℝ)
    let φ := (m.totient:ℝ)
    let H := (4*a)^2/(2*φ) - (4*a)^2/(100*φ) -
      2*((3*a)^2/(2*φ)+(3*a)^2/(100*φ)) +
      ((2*a)^2/(2*φ)-(2*a)^2/(100*φ))
    have hH : H = (31:ℝ)/50*(a^2/φ) := by dsimp [H]; ring
    have hpos : 0 ≤ a^2/φ := by dsimp [a,φ]; positivity
    calc
      _ = (1/2:ℝ)*(a^2/φ) := by dsimp [a,φ]; ring
      _ ≤ (31:ℝ)/50*(a^2/φ) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = H := hH.symm
      _ ≤ apRamp m r (4*h) - 2*apRamp m r (3*h) + apRamp m r (2*h) := by
        dsimp [H,a,φ]
        linarith only [he2,he3,he4]
      _ ≤ _ := hs
  apply le_of_mul_le_mul_left _ hhR
  calc
    _ = (h:ℝ)^2/(2*(m.totient:ℝ)) := by ring
    _ ≤ _ := hscale

/-- The uniform O(x^(3/2) log²(xm)) remainder is a relative 1/100 on the
actual selected scale, even with m up to 4 B^(1/6). -/
theorem apRamp_relative_selected_eventually (hf : SmoothedPrimeAPInput) :
    ∀ᶠ B : ℕ in atTop, ∀ m r x : ℕ, 0 < m →
      (m:ℝ) ≤ 4*(B:ℝ)^(1/6:ℝ) → r.Coprime m →
      (B:ℝ)^(3/4:ℝ) ≤ x → (x:ℝ) ≤ (B:ℝ)^(7/8:ℝ) →
      |apRamp m r x - (x:ℝ)^2/(2*(m.totient:ℝ))| ≤
        (x:ℝ)^2/(100*(m.totient:ℝ)) := by
  obtain ⟨C,hC,herr⟩ := hf
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun B : ℕ => (B:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp hnat
  have hsmall : Tendsto (fun B : ℝ => Real.log B ^ (2:ℕ) / B^(5/24:ℝ)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<5/24)).tendsto_div_nhds_zero
    simpa only [show (2:ℝ) = (2:ℕ) from by norm_num, Real.rpow_natCast] using h
  have hAt := (hsmall.comp hnat).eventually_le_const (by positivity : (0:ℝ) < (6400*C)⁻¹)
  filter_upwards [eventually_ge_atTop (2:ℕ),ha.eventually_ge_atTop 144,hAt]
    with B hB h144 hsmallB m r x hm hmB hr hx₁ hx₂
  let b : ℝ := B
  have hb1 : (1:ℝ) ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ B by omega)
  have hb2 : (2:ℝ) ≤ b := by dsimp [b]; exact_mod_cast hB
  have hb : 0 < b := by linarith
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hx144 : 144 ≤ x := by exact_mod_cast h144.trans hx₁
  have hxR : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxB : (x:ℝ) ≤ b := hx₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hb1 (show (7/8:ℝ) ≤ 1 by norm_num))
  have hm_pow : (m:ℝ) ≤ b^3 := by
    have hR : b^(1/6:ℝ) ≤ b :=
      by simpa using Real.rpow_le_rpow_of_exponent_le hb1 (show (1/6:ℝ) ≤ 1 by norm_num)
    have h4 : (4:ℝ) ≤ b^2 := by nlinarith [sq_nonneg (b-2)]
    calc
      _ ≤ 4*(b^(1/6:ℝ)) := hmB
      _ ≤ b^2*b := mul_le_mul h4 hR (by positivity) (by positivity)
      _ = _ := by ring
  have hlpos : 0 ≤ Real.log ((x:ℝ)*(m:ℝ)) := Real.log_nonneg (by
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact one_le_mul_of_one_le_of_one_le hx1 hm1)
  have hlog : Real.log ((x:ℝ)*(m:ℝ)) ≤ 4*Real.log b := by
    have hxM : (x:ℝ)*(m:ℝ) ≤ b^4 := by
      calc
        _ ≤ b*b^3 := mul_le_mul hxB hm_pow hmR.le hb.le
        _ = _ := by ring
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (x:ℝ)*(m:ℝ)) hxM
  have hlog2 : Real.log ((x:ℝ)*(m:ℝ))^2 ≤ 16*(Real.log b)^2 := by
    have hPow := pow_le_pow_left₀ hlpos hlog 2
    nlinarith
  have hPhi : (m.totient:ℝ) ≤ 4*b^(1/6:ℝ) :=
    (by exact_mod_cast Nat.totient_le m : (m.totient:ℝ) ≤ m).trans hmB
  have hphi_pos : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hSQ : b^(3/8:ℝ) ≤ Real.sqrt x := by
    have hh := Real.sqrt_le_sqrt hx₁
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le] at hh
    norm_num at hh
    exact hh
  have hsmall' : (Real.log b)^2 ≤ (6400*C)⁻¹*b^(5/24:ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hb _)).mp hsmallB
  have he : (6400*C)*(Real.log b)^2 ≤ b^(5/24:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hsmall' (by positivity : 0 ≤ 6400*C)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 6400*C ≠ 0), one_mul] at hh
    exact hh
  have herr1 : 100*(m.totient:ℝ)*C*(Real.log ((x:ℝ)*(m:ℝ)))^2 ≤ Real.sqrt x := by
    calc
      _ ≤ 100*(4*b^(1/6:ℝ))*C*(16*(Real.log b)^2) := by gcongr
      _ = (6400*C*(Real.log b)^2)*b^(1/6:ℝ) := by ring
      _ ≤ b^(5/24:ℝ)*b^(1/6:ℝ) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = b^(3/8:ℝ) := by rw [← Real.rpow_add hb]; norm_num
      _ ≤ _ := hSQ
  refine (herr m r x hm hr hx144).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < 100*(m.totient:ℝ))).mpr
  calc
    _ = (100*(m.totient:ℝ)*C*(Real.log ((x:ℝ)*(m:ℝ)))^2)*((x:ℝ)*Real.sqrt x) := by ring
    _ ≤ Real.sqrt x*((x:ℝ)*Real.sqrt x) :=
      mul_le_mul_of_nonneg_right herr1 (by positivity)
    _ = _ := by nlinarith [Real.sq_sqrt hxR.le]

private theorem dyadic_distinct_disjoint {B m r : ℕ} :
    (↑(dyadicIndices B (3/4) (7/8)) : Set ℕ).PairwiseDisjoint
      (fun i => (Finset.Ico (2^i) (2^(i+1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro q hqi hqj
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hqi).1
  have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hqj).1
  rcases lt_or_gt_of_ne hij with hh | hh
  · have hl := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (Nat.succ_le_of_lt hh)
    exact (not_le_of_gt hi.2) (hl.trans hj.1)
  · have hl := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (Nat.succ_le_of_lt hh)
    exact (not_le_of_gt hj.2) (hl.trans hi.1)

/-- The full wide-family reciprocal lower estimate follows from the single
portable smoothed AP theorem by triangular dyadic extraction. -/
theorem wide_reciprocal_ap_from_smoothed (hf : SmoothedPrimeAPInput) :
    WideReciprocalAPInput := by
  let θ : ℝ := ((7/8:ℝ)-3/4)/(2*Real.log 2)
  have hθ : 0 < θ := div_pos (by norm_num) (by positivity)
  refine ⟨θ/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    apRamp_relative_selected_eventually hf,
    dyadic_indices_card_eventually (μ:=3/4) (ν:=7/8) (by norm_num) (by norm_num)]
    with B hB herr hcard m r hm hmB hr
  let J := dyadicIndices B (3/4) (7/8)
  let Q : ℕ → Finset ℕ := fun i =>
    (Finset.Ico (2^i) (2^(i+1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])
  let X : ℕ → ℝ := fun i => ((2^(i+1):ℕ):ℝ)
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hQ : ∀ i ∈ J, Q i ⊆ (selected B).filter (fun q => q ≡ r [MOD m]) := by
    intro i hi q hq
    obtain ⟨hq,hp,hcon⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Ico.mp hq
    obtain ⟨hlo,hhi⟩ := dyadic_index_bounds hB (by norm_num : (0:ℝ)≤7/8) hi
    have he : (q:ℝ) ≤ (B:ℝ)^(7/8:ℝ) := (by exact_mod_cast hq₂.le : (q:ℝ) ≤ (2^(i+1):ℕ)).trans hhi
    have he' := he.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1.le (show (7/8:ℝ)≤1 by norm_num))
    have hqB : q ≤ B := by exact_mod_cast he'
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp, hlo.trans (by exact_mod_cast hq₁), he⟩,hcon⟩
  have hX : ∀ i ∈ J, 0 < X i := by intro i _; dsimp [X]; positivity
  have hqX : ∀ i ∈ J, ∀ q ∈ Q i, (q:ℝ) ≤ X i := by
    intro i hi q hq
    have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2.le
    dsimp [X]
    exact_mod_cast h
  have hc : ∀ i ∈ J, (1/8:ℝ)*X i/(m.totient:ℝ) ≤ ∑ q ∈ Q i, Real.log q := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := dyadic_index_bounds hB (by norm_num : (0:ℝ)≤7/8) hi
    have hi0 : i ≠ 0 := by
      intro he
      subst i
      norm_num at hlo
      exact (not_le_of_gt (Real.one_lt_rpow hB1 (by norm_num : (0:ℝ)<3/4))) hlo
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    let h := (2:ℕ)^j
    have hh : 0 < h := by dsimp [h]; positivity
    have h2 : 2^(j+1) = 2*h := by dsimp [h]; rw [pow_succ, mul_comm]
    have h4 : 2^(j+1+1) = 4*h := by rw [pow_succ,h2]; ring
    have hloc := ap_log_mass_from_three_ramps (m:=m) (r:=r) hm hh (by
      intro k hk
      have hk' : 2 ≤ k ∧ k ≤ 4 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        omega
      apply herr m r (k*h) hm hmB hr
      · exact hlo.trans (by
          rw [h2]
          exact_mod_cast Nat.mul_le_mul_right h hk'.1)
      · exact (by
          rw [h4]
          exact_mod_cast Nat.mul_le_mul_right h hk'.2 :
            ((k*h:ℕ):ℝ) ≤ (2^(j+1+1):ℕ)).trans hhi)
    dsimp only [Q,X]
    rw [h2,h4]
    push_cast
    convert hloc using 1
    ring
  have h := narrow_reciprocal_ap_lower_from_log_counts (κ:=1/8) hB hm
    (by norm_num) J Q X hcard dyadic_distinct_disjoint hQ hX hqX hc
  convert h using 1
  ring

theorem uniform_independent_mass_from_smoothed
    (hf : DirichletGRH → SmoothedPrimeAPInput) : UniformIndependentMass :=
  uniform_independent_mass_from_prime_AP fun hGRH => wide_reciprocal_ap_from_smoothed (hf hGRH)

#print axioms dirichlet_grh_nonvanishing_right_half
#print axioms apRamp_second_difference_le
#print axioms ap_log_mass_from_three_ramps
#print axioms apRamp_relative_selected_eventually
#print axioms wide_reciprocal_ap_from_smoothed
#print axioms uniform_independent_mass_from_smoothed
end
end QuarterBarrier.Manuscript
