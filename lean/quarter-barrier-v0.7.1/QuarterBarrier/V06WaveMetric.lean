import QuarterBarrier.V06MetricUniformBridge
import QuarterBarrier.Manuscript.RelativeProof

/-! # Uniform dyadic relative counts imply the metric critical exponent

No prime counting asymptotic is needed for this implication: arbitrarily
large primes congruent to 1 modulo 840 supply nonempty dyadic intervals
in either model. On these intervals the uniform relative error forces
at least one avoiding prime, however small the positive mean is.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.PaperV06.RemainingDraft
open QuarterBarrier.Manuscript
open QuarterBarrier.Manuscript.MetricUniform
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A single residue suffices for positivity; no quantitative CRT lower
bound is used for this implication. -/
theorem metric_mass_eventually_pos (prog : Bool) :
    ∀ᶠ B : ℕ in atTop, 0 < metricMass prog B := by
  filter_upwards [eventually_ge_atTop (840:ℕ)] with B hB
  cases prog with
  | false => exact avoidance_avg_pos hB false
  | true =>
    simp only [metricMass,ite_true]
    unfold avg integral
    apply Finset.sum_pos' (fun x _ => mul_nonneg (weight_nonneg x) (avoidance_nonneg B false _))
    refine ⟨1,Finset.mem_univ _,?_⟩
    simp only [Subgroup.coe_one,map_one,avoidance_unit_one hB,mul_one]
    unfold weight
    have hp := Fintype.card_pos (α := H (max B 840) (le_max_right _ _))
    positivity

/-- Every tail of the dyadic sequence contains a nonempty interval, also
for the progression. This does not assert that all intervals are nonempty. -/
theorem dyadic_nonempty_tail (prog : Bool) (J : ℕ) :
    ∃ j > J, (intervalPrimes ((2:ℝ)^j) prog).Nonempty := by
  obtain ⟨p,hpJ,hp,hp1⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one : IsUnit (1 : ZMod 840)) (2^J)
  have h1 := hp.two_le
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ p-1) (by decide : 1 < (2:ℕ))
  have hkp : p ≤ 2^(k+1) := by omega
  have hj : J < k+1 := by
    by_contra! h
    exact (not_le_of_gt hpJ) (hkp.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h))
  refine ⟨k+1,hj,p,Finset.mem_filter.mpr ⟨?_,hp,?_,?_⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by exact_mod_cast hkp)))
  · have hkk : 2^k < p := by omega
    rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast hkk
  · intro _
    have hm := (ZMod.natCast_eq_natCast_iff' p 1 840).mp (by simpa using hp1)
    simpa using hm

theorem metric_cutoff_atTop {κ : ℝ} (hk : 0 < κ) :
    Tendsto (metricCutoff κ) atTop atTop := by
  have hw : Tendsto (fun j => (t j)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp t_atTop
  have he : Tendsto (fun j => Real.exp (κ*(t j)^(1/3:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hw.const_mul_atTop hk)
  apply tendsto_atTop.2
  intro b
  filter_upwards [he.eventually_ge_atTop (b:ℝ)] with j hj
  unfold metricCutoff
  rw [Real.log_pow]
  exact Nat.le_floor hj

theorem metric_cutoff_dominates {κ α : ℝ} (hk : 0 < κ) (ha : α < 1/3) :
    ∀ᶠ j : ℕ in atTop, (t j)^α ≤ κ*(t j)^(1/3:ℝ) := by
  have hw : Tendsto (fun j => (t j)^(1/3-α:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp t_atTop
  filter_upwards [hw.eventually_ge_atTop (1/κ),t_atTop.eventually_gt_atTop 0] with j hj ht
  have hb : 1 ≤ κ*(t j)^(1/3-α:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp hj
  calc
    _ ≤ (κ*(t j)^(1/3-α:ℝ))*(t j)^α := le_mul_of_one_le_left (by positivity) hb
    _ = _ := by rw [mul_assoc,← Real.rpow_add ht,sub_add_cancel]

theorem metric_depth_lower (u : ProfiniteUnits) {p j : ℕ}
    {κ α : ℝ} (ha : 0 ≤ α) (hp : 3 < p) (hpj : (p:ℝ) ≤ (2:ℝ)^j)
    (hdom : (t j)^α ≤ κ*(t j)^(1/3:ℝ))
    (h : ¬ ∃ R ≤ metricCutoff κ j, twistedWitness u p R) :
    (α : EReal) ≤ normalizedDepth u p := by
  have hbound : ((metricCutoff κ j + 1 : ℕ) : WithTop ℕ) ≤ twistedDepth u p := by
    apply le_sInf
    rintro _ ⟨r,rfl,hr⟩
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun h₁ => h ⟨r,h₁,hr⟩)
  unfold normalizedDepth
  cases he : twistedDepth u p with
  | top => exact le_top
  | coe R =>
    rw [he] at hbound
    have hR : metricCutoff κ j < R := Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hbound)
    have hp' : (3 : ℝ) < p := by exact_mod_cast hp
    have hlogp : 1 < Real.log p :=
      (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ) < p)).mpr (Real.exp_one_lt_three.trans hp')
    have hlogp' : 0 < Real.log (Real.log p) := Real.log_pos hlogp
    have hlog : Real.log p ≤ t j := by
      simpa only [Real.log_pow,t] using Real.log_le_log (by linarith : (0:ℝ) < p) hpj
    have hpow : Real.exp (α*Real.log (Real.log p)) ≤ κ*(t j)^(1/3:ℝ) := by
      rw [mul_comm,← Real.rpow_def_of_pos (by linarith : 0 < Real.log p)]
      exact (Real.rpow_le_rpow (by linarith) hlog ha).trans hdom
    have hfl : Real.exp (κ*(t j)^(1/3:ℝ)) < (R:ℝ) := by
      unfold metricCutoff at hR
      rw [Real.log_pow] at hR
      exact (Nat.lt_floor_add_one _).trans_le
        (by exact_mod_cast (show ⌊Real.exp (κ*(t j)^(1/3:ℝ))⌋₊+1 ≤ R from hR))
    have h1 : Real.exp (α*Real.log (Real.log p)) < Real.log R := by
      exact hpow.trans_lt (by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hfl)
    have h2 : α*Real.log (Real.log p) < Real.log (Real.log R) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hlogp').mpr h2.le)

theorem metric_critical_lower {κ : ℝ} (hk : 0 < κ)
    {prog : Bool} {u : ProfiniteUnits} (hu : metricUniformAt κ prog u) :
    ((1/3:ℝ):EReal) ≤ critical u prog := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := EReal.exists_rat_btwn_of_lt h
  have hqr : (q:ℝ) < 1/3 := EReal.coe_lt_coe_iff.mp hq'
  let α : ℝ := max 0 q
  have ha : 0 ≤ α := le_max_left _ _
  have ha' : α < 1/3 := max_lt (by norm_num) hqr
  have hB := metric_cutoff_atTop hk
  have hmass := hB.eventually (metric_mass_eventually_pos prog)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((hu (1/2) (by norm_num)).and (hmass.and ((hB.eventually_ge_atTop 2).and
      (metric_cutoff_dominates hk ha'))))
  have hf : ∃ᶠ p in primesTowardsInfinity prog, (α:EReal) ≤ normalizedDepth u p := by
    rw [primesTowardsInfinity,frequently_inf_principal,frequently_atTop]
    intro N
    obtain ⟨j,hj,hj'⟩ := dyadic_nonempty_tail prog (max J (max 3 N))
    obtain ⟨hrel,hpos,hlo,hdom⟩ := hJ j ((le_max_left _ _).trans hj.le)
    let B := metricCutoff κ j
    let P := intervalPrimes ((2:ℝ)^j) prog
    have hn : (0:ℝ) < P.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hj')
    have hm : 0 < (P.card : ℝ) * metricMass prog B := mul_pos hn hpos
    have hcnt : 0 < dyadicTwistedCount prog u j B := by
      have h1 : |dyadicTwistedCount prog u j B - (P.card:ℝ)*metricMass prog B| ≤
          1/2*((P.card:ℝ)*metricMass prog B) := hrel B hlo le_rfl
      linarith only [(abs_le.mp h1).1,hm]
    unfold dyadicTwistedCount at hcnt
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcnt)
    obtain ⟨hp',havoid⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hhp,hl,hprog⟩ := Finset.mem_filter.mp hp'
    have hpj : (p:ℝ) ≤ (2:ℝ)^j :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
        (Nat.floor_le (by positivity))
    have hpmax : max 3 N < p := by
      have hnj := (le_max_right _ _).trans_lt hj
      have he : 2^(max 3 N+1) ≤ (2:ℕ)^j :=
        pow_le_pow_right₀ (by decide) (Nat.succ_le_of_lt hnj)
      have he' : ((max 3 N:ℕ):ℝ)*2 ≤ (2:ℝ)^j := by
        rw [pow_succ] at he
        exact_mod_cast (Nat.mul_le_mul_right 2 (show max 3 N < 2 ^ (max 3 N) from Nat.lt_two_pow_self).le).trans he
      exact_mod_cast (show ((max 3 N:ℕ):ℝ) < p by linarith)
    exact ⟨p,(le_max_right _ _).trans hpmax.le,⟨hhp,hprog⟩,
      metric_depth_lower u ha ((le_max_left _ _).trans_lt hpmax) hpj hdom havoid⟩
  have hlim : (α:EReal) ≤ critical u prog := le_limsup_of_frequently_le hf
  have hqα : (q:ℝ) ≤ α := le_max_right _ _
  exact (not_le_of_gt hq) ((EReal.coe_le_coe_iff.mpr hqα).trans hlim)

/-- The metric theorem follows from the existing unconditional upper-bound
input and uniform relative asymptotics alone. -/
theorem metric_critical_exponent (hn : UnconditionalIndependentMass)
    (hu : UniformMetricRelative) : MetricCriticalExponent := by
  obtain ⟨hfull,hprog⟩ := metric_upper_from_narrow_mass hn
  refine ⟨uniform_haar_exists.1,uniform_haar_exists.2,hfull,hprog,?_⟩
  intro hg
  obtain ⟨κ,hk,huf,hup⟩ := hu hg
  constructor
  · intro μ hμ
    filter_upwards [hfull μ hμ,huf μ hμ] with u hle hrel
    exact le_antisymm hle (metric_critical_lower hk hrel)
  · intro μ hμ
    filter_upwards [hprog μ hμ,hup μ hμ] with u hle hrel
    exact le_antisymm hle (metric_critical_lower hk hrel)

#print axioms metric_critical_lower
#print axioms metric_critical_exponent

end
end QuarterBarrier.PaperV06.RemainingDraft
