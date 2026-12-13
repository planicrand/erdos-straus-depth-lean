import QuarterBarrier.Manuscript.MetricUpperProof

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

namespace MetricUniform

/-- Chebyshev with a uniform finite quotient, in log coordinates t = log X.
No independence between distinct cutoffs is needed. -/
theorem one_cutoff {U A : Type*} [MeasurableSpace U] (μ : Measure U)
    (proj : U → A) (S : Finset A) (Y : A → ℝ)
    (hS : ∀ u, proj u ∈ S)
    (hf : ∀ a ∈ S, μ {u | proj u = a} = (S.card : ℝ≥0∞)⁻¹)
    {n m t : ℝ} (hn : Real.exp (19/20*t) ≤ n) (hm : Real.exp (-(1/2)*t) ≤ m)
    (hV : ∑ a ∈ S, (Y a - n*m)^2 ≤ (S.card:ℝ) * (Real.exp (21/20*t)*m)) :
    μ {u | Real.exp (-(1/10)*t)*(n*m) < |Y (proj u) - n*m|} ≤
      ENNReal.ofReal (Real.exp (-(3/20)*t)) := by
  have hn' := (Real.exp_pos _).trans_le hn
  have hm' := (Real.exp_pos _).trans_le hm
  let e := Real.exp (-(1/10)*t)*(n*m)
  have he : 0 < e := by unfold e; positivity
  let bad := S.filter fun a => e < |Y a - n*m|
  have hbase : Real.exp (21/20*t)*m ≤ Real.exp (-(3/20)*t) * e^2 := by
    calc
      _ = Real.exp (-(3/20)*t) * (Real.exp (-(1/10)*t))^2 *
          (Real.exp (19/20*t))^2 * Real.exp (-(1/2)*t) * m := by
            simp only [sq, ← Real.exp_add]
            ring_nf
      _ ≤ Real.exp (-(3/20)*t) * (Real.exp (-(1/10)*t))^2 *
          n^2 * m * m := by gcongr
      _ = _ := by unfold e; ring
  have hbad : (bad.card:ℝ) ≤ Real.exp (-(3/20)*t) * S.card := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
    calc
      _ = ∑ _a ∈ bad, e^2 := by simp
      _ ≤ ∑ a ∈ bad, (Y a - n*m)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have h := (Finset.mem_filter.mp ha).2
        exact (pow_le_pow_left₀ he.le h.le 2).trans_eq (sq_abs _)
      _ ≤ ∑ a ∈ S, (Y a - n*m)^2 := Finset.sum_le_sum_of_subset_of_nonneg
         (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hV.trans ((mul_le_mul_of_nonneg_left hbase
        (Nat.cast_nonneg S.card)).trans_eq (by ring))
  calc
    _ ≤ μ (⋃ a ∈ bad, {u | proj u = a}) := by
      apply measure_mono
      intro u hu
      exact Set.mem_iUnion₂.mpr ⟨proj u,Finset.mem_filter.mpr ⟨hS u,hu⟩,rfl⟩
    _ ≤ ∑ a ∈ bad, μ {u | proj u = a} := measure_biUnion_finset_le _ _
    _ = (bad.card:ℝ≥0∞) * (S.card:ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_congr rfl (fun a ha => hf a (Finset.mem_filter.mp ha).1)]
      simp [bad]
    _ ≤ _ := by
      have h := ENNReal.ofReal_le_ofReal hbad
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast] at h
      exact (mul_le_mul_left h _).trans (by
        rw [mul_assoc]
        exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _))

def t (j : ℕ) := (j:ℝ)*Real.log 2

def window (κ : ℝ) (j : ℕ) := Real.exp (κ*(t j)^(1/3:ℝ))

def cutoffs (κ : ℝ) (j : ℕ) := Finset.Icc 2 ⌊window κ j⌋₊

theorem t_atTop : Tendsto t atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ)<2))

theorem cutoff_card (κ : ℝ) :
    ∀ᶠ j in atTop, ((cutoffs κ j).card:ℝ) ≤ Real.exp (1/20*t j) := by
  have hR : Tendsto (fun j => (t j)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp t_atTop
  filter_upwards [hR.eventually_ge_atTop (20*κ),t_atTop.eventually_gt_atTop 0] with j hj ht
  have hcard : (cutoffs κ j).card ≤ ⌊window κ j⌋₊ := by
    rw [cutoffs,Nat.card_Icc]; omega
  refine (Nat.cast_le.mpr hcard).trans ((Nat.floor_le
    (show 0 ≤ window κ j from (Real.exp_pos _).le)).trans (Real.exp_le_exp.mpr ?_))
  have hm := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg ht.le (1/3 : ℝ))
  rw [← Real.rpow_add ht,show (2/3:ℝ)+1/3 = 1 by norm_num,Real.rpow_one] at hm
  linarith

theorem small_constant {C : ℝ} (hC : 0 < C) : ∃ κ : ℝ, 0 < κ ∧ C*κ^3 ≤ 1/2 := by
  refine ⟨(1/(2*C))^(1/3:ℝ),by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp
  linarith

theorem density_on_window {C κ : ℝ} (hC : 0 < C) (hκ : C*κ^3 ≤ 1/2)
    {j B : ℕ} (hB : B ∈ cutoffs κ j) :
    Real.exp (-(1/2)*t j) ≤ Real.exp (-C*(logB B)^3) := by
  obtain ⟨hb,hb'⟩ := Finset.mem_Icc.mp hB
  have ht : 0 ≤ t j := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hL : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hbase : logB B ≤ κ*(t j)^(1/3:ℝ) := by
    apply (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < B))).mpr
    exact (Nat.cast_le.mpr hb').trans (Nat.floor_le (Real.exp_pos _).le)
  have hcube := pow_le_pow_left₀ hL hbase 3
  rw [mul_pow,← Real.rpow_mul_natCast ht,show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at hcube
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hcube hC.le,mul_le_mul_of_nonneg_right hκ ht]

theorem uniform_ae {U : Type*} [MeasurableSpace U] (μ : Measure U) (κ : ℝ)
    (E : ℕ → ℕ → Set U)
    (hE : ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j, μ (E j B) ≤
      ENNReal.ofReal (Real.exp (-(3/20)*t j))) :
    ∀ᵐ u ∂μ, ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j, u ∉ E j B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hE.and (cutoff_card κ))
  let bad := fun j => if N ≤ j then ⋃ B ∈ cutoffs κ j, E j B else ∅
  let r := Real.exp (-(1/10)*Real.log 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hbound (j : ℕ) : μ (bad j) ≤ ENNReal.ofReal (r^j) := by
    unfold bad
    split_ifs with hj
    · obtain ⟨h1,h2⟩ := hN j hj
      calc
        _ ≤ ∑ B ∈ cutoffs κ j, μ (E j B) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ cutoffs κ j, ENNReal.ofReal (Real.exp (-(3/20)*t j)) :=
          Finset.sum_le_sum h1
        _ = ENNReal.ofReal (((cutoffs κ j).card:ℝ)*Real.exp (-(3/20)*t j)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]; simp
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
          unfold r t
          rw [← Real.exp_add,← Real.exp_nat_mul]
          ring_nf
    · simp
  have hsum : (∑' j, μ (bad j)) ≠ ⊤ := ne_top_of_le_ne_top
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).tsum_ofReal_ne_top
    (tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hsum] with u hu
  filter_upwards [hu,eventually_ge_atTop N] with j hj hN' B hB hmem
  rw [show bad j = ⋃ B ∈ cutoffs κ j, E j B by simp only [bad,ite_eq_left hN']] at hj
  exact hj (Set.mem_iUnion₂.mpr ⟨B,hB,hmem⟩)


variable {U : Type*} [MeasurableSpace U]

/-- Haar probability of avoidance on the image of the projection. This also
defines the correct restricted density at levels strictly below 840. -/
def density (μ : Measure U) (f : U → ProfiniteUnits) (B : ℕ) : ℝ :=
  (μ (f ⁻¹' escaped 1 B)).toReal

theorem density_antitone (μ : Measure U) [IsProbabilityMeasure μ] (f : U → ProfiniteUnits) :
    Antitone (density μ f) := by
  intro B D hBD
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro u hu
  rintro ⟨R,hR,h⟩
  exact hu ⟨R,hR.trans hBD,h⟩

theorem aux_prime {B : ℕ} (h : 840 ≤ B) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p % 840 = 1 ∧ escaped 1 B = escaped p B := by
  obtain ⟨p,hpB,hp,hp1⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one : IsUnit (1 : ZMod (witnessLevel B))) B
  have hmod (R : ℕ) (hR : 0 < R) (hr : R ≤ B) : (p : ZMod R) = 1 := by
    have he := congrArg (ZMod.castHom (witness_dvd_level hR hr) (ZMod R)) hp1
    simpa only [map_natCast,map_one] using he
  refine ⟨p,hp,hpB,?_,?_⟩
  · have hm := (ZMod.natCast_eq_natCast_iff' p 1 840).mp (by
      simpa using hmod 840 (by decide) h)
    simpa using hm
  · ext u
    apply not_congr
    constructor
    · rintro ⟨R,hr,a,b,w,ha,hb,hw,hf,hR,he⟩
      exact ⟨R,hr,a,b,w,ha,hb,hw,hf,hR,by simpa only [hmod R hR hr, Nat.cast_one] using he⟩
    · rintro ⟨R,hr,a,b,w,ha,hb,hw,hf,hR,he⟩
      exact ⟨R,hr,a,b,w,ha,hb,hw,hf,hR,by simpa only [hmod R hR hr, Nat.cast_one] using he⟩

theorem density_bound_on_window (μ : Measure U) [IsProbabilityMeasure μ]
    (f : U → ProfiniteUnits) {C κ : ℝ} (hC : 0 < C) (hκ : C*κ^3 ≤ 1/2)
    {D : ℕ} (_hD : 840 ≤ D)
    (hlow : ∀ B ≥ D, Real.exp (-C*(logB B)^3) ≤ density μ f B) :
    ∀ᶠ j in atTop, ∀ B ∈ cutoffs κ j, Real.exp (-(1/2)*t j) ≤ density μ f B := by
  filter_upwards [t_atTop.eventually_ge_atTop (2*C*(logB D)^3)] with j hj B hB
  rcases le_total D B with h | h
  · exact (density_on_window hC hκ hB).trans (hlow B h)
  · exact (Real.exp_le_exp.mpr (by linarith : -(1/2)*t j ≤ -C*(logB D)^3)).trans
      ((hlow D le_rfl).trans (density_antitone μ f h))

#print axioms one_cutoff
#print axioms density_on_window
#print axioms uniform_ae
#print axioms aux_prime
#print axioms density_bound_on_window

end MetricUniform
end
end QuarterBarrier.Manuscript
