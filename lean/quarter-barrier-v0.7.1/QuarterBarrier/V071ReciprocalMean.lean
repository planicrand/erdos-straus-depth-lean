import QuarterBarrier.V071MeanRectangle
import QuarterBarrier.V071MaximalProfile
import QuarterBarrier.V071ReciprocalAbel

/-! Source proof of the missing averaged reciprocal-AP input.
This checkpoint has not been elaborated or kernel checked. The only
analytic hypothesis of the bridge is the maximal theta BV profile;
optional/V071MaximalBV.lean discharges it with the pinned BV theorem. -/
open Filter Finset QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveMass.V071
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

open QuarterBarrier.Manuscript.Averaged.V071 in
private theorem theta_exclusive_eq (m r n : ℕ) :
    V071Abel.θ m r n = globalAPTheta (n-1) m r := by
  unfold V071Abel.θ globalAPTheta
  congr 1
  ext q
  simp only [mem_filter,mem_range,mem_Icc]
  constructor
  · rintro ⟨hq,hp,hr⟩
    exact ⟨⟨hp.pos,by omega⟩,hp,hr⟩
  · rintro ⟨⟨hq₀,hq⟩,hp,hr⟩
    exact ⟨by omega,hp,hr⟩

-- The following elementary estimates are the wider-window analogues of
-- the private lemmas in V06Wave5Narrow. No new prime distribution is used.
private theorem shifted_harmonic_cap {A : Finset ℕ} {B m x : ℕ}
    (hA : A ⊆ Finset.Icc 1 B) (hm : 0 < m)
    (hbound : ∀ a ∈ A, m ∣ x+a → m ≤ a) :
    (∑ a ∈ A, if m ∣ x+a then (a:ℝ)⁻¹ else 0) ≤
      (m:ℝ)⁻¹*(harmonic B:ℝ) := by
  rw [← sum_filter, harmonic_eq_sum_Icc_real, mul_sum]
  refine sum_le_sum_of_injOn (fun a => a/m) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb he
    have hh := Nat.ModEq.add_left_cancel' x
      ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hb).2).symm)
    change a%m = b%m at hh
    change a/m = b/m at he
    exact (Nat.mod_add_div a m).symm.trans (by rw [hh,he,Nat.mod_add_div])
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hdvd⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨Nat.div_pos (hbound a ha hdvd) hm,
      (Nat.div_le_self _ _).trans (mem_Icc.mp (hA ha)).2⟩
  · intro a ha
    obtain ⟨ha,hdvd⟩ := mem_filter.mp ha
    have hp := Nat.div_pos (hbound a ha hdvd) hm
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.mul_div_le a m)

private theorem totient_cap {m B : ℕ} (hm : 0 < m) (h : m ≤ B) :
    (m.totient:ℝ)⁻¹ ≤ (m:ℝ)⁻¹*(Real.exp 1 * (harmonic B:ℝ)) := by
  apply (reciprocal_totient_majorant hm h).trans
  rw [←sum_filter,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (primeSubset_sum_weight_le B)
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS
    exact mem_filter.mpr ⟨(mem_filter.mp hS).1,(Nat.le_of_dvd hm (mem_filter.mp hS).2).trans h⟩
  · intro S hS _
    exact primeSubsetWeight_nonneg S (fun p hp =>
      (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hS).1) hp)).2)

private theorem reciprocal_cap {m B r : ℕ} {l u : ℝ} (hm : 0 < m)
    (hB : 2 ≤ B) (hmX : (m:ℝ) ≤ Real.exp (l*logB B)) :
    reciprocalAP B m r l u ≤ 2*((m:ℝ)⁻¹*(harmonic B:ℝ)) := by
  let A := (Finset.Icc 2 B).filter (fun q =>
    q.Prime ∧ logB q/logB B ∈ Set.Ico l u ∧ q ≡ r [MOD m])
  let x := m-r%m
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hsub : A ⊆ Finset.Icc 1 B := fun q hq => by
    have hh := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  have hx (q : ℕ) (hq : q ∈ A) : m ∣ x+q := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hr : q ≡ r%m [MOD m] := (mem_filter.mp hq).2.2.2.trans (Nat.mod_modEq _ _).symm
    apply (hr.add_left x).trans
    rw [show x + r%m = m from Nat.sub_add_cancel (Nat.mod_lt _ hm).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hbd (q : ℕ) (hq : q ∈ A) (_ : m ∣ x+q) : m ≤ q := by
    have hp := (mem_filter.mp hq).2.1
    have he : Real.exp (l*logB B) ≤ q :=
      (Real.le_log_iff_exp_le (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp
        ((le_div_iff₀ hL).mp (mem_filter.mp hq).2.2.1.1)
    exact_mod_cast hmX.trans he
  apply le_trans _ (mul_le_mul_of_nonneg_left (shifted_harmonic_cap hsub hm hbd)
    (by norm_num : (0:ℝ) ≤ 2))
  change (∑ q ∈ A, ((q-1:ℕ):ℝ)⁻¹) ≤ _
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  simp only [hx q hq, ↓reduceIte]
  have hq2 := (mem_filter.mp hq).2.1.two_le
  have hq' : (0:ℝ) < ((q-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q-1)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  field_simp
  exact_mod_cast (by omega : q ≤ (q-1)*2)

private theorem totient_sum_four (B : ℕ) :
    (∑ n ∈ Finset.Icc 1 B, ((4*n).totient:ℝ)⁻¹) ≤
      Real.exp 1 * (harmonic B:ℝ) := by
  apply le_trans _ (sum_reciprocal_totient_le B)
  apply sum_le_sum
  intro n hn
  have hn₀ := (mem_Icc.mp hn).1
  have hh := Nat.totient_super_multiplicative 4 n
  rw [show Nat.totient 4 = 2 by decide] at hh
  exact inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr hn₀)
    (by exact_mod_cast (show n.totient ≤ (4*n).totient by omega))

private theorem error_cap {B n r : ℕ} {l u T : ℝ} (hB : 2 ≤ B)
    (hn : 0 < n) (hmB : 4*n ≤ B) (hmX : ((4*n:ℕ):ℝ) ≤ Real.exp (l*logB B))
    (hl : 1/2 ≤ l) (hlu : l < u) (hu : u ≤ 1)
    (hT : 2 ≤ T) (heT : Real.exp 1 ≤ T) (hH : (harmonic B:ℝ) ≤ T) :
    |reciprocalAP B (4*n) r l u - Real.log (u/l)*((4*n).totient:ℝ)⁻¹| ≤ T^2*(n:ℝ)⁻¹ := by
  have hl₀ : 0 < l := by linarith
  have hu₀ : 0 < u := hl₀.trans hlu
  have hq : 0 < u/l := div_pos hu₀ hl₀
  have hlog₀ : 0 ≤ Real.log (u/l) := Real.log_nonneg ((le_div_iff₀ hl₀).mpr (by linarith))
  have hlog₁ : Real.log (u/l) ≤ 1 := (Real.log_le_sub_one_of_pos hq).trans
    (by linarith [(div_le_iff₀ hl₀).mpr (show u ≤ 2*l by linarith)])
  have hH₀ : 0 ≤ (harmonic B:ℝ) := by rw [harmonic_eq_sum_Icc_real]; positivity
  have hi : ((4*n:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := inv_anti₀ (by positivity)
    (by exact_mod_cast (show n ≤ 4*n by omega))
  have ha : 0 ≤ reciprocalAP B (4*n) r l u := by unfold reciprocalAP; positivity
  have hb : 0 ≤ Real.log (u/l)*((4*n).totient:ℝ)⁻¹ := mul_nonneg hlog₀ (by positivity)
  have h₁ : reciprocalAP B (4*n) r l u ≤ T^2*(n:ℝ)⁻¹ := by
    apply (reciprocal_cap (by omega : 0 < 4*n) hB hmX).trans
    rw [show 2 * (((4*n:ℕ):ℝ)⁻¹ * (harmonic B:ℝ)) =
      (2*(harmonic B:ℝ))*((4*n:ℕ):ℝ)⁻¹ by ring,pow_two]
    exact mul_le_mul (mul_le_mul hT hH hH₀ (by positivity)) hi (by positivity) (by positivity)
  have h₂ : Real.log (u/l)*((4*n).totient:ℝ)⁻¹ ≤ T^2*(n:ℝ)⁻¹ := by
    apply (mul_le_of_le_one_left (by positivity) hlog₁).trans
    apply (totient_cap (by omega : 0 < 4*n) hmB).trans
    rw [show ((4*n:ℕ):ℝ)⁻¹*(Real.exp 1*(harmonic B:ℝ)) =
      (Real.exp 1*(harmonic B:ℝ))*((4*n:ℕ):ℝ)⁻¹ by ring,pow_two]
    exact mul_le_mul (mul_le_mul heT hH hH₀ (by positivity)) hi (by positivity) (by positivity)
  exact abs_le.mpr ⟨by linarith only [ha,h₂],by linarith only [hb,h₁]⟩

private theorem exp_eq_rpow {B : ℕ} (hB : 0 < B) (a : ℝ) :
    Real.exp (a*logB B) = (B:ℝ)^a := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hB : 0 < (B:ℝ)),logB,mul_comm]

private theorem eventual_rounding (l : ℝ) (hl : 0 < l) :
    ∀ᶠ B : ℕ in atTop, 4*(2*logB B)^18 ≤ Real.exp (l*logB B) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 18 hl).bound
    (show (0:ℝ) < (4*2^18)⁻¹ by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh,
    eventually_ge_atTop (2:ℕ)] with B h hB
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  change ‖Real.log (B:ℝ) ^ (18:ℝ)‖ ≤ (4*2^18:ℝ)⁻¹ * ‖(B:ℝ)^l‖ at h
  rw [show (18:ℝ) = ((18:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hB') _), abs_of_nonneg (by positivity)] at h
  have hh : Real.log (B:ℝ)^18 ≤ (B:ℝ)^l / (4*2^18) := by
    simpa only [div_eq_mul_inv,mul_comm] using h
  rw [exp_eq_rpow (by omega : 0 < B),mul_pow,←mul_assoc,mul_comm (4*2^18:ℝ)]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4*2^18)).mp hh

private theorem raw_budget {B : ℕ} {T : ℝ} {e : ℕ → ℝ}
    (hT : 2 ≤ T) (he : ∀ n, 0 ≤ e n)
    (hsmall : 32*T^16*(∑ n ∈ Finset.Icc 1 B, e n) ≤ 1)
    (hφ : (∑ n ∈ Finset.Icc 1 B, ((4*n).totient:ℝ)⁻¹) ≤ T^2) :
    T^14*(∑ n ∈ Finset.Icc 1 B, (6*e n + (T^18)⁻¹*((4*n).totient:ℝ)⁻¹)) ≤ 1 := by
  have hT₀ : 0 < T := by linarith
  have hS : 0 ≤ ∑ n ∈ Finset.Icc 1 B, e n := sum_nonneg (fun n _ => he n)
  have hpow : 1 ≤ T^2 := one_le_pow₀ (by linarith)
  have hpow' : 6*T^14 ≤ 16*T^16 := by
    have hh : T^14 ≤ T^16 := by
      rw [show T^16 = T^14*T^2 by ring]
      exact le_mul_of_one_le_right (by positivity) hpow
    linarith only [hh,show 0 ≤ T^14 by positivity]
  have h₁ : T^14 * (6 * ∑ n ∈ Finset.Icc 1 B, e n) ≤ 1/2 := by
    rw [←mul_assoc,mul_comm (T^14) 6]
    linarith only [mul_le_mul_of_nonneg_right hpow' hS,hsmall]
  have h₂ : T^14*((T^18)⁻¹ * ∑ n ∈ Finset.Icc 1 B, ((4*n).totient:ℝ)⁻¹) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ (by positivity)) (by positivity)).trans
    have hh : T^14*((T^18)⁻¹*T^2) = (T^2)⁻¹ := by field_simp [hT₀.ne']
    rw [hh]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<2) (by nlinarith : (2:ℝ) ≤ T^2)).trans_eq (by norm_num)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_add]
  linarith only [h₁,h₂]

/-- Full connecting proof: the normalized maximal theta profile supplies
all five clauses of the manuscript's reciprocal-mean proposition. -/
theorem reciprocalMean_of_maximalTheta
    (h : QuarterBarrier.Manuscript.Averaged.V071.MaximalThetaBV) : ReciprocalMeanInput := by
  intro l u d hl hlu hu hd hdl
  let l₀ := (max (1/4:ℝ) (2*d)+l)/2
  have hmax : max (1/4:ℝ) (2*d) < l := max_lt (by linarith) (by linarith)
  have hl₀ : 1/4 ≤ l₀ := by dsimp [l₀]; linarith [le_max_left (1/4:ℝ) (2*d)]
  have hl₀l : l₀ < l := by dsimp [l₀]; linarith
  have hd₀ : d < l₀/2 := by dsimp [l₀]; linarith [le_max_right (1/4:ℝ) (2*d)]
  have hlpos : 0 < l := by linarith
  have ht : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrow := (tendsto_rpow_atTop (by linarith : 0 < l-l₀)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hbase := (tendsto_rpow_atTop (by linarith : 0 < l₀)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [QuarterBarrier.Manuscript.Averaged.V071.normalized_theta h hl₀ hd₀,
    eventually_ge_atTop (2:ℕ),ht.eventually_ge_atTop (max 4 (Real.exp 1)),
    hgrow.eventually_ge_atTop 4,hbase.eventually_ge_atTop 2,eventual_rounding l hlpos] with B hprofile hB hL hgap hbase hround
  obtain ⟨e,he,hsmall,hAP⟩ := hprofile
  let T := 2*logB B
  let δ := (T^18)⁻¹
  let E₀ (n : ℕ) := 6*e n + δ*((4*n).totient:ℝ)⁻¹
  let E (n : ℕ) := if n ≤ B then min (E₀ n) (T^2*(n:ℝ)⁻¹) else 0
  have hT : 2 ≤ T := by dsimp [T]; linarith [le_max_left (4:ℝ) (Real.exp 1)]
  have hTp : 0 < T := by linarith
  have hTexp : Real.exp 1 ≤ T := by dsimp [T]; linarith [le_max_right (4:ℝ) (Real.exp 1),Real.exp_pos 1]
  have hB₀ : 0 < B := by omega
  have hB₁ : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hBpos : (0:ℝ) < B := by positivity
  have hH : (harmonic B:ℝ) ≤ T := (harmonic_le_one_add_log B).trans (by
    dsimp [T]; unfold logB at *; linarith [le_max_left (4:ℝ) (Real.exp 1)])
  have hH₀ : 0 ≤ (harmonic B:ℝ) := by rw [harmonic_eq_sum_Icc_real]; positivity
  have hφ : (∑ n ∈ Finset.Icc 1 B, ((4*n).totient:ℝ)⁻¹) ≤ T^2 :=
    (totient_sum_four B).trans (by rw [pow_two]; exact mul_le_mul hTexp hH hH₀ hTp.le)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpow18 : 2 ≤ T^18 := by
    exact (by norm_num : (2:ℝ) ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hT 18)
  have hδ' : δ ≤ 1/2 := by
    dsimp [δ]; exact (inv_anti₀ (by norm_num : (0:ℝ)<2) hpow18).trans_eq (by norm_num)
  have hX : 6 ≤ Real.exp (l*logB B) := by
    change 4*T^18 ≤ _ at hround
    linarith only [hround,hpow18]
  have hX' : 2/δ+2 ≤ Real.exp (l*logB B) := by
    change 4*T^18 ≤ _ at hround
    dsimp [δ]; rw [div_inv_eq_mul]
    linarith only [hround,hpow18]
  have hgap' : 4*(B:ℝ)^l₀ ≤ (B:ℝ)^l := by
    have hh : 4 ≤ (B:ℝ)^(l-l₀) := hgap
    apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
    rw [←Real.rpow_add hBpos,sub_add_cancel]
  have hbase' : 2 ≤ (B:ℝ)^l₀ := hbase
  have hY : Real.exp (u*logB B) ≤ B := by
    rw [exp_eq_rpow hB₀]
    exact Real.rpow_le_self_of_one_le hB₁ hu
  have hE₀ (n : ℕ) : 0 ≤ E₀ n := by dsimp [E₀]; exact add_nonneg (mul_nonneg (by norm_num) (he n)) (by positivity)
  have hE (n : ℕ) : 0 ≤ E n := by
    dsimp [E]; split
    · exact le_min (hE₀ n) (by positivity)
    · rfl
  refine ⟨E,hE,?_,?_,?_,?_⟩
  · intro n hn; simp [E,hn.not_ge]
  · intro n; dsimp [E]; split
    · exact min_le_right _ _
    · positivity
  · change T^14 * (∑ n ∈ Finset.Icc 1 B, E n) ≤ 1
    apply le_trans _ (raw_budget hT he (by simpa only [T] using hsmall) hφ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro n hn
    simp only [E,if_pos (mem_Icc.mp hn).2]
    exact min_le_left _ _
  · intro n r hn hn' hr
    have hnd : (n:ℝ) ≤ (B:ℝ)^d := by simpa only [exp_eq_rpow hB₀] using hn'
    have hmX : ((4*n:ℕ):ℝ) ≤ Real.exp (l*logB B) := by
      rw [exp_eq_rpow hB₀,Nat.cast_mul,Nat.cast_ofNat]
      have hnd₀ : (B:ℝ)^d ≤ (B:ℝ)^l₀ :=
        Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith)
      exact (mul_le_mul_of_nonneg_left (hnd.trans hnd₀) (by norm_num)).trans hgap'
    have hmB : 4*n ≤ B := by
      have hh : Real.exp (l*logB B) ≤ B := by
        rw [exp_eq_rpow hB₀]; exact Real.rpow_le_self_of_one_le hB₁ (by linarith)
      exact_mod_cast hmX.trans hh
    have hnB : n ≤ B := by omega
    have hθ (j : ℕ) (hj : ⌈Real.exp (l*logB B)⌉₊ ≤ j)
        (hj' : j ≤ ⌈Real.exp (u*logB B)⌉₊) :
        |V071Abel.θ (4*n) r j - ((j:ℝ)-1)/((4*n).totient:ℝ)| ≤ e n*j := by
      have hjreal : Real.exp (l*logB B) ≤ (j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      rw [exp_eq_rpow hB₀] at hjreal
      have hj0 : 1 ≤ j := by
        have hh : (2:ℝ) ≤ j := hbase'.trans (by linarith only [hgap',hjreal,hbase'])
        exact_mod_cast (show (1:ℝ) ≤ j by linarith)
      have hlo : (B:ℝ)^l₀ ≤ ((j-1:ℕ):ℝ) := by
        rw [Nat.cast_sub hj0,Nat.cast_one]
        linarith only [hgap',hjreal,hbase']
      have hjB : j ≤ B := hj'.trans (Nat.ceil_le.mpr hY)
      have hh := hAP n r hn hnd hr (j-1) hlo (by omega : j-1 ≤ 2*B)
      unfold QuarterBarrier.Manuscript.Averaged.V071.thetaError at hh
      rw [Nat.cast_sub hj0,Nat.cast_one] at hh
      rw [theta_exclusive_eq]
      exact hh.trans (by linarith only [he n])
    have ha := V071Abel.reciprocal_error_of_theta hB (by omega : 0 < 4*n)
      hl hlu hu (he n) hδ hδ' hX hX' hθ
    have hb := error_cap (r := r) hB hn hmB hmX hl hlu hu hT hTexp hH
    simp only [E,if_pos hnB]
    exact le_min ha hb

#print axioms reciprocalMean_of_maximalTheta
end
end QuarterBarrier.PaperV06.WaveMass.V071
