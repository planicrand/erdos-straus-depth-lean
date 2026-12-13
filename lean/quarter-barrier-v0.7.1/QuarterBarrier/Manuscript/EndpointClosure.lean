import QuarterBarrier.Manuscript.FourierCountClosure
import QuarterBarrier.Manuscript.MetricUpperProof
import QuarterBarrier.Manuscript.BudgetClosure

open scoped BigOperators Topology
open Filter

namespace QuarterBarrier.Manuscript

noncomputable section

/-- A finite prime sample whose primes all exceed the CRT cutoff. -/
private theorem endpointPrimeCoprime (X : ℝ) (B : ℕ) (h : (B : ℝ) ≤ X/2)
    (p : ↑(intervalPrimes X false)) : p.val.Coprime (witnessLevel B) := by
  have hp := (Finset.mem_filter.mp p.property).2
  have hb : B < p.val := by exact_mod_cast h.trans_lt hp.2.1
  exact prime_coprime_level hp.1 hb

def endpointPrimeUnit (X : ℝ) (B : ℕ) (h : (B : ℝ) ≤ X/2)
    (p : ↑(intervalPrimes X false)) : G B :=
  ZMod.unitOfCoprime p.val (endpointPrimeCoprime X B h p)

theorem endpointPrimeUnit_apply (X : ℝ) (B : ℕ) (h : (B : ℝ) ≤ X/2)
    (p : ↑(intervalPrimes X false)) : (endpointPrimeUnit X B h p).val = (p.val : RingResidue B) :=
  ZMod.coe_unitOfCoprime _ (endpointPrimeCoprime X B h p)

theorem endpointPrimeUnit_F (X : ℝ) (B : ℕ) (h : (B : ℝ) ≤ X/2) (hB : 840 ≤ B)
    (prog : Bool) (p : ↑(intervalPrimes X false)) :
    F B prog (endpointPrimeUnit X B h p) = primeAvoidance B prog p.val := by
  classical
  let x := endpointPrimeUnit X B h p
  have he : (x.val.val : RingResidue B) = (p.val : RingResidue B) :=
    (ZMod.natCast_zmod_val _).trans (endpointPrimeUnit_apply X B h p)
  have hmod : x.val.val ≡ p.val [MOD witnessLevel B] :=
    (ZMod.natCast_eq_natCast_iff' _ _ (witnessLevel B)).mp he
  have h840 := hmod.of_dvd (witness_dvd_level (by decide) hB)
  have H : x.val.val % 840 = p.val % 840 := h840
  have htype : TypeIIWitness B (x.val.val : ℤ) ↔ TypeIIWitness B (p.val : ℤ) := by
    apply typeII_residue_invariant
    have hzi : (p.val : ℤ) ≡ (x.val.val : ℤ) [ZMOD (witnessLevel B : ℤ)] := by
      exact_mod_cast hmod.symm
    exact Int.modEq_iff_dvd.mp hzi
  change F B prog x = primeAvoidance B prog p.val
  unfold F primeAvoidance avoidance
  rw [H]
  simp only [htype]

theorem endpointPrimeUnit_avg (X : ℝ) (B : ℕ) (h : (B : ℝ) ≤ X/2) (hB : 840 ≤ B)
    (prog : Bool) :
    avg (F B prog ∘ endpointPrimeUnit X B h) = primeMean X (primeAvoidance B prog) := by
  classical
  unfold avg integral primeMean weight
  simp only [Function.comp_apply, endpointPrimeUnit_F X B h hB, Fintype.card_coe, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort]
  ring

private theorem endpoint_avg_mono {A : Type*} [Fintype A] {g h : A → ℝ}
    (hgh : ∀ a, g a ≤ h a) : avg g ≤ avg h :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hgh a) (weight_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Take the upper and lower approximation through the sample separately;
the CRT average of either is within the sandwich gap of the target. -/
theorem finite_residue_sandwich_gap {B : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → G B) {T lo hi : G B → ℝ} {D ξ ε K : ℝ}
    (hε : 0 ≤ ε) (hpt : ∀ x, lo x ≤ T x ∧ T x ≤ hi x)
    (hgap : avg (fun x => hi x - lo x) ≤ ξ)
    (hlo : supportsCost B lo D) (hhi : supportsCost B hi D)
    (hnlo : fourierNorm B lo ≤ K * Real.exp (2*D))
    (hnhi : fourierNorm B hi ≤ K * Real.exp (2*D))
    (hmean : ∀ χ : GChar B, χ ≠ 1 → logConductor B χ ≤ D →
      ‖moment (weight : Ω → ℝ) (fun x => χ (f x).val)‖ ≤ ε) :
    |avg (T ∘ f) - avg T| ≤ ξ + K * Real.exp (2*D) * ε := by
  have hLo : avg lo ≤ avg T := endpoint_avg_mono fun x => (hpt x).1
  have hHi : avg T ≤ avg hi := endpoint_avg_mono fun x => (hpt x).2
  have hpLo : avg (lo ∘ f) ≤ avg (T ∘ f) := endpoint_avg_mono fun x => (hpt (f x)).1
  have hpHi : avg (T ∘ f) ≤ avg (hi ∘ f) := endpoint_avg_mono fun x => (hpt (f x)).2
  have heq : avg (fun x => hi x - lo x) = avg hi - avg lo := by
    unfold avg integral
    simp only [mul_sub,Finset.sum_sub_distrib]
  rw [heq] at hgap
  have hmlo := abs_le.mp ((finite_residue_mean_fourier_gap f lo hε hlo hmean).trans
    (mul_le_mul_of_nonneg_right hnlo hε))
  have hmhi := abs_le.mp ((finite_residue_mean_fourier_gap f hi hε hhi hmean).trans
    (mul_le_mul_of_nonneg_right hnhi hε))
  exact abs_le.mpr ⟨by linarith only [hgap, hHi, hpLo, hmlo.1],
    by linarith only [hgap,hLo,hpHi,hmhi.2]⟩

theorem endpoint_relative_of_abs_estimate {f g err : ℝ → ℝ}
    (hg : ∀ᶠ x in atTop, 0 < g x)
    (he : ∀ᶠ x in atTop, |f x - g x| ≤ err x)
    (hsmall : Tendsto (fun x => err x / g x) atTop (𝓝 0)) :
    relativeLimit f g := by
  unfold relativeLimit
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsmall
  filter_upwards [hg,he] with x hx hxe
  rw [Real.norm_eq_abs,show (1:ℝ) = g x / g x by field_simp,← sub_div,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right hxe hx.le

/-- Endpoint relative transfer, reduced to explicit uniform arithmetic
and asymptotic bounds. The hypothesis hchar controls only the advertised
conductor packet; no distributional assertion is assumed for the avoidance
indicator itself. -/
theorem endpoint_relative_from_prime_characters (ha : TwoSidedApproximation)
    (cut : ℝ → ℕ) (a ε ξ : ℝ → ℝ)
    (hB : ∀ᶠ X in atTop, 840 ≤ cut X)
    (hξ : ∀ᶠ X in atTop, 0 < ξ X ∧ ξ X < 1)
    (hε : ∀ᶠ X in atTop, 0 ≤ ε X)
    (hae : ∀ᶠ X in atTop, (cut X : ℝ) ≤ X/2)
    (hne : ∀ᶠ X in atTop, (intervalPrimes X false).Nonempty)
    (hchar : ∀ K > 0, ∀ᶠ X in atTop, ∀ h : (cut X : ℝ) ≤ X/2,
      ∀ χ : GChar (cut X), χ ≠ 1 →
      logConductor (cut X) χ ≤ K * a X →
      ‖moment weight (fun p : ↑(intervalPrimes X false) =>
        χ (endpointPrimeUnit X (cut X) h p).val)‖ ≤ ε X)
    (hbudget : ∀ᶠ X in atTop,
      logB (cut X) * (logB (cut X) + Real.log (1 / ξ X)) ≤ a X)
    (hpos : ∀ prog, ∀ᶠ X in atTop, 0 < avg (F (cut X) prog))
    (hsmall : ∀ K > 0, ∀ prog,
      Tendsto (fun X => (ξ X + K * Real.exp (2*(K*a X)) * ε X) /
        avg (F (cut X) prog)) atTop (𝓝 0)) :
    ∀ prog, relativeLimit
      (fun X => primeMean X (primeAvoidance (cut X) prog))
      (fun X => avg (F (cut X) prog)) := by
  obtain ⟨K,hK,hA⟩ := ha
  intro prog
  apply endpoint_relative_of_abs_estimate (hpos prog) _ (hsmall K hK prog)
  filter_upwards [hB,hξ,hε,hae,hne,hchar K hK,hbudget] with X hBX hξX hεX haX hnX hχX hbd
  obtain ⟨p,hp⟩ := hnX
  letI : Nonempty ↑(intervalPrimes X false) := ⟨⟨p,hp⟩⟩
  obtain ⟨D,lo,hi,_,hD,hpt,hgap,hlo,hhi,hnlo,hnhi⟩ :=
    hA (cut X) hBX prog (ξ X) hξX.1 hξX.2
  have hD' : D ≤ K * a X := hD.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbd hK.le)
  rw [← endpointPrimeUnit_avg X (cut X) haX hBX prog]
  apply (finite_residue_sandwich_gap (endpointPrimeUnit X (cut X) haX)
    hεX hpt hgap hlo hhi hnlo hnhi (fun χ hnc hχ => hχX haX χ hnc (hχ.trans hD'))).trans
  gcongr


/-- For a sufficiently small constant-scaled quarter budget, the normalized
error goes to zero: the approximation error is exponentially smaller than
the CRT density and the normalized prime error is still power-saving. -/
theorem endpoint_small_error_from_logs {L T μ a : ℝ → ℝ} {C K κ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hκ : 0 ≤ κ)
    (hL : Tendsto L atTop atTop) (hT : Tendsto T atTop atTop)
    (hquartic : ∀ᶠ X in atTop, (L X)^4 ≤ κ^4 * T X)
    (hbudget : ∀ᶠ X in atTop, 2*(K*a X) ≤ T X / 8)
    (hmass : ∀ᶠ X in atTop, Real.exp (-C*(L X)^3) ≤ μ X) :
    Tendsto (fun X =>
      (Real.exp (-2*C*(L X)^3) +
        K * Real.exp (2*(K*a X)) * Real.exp (-T X / 3)) / μ X) atTop (𝓝 0) := by
  have hnegL : Tendsto (fun X => -C*(L X)^3) atTop atBot := by
    have hp := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hL
    have H : Tendsto (fun X => -(C*(L X)^3)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop hC)
    convert H using 1 <;> ext X <;> ring
  have hnegT : Tendsto (fun X => -T X / 8) atTop atBot := by
    have hp := hT.const_mul_atTop (by norm_num : (0:ℝ) < 1/8)
    convert (tendsto_neg_atTop_atBot.comp hp) using 1 <;> ext X <;> simp only [Function.comp_apply] <;> ring
  have hconv : Tendsto (fun X => Real.exp (-C*(L X)^3) +
      K * Real.exp (-T X / 8)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp hnegL
    have h2 := (Real.tendsto_exp_atBot.comp hnegT).const_mul K
    simpa using h1.add h2
  apply squeeze_zero' _ _ hconv
  · filter_upwards [hmass] with X hX
    have hpos := (Real.exp_pos _).trans_le hX
    positivity
  · filter_upwards [hquartic,hbudget,hmass,hL.eventually_ge_atTop 1,
      hL.eventually_ge_atTop (12*C*κ^4),hT.eventually_ge_atTop 0]
      with X hq hb hm h1 hlarge htx
    have hl0 : 0 ≤ L X := by linarith only [h1]
    have hpos := (Real.exp_pos _).trans_le hm
    have hb₃ : C*(L X)^3 ≤ T X / 12 := by
      have hp := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hl0 3)
      by_cases hk0 : κ = 0
      · have hh : (L X)^4 ≤ 0 := by simpa [hk0] using hq
        have hh' : 0 < (L X)^4 := pow_pos (by linarith only [h1]) _
        linarith
      · have hk : 0 < κ^4 := pow_pos (lt_of_le_of_ne hκ (Ne.symm hk0)) _
        have hh : κ^4 * (12*(C*(L X)^3)) ≤ κ^4 * T X := by
          calc
            _ = (12*C*κ^4)*(L X)^3 := by ring
            _ ≤ L X * (L X)^3 := hp
            _ = (L X)^4 := by ring
            _ ≤ _ := hq
        exact (le_div_iff₀ (by norm_num : (0:ℝ) < 12)).mpr
          (by have h := le_of_mul_le_mul_left hh hk; linarith only [h])
    calc
      _ ≤ (Real.exp (-2*C*(L X)^3) +
          K * Real.exp (2*(K*a X)) * Real.exp (-T X / 3)) /
            Real.exp (-C*(L X)^3) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hm
      _ = Real.exp (-C*(L X)^3) +
          K * Real.exp (2*(K*a X) - T X/3 + C*(L X)^3) := by
        rw [add_div, ← Real.exp_sub]
        have he : K * Real.exp (2*(K*a X)) * Real.exp (-T X / 3) /
            Real.exp (-C*(L X)^3) =
            K * ((Real.exp (2*(K*a X)) * Real.exp (-T X / 3)) /
              Real.exp (-C*(L X)^3)) := by ring
        rw [he,← Real.exp_add, ← Real.exp_sub]
        congr 2 <;> ring
      _ ≤ _ := by
        gcongr
        linarith only [hb,hb₃,htx]

/-- Flooring the exponential cutoff preserves the needed quartic upper
bound and its logarithm still tends to infinity. -/
theorem quarter_cutoff_log_budget {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun X => logB (quarterCutoff X κ)) atTop atTop ∧
      ∀ᶠ X : ℝ in atTop, (logB (quarterCutoff X κ))^4 ≤ κ^4 * Real.log X := by
  let S (X : ℝ) := κ * (Real.log X)^(1/4 : ℝ)
  have hS : Tendsto S atTop atTop := by
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      Real.tendsto_log_atTop).const_mul_atTop hκ
  have hCut : Tendsto (fun X => quarterCutoff X κ) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp hS)
  constructor
  · exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hCut)
  · filter_upwards [hCut.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 0]
      with X hB hT
    have hb : (0:ℝ) < quarterCutoff X κ := by exact_mod_cast Nat.zero_lt_of_lt hB
    have he : (quarterCutoff X κ : ℝ) ≤ Real.exp (S X) := Nat.floor_le (Real.exp_pos _).le
    have hl : logB (quarterCutoff X κ) ≤ S X := by
      simpa only [logB, Real.log_exp] using Real.log_le_log hb he
    have hp : 0 ≤ logB (quarterCutoff X κ) :=
      Real.log_nonneg (by exact_mod_cast hB)
    calc
      _ ≤ (S X)^4 := pow_le_pow_left₀ hp hl 4
      _ = _ := by
        unfold S
        rw [mul_pow, ← Real.rpow_natCast (Real.log X ^ (1/4 : ℝ)) 4, ← Real.rpow_mul hT]
        norm_num

#print axioms endpoint_relative_from_prime_characters
#print axioms quarter_cutoff_log_budget
#print axioms endpoint_small_error_from_logs

end
end QuarterBarrier.Manuscript
