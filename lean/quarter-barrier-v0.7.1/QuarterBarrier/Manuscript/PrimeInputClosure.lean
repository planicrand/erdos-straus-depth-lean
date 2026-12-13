import QuarterBarrier.Manuscript.MassClosure
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Parity

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev wideLattice (B z : ℕ) := exponentLattice (1/64) (1/16) (1/12) B z

theorem wide_compatible_iff {B q z : ℕ} (hq : q ∈ selected B) (v : ℕ × ℕ × ℕ) :
    v ∈ wideCompatibleTriples B q z ↔
      v ∈ wideLattice B z ∧ 4*v.1*v.2.1 ∣ q*v.2.2+1 := by
  rcases v with ⟨a,t,s⟩
  unfold wideCompatibleTriples wideLattice exponentLattice
  simp only [Finset.mem_filter, independentTriple, witnessBox, hq, true_and]
  constructor
  · rintro ⟨hbox,⟨_,hs,ho,ha,ht,hat,b,_,h⟩,hcon⟩
    refine ⟨⟨hbox,hs,ho,ha,ht,hat,hcon⟩,b,?_⟩
    rw [h]
    ring
  · rintro ⟨⟨hbox,hs,ho,ha,ht,hat,hcon⟩,b,hb⟩
    have hs₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2).1
    have hb₀ : 0 < b := by
      by_contra! h
      have hz : b = 0 := by omega
      simp [hz] at hb
    refine ⟨hbox,⟨hs₀,hs,ho,ha,ht,hat,b,hb₀,?_⟩,hcon⟩
    rw [hb]
    ring

set_option maxHeartbeats 1200000 in
theorem wide_lattice_parameters {B z a t s : ℕ} (hB : 2 ≤ B)
    (hz : z.Coprime (outsideLevel B)) (h : (a,t,s) ∈ wideLattice B z) :
    0 < 4*a*t ∧ (4*a*t:ℝ) ≤ 4*(B:ℝ)^(1/6:ℝ) ∧ s.Coprime (4*a*t) := by
  have hB1 : (1:ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0:ℝ) < B := by linarith
  obtain ⟨hbox,hs,ho,ha,ht,hat,hcon⟩ := Finset.mem_filter.mp h
  obtain ⟨ha₀,_⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hbox).1
  obtain ⟨ht₀,_⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).1
  obtain ⟨hs₀,hsB⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2
  have hsq (q : ℕ) (hq : q ∈ selected B) : s < q := by
    have hlo := (Finset.mem_filter.mp hq).2.2.1
    have hr := Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num : (1/64:ℝ) < 3/4)
    exact_mod_cast hs.trans_lt (hr.trans_le hlo)
  have hsz := hz.coprime_dvd_right (small_dvd_outside hs₀ hsB hsq)
  obtain ⟨has,hts⟩ := primitive_lattice_coprime hsz hat hcon
  have h4 : s.Coprime 4 := by
    rw [show 4 = (2:ℕ)^2 by norm_num]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm).pow_right _
  refine ⟨by positivity,?_,(h4.mul_right has.symm).mul_right hts.symm⟩
  calc
    _ ≤ 4*((B:ℝ)^(1/12:ℝ))*((B:ℝ)^(1/12:ℝ)) := by
      have hb : (a:ℝ)*t ≤ ((B:ℝ)^(1/12:ℝ))*((B:ℝ)^(1/12:ℝ)) :=
        mul_le_mul ha.2 ht.2 (by positivity) (by positivity)
      linarith
    _ = 4*((B:ℝ)^(1/12:ℝ)*(B:ℝ)^(1/12:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hB0]; norm_num

theorem wide_fiber_eq_ap {B z a t s : ℕ}
    (h : (a,t,s) ∈ wideLattice B z) (hm : 0 < 4*a*t) (hc : s.Coprime (4*a*t)) :
    widePrimeFiberWeight B z (a,t,s) =
      narrowReciprocalAP B (4*a*t) (narrowAPResidue hc) := by
  unfold widePrimeFiberWeight narrowReciprocalAP
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [(wide_compatible_iff hq (a,t,s)).trans (and_iff_right h),
    div_mul_add_one_iff_narrowAP hm hc]

theorem wide_fiber_nonneg (B z : ℕ) (v : ℕ × ℕ × ℕ) : 0 ≤ widePrimeFiberWeight B z v := by
  unfold widePrimeFiberWeight
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

/-- The only remaining input for the original wide-family lemma: a uniform
reciprocal-prime lower bound on the actual selected interval, in reduced
progressions at moduli up to 4 B^(1/6). -/
def WideReciprocalAPInput : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ B : ℕ in atTop, ∀ (m r : ℕ),
    0 < m → (m:ℝ) ≤ 4*(B:ℝ)^(1/6:ℝ) → r.Coprime m →
      k*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r

theorem uniform_independent_mass_from_prime_AP
    (hAP : DirichletGRH → WideReciprocalAPInput) : UniformIndependentMass := by
  intro hGRH
  obtain ⟨k,hk,hAP⟩ := hAP hGRH
  obtain ⟨c,hc,hLat⟩ := exponent_lattice_harmonic_eventually
    (σ:=1/64) (μ:=1/16) (ν:=1/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₀,h₀⟩ := eventually_atTop.mp (hAP.and (hLat.and (eventually_ge_atTop (2:ℕ))))
  refine ⟨k*c,2,mul_pos hk hc,by norm_num,B₀,?_⟩
  intro B hB z hz
  obtain ⟨hprime,hcount,hB2⟩ := h₀ B hB
  refine ⟨?_,fun q hq => wide_local_upper hB2 hq⟩
  rw [wide_mass_double_count hB2]
  calc
    _ = k*(c*(logB B)^3) := by ring
    _ ≤ k*(∑ v ∈ wideLattice B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (hcount z) hk.le
    _ ≤ ∑ v ∈ wideLattice B z, widePrimeFiberWeight B z v := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      rintro ⟨a,t,s⟩ hv
      obtain ⟨hm,hbound,hred⟩ := wide_lattice_parameters hB2 hz hv
      rw [wide_fiber_eq_ap hv hm hred]
      exact hprime _ _ hm (by push_cast; exact hbound) (narrowAPResidue_coprime hred)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun v _ _ => wide_fiber_nonneg B z v)

#print axioms uniform_independent_mass_from_prime_AP
end
end QuarterBarrier.Manuscript
