import QuarterBarrier.Manuscript.PrimeInputClosure
import QuarterBarrier.Manuscript.AdditiveClosure

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section

theorem narrow_lattice_modulus_le {B z a t s : ℕ} {δ : ℝ} (hB : 2 ≤ B)
    (h : (a,t,s) ∈ narrowLattice δ B z) :
    0 < 4*a*t ∧ ((4*a*t:ℕ):ℝ) ≤ 4*(B:ℝ)^(2*δ) := by
  classical
  have hB0 : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  obtain ⟨hbox,_,_,ha,ht,_,_⟩ := Finset.mem_filter.mp h
  have ha₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp hbox).1).1
  have ht₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).1).1
  refine ⟨by positivity,?_⟩
  push_cast
  have hprod : (a:ℝ)*t ≤ ((B:ℝ)^δ)*((B:ℝ)^δ) :=
    mul_le_mul ha.2 ht.2 (by positivity) (by positivity)
  rw [← Real.rpow_add hB0,← two_mul] at hprod
  linarith

/-- A deliberately explicit analytic hypothesis without exceptional
exclusion, useful also under GRH. The unconditional paper obtains a
weaker prime estimate by removing moduli with one possible conductor. -/
def NarrowReciprocalLowerInput (δ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop, ∀ (m r : ℕ),
    0 < m → (m:ℝ) ≤ 4*(B:ℝ)^(2*δ) → r.Coprime m →
      η*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r

theorem narrow_lower_mass_from_uniform_AP {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hAP : NarrowReciprocalLowerInput δ) : NarrowLowerMass := by
  obtain ⟨η,hη,hAP⟩ := hAP
  obtain ⟨c,hc,hLat⟩ := exponent_lattice_harmonic_eventually
    (σ:=δ/10) (μ:=δ/2) (ν:=δ) (by positivity) (by linarith) (by linarith) (by linarith)
  obtain ⟨B₀,h₀⟩ := eventually_atTop.mp (hAP.and (hLat.and (eventually_ge_atTop (2:ℕ))))
  refine ⟨δ,η*c,hδ,hδ',mul_pos hη hc,B₀,?_⟩
  intro B hB z hz
  obtain ⟨hAP,hLat,hB2⟩ := h₀ B hB
  have hsum : c*(logB B)^3 ≤
      ∑ v ∈ narrowLattice δ B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹ := hLat z
  rw [narrow_mass_eq_lattice_ap hB2 hδ hδ' hz]
  calc
    _ = η*(c*(logB B)^3) := by ring
    _ ≤ η*(∑ v ∈ narrowLattice δ B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hsum hη.le
    _ ≤ _ := by
      rw [Finset.mul_sum,← Finset.sum_attach]
      apply Finset.sum_le_sum
      rintro ⟨⟨a,t,s⟩,hv⟩ _
      obtain ⟨hm,hbound⟩ := narrow_lattice_modulus_le hB2 hv
      have hred := narrow_lattice_reduced hB2 hδ' hz hv
      exact hAP _ _ hm hbound (narrowAPResidue_coprime hred)

def retainedNarrowLattice (δ : ℝ) (B z : ℕ) (exclude : Option ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  (narrowLattice δ B z).filter (fun v => ∀ ℓ ∈ exclude, ¬ ℓ ∣ 4*v.1*v.2.1)

theorem mem_retainedNarrowLattice {δ : ℝ} {B z : ℕ} {ex : Option ℕ} {v : ℕ × ℕ × ℕ} :
    v ∈ retainedNarrowLattice δ B z ex ↔
      v ∈ narrowLattice δ B z ∧ (∀ ℓ ∈ ex, ¬ ℓ ∣ 4*v.1*v.2.1) := by
  unfold retainedNarrowLattice
  exact Finset.mem_filter

/-- The unconditional route: a lower estimate may ignore a single odd
prime factor of an exceptional conductor. Precisely its two remaining
inputs are the AP estimate after exclusion and the lattice sum after
the same exclusion, uniformly in the exterior residue. -/
theorem narrow_lower_mass_from_exceptional_AP
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100) (excluded : ℕ → Option ℕ)
    (hAP : ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop, ∀ (m r : ℕ),
      0 < m → (m:ℝ) ≤ 4*(B:ℝ)^(2*δ) → r.Coprime m →
      (∀ ℓ ∈ excluded B, ¬ ℓ ∣ m) →
        η*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r)
    (hLat : ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, ∀ z : ℕ,
      c*(logB B)^3 ≤ ∑ v ∈ retainedNarrowLattice δ B z (excluded B),
        ((4*v.1*v.2.1).totient:ℝ)⁻¹) : NarrowLowerMass := by
  obtain ⟨η,hη,hAP⟩ := hAP
  obtain ⟨c,hc,hLat⟩ := hLat
  obtain ⟨B₀,h₀⟩ := eventually_atTop.mp (hAP.and (hLat.and (eventually_ge_atTop (2:ℕ))))
  refine ⟨δ,η*c,hδ,hδ',mul_pos hη hc,B₀,?_⟩
  intro B hB z hz
  obtain ⟨hAP,hLat,hB2⟩ := h₀ B hB
  let Good := retainedNarrowLattice δ B z (excluded B)
  let w := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
  rw [narrow_mass_double_count hB2 hδ (by linarith)]
  calc
    _ = η*(c*(logB B)^3) := by ring
    _ ≤ η*(∑ v ∈ Good, w v) := mul_le_mul_of_nonneg_left (hLat z) hη.le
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

theorem narrow_fourier_barriers_from_uniform_AP {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hAP : NarrowReciprocalLowerInput δ) :
    FourierObstruction ∧ AdditiveObstruction ∧ RelativeObstruction := by
  have h := narrow_lower_mass_from_uniform_AP hδ hδ' hAP
  exact ⟨fourier_obstruction_from_lower_mass h,additive_obstruction_from_lower_mass h,
    relative_obstruction_from_lower_mass h⟩


/-- Keeping the upper AP input and the purely arithmetic upper lattice
input separate makes clear neither is needed by the Fourier barriers. -/
theorem narrow_upper_sum_from_AP {δ : ℝ} {B z : ℕ} {U K : ℝ} (hB : 2 ≤ B)
    (hδ : 0 < δ) (hδ' : δ < 1/100) (hz : z.Coprime (outsideLevel B))
    (hK : 0 ≤ K)
    (hAP : ∀ m r : ℕ, 0 < m → (m:ℝ) ≤ 4*(B:ℝ)^(2*δ) → r.Coprime m →
      narrowReciprocalAP B m r ≤ K*((m.totient:ℝ)⁻¹))
    (hLat : (∑ v ∈ narrowLattice δ B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹) ≤ U) :
    (∑ q ∈ selected B, narrowProb δ B q z) ≤ K*U := by
  rw [narrow_mass_eq_lattice_ap hB hδ hδ' hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hLat hK)
  rw [Finset.mul_sum,← Finset.sum_attach (narrowLattice δ B z)
    (fun v => K*((4*v.1*v.2.1).totient:ℝ)⁻¹)]
  apply Finset.sum_le_sum
  rintro ⟨⟨a,t,s⟩,hv⟩ _
  obtain ⟨hm,hbound⟩ := narrow_lattice_modulus_le hB hv
  have hred := narrow_lattice_reduced hB hδ' hz hv
  exact hAP _ _ hm hbound (narrowAPResidue_coprime hred)

#print axioms narrow_upper_sum_from_AP
#print axioms narrow_lower_mass_from_uniform_AP
#print axioms narrow_lower_mass_from_exceptional_AP
#print axioms narrow_fourier_barriers_from_uniform_AP
end
end QuarterBarrier.Manuscript
