import QuarterBarrier.Manuscript.ExcludedPrimeClosure
import QuarterBarrier.Manuscript.LatticeSumClosure

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section

/-- The pair of prime-distribution estimates on the actual selected
interval. In the lower estimate a single possible odd prime may have
to be excluded from the AP modulus. No lattice bounds are assumed. -/
def NarrowPrimeEstimates : Prop :=
  ∃ δ η K : ℝ, 0 < δ ∧ δ < 1/100 ∧ 0 < η ∧ 0 < K ∧
  ∃ ex : ℕ → Option ℕ, (∀ B ℓ : ℕ, ℓ ∈ ex B → ℓ.Prime ∧ Odd ℓ) ∧
    ∀ᶠ B : ℕ in atTop, ∀ (m r : ℕ), 0 < m → (m:ℝ) ≤ 4*(B:ℝ)^(2*δ) →
      r.Coprime m →
      narrowReciprocalAP B m r ≤ K*((m.totient:ℝ)⁻¹) ∧
      ((∀ ℓ ∈ ex B, ¬ℓ ∣ m) → η*((m.totient:ℝ)⁻¹) ≤ narrowReciprocalAP B m r)

theorem unconditional_independent_mass_from_narrow_prime_estimates
    (h : NarrowPrimeEstimates) : UnconditionalIndependentMass := by
  obtain ⟨δ,η,K,hδ,hδ',hη,hK,ex,hex,hprime⟩ := h
  obtain ⟨c,hc,hlo⟩ := narrow_retained_harmonic_eventually hδ hδ' ex hex
  obtain ⟨C,hC,hup⟩ := narrow_lattice_totient_upper hδ hδ'
  apply unconditional_mass_from_cubic_sum
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp (hprime.and (hlo.and (hup.and (eventually_ge_atTop (2:ℕ)))))
  refine ⟨δ,η*c,K*C,hδ,hδ',mul_pos hη hc,mul_pos hK hC,B₀,?_⟩
  intro B hB z hz
  obtain ⟨hprime,hlo,hup,hB2⟩ := hB₀ B hB
  constructor
  · rw [narrow_mass_double_count hB2 hδ (by linarith)]
    let Good := retainedNarrowLattice δ B z (ex B)
    let w := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
    calc
      _ = η*(c*(logB B)^3) := by ring
      _ ≤ η*(∑ v ∈ Good,w v) := mul_le_mul_of_nonneg_left (hlo z hz) hη.le
      _ ≤ ∑ v ∈ Good,primeFiberWeight δ B z v := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        rintro ⟨a,t,s⟩ hG
        obtain ⟨hv,hx⟩ := mem_retainedNarrowLattice.mp hG
        obtain ⟨hm,hbound⟩ := narrow_lattice_modulus_le hB2 hv
        have hred := narrow_lattice_reduced hB2 hδ' hz hv
        rw [prime_fiber_weight_eq_ap hv hred]
        exact (hprime _ _ hm hbound (narrowAPResidue_coprime hred)).2 hx
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          have hv' := (mem_retainedNarrowLattice.mp hv).1
          classical
          exact (Finset.mem_filter.mp hv').1
        · intro v _ _
          unfold primeFiberWeight
          exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  · have hu := narrow_upper_sum_from_AP hB2 hδ hδ' hz hK.le
        (fun m r hm hr hcr => (hprime m r hm hr hcr).1) (hup z hz)
    exact hu.trans_eq (by ring)

theorem fourier_barriers_from_narrow_prime_estimates
    (h : NarrowPrimeEstimates) :
    FourierObstruction ∧ AdditiveObstruction ∧ RelativeObstruction := by
  have hm := unconditional_independent_mass_from_narrow_prime_estimates h
  exact ⟨fourier_obstruction_from_narrow_mass hm,
    additive_obstruction_from_narrow_mass hm,relative_obstruction_from_narrow_mass hm⟩

#print axioms unconditional_independent_mass_from_narrow_prime_estimates
#print axioms fourier_barriers_from_narrow_prime_estimates
end
end QuarterBarrier.Manuscript
