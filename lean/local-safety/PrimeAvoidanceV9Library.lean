import PrimeAvoidanceV9Spec
import CRTNoncover.WeightedProductLLL

/-! Verified adapter between v9's flat bit cube and the finite CRT library.
The CRT-state and full encoder constructions remain separate interfaces. -/
namespace PrimeAvoidanceV9
open ESCDepthStretched
open scoped BigOperators
noncomputable section

private def flattenBits (n t : ℕ) : (Fin n → Fin t → Bool) ≃ Bits (Fin n × Fin t) where
  toFun b ij := b ij.1 ij.2
  invFun b i j := b (i,j)
  left_inv b := by rfl
  right_inv b := by funext ij; cases ij; rfl

private theorem eventMass_transport {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (P : Ξ → Prop) :
    CRTNoncover.eventMass (fun x => P (e x)) = CRTNoncover.eventMass P := by
  classical
  have h : (CRTNoncover.eventFinset (fun x => P (e x))).map e.toEmbedding =
      CRTNoncover.eventFinset P := by
    ext y
    simp only [Finset.mem_map, CRTNoncover.mem_eventFinset, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨x,hx,he⟩ => he ▸ hx, fun hy => ⟨e.symm y,by simpa using hy,e.apply_symm_apply y⟩⟩
  unfold CRTNoncover.eventMass CRTNoncover.uniformMass
  rw [Fintype.card_congr e, ← h, Finset.card_map]

private theorem mass_indicator {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    CRTNoncover.eventMass P = eventMass P := by
  classical
  unfold CRTNoncover.eventMass CRTNoncover.uniformMass CRTNoncover.eventFinset
    eventMass expect uniform
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

/-- The v9 LLL field follows from the library's finite product-space theorem.
No independence assumption is introduced: the v9 block dependency condition
is exactly dependence on the corresponding product coordinates. -/
theorem inflated_event_weighted_lll_from_library : InflatedEventWeightedLLL := by
  classical
  intro n t I supp bad u c β ell H hβ hell hell4 hgap hu hzero hdepends hinflate hload hH
  let e := flattenBits n t
  let x (R : ℕ) := c^(supp R).card * u R
  have hβ0 : 0 < β := by linarith
  have hβc : β < c := by
    have hh := Real.one_lt_exp_iff.mpr (show 0 < 2*ell by linarith)
    exact (by simpa using mul_lt_mul_of_pos_left hh hβ0 :
      β < β*Real.exp (2*ell)).trans_le hgap
  have hc : 0 < c := hβ0.trans hβc
  have hellc : 2*ell ≤ Real.log (c/β) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (div_pos hc hβ0)]
    apply (le_div_iff₀ hβ0).mpr
    simpa only [mul_comm] using hgap
  have hm (P : Bits (Fin n × Fin t) → Prop) :
      CRTNoncover.eventMass (fun b => P (e b)) = eventMass P :=
    (eventMass_transport e P).trans (mass_indicator P)
  have hxx (R : ℕ) (hR : R ∈ I) : 0 ≤ x R := mul_nonneg (pow_nonneg hc.le _) (hu R hR)
  have hz (R : ℕ) (hR : R ∈ I) (he : supp R = ∅) : x R = 0 := by
    simp [x,hzero R hR he]
  have hf (i : Fin n) : (∑ R ∈ I.filter (fun R => i ∈ supp R), x R) ≤ ell := by
    simpa only [Finset.sum_filter, x] using hload i
  have hinf (R : ℕ) (hR : R ∈ I) :
      CRTNoncover.eventMass (fun b => bad R (e b)) ≤ (β/c)^(supp R).card * x R := by
    rw [hm]
    change _ ≤ (β/c)^(supp R).card * (c^(supp R).card * u R)
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
    exact hinflate R hR
  have hd (R : ℕ) (hR : R ∈ I) :
      CRTNoncover.dependsOn (supp R : Set (Fin n)) (fun b => bad R (e b)) := by
    intro b b' hh
    apply hdepends R hR (e b) (e b')
    intro i hi j
    exact congrFun (hh i hi) j
  have hsurv := CRTNoncover.inflated_event_weighted_lll_on_product
    I (fun R b => bad R (e b)) supp x hβ0 hβc hell4 hellc hxx hz hf hH hinf hd
  rw [hm (fun b => ∀ i ∈ I, ¬ bad i b)] at hsurv
  -- Use the same indicator as the v9 statement, with the event for avoidance.
  have hv : expect uniform (avoidValue I bad) = eventMass (fun b => ∀ i ∈ I, ¬ bad i b) := by
    unfold expect eventMass
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : ∀ i ∈ I, ¬ bad i b <;> simp [avoidValue, hb]
  rwa [hv]

/-- Supply the proved LLL field; no constructor for the other two fields is asserted. -/
theorem libraries_with_verified_lll (descent : WeightedLocalSafetyDescent)
    (encoding : NestedCRTIntervalEncoding) : Libraries :=
  ⟨descent,encoding,inflated_event_weighted_lll_from_library⟩

#print axioms inflated_event_weighted_lll_from_library
#print axioms libraries_with_verified_lll

end
end PrimeAvoidanceV9
