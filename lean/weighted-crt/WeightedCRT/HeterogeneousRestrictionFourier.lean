import WeightedCRT.DirectSwitching
import WeightedCRT.WeightedFourierConcentration
import TCSlib.BooleanAnalysis.LMN.RestrictionFourier

/-! Exact heterogeneous random-restriction second moment. Generalizes the
local-factor proof in the bundled RestrictionFourier module; no ordinary
LMN concentration theorem or parity lift is used. -/
namespace WeightedCRT.DirectFourier
open scoped BigOperators
open BooleanAnalysis SwitchingLemma RestrictionFourier
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ}

lemma sum_restrictionMass_prod (p : Fin n → ℝ) (h : Fin n → Option Bool → ℝ) :
    (∑ r : Restriction n, restrictionMass p r * ∏ i : Fin n, h i (r i)) =
      ∏ i : Fin n, ∑ v : Option Bool, localMass (p i) v * h i v := by
  calc
    _ = ∑ r : Restriction n, ∏ i : Fin n, localMass (p i) (r i) * h i (r i) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [restrictionMass, Finset.prod_mul_distrib]
    _ = _ := sum_restriction_prod (fun i v => localMass (p i) v * h i v)

lemma sum_localMass_factor_mul (p : Fin n → ℝ) (U V S : Finset (Fin n)) (i : Fin n) :
    (∑ v : Option Bool, localMass (p i) v * (localFactor U S i v * localFactor V S i v)) =
      if i ∈ S then p i else if i ∈ U ∧ i ∈ V then (1-p i)
        else if i ∈ U ∨ i ∈ V then 0 else 1 := by
  by_cases hiS : i ∈ S <;> by_cases hiU : i ∈ U <;> by_cases hiV : i ∈ V <;>
    simp [Fintype.sum_option, Fintype.sum_bool, localMass, localFactor, boolToSign, hiS, hiU, hiV] <;> ring

lemma prod_if_subset_heterogeneous (p : Fin n → ℝ) (S U : Finset (Fin n)) :
    (∏ i : Fin n, if i ∈ S then p i else if i ∈ U then (1-p i) else 1) = thinMass p U S := by
  classical
  unfold thinMass
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have h1 : (∏ i ∈ S, if i ∈ S then p i else if i ∈ U then (1-p i) else 1) = ∏ i ∈ S, p i := by
    exact Finset.prod_congr rfl (fun i hi => if_pos hi)
  have h2 : (∏ i ∈ Finset.univ \ S, if i ∈ S then p i else if i ∈ U then (1-p i) else 1) =
      ∏ i ∈ U \ S, (1-p i) := by
    have he : (Finset.univ \ S) ∩ U = U \ S := by ext i; simp [and_comm]
    rw [Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2), Finset.prod_ite_mem, he]
  rw [h1, h2, mul_comm]

/-- O'Donnell's restriction second-moment identity with coordinatewise p. -/
theorem heterogeneous_coeff_sq (p : Fin n → ℝ) (f : BooleanFunc n)
    (S : Finset (Fin n)) :
    ∑ ρ : Restriction n,
        restrictionMass p ρ * fourierCoeff (restrictBF f ρ) S ^ 2
      = ∑ U : Finset (Fin n),
          (if S ⊆ U
            then thinMass p U S * fourierCoeff f U ^ 2
            else 0) := by
  have hinner : ∀ U V : Finset (Fin n),
      (∑ ρ : Restriction n, restrictionMass p ρ *
        ((if U ∩ ρ.freeVars = S then signProd ρ (U \ ρ.freeVars) else 0)
          * (if V ∩ ρ.freeVars = S then signProd ρ (V \ ρ.freeVars) else 0)))
      = if U = V ∧ S ⊆ U
          then thinMass p U S else 0 := by
    intro U V
    by_cases hSU : S ⊆ U
    · by_cases hSV : S ⊆ V
      · rw [Finset.sum_congr rfl fun ρ _ => by
          rw [indicator_signProd_eq_prod U S hSU ρ,
            indicator_signProd_eq_prod V S hSV ρ, ← Finset.prod_mul_distrib]]
        rw [sum_restrictionMass_prod p (fun i v => localFactor U S i v * localFactor V S i v)]
        rw [Finset.prod_congr rfl fun i _ =>
          sum_localMass_factor_mul p U V S i]
        by_cases hUV : U = V
        · subst hUV
          rw [if_pos ⟨rfl, hSU⟩]
          have hcong : ∀ i : Fin n,
              (if i ∈ S then p i
                else if i ∈ U ∧ i ∈ U then (1 - p i)
                else if i ∈ U ∨ i ∈ U then 0 else 1)
              = if i ∈ S then p i else if i ∈ U then (1 - p i) else 1 := by
            intro i
            by_cases hiS : i ∈ S <;> by_cases hiU : i ∈ U <;>
              simp [hiS, hiU]
          rw [Finset.prod_congr rfl fun i _ => hcong i]
          exact prod_if_subset_heterogeneous p S U
        · rw [if_neg (fun h => hUV h.1)]
          have hex : ∃ i : Fin n, (i ∈ U ∧ i ∉ V) ∨ (i ∈ V ∧ i ∉ U) := by
            by_contra hall
            push_neg at hall
            apply hUV
            ext i
            have := hall i
            tauto
          obtain ⟨i₀, hi₀⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rcases hi₀ with ⟨hU, hV⟩ | ⟨hV, hU⟩
          · have hiS : i₀ ∉ S := fun h => hV (hSV h)
            simp [hiS, hU, hV]
          · have hiS : i₀ ∉ S := fun h => hU (hSU h)
            simp [hiS, hU, hV]
      · have hzero : ∀ ρ : Restriction n,
            (if V ∩ ρ.freeVars = S then signProd ρ (V \ ρ.freeVars) else 0)
              = 0 := by
          intro ρ
          rw [if_neg]
          intro h
          exact hSV (h ▸ Finset.inter_subset_left)
        rw [Finset.sum_congr rfl fun ρ _ => by rw [hzero ρ, mul_zero, mul_zero]]
        rw [Finset.sum_const_zero]
        rw [if_neg (by rintro ⟨rfl, hs⟩; exact hSV hs)]
    · have hzero : ∀ ρ : Restriction n,
          (if U ∩ ρ.freeVars = S then signProd ρ (U \ ρ.freeVars) else 0)
            = 0 := by
        intro ρ
        rw [if_neg]
        intro h
        exact hSU (h ▸ Finset.inter_subset_left)
      rw [Finset.sum_congr rfl fun ρ _ => by rw [hzero ρ, zero_mul, mul_zero]]
      rw [Finset.sum_const_zero]
      rw [if_neg (fun h => hSU h.2)]
  calc ∑ ρ : Restriction n,
        restrictionMass p ρ * fourierCoeff (restrictBF f ρ) S ^ 2
      = ∑ ρ : Restriction n, ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
          fourierCoeff f U * fourierCoeff f V *
            (restrictionMass p ρ *
              ((if U ∩ ρ.freeVars = S then signProd ρ (U \ ρ.freeVars) else 0)
                * (if V ∩ ρ.freeVars = S
                    then signProd ρ (V \ ρ.freeVars) else 0))) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [pow_two, fourierCoeff_restrictBF, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        split_ifs <;> ring
    _ = ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
          fourierCoeff f U * fourierCoeff f V *
            ∑ ρ : Restriction n, restrictionMass p ρ *
              ((if U ∩ ρ.freeVars = S then signProd ρ (U \ ρ.freeVars) else 0)
                * (if V ∩ ρ.freeVars = S
                    then signProd ρ (V \ ρ.freeVars) else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
          fourierCoeff f U * fourierCoeff f V *
            (if U = V ∧ S ⊆ U
              then thinMass p U S else 0) := by
        exact Finset.sum_congr rfl fun U _ =>
          Finset.sum_congr rfl fun V _ => by rw [hinner U V]
    _ = ∑ U : Finset (Fin n),
          (if S ⊆ U
            then thinMass p U S * fourierCoeff f U ^ 2
            else 0) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hSU : S ⊆ U
        · rw [if_pos hSU]
          rw [Finset.sum_eq_single U]
          · rw [if_pos ⟨rfl, hSU⟩]
            ring
          · intro V _ hVU
            rw [if_neg (fun h => hVU h.1.symm), mul_zero]
          · intro h
            exact absurd (Finset.mem_univ U) h
        · rw [if_neg hSU]
          rw [Finset.sum_congr rfl fun V _ => by
            rw [if_neg (fun h => hSU h.2), mul_zero]]
          exact Finset.sum_const_zero


end
end WeightedCRT.DirectFourier
