import V14RankinTail

/-! Elementary harmonic majorants and smooth tail reduction. All constants
are intentionally generous because their powers of log y or log T0 are harmless. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open ESCDensityK7 PrimeCongruenceAvoidanceV8
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

theorem roughPart_pos (y R : ℕ) : 0 < roughPart y R := by
  unfold roughPart
  exact Finset.prod_pos (fun q hq => pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _)

theorem smallPart_mul_roughPart (y R : ℕ) (hR : R ≠ 0) :
    smallPart y R * roughPart y R = R := by
  classical
  unfold smallPart roughPart
  have hd : Disjoint (R.primeFactors.filter (fun q => q ≤ y))
      (R.primeFactors.filter (fun q => y < q)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hp').2
  have hu : R.primeFactors.filter (fun q => q ≤ y) ∪
      R.primeFactors.filter (fun q => y < q) = R.primeFactors := by
    ext p
    simp only [Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      by_cases hp : p ≤ y
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨h,by omega⟩
  rw [← Finset.prod_union hd,hu,← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hR

theorem roughPart_dvd (y R : ℕ) (hR : R ≠ 0) : roughPart y R ∣ R := by
  exact ⟨smallPart y R, by rw [mul_comm,smallPart_mul_roughPart y R hR]⟩

/-- All fixed powers of the divisor function have polylogarithmic harmonic
mass. This avoids proving a separate mean theorem for each high power. -/
theorem divisor_power_harmonic (m T : ℕ) (hT : 2 ≤ T) :
    (∑ n ∈ Finset.Ioc 0 T, (n.divisors.card:ℝ)^m/(n:ℝ)) ≤
      (Real.exp 6*(1+Real.log (T:ℝ)))^(eulerExponent m) := by
  let M := Nat.lcmUpto T
  have hM : M ≠ 0 := Nat.lcmUpto_ne_zero T
  have hsub : Finset.Ioc 0 T ⊆ M.divisors := by
    intro n hn
    obtain ⟨hn0,hnT⟩ := Finset.mem_Ioc.mp hn
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hM⟩
    unfold M Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,hnT⟩)
  have hp : M.primeFactors ⊆ T.primesLE := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hfact : M.factorization p ≠ 0 := by
      simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
    change (Nat.lcmUpto T).factorization p ≠ 0 at hfact
    rw [Nat.factorization_lcmUpto T hpr] at hfact
    have hd := Nat.pow_log_le_self p (by omega : T ≠ 0)
    have hpn : p ≤ p ^ Nat.log p T := by
      simpa using (Nat.pow_le_pow_right hpr.pos (show 1 ≤ Nat.log p T by omega))
    exact Nat.mem_primesLE.mpr ⟨hpn.trans hd,hpr⟩
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 T, eulerWeight m n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 := (Finset.mem_Ioc.mp hn).1
      have hnr : (0:ℝ)<n := by exact_mod_cast hn0
      have hφ : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn0
      have ht : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have hpow : (1:ℝ) ≤ 2^n.primeFactors.card := one_le_pow₀ (by norm_num)
      unfold eulerWeight
      calc
        _ ≤ (n.divisors.card:ℝ)^m/(n.totient:ℝ) := by
          exact div_le_div_of_nonneg_left (by positivity) hφ ht
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hφ.le
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (show 0 ≤ (n.divisors.card:ℝ)^m by positivity)
    _ ≤ ∑ n ∈ M.divisors,eulerWeight m n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => eulerWeight_nonneg _ _)
    _ ≤ _ := divisor_euler_bound m M T hM hT hp

/-- Bound the harmonic mass of integers whose small part is large, by the
Rankin tail on divisors of the fixed modulus. -/
theorem large_smallPart_harmonic (B y : ℕ) (S u : ℝ) (hB : 1 ≤ B)
    (hS : 0 < S) (hy : 2 ≤ y) (hu : 0 ≤ u) (hu2 : u ≤ 1/2)
    (hcost : u*Real.log (y:ℝ) ≤ 1) :
    (∑ R ∈ (Finset.Icc 2 B).filter (fun R => S < (smallPart y R:ℝ)), (R:ℝ)⁻¹) ≤
      (1+Real.log (B:ℝ))* (S^(-u)*(Real.exp 6*(1+Real.log (y:ℝ)))^12) := by
  classical
  let I := (Finset.Icc 2 B).filter (fun R => S < (smallPart y R:ℝ))
  let M := fixedMod B y
  let D := M.divisors.filter (fun s : ℕ => S < (s:ℝ))
  have hM : M ≠ 0 := (smallPart_pos y _).ne'
  have hmem (R : ℕ) (hR : R ∈ I) : smallPart y R ∈ D := by
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨smallPart_dvd_fixedMod hr,hM⟩,hs⟩
  have hgroup : (∑ R ∈ I,(R:ℝ)⁻¹) =
      ∑ s ∈ D, ∑ R ∈ I, if smallPart y R = s then (R:ℝ)⁻¹ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro R hR
    rw [Finset.sum_eq_single (smallPart y R)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro hs; exact (hs (hmem R hR)).elim
  have hlocal (s : ℕ) (hs : s ∈ D) :
      (∑ R ∈ I, if smallPart y R = s then (R:ℝ)⁻¹ else 0) ≤
        (s:ℝ)⁻¹*(1+Real.log (B:ℝ)) := by
    let J := I.filter (fun R => smallPart y R = s)
    have hs0 : 0 < s := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hs).1
    have hprod (R : ℕ) (hR : R ∈ J) : s*roughPart y R = R := by
      obtain ⟨hRI,hRs⟩ := Finset.mem_filter.mp hR
      have hr := Finset.mem_Icc.mp (Finset.mem_filter.mp hRI).1
      rw [← hRs,smallPart_mul_roughPart y R (by omega)]
    have hRpos (R : ℕ) (hR : R ∈ J) : 0 < R := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).1
      omega
    have hinj : Set.InjOn (roughPart y) ↑J := by
      intro R hR V hV he
      have h1 := hprod R hR
      have h2 := hprod V hV
      rw [he,h2] at h1
      exact h1.symm
    have hsub : J.image (roughPart y) ⊆ Finset.Ioc 0 B := by
      intro n hn
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hn
      have hRB := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).2
      exact Finset.mem_Ioc.mpr ⟨roughPart_pos y R,(Nat.le_of_dvd (hRpos R hR) (roughPart_dvd y R (hRpos R hR).ne')).trans hRB⟩
    rw [← Finset.sum_filter]
    change (∑ R ∈ J,(R:ℝ)⁻¹) ≤ _
    calc
      _ = ∑ R ∈ J,(s:ℝ)⁻¹*(roughPart y R:ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro R hR
        have he : (R:ℝ) = (s:ℝ)*(roughPart y R:ℝ) := by exact_mod_cast (hprod R hR).symm
        rw [he,mul_inv]
      _ = (s:ℝ)⁻¹*∑ n ∈ J.image (roughPart y),(n:ℝ)⁻¹ := by
        rw [Finset.mul_sum,Finset.sum_image hinj]
      _ ≤ (s:ℝ)⁻¹*∑ n ∈ Finset.Ioc 0 B,(n:ℝ)⁻¹ := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_sum_le B) (by positivity)
  rw [hgroup]
  calc
    _ ≤ ∑ s ∈ D,(s:ℝ)⁻¹*(1+Real.log (B:ℝ)) := Finset.sum_le_sum hlocal
    _ = (1+Real.log (B:ℝ))*∑ s ∈ D,(s:ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (smooth_reciprocal_tail B y S u hS hy hu hu2 hcost)
      (by linarith [Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)])

end
end PrimeAvoidanceV11
