import ESCDensityK7
import GeneralCRTIntegration

/-! Conditional interface to Nair–Tenenbaum, followed by a finite Abel
summation proof, the ES density reduction, and the v8 counting theorem.
The analytic shifted mean is an explicit theorem argument, not an axiom.
See SHIFTED_DENSITY_README.md for its classical derivation and provenance.
The Rankin entry point discharges the analytic input. -/
namespace ESCDensityShifted
open scoped BigOperators
open ESCDepthMain PrimeCongruenceAvoidanceV8 ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def weightAt (c : ℝ) (n : ℕ) : ℝ :=
  c^n.primeFactors.card * (n:ℝ) / (n.totient:ℝ)

def shifted (c : ℝ) (m : ℕ) : ℝ :=
  weightAt c (4*m-1) * (tau 3 m:ℝ)

theorem shifted_nonneg (c : ℝ) (hc : 0 ≤ c) (m : ℕ) : 0 ≤ shifted c m := by
  unfold shifted weightAt
  positivity

/-- The ordinary (unweighted) Nair–Tenenbaum consequence, with the constant
allowed to depend on c. It is independent of GRH and of the ES conjecture. -/
def ShiftedMeanBound (c : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, 1 ≤ T →
    (∑ m ∈ Finset.Ioc 0 T, shifted c m) ≤
      D * (T:ℝ) * (1+Real.log (T:ℝ))^(c+1)

/-- It suffices to have the analytic input for 2<c≤3. -/
def ShiftedMeanInput : Prop := ∀ c : ℝ, 2 < c → c ≤ 3 → ShiftedMeanBound c

private def plainPrefix (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, a (i+1)

private theorem prefix_eq (a : ℕ → ℝ) (N : ℕ) :
    plainPrefix a N = ∑ m ∈ Finset.Ioc 0 N, a m := by
  classical
  have he : (Finset.range N).image (fun i : ℕ => i+1) = Finset.Ioc 0 N := by
    ext m
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hm
      exact ⟨m-1, by omega, by omega⟩
  rw [← he, Finset.sum_image]
  · rfl
  · intro x _ y _ h
    change x + 1 = y + 1 at h
    exact Nat.add_right_cancel h

private theorem prefix_succ (a : ℕ → ℝ) (n : ℕ) :
    plainPrefix a (n+1) = plainPrefix a n + a (n+1) := by
  unfold plainPrefix
  rw [Finset.sum_range_succ]

private def weightedPrefix (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  plainPrefix (fun m => a m/(m:ℝ)) N

private theorem weightedPrefix_succ (a : ℕ → ℝ) (n : ℕ) :
    weightedPrefix a (n+1) = weightedPrefix a n + a (n+1)/((n:ℝ)+1) := by
  unfold weightedPrefix
  rw [prefix_succ]
  push_cast <;> rfl

/-- Finite summation by parts with a uniform linear plainPrefix bound. No
asymptotic or analytic theorem is assumed in this lemma. -/
private theorem abel_aux (a : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (N : ℕ)
    (hA : ∀ n ≤ N, plainPrefix a n ≤ D*(n:ℝ)) :
    weightedPrefix a N - plainPrefix a N/((N:ℝ)+1) ≤
      D*weightedPrefix (fun _ => 1) N := by
  induction N with
  | zero => simp [weightedPrefix,plainPrefix]
  | succ n ih =>
    have hprev := ih (fun j hj => hA j (by omega))
    have hpos : 0 < (n:ℝ)+1 := by positivity
    have hpos2 : 0 < (n:ℝ)+2 := by positivity
    have htop := hA (n+1) (by omega)
    push_cast at htop
    have htop' : plainPrefix a (n+1)/((n:ℝ)+1) ≤ D :=
      (div_le_iff₀ hpos).2 (by simpa [mul_comm] using htop)
    have hdelta : plainPrefix a (n+1)/((n:ℝ)+1)/((n:ℝ)+2) ≤ D/((n:ℝ)+1) := by
      exact (div_le_div_of_nonneg_right htop' hpos2.le).trans
        (div_le_div_of_nonneg_left hD hpos (by linarith))
    have he : weightedPrefix a (n+1)-plainPrefix a (n+1)/((n:ℝ)+2) =
        (weightedPrefix a n-plainPrefix a n/((n:ℝ)+1)) +
          plainPrefix a (n+1)/((n:ℝ)+1)/((n:ℝ)+2) := by
      rw [weightedPrefix_succ, prefix_succ]
      field_simp [hpos.ne',hpos2.ne'] <;> ring
    change weightedPrefix a (n+1)-plainPrefix a (n+1)/(((n.succ:ℕ):ℝ) + 1) ≤
      D*weightedPrefix (fun _ => 1) (n+1)
    push_cast
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring,he,weightedPrefix_succ]
    rw [mul_add,mul_one_div]
    linarith

/-- The factor 2 avoids endpoint corrections to the harmonic sum. -/
theorem harmonic_of_linear_prefix (a : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (B : ℕ)
    (hB : 1 ≤ B)
    (hA : ∀ n ≤ B, (∑ m ∈ Finset.Ioc 0 n, a m) ≤ D*(n:ℝ)) :
    (∑ m ∈ Finset.Ioc 0 B, a m/(m:ℝ)) ≤
      2*D*(1+Real.log (B:ℝ)) := by
  have hp : ∀ n ≤ B, plainPrefix a n ≤ D*(n:ℝ) := by
    intro n hn
    rw [prefix_eq]
    exact hA n hn
  have hab := abel_aux a D hD B hp
  have hB0 : 0 < (B:ℝ)+1 := by positivity
  have htop : plainPrefix a B/((B:ℝ)+1) ≤ D := by
    apply (div_le_iff₀ hB0).2
    have h := hp B le_rfl
    linarith
  have hh : weightedPrefix (fun _ => 1) B ≤ 1+Real.log (B:ℝ) := by
    unfold weightedPrefix
    rw [prefix_eq]
    simpa [ESCDensityK7.harm,one_div] using harmonic_sum_le B
  have hlog : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hmul := mul_le_mul_of_nonneg_left hh hD
  have htail : D ≤ D*(1+Real.log (B:ℝ)) := by nlinarith [mul_nonneg hD hlog]
  have hW : weightedPrefix a B ≤ 2*D*(1+Real.log (B:ℝ)) := by
    linarith
  simpa only [weightedPrefix,prefix_eq] using hW

/-- Abel transfer: c+1 in the shifted ordinary mean becomes c+2 in its
harmonic mean. The proof uses only the explicit shifted-mean input. -/
theorem shifted_harmonic (c : ℝ) (hc : 2 < c) (hmean : ShiftedMeanBound c) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : ℕ, 1 ≤ B →
      (∑ m ∈ Finset.Ioc 0 B, shifted c m/(m:ℝ)) ≤
        D*(1+Real.log (B:ℝ))^(c+2) := by
  obtain ⟨D,hD,hmean⟩ := hmean
  refine ⟨2*D,by positivity,?_⟩
  intro B hB
  let L := 1+Real.log (B:ℝ)
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hB)]
  have hL0 : 0 < L := by linarith
  have hDL : 0 ≤ D*L^(c+1) := by positivity
  have hA : ∀ n ≤ B, (∑ m ∈ Finset.Ioc 0 n, shifted c m) ≤
      (D*L^(c+1))*(n:ℝ) := by
    intro n hn
    by_cases hz : n = 0
    · subst n; simp
    have hn1 : 1 ≤ n := by omega
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_log hnR (show (n:ℝ) ≤ B by exact_mod_cast hn)
    have hlog0 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
    have hpow : (1+Real.log (n:ℝ))^(c+1) ≤ L^(c+1) :=
      Real.rpow_le_rpow (by linarith) (by dsimp [L]; linarith) (by linarith)
    calc
      _ ≤ D*(n:ℝ)*(1+Real.log (n:ℝ))^(c+1) := hmean n hn1
      _ ≤ D*(n:ℝ)*L^(c+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have h := harmonic_of_linear_prefix (shifted c) (D*L^(c+1)) hDL B hB hA
  change _ ≤ 2*D*L^(c+2)
  calc
    _ ≤ 2*(D*L^(c+1))*L := h
    _ = 2*D*L^(c+2) := by
      rw [show c+2=c+1+1 by ring, Real.rpow_add hL0 (c+1) 1, Real.rpow_one]
      ring

/-- The shift m=(R+1)/4 is injective on witness moduli. We retain the
original family and do not replace the ES problem by a smaller family. -/
theorem density_le_shifted_harmonic (c : ℝ) (hc : 2 < c) (B : ℕ) :
    density esFamily c B ≤ ∑ m ∈ Finset.Ioc 0 B, shifted c m/(m:ℝ) := by
  classical
  let S := ESCDepthStretched.witnessModuli B
  let g (R : ℕ) := (R+1)/4
  have hS : S ⊆ Finset.Icc 2 B := by
    intro R hR
    have hr := ESCDepthStretched.density_modulus_mem B R hR
    exact Finset.mem_Icc.mpr ⟨by omega,hr.2.1⟩
  have hzero (R : ℕ) (hR : R ∉ S) (hRB : R ∈ Finset.Icc 2 B) : esFamily R = ∅ := by
    have h4 : R % 4 ≠ 3 := by
      intro hh
      apply hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hRB).2; omega),hh⟩
    have he : ESCDepthStretched.witnessClasses R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact h4 (Finset.mem_filter.mp hr).2.1
    simp [esFamily,he]
  have hsum : density esFamily c B = ∑ R ∈ S,
      c^R.primeFactors.card * ((esFamily R).card:ℝ)/(R.totient:ℝ) := by
    unfold density
    symm
    apply Finset.sum_subset hS
    intro R hRB hR
    rw [hzero R hR hRB]
    simp
  have hgmem (R : ℕ) (hR : R ∈ S) : g R ∈ Finset.Ioc 0 B := by
    have hr := ESCDepthStretched.density_modulus_mem B R hR
    apply Finset.mem_Ioc.mpr
    dsimp [g]; omega
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro a ha b hb he
    have ha' := ESCDepthStretched.density_modulus_mem B a ha
    have hb' := ESCDepthStretched.density_modulus_mem B b hb
    dsimp [g] at he
    omega
  have hsub : S.image g ⊆ Finset.Ioc 0 B := by
    intro n hn
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hn
    exact hgmem R hR
  rw [hsum]
  calc
    _ ≤ ∑ R ∈ S, shifted c (g R)/(g R:ℝ) := by
      apply Finset.sum_le_sum
      intro R hR
      have hr := ESCDepthStretched.density_modulus_mem B R hR
      have hg := (Finset.mem_Ioc.mp (hgmem R hR)).1
      have hle : g R ≤ R := by dsimp [g]; omega
      have hshift : 4*g R-1=R := by dsimp [g]; omega
      have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast hr.1.ne'
      have hφ : (R.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr.1).ne'
      have hcard0 : (esFamily R).card ≤ (ESCDepthStretched.witnessClasses R).card := by
        unfold esFamily
        exact Finset.card_image_le
      have hcard : (esFamily R).card ≤ tau 3 (g R) := hcard0.trans (witness_card_tau_three R)
      have hcard' : ((esFamily R).card:ℝ) ≤ tau 3 (g R) := by exact_mod_cast hcard
      have hc0 : 0 ≤ c := by linarith
      calc
        _ ≤ c^R.primeFactors.card * (tau 3 (g R):ℝ)/(R.totient:ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hcard' (by positivity)
        _ = shifted c (g R)/(R:ℝ) := by
          unfold shifted weightAt
          rw [hshift]
          field_simp [hR0,hφ] <;> ring
        _ ≤ shifted c (g R)/(g R:ℝ) :=
          div_le_div_of_nonneg_left (shifted_nonneg c hc0 _) (by exact_mod_cast hg) (by exact_mod_cast hle)
    _ = ∑ m ∈ S.image g, shifted c m/(m:ℝ) := (Finset.sum_image (f := fun m : ℕ => shifted c m/(m:ℝ)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
      div_nonneg (shifted_nonneg c (by linarith) n) (by positivity))

/-- The density exponent is c+2, rather than 7. -/
theorem es_density_shifted (c : ℝ) (hc : 2 < c) (hmean : ShiftedMeanBound c) :
    DensityBound esFamily c (c+2) := by
  obtain ⟨D,hD,harmonic⟩ := shifted_harmonic c hc hmean
  exact ⟨D,hD,fun B hB => (density_le_shifted_harmonic c hc B).trans (harmonic B (by omega))⟩

/-- Any fixed epsilon>0 (at most 1) gives K=4+epsilon and alpha<1/(7+epsilon). -/
theorem es_counting_K4_add (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (ε α : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α)
    (hα' : α < 1/(7+ε)) : CountingConclusion esFamily (4+ε) α := by
  let c := 2+ε
  have hc : 2 < c := by dsimp [c]; linarith
  have hc3 : c ≤ 3 := by dsimp [c]; linarith
  have hden : DensityBound esFamily c (4+ε) := by
    have h := es_density_shifted c hc (hmean c hc hc3)
    simpa only [show c+2=4+ε by dsimp [c]; ring] using h
  have ha : α < 1/(max (4+ε) 2+3) := by
    rw [max_eq_left (by linarith : (2:ℝ) ≤ 4+ε),show 4+ε+3=7+ε by ring]
    exact hα'
  exact GeneralCRTProof.prime_congruence_avoidance_full esFamily c (4+ε) α
    hGRH hc (by linarith) hα ha es_barrier hden

/-- Choose epsilon after alpha. This proves the open range alpha<1/7,
not the endpoint alpha=1/7. The analytic input is still explicit. -/
theorem es_counting_below_one_seventh (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(7+ε) ∧
      CountingConclusion esFamily (4+ε) α := by
  let ε := (1-7*α)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 := by dsimp [ε]; linarith
  have ha1 : α ≤ 1 := by linarith
  have hprod : α*ε ≤ ε := by
    simpa using mul_le_mul_of_nonneg_right ha1 he.le
  have ha : α < 1/(7+ε) := by
    apply (lt_div_iff₀ (show 0 < 7+ε by linarith)).2
    have hh : 7*α+ε < 1 := by dsimp [ε]; linarith
    nlinarith only [hprod,hh]
  exact ⟨ε,he,he1,ha,es_counting_K4_add hGRH hmean ε α he he1 hα ha⟩

/-- Explicit original ES count. The exponent in the count is (6+epsilon)alpha. -/
theorem es_stretched_counting_one_seventh (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ α < 1/(7+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((6+ε)*α)) ≤ (esGoodPrimes α X).card := by
  obtain ⟨ε,he,_,ha,h⟩ := es_counting_below_one_seventh hGRH hmean α hα hα'
  refine ⟨ε,he,ha,?_⟩
  unfold CountingConclusion at h
  simpa only [show (4+ε)+2=6+ε by ring,es_goodPrimes_eq] using h

/-- Type II avoidance in the prime class 1 mod 840. -/
def esGoodPrimesMod840 (α : ℝ) (X : ℕ) : Finset ℕ :=
  (esGoodPrimes α X).filter (fun p => p % 840 = 1)

private theorem goodPrimesOn_es_mod840 (α : ℝ) (X : ℕ) :
    goodPrimesOn (fun p => p % 840 = 1) esFamily (ESCBudgetGrowth.bound α X) X =
      esGoodPrimesMod840 α X := by
  ext p
  simp only [goodPrimesOn, esGoodPrimesMod840, Finset.mem_filter, es_goodPrimes_eq]

/-- Any fixed epsilon>0 (at most 1) gives K=4+epsilon and alpha<1/(7+epsilon). -/
theorem es_counting_K4_add_mod840 (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (ε α : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α)
    (hα' : α < 1/(7+ε)) : CountingConclusionOn (fun p => p % 840 = 1) esFamily (4+ε) α := by
  let c := 2+ε
  have hc : 2 < c := by dsimp [c]; linarith
  have hc3 : c ≤ 3 := by dsimp [c]; linarith
  have hden : DensityBound esFamily c (4+ε) := by
    have h := es_density_shifted c hc (hmean c hc hc3)
    simpa only [show c+2=4+ε by dsimp [c]; ring] using h
  have ha : α < 1/(max (4+ε) 2+3) := by
    rw [max_eq_left (by linarith : (2:ℝ) ≤ 4+ε),show 4+ε+3=7+ε by ring]
    exact hα'
  exact GeneralCRTProof.prime_congruence_avoidance_full_mod840 esFamily c (4+ε) α
    hGRH hc (by linarith) hα ha es_barrier hden

/-- Choose epsilon after alpha. This proves the open range alpha<1/7,
not the endpoint alpha=1/7. The analytic input is still explicit. -/
theorem es_counting_below_one_seventh_mod840 (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(7+ε) ∧
      CountingConclusionOn (fun p => p % 840 = 1) esFamily (4+ε) α := by
  let ε := (1-7*α)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 := by dsimp [ε]; linarith
  have ha1 : α ≤ 1 := by linarith
  have hprod : α*ε ≤ ε := by
    simpa using mul_le_mul_of_nonneg_right ha1 he.le
  have ha : α < 1/(7+ε) := by
    apply (lt_div_iff₀ (show 0 < 7+ε by linarith)).2
    have hh : 7*α+ε < 1 := by dsimp [ε]; linarith
    nlinarith only [hprod,hh]
  exact ⟨ε,he,he1,ha,es_counting_K4_add_mod840 hGRH hmean ε α he he1 hα ha⟩

/-- Explicit original ES count. The exponent in the count is (6+epsilon)alpha. -/
theorem es_stretched_counting_one_seventh_mod840 (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/7) :
    ∃ ε : ℝ, 0 < ε ∧ α < 1/(7+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((6+ε)*α)) ≤ (esGoodPrimesMod840 α X).card := by
  obtain ⟨ε,he,_,ha,h⟩ := es_counting_below_one_seventh_mod840 hGRH hmean α hα hα'
  refine ⟨ε,he,ha,?_⟩
  unfold CountingConclusionOn at h
  simpa only [show (4+ε)+2=6+ε by ring,goodPrimesOn_es_mod840] using h

#print axioms harmonic_of_linear_prefix
#print axioms shifted_harmonic
#print axioms density_le_shifted_harmonic
#print axioms es_density_shifted
#print axioms es_counting_K4_add
#print axioms es_stretched_counting_one_seventh
end
end ESCDensityShifted
