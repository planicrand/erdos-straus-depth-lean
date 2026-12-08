import V10Main
import ESCShiftedRankinMain

/-! Concrete Jacobi-barrier producer using the constant-threshold CRT descent.
The general local-safety analogue may use from_exact_producer, but the
Jacobi case does not take any V9 library inputs. -/
namespace PrimeAvoidanceV10
open scoped BigOperators
open WeightedCRT V10ExactModel V10CharacterMoment PrimeCongruenceAvoidanceV8
open GeneralCRTProof ESCDepthCRTCounting ESCDepthMain ESCDensityK7 ESCDensityShifted
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000
variable {cfg : Config} {B : ℕ} {H : ℝ}

private theorem selected_factor {n : ℕ} (L : ℕ) (q : Fin n → ℕ)
    (hq : Function.Injective q) (hp : ∀ i,(q i).Prime) (s : Finset (Fin n)) (p : ℕ) :
    (∏ i ∈ s,q i ^ L.factorization (q i)).factorization p =
      if ∃ i ∈ s,q i=p then L.factorization p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
  have hterm (i : Fin n) (hi : i ∈ s) :
      (q i ^ L.factorization (q i)).factorization p = if q i=p then L.factorization (q i) else 0 := by
    rw [(hp i).factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · obtain ⟨i,hi,hip⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hip]
    · intro j hj hji
      have hne : q j ≠ p := fun hh => hji (hq (hh.trans hip.symm))
      simp [hne]
    · exact fun hh => (hh hi).elim
  · apply Finset.sum_eq_zero
    intro i hi
    simp [show q i ≠ p from fun hh => h ⟨i,hi,hh⟩]

private theorem fixed_factor (c : V10CRT.FixedCRT cfg B H) (p : ℕ) :
    c.M.factorization p = if p ∈ c.M.primeFactors then (Nat.lcmUpto B).factorization p else 0 := by
  classical
  by_cases hp : p ∈ c.M.primeFactors
  · rw [if_pos hp]
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl := (Nat.factorization_le_iff_dvd c.hM.ne' (Nat.lcmUpto_ne_zero B)).mpr c.hdvd p
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hpr.ne_zero) c.hM.ne').mpr (c.hfull p hp) p
    rw [Nat.factorization_pow_self hpr,← Nat.factorization_lcmUpto B hpr] at h
    exact le_antisymm hl h
  · rw [if_neg hp]
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

theorem model_of_fixed (c : V10CRT.FixedCRT cfg B H) (hB : 840≤B) :
    ∃ g : Model B, g.M=c.M ∧ g.r=c.a := by
  classical
  let L := Nat.lcmUpto B
  let F := L.primeFactors \ c.M.primeFactors
  let n := F.card
  let e : Fin n ≃ (F : Type) := (Finset.equivFinOfCardEq (s:=F) rfl).symm
  let q (i : Fin n) : ℕ := (e i).val
  have hqF (i : Fin n) : q i ∈ F := (e i).property
  have hqL (i : Fin n) : q i ∈ L.primeFactors := (Finset.mem_sdiff.mp (hqF i)).1
  have hqM (i : Fin n) : q i ∉ c.M.primeFactors := (Finset.mem_sdiff.mp (hqF i)).2
  have hq (i : Fin n) : (q i).Prime := Nat.prime_of_mem_primeFactors (hqL i)
  have hinj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hall (p : ℕ) (hp : p ∈ F) : ∃ i : Fin n,q i=p := ⟨e.symm ⟨p,hp⟩,by simp [q]⟩
  let d (i : Fin n) := q i ^ L.factorization (q i)
  have hd0 (i : Fin n) : 0 < d i := pow_pos (hq i).pos _
  have hdB (i : Fin n) : d i ≤ B := by
    dsimp [d,L]
    rw [Nat.factorization_lcmUpto B (hq i)]
    exact Nat.pow_log_le_self _ (by omega)
  have hdM (i : Fin n) : Nat.Coprime (d i) c.M := by
    exact ((hq i).coprime_iff_not_dvd.mpr (fun hd => hqM i (Nat.mem_primeFactors.mpr ⟨hq i,hd,c.hM.ne'⟩))).pow_left _
  have hpair (i j : Fin n) (hij : i ≠ j) : Nat.Coprime (d i) (d j) :=
    Nat.coprime_pow_primes _ _ (hq i) (hq j) (fun he => hij (hinj he))
  have hn : n ≤ B := by
    have hsub : F ⊆ Finset.Ioc 0 B := by
      intro p hp
      have hp' := (Finset.mem_sdiff.mp hp).1
      have hpr := Nat.prime_of_mem_primeFactors hp'
      have hle : p ≤ B := by
        have hm : p ∈ Nat.primesLE B := by rwa [← Nat.primeFactors_lcmUpto]
        exact Nat.le_of_mem_primesLE hm
      exact Finset.mem_Ioc.mpr ⟨hpr.pos,hle⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hprod : c.M*(∏ i,d i)=L := by
    have hp0 : (∏ i,d i) ≠ 0 := (Finset.prod_pos (fun i _ => hd0 i)).ne'
    have hL := Nat.lcmUpto_ne_zero B
    have he : (c.M*(∏ i,d i)).factorization = L.factorization := by
      ext p
      rw [Nat.factorization_mul c.hM.ne' hp0,Finsupp.add_apply,fixed_factor c]
      change (if p ∈ c.M.primeFactors then L.factorization p else 0) +
        (∏ i ∈ Finset.univ,q i ^ L.factorization (q i)).factorization p = L.factorization p
      rw [selected_factor L q hinj hq]
      by_cases hp : p ∈ c.M.primeFactors
      · have hh : ¬∃ i ∈ (Finset.univ : Finset (Fin n)),q i=p := by
          rintro ⟨i,_,rfl⟩; exact hqM i hp
        simp only [if_pos hp, if_neg hh, add_zero]
      · by_cases hpL : p ∈ L.primeFactors
        · obtain ⟨i,hi⟩ := hall p (Finset.mem_sdiff.mpr ⟨hpL,hp⟩)
          have hh : ∃ i ∈ (Finset.univ : Finset (Fin n)),q i=p := ⟨i,Finset.mem_univ _,hi⟩
          simp only [if_neg hp, if_pos hh, zero_add]
        · have hz : L.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          simp [hp,hz]
    apply Nat.dvd_antisymm
    · exact (Nat.factorization_le_iff_dvd (mul_ne_zero c.hM.ne' hp0) hL).mp (le_of_eq he)
    · exact (Nat.factorization_le_iff_dvd hL (mul_ne_zero c.hM.ne' hp0)).mp (le_of_eq he.symm)
  have he (i : Fin n) : 0<L.factorization (q i) := by
    apply Nat.pos_of_ne_zero
    simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hqL i
  let g : Model B := {
    M := c.M
    r := c.a
    n := n
    q := q
    e := fun i=>L.factorization (q i)
    hM := c.hM
    hr := c.ha
    hrc := c.hcop
    hq := hq
    he := he
    hi := hinj
    hsmall := hdB
    hco := Nat.coprime_fintype_prod_right_iff.mpr (fun i=>(hdM i).symm)
    hprod := hprod
    hfull := c.hfull }
  exact ⟨g,rfl,rfl⟩

/-- Uniform acceptance mass is the exact mass from the finite CRT lemma. -/
theorem mean_accept_eq (g : Model B) (cfg : Config) :
    V10CharacterMoment.mean (accept g cfg.W) = V10CRT.survival cfg B g.M g.r := by
  classical
  let U := V10CRT.residueSpace B g.M g.r
  let V := U.filter (Good cfg B)
  let J := (Finset.univ : Finset (ZMod g.N)ˣ).filter (fun x=>Avoids cfg.W B (g.representative x))
  have hcard : J.card=V.card := by
    apply Finset.card_bij (fun x _=>g.representative x)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨g.representative_mem x,(good_iff_avoids cfg B _).mpr (Finset.mem_filter.mp hx).2⟩
    · intro x hx y hy hxy
      exact g.residueEquiv.injective (Subtype.ext hxy)
    · intro r hr
      obtain ⟨x,hx⟩ := g.residueEquiv.surjective ⟨r,(Finset.mem_filter.mp hr).1⟩
      have hx' : g.representative x=r := congrArg Subtype.val hx
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hx']; exact (good_iff_avoids cfg B _).mp (Finset.mem_filter.mp hr).2⟩,hx'⟩
  have hU : U.card=g.N.totient := by
    have hh := Fintype.card_congr g.residueEquiv
    simpa [U,Fintype.card_coe,ZMod.card_units_eq_totient] using hh.symm
  unfold V10CharacterMoment.mean accept V10CRT.survival
  have hs : (∑ x : (ZMod g.N)ˣ, if Avoids cfg.W B (g.representative x) then (1:ℝ) else 0) = J.card := by
    rw [← Finset.sum_filter]; simp [J]
  rw [hs,hcard,← hU] <;> rfl

/-- No finite producer premise is needed for Jacobi-barrier families. -/
theorem jacobi_producer (W : Family) (c K : ℝ) (hc : 2<c) (hK : 0≤K)
    (hj : JacobiBarrier W) (hden : DensityBound W c K) : ExactProducer W K := by
  classical
  obtain ⟨A,hA,hraw⟩ := hden
  let cfg : Config := ⟨W,c,hc,hj⟩
  let C := 64/dropFactor cfg+5
  let A₀ := 840*A+1
  let D := A₀+C*A₀
  have hd := dropFactor_pos cfg
  have hC : 0≤C := by dsimp [C]; positivity
  have hA₀ : 1≤A₀ := by dsimp [A₀]; linarith
  have hD : 1≤D := by dsimp [D]; nlinarith [mul_nonneg hC (show 0≤A₀ by linarith)]
  refine ⟨D,hD,?_⟩
  intro B hB
  let L := logScale B
  let H := A₀*L^K
  have hL : 1≤L := by dsimp [L,logScale]; linarith [Real.log_nonneg (show (1:ℝ)≤B by exact_mod_cast (show 1≤B by omega))]
  have hLpos : 0<L := by linarith
  have hH : 1≤H := one_le_mul_of_one_le_of_one_le hA₀ (by simpa using (Real.rpow_le_rpow_of_exponent_le hL hK : L^(0:ℝ)≤L^K))
  have hbound : weightedDensity cfg B≤H := by
    have h := weightedDensity_le cfg B
    have hD' := hraw B (by omega)
    have h0 : 0≤L^K := Real.rpow_nonneg hLpos.le _
    change weightedDensity cfg B≤A₀*L^K
    change weightedDensity cfg B≤840*density W c B at h
    change density W c B≤A*L^K at hD'
    have hh := mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ)≤840)
    dsimp [A₀]; nlinarith only [h,hh,h0]
  obtain ⟨f⟩ := V10CRT.fixed_crt_exists (cfg:=cfg) B hB H hH hbound
  obtain ⟨g,hgM,hgr⟩ := model_of_fixed f hB
  refine ⟨H,g,hH,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [mul_nonneg hC (show 0≤A₀ by linarith)]) (Real.rpow_nonneg hLpos.le _)
  · rw [hgM]
    have hs := f.hsize
    change Real.log (f.M:ℝ)≤C*H*L at hs
    have heq : C*H*L=(C*A₀)*L^(K+1) := by
      have hh : L^K * L = L^(K+1) := by
        calc
          _ = L^K * L^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := (Real.rpow_add hLpos K 1).symm
      dsimp [H]
      rw [← hh]
      ring
    rw [heq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (Real.rpow_nonneg hLpos.le _))
  · change Real.exp (-4*H)≤ V10CharacterMoment.mean (accept g cfg.W)
    rw [mean_accept_eq g cfg,hgM,hgr]; exact f.hsurv

/-- V10 general Jacobi-barrier theorem. Only Dirichlet GRH is an analytic
hypothesis; the density bound is the explicit structural hypothesis. -/
theorem jacobi_noncovering (W : Family) (c K α : ℝ) (hGRH : DirichletGRH)
    (hc : 2<c) (hK : 0≤K) (hα : 0<α) (hα' : α<1/(max K 1+1))
    (hj : JacobiBarrier W) (hden : DensityBound W c K) : CountingConclusion W K α :=
  from_exact_producer W K α hGRH hK hα hα' (jacobi_producer W c K hc hK hj hden)

/-- ES application: state the shifted-V10CharacterMoment.mean dependency separately for audit. -/
theorem es_counting_one_fifth_of_mean (hGRH : DirichletGRH) (hmean : ShiftedMeanInput)
    (α : ℝ) (hα : 0<α) (hα' : α<1/5) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ α<1/(5+ε) ∧
      ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α))≤(esGoodPrimes α X).card := by
  let ε := (1-5*α)/2
  have he : 0<ε := by dsimp [ε]; linarith
  have he1 : ε≤1 := by dsimp [ε]; linarith
  have hprod : α*ε≤ε := by nlinarith only [mul_le_mul_of_nonneg_right (show α≤1 by linarith) he.le]
  have ha : α<1/(5+ε) := by
    apply (lt_div_iff₀ (show 0<5+ε by linarith)).mpr
    have hh : 5*α+ε<1 := by dsimp [ε]; linarith
    nlinarith only [hprod,hh]
  let c := 2+ε
  have hc : 2<c := by dsimp [c]; linarith
  have hc3 : c≤3 := by dsimp [c]; linarith
  have hden : DensityBound esFamily c (4+ε) := by
    have h := es_density_shifted c hc (hmean c hc hc3)
    simpa only [show c+2=4+ε by dsimp [c]; ring] using h
  have hαmax : α<1/(max (4+ε) 1+1) := by
    rw [max_eq_left (by linarith : (1:ℝ)≤4+ε),show 4+ε+1=5+ε by ring]; exact ha
  have h := jacobi_noncovering esFamily c (4+ε) α hGRH hc (by linarith) hα hαmax es_barrier hden
  refine ⟨ε,he,he1,ha,?_⟩
  unfold CountingConclusion at h
  simpa only [show (4+ε)+1=5+ε by ring,es_goodPrimes_eq] using h

/-- Final V10 theorem. GRH is the sole explicit analytic premise. The entire
source dependency graph, especially the inherited Rankin proof, must still
be elaborated and axiom-audited in the pinned Lean project. -/
theorem es_counting_one_fifth (hGRH : DirichletGRH) (α : ℝ) (hα : 0<α) (hα' : α<1/5) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ α<1/(5+ε) ∧
      ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α))≤(esGoodPrimes α X).card :=
  es_counting_one_fifth_of_mean hGRH ESCShiftedRankin.shifted_mean α hα hα'

#print axioms jacobi_producer
#print axioms jacobi_noncovering
#print axioms es_counting_one_fifth_of_mean
#print axioms es_counting_one_fifth
end
end PrimeAvoidanceV10
