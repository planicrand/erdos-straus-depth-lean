import V10DNF
import V10CharacterMoment

/-! The fixed CRT class is in bijection with the units of the free modulus.
Each compatible forbidden class gives exactly one truncated-prefix term. -/
namespace V10ExactModel
open scoped BigOperators
open WeightedCRT WeightedCRT.DirectAlphabet PrimeCongruenceAvoidanceV8 V10CharacterMoment
open ESCDepthCRTCounting ESCMoment
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Model (B : ℕ) where
  M : ℕ
  r : ℕ
  n : ℕ
  q : Fin n → ℕ
  e : Fin n → ℕ
  hM : 0<M
  hr : r<M
  hrc : r.Coprime M
  hq : ∀ i,(q i).Prime
  he : ∀ i,0<e i
  hi : Function.Injective q
  hsmall : ∀ i,q i ^ e i≤B
  hco : M.Coprime (dyadicModulus q e)
  hprod : M*dyadicModulus q e=Nat.lcmUpto B
  hfull : ∀ p∈M.primeFactors,p^(Nat.log p B)∣M

 theorem mod_lcm {R : ℕ} (hR : 2≤R) (hRB : R≤B) : R∣Nat.lcmUpto B := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by omega,hRB⟩)

namespace Model
variable {B : ℕ} (g : Model B)
abbrev N := dyadicModulus g.q g.e
instance : NeZero g.N := ⟨(dyadicModulus_pos g.q g.e g.hq).ne'⟩
abbrev Layout := finDyadicLayout g.q g.e g.hq g.he g.hi
abbrev decode := g.Layout.decode (finDyadic_fits g.q g.e g.hq g.he g.hi)

def representative (x : (ZMod g.N)ˣ) : ℕ :=
  (Nat.chineseRemainder g.hco g.r (x:ZMod g.N).val).val

theorem representative_lt (x : (ZMod g.N)ˣ) : g.representative x < Nat.lcmUpto B := by
  rw [← g.hprod]; exact Nat.chineseRemainder_lt_mul g.hco _ _ g.hM.ne' (NeZero.ne _)

theorem representative_fixed (x : (ZMod g.N)ˣ) : g.representative x % g.M=g.r :=
  (show g.representative x%g.M=g.r%g.M from (Nat.chineseRemainder g.hco g.r (x:ZMod g.N).val).property.1).trans (Nat.mod_eq_of_lt g.hr)

theorem representative_free (x : (ZMod g.N)ˣ) : g.representative x % g.N=(x:ZMod g.N).val :=
  (show g.representative x%g.N=(x:ZMod g.N).val%g.N from (Nat.chineseRemainder g.hco g.r (x:ZMod g.N).val).property.2).trans (Nat.mod_eq_of_lt (ZMod.val_lt _))

theorem representative_mem (x : (ZMod g.N)ˣ) : g.representative x ∈ V10CRT.residueSpace B g.M g.r := by
  have hm : (g.representative x).Coprime g.M := (V10CRT.CRTState.mod_coprime _ _).mp (by rw [g.representative_fixed]; exact g.hrc)
  have hn : (g.representative x).Coprime g.N := (V10CRT.CRTState.mod_coprime _ _).mp (by rw [g.representative_free]; exact ZMod.val_coe_unit_coprime x)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (g.representative_lt x),by rw [← g.hprod]; exact hm.mul_right hn,g.representative_fixed x⟩

def residueEquiv : (ZMod g.N)ˣ ≃ (V10CRT.residueSpace B g.M g.r : Type) := by
  apply Equiv.ofBijective (fun x=>⟨g.representative x,g.representative_mem x⟩)
  constructor
  · intro x y h
    apply Units.ext
    apply ZMod.val_injective g.N
    have hh : g.representative x = g.representative y := congrArg Subtype.val h
    rw [← g.representative_free x,← g.representative_free y,hh]
  · intro z
    have hz := Finset.mem_filter.mp z.property
    have hc : z.val.Coprime g.N := hz.2.1.coprime_dvd_right (g.hprod ▸ dvd_mul_left g.N g.M)
    let x := unitAt g.N z.val
    have hfree : g.representative x%g.N=z.val%g.N := by
      rw [g.representative_free,unitAt_val _ _ hc,ZMod.val_natCast]
    have hfixed : g.representative x%g.M=z.val%g.M := (g.representative_fixed x).trans hz.2.2.symm
    have hmod : g.representative x ≡ z.val [MOD Nat.lcmUpto B] := by
      rw [← g.hprod]; exact (Nat.modEq_and_modEq_iff_modEq_mul g.hco).mp ⟨hfixed,hfree⟩
    exact ⟨x,Subtype.ext (hmod.eq_of_lt_of_lt (g.representative_lt x) (Finset.mem_range.mp hz.1))⟩

theorem prime_representative (p : ℕ) (hp : p.Coprime g.N) (hr : p%g.M=g.r) :
    g.representative (unitAt g.N p) ≡ p [MOD Nat.lcmUpto B] := by
  rw [← g.hprod]
  apply (Nat.modEq_and_modEq_iff_modEq_mul g.hco).mp
  refine ⟨(g.representative_fixed _).trans hr.symm,?_⟩
  rw [Nat.ModEq,g.representative_free,unitAt_val _ _ hp,ZMod.val_natCast]

theorem prime_coprime (X : ℕ) (hB : B<X/2) (p : ℕ) (hp : p∈primeClass X g.M g.r) : p.Coprime g.N := by
  have hp' := Finset.mem_filter.mp hp
  unfold N dyadicModulus
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  exact small_coprime hB (g.hsmall i) (Finset.mem_Ioc.mp hp'.1).1 hp'.2.1 (pow_pos (g.hq i).pos _)

 theorem pow_factor_dvd (R p : ℕ) (hp : p∈R.primeFactors) : p^R.factorization p∣R := by
  have hR : R≠0 := (Nat.mem_primeFactors.mp hp).2.2
  have h := Finset.dvd_prod_of_mem (fun p=>p^R.factorization p) hp
  rwa [← Nat.prod_factorization_eq_prod_primeFactors,Nat.prod_factorization_pow_eq_self hR] at h

 theorem exponent_le (R : ℕ) (hR : 2≤R) (hRB : R≤B) (i : Fin g.n) : R.factorization (g.q i)≤g.e i := by
  have hd : R∣g.M*g.N := by rw [g.hprod]; exact mod_lcm hR hRB
  have h := (Nat.factorization_le_iff_dvd (by omega : R≠0) (mul_ne_zero g.hM.ne' (NeZero.ne g.N))).mpr hd (g.q i)
  have hM : g.M.factorization (g.q i)=0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [Nat.support_factorization]
    intro hp
    have hd' : g.q i∣g.N := by
      unfold N dyadicModulus
      have hpow : g.q i ∣ g.q i ^ g.e i := by
        simpa using pow_dvd_pow (g.q i) (show 1≤g.e i from g.he i)
      exact hpow.trans (Finset.dvd_prod_of_mem (fun j => g.q j ^ g.e j) (Finset.mem_univ i))
    exact (g.hq i).not_dvd_one (by rw [← g.hco.gcd_eq_one]; exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd')
  have hN : g.N.factorization (g.q i)=g.e i := by
    unfold N dyadicModulus
    rw [Nat.factorization_prod_apply (fun j _=>pow_ne_zero _ (g.hq j).ne_zero)]
    rw [Finset.sum_eq_single i]
    · rw [(g.hq i).factorization_pow]; simp [Finsupp.single_apply]
    · intro j _ hj
      rw [(g.hq j).factorization_pow]; simp [Finsupp.single_apply,show g.q j≠g.q i from fun h=>hj (g.hi h)]
    · simp
  rw [Nat.factorization_mul g.hM.ne' (NeZero.ne g.N),Finsupp.add_apply,hM,hN,zero_add] at h
  exact h

def fixedOK (R v : ℕ) : Prop := ∀ p∈R.primeFactors, p∣g.M → v ≡ g.r [MOD p^R.factorization p]

theorem fixed_power (R p : ℕ) (hR : 2≤R) (hRB : R≤B) (hp : p∈R.primeFactors) (hd : p∣g.M) : p^R.factorization p∣g.M := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hh := (Nat.factorization_le_iff_dvd (by omega : R≠0) (Nat.lcmUpto_ne_zero B)).mpr (mod_lcm hR hRB) p
  rw [Nat.factorization_lcmUpto B hpr] at hh
  exact (pow_dvd_pow p hh).trans (g.hfull p (Nat.mem_primeFactors.mpr ⟨hpr,hd,g.hM.ne'⟩))

theorem free_index (p : ℕ) (hp : p.Prime) (hd : p∣g.N) : ∃ i,g.q i=p := by
  by_contra! hn
  have hc : p.Coprime g.N := by
    unfold N dyadicModulus
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    exact (hp.coprime_iff_not_dvd.mpr (fun h =>
      hn i ((Nat.prime_dvd_prime_iff_eq hp (g.hq i)).mp h).symm)).pow_right _
  exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) hd)

/-- A fixed-compatible term is exactly the specified residue class, including
partial upper blocks. -/
theorem residue_iff (R v : ℕ) (hR : 2≤R) (hRB : R≤B) (x : (ZMod g.N)ˣ) :
    g.fixedOK R v ∧ (V10DNF.residueTerm g.q g.e g.hq g.he g.hi (fun i=>R.factorization (g.q i)) v).holds (g.decode x) ↔
      g.representative x ≡ v [MOD R] := by
  rw [V10DNF.residueTerm_holds _ _ _ _ _ _ _ (g.exponent_le R hR hRB)]
  constructor
  · rintro ⟨hf,hfree⟩
    have hh : ∀ p∈R.primeFactors,g.representative x ≡ v [MOD p^R.factorization p] := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      by_cases hM : p∣g.M
      · exact ((show g.representative x ≡ g.r [MOD g.M] by
          rw [Nat.ModEq,g.representative_fixed,Nat.mod_eq_of_lt g.hr]).of_dvd (g.fixed_power R p hR hRB hp hM)).trans (hf p hp hM).symm
      · have hN : p∣g.N := by
          have hh := (Nat.dvd_of_mem_primeFactors hp).trans (mod_lcm hR hRB)
          rw [← g.hprod] at hh
          exact (hpr.dvd_mul.mp hh).resolve_left hM
        obtain ⟨i,hi⟩ := g.free_index p hpr hN
        have hd : p^R.factorization p∣g.N := by
          rw [← hi]
          exact (pow_dvd_pow _ (g.exponent_le R hR hRB i)).trans (Finset.dvd_prod_of_mem (fun i=>g.q i^g.e i) (Finset.mem_univ i))
        rw [Nat.ModEq,← Nat.mod_mod_of_dvd (g.representative x) hd,g.representative_free,← hi]
        exact hfree i
    have h := WeightedCRT.crt_unique R.primeFactors (fun p=>p^R.factorization p) (g.representative x) v
      (fun p hp q hq hn=>Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hn) hh
    rwa [← Nat.prod_factorization_eq_prod_primeFactors,Nat.prod_factorization_pow_eq_self (by omega : R≠0)] at h
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp hM
      exact (h.of_dvd (pow_factor_dvd R p hp)).symm.trans ((show g.representative x ≡ g.r [MOD g.M] by
        rw [Nat.ModEq,g.representative_fixed,Nat.mod_eq_of_lt g.hr]).of_dvd (g.fixed_power R p hR hRB hp hM))
    · intro i
      by_cases hz : R.factorization (g.q i)=0
      · simp [hz, Nat.mod_one]
      have hp : g.q i∈R.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
      have hd : g.q i ^ R.factorization (g.q i)∣g.N := (pow_dvd_pow _ (g.exponent_le R hR hRB i)).trans
        (Finset.dvd_prod_of_mem (fun i=>g.q i^g.e i) (Finset.mem_univ i))
      rw [← g.representative_free x,Nat.mod_mod_of_dvd _ hd]
      exact h.of_dvd (pow_factor_dvd R _ hp)

-- One index per compatible class; in particular the length is <= B^2.
def indices (W : Family) : Finset (ℕ×ℕ) :=
  ((Finset.Icc 2 B).product (Finset.range B)).filter
    (fun z=>z.2<z.1 ∧ (z.2:ZMod z.1)∈W z.1 ∧ g.fixedOK z.1 z.2)

def terms (W : Family) : List (AlphabetTerm g.Layout.Alphabet) :=
  (g.indices W).toList.map fun z=>V10DNF.residueTerm g.q g.e g.hq g.he g.hi (fun i=>z.1.factorization (g.q i)) z.2

theorem terms_length (W : Family) : (g.terms W).length≤B^2 := by
  unfold terms indices
  rw [List.length_map,Finset.length_toList]
  apply (Finset.card_filter_le _ _).trans
  change ((Finset.Icc 2 B) ×ˢ (Finset.range B)).card ≤ B^2
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc, pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

theorem log_factor_sum (R : ℕ) (hR : 0<R) :
    ∑ i : Fin g.n, (R.factorization (g.q i):ℝ)*Real.log (g.q i)≤Real.log R := by
  classical
  let f (p : ℕ) := (R.factorization p:ℝ)*Real.log p
  have hsum : (∑ p∈R.primeFactors,f p)=Real.log R := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hR.ne',Nat.prod_factorization_eq_prod_primeFactors,Nat.cast_prod,Real.log_prod (fun p hp=>by exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    apply Finset.sum_congr rfl
    intro p hp; simp [f,Nat.cast_pow,Real.log_pow]
  rw [← hsum]
  change (∑ i : Fin g.n,f (g.q i))≤_
  rw [← Finset.sum_image (fun i _ j _ h=>g.hi h)]
  let S := (Finset.univ : Finset (Fin g.n)).image g.q
  have hz : ∑ p∈S,f p = ∑ p∈S∩R.primeFactors,f p := by
    symm; apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hnot
    have hnp : p∉R.primeFactors := fun h=>hnot (Finset.mem_inter.mpr ⟨hp,h⟩)
    have hf : R.factorization p=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [f,hf]
  change ∑ p∈S,f p≤_
  rw [hz]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p hp _=>mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)))

theorem terms_cost (W : Family) (C : AlphabetTerm g.Layout.Alphabet) (hC : C∈g.terms W) :
    (∑ i∈C.support,g.Layout.weight i)≤4*(1+Real.log (B:ℝ)) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hC
  have hR := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).1).1
  have hw := V10DNF.residueTerm_cost g.q g.e g.hq g.he g.hi (fun i=>z.1.factorization (g.q i)) z.2 (g.exponent_le z.1 hR.1 hR.2)
  exact hw.trans (by linarith [g.log_factor_sum z.1 (by omega),Real.log_le_log (show (0:ℝ)<z.1 by exact_mod_cast (show 0<z.1 by omega)) (show (z.1:ℝ)≤B by exact_mod_cast hR.2)])

 theorem terms_exact (W : Family) (x : (ZMod g.N)ˣ) :
    1-indicatorDNF (g.terms W) (g.decode x) = if Avoids W B (g.representative x) then 1 else 0 := by
  classical
  have he : (∃ C∈g.terms W,C.holds (g.decode x)) ↔ ¬Avoids W B (g.representative x) := by
    constructor
    · rintro ⟨C,hC,hholds⟩ hgood
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hC
      have hz' := Finset.mem_filter.mp (Finset.mem_toList.mp hz)
      have hR := Finset.mem_Icc.mp (Finset.mem_product.mp hz'.1).1
      have hmod := (g.residue_iff z.1 z.2 hR.1 hR.2 x).1 ⟨hz'.2.2.2,hholds⟩
      letI : NeZero z.1 := ⟨by omega⟩
      have hh : (g.representative x:ZMod z.1)=(z.2:ZMod z.1) := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
      apply hgood z.1 hR.1 hR.2
      rw [hh]
      exact hz'.2.2.1
    · intro hn
      unfold Avoids at hn; push_neg at hn
      obtain ⟨R,hR,hRB,hr⟩ := hn
      let v := g.representative x%R
      letI : NeZero R := ⟨by omega⟩
      have hv : v<R := Nat.mod_lt _ (by omega)
      have hmod : g.representative x ≡ v [MOD R] := by simp [v,Nat.ModEq]
      obtain ⟨hf,ht⟩ := (g.residue_iff R v hR hRB x).2 hmod
      have hmem : (R,v)∈g.indices W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hR,hRB⟩,Finset.mem_range.mpr (hv.trans_le hRB)⟩,hv,?_,hf⟩
        simpa [v,← ZMod.val_natCast,ZMod.natCast_zmod_val] using hr
      exact ⟨_,List.mem_map.mpr ⟨(R,v),Finset.mem_toList.mpr hmem,rfl⟩,ht⟩
  unfold indicatorDNF alphabetDNF
  by_cases hg : Avoids W B (g.representative x)
  · simp [hg,show ¬∃ C∈g.terms W,C.holds (g.decode x) from fun h=>he.mp h hg]
  · simp [hg,he.mpr hg]

end Model
end
end V10ExactModel
