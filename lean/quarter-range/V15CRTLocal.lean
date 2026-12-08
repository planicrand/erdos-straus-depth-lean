import V11Quarter
import V12FixingFiber
import V15CRTCore

/-! Construct the exact CRT realization without the analytic estimates. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open V10ExactModel PrimeCongruenceAvoidanceV8 ESCDensityK7 CRTNoncover ESCDepthStretched ESCDepthMain
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace CRTCore

private def low (y R : ℕ) := R.primeFactors.filter (fun p => p ≤ y)
private def high (y R : ℕ) := R.primeFactors.filter (fun p => y < p)

private theorem high_eq_sdiff (y R : ℕ) : high y R = R.primeFactors \ low y R := by
  ext p
  simp only [high, low, Finset.mem_filter, Finset.mem_sdiff]
  constructor <;> rintro ⟨hp,h⟩
  · exact ⟨hp, fun hh => (not_le_of_gt h) hh.2⟩
  · exact ⟨hp, lt_of_not_ge (fun hy => h ⟨hp,hy⟩)⟩

private theorem low_sub (y R : ℕ) : low y R ⊆ R.primeFactors := Finset.filter_subset _ _
private theorem high_sub (y R : ℕ) : high y R ⊆ R.primeFactors := Finset.filter_subset _ _

private theorem split (y R : ℕ) (hR : R ≠ 0) : smallPart y R * roughPart y R = R := by
  change ESCDepthCRTCounting.block R (low y R) * ESCDepthCRTCounting.block R (high y R) = R
  rw [high_eq_sdiff]
  exact ESCDepthCRTCounting.block_split R hR (low y R) (low_sub y R)

private theorem split_coprime (y R : ℕ) : (smallPart y R).Coprime (roughPart y R) := by
  change (ESCDepthCRTCounting.block R (low y R)).Coprime (ESCDepthCRTCounting.block R (high y R))
  rw [high_eq_sdiff]
  exact ESCDepthCRTCounting.block_coprime R (low y R) (low_sub y R)

private theorem rough_pos (y R : ℕ) : 0 < roughPart y R :=
  ESCDepthCRTCounting.block_pos R (high y R) (high_sub y R)

private theorem rough_primes (y R : ℕ) : (roughPart y R).primeFactors = high y R :=
  ESCDepthCRTCounting.block_primeFactors R (high y R) (high_sub y R)

private theorem small_dvd_fixed {B y R : ℕ} (hR : 2 ≤ R) (hRB : R ≤ B) :
    smallPart y R ∣ fixedMod B y := by
  let L := Nat.lcmUpto B
  have hRL : R ∣ L := mod_lcm hR hRB
  have hSL : smallPart y R ∣ L := (smallPart_dvd y R (by omega)).trans hRL
  change smallPart y R ∣ ESCDepthCRTCounting.block L (low y L)
  apply ESCDepthCRTCounting.dvd_block L (smallPart y R) (Nat.lcmUpto_ne_zero B)
    (smallPart_pos y R).ne' hSL (low y L) (low_sub y L)
  rw [show (smallPart y R).primeFactors = low y R from
    ESCDepthCRTCounting.block_primeFactors R (low y R) (low_sub y R)]
  intro p hp
  obtain ⟨hpR,hpy⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨primeFactors_subset_of_dvd' hRL (Nat.lcmUpto_ne_zero B) hpR,hpy⟩

private theorem free_eq_rough {B y : ℕ} (g : Model B) (hM : g.M = fixedMod B y) :
    g.N = roughPart y (Nat.lcmUpto B) := by
  have h := split y (Nat.lcmUpto B) (Nat.lcmUpto_ne_zero B)
  change fixedMod B y * roughPart y (Nat.lcmUpto B) = Nat.lcmUpto B at h
  have he : g.M*g.N = g.M*roughPart y (Nat.lcmUpto B) := by rw [g.hprod,hM,h]
  exact Nat.mul_left_cancel g.hM he

private theorem rough_dvd_free {B y R : ℕ} (g : Model B) (hM : g.M = fixedMod B y)
    (hR : 2 ≤ R) (hRB : R ≤ B) : roughPart y R ∣ g.N := by
  let L := Nat.lcmUpto B
  have hRL : R ∣ L := mod_lcm hR hRB
  have hd : roughPart y R ∣ R := ⟨smallPart y R,by rw [mul_comm,split y R (by omega)]⟩
  rw [free_eq_rough g hM]
  change roughPart y R ∣ ESCDepthCRTCounting.block L (high y L)
  apply ESCDepthCRTCounting.dvd_block L (roughPart y R) (Nat.lcmUpto_ne_zero B)
    (rough_pos y R).ne' (hd.trans hRL) (high y L) (high_sub y L)
  rw [rough_primes]
  intro p hp
  obtain ⟨hpR,hpy⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨primeFactors_subset_of_dvd' hRL (Nat.lcmUpto_ne_zero B) hpR,hpy⟩

private theorem freePrimes_eq {B y : ℕ} (g : Model B) (hM : g.M = fixedMod B y) :
    g.N.primeFactors = freePrimes B y := by
  rw [free_eq_rough g hM,rough_primes] <;> rfl

private theorem q_mem_free {B y : ℕ} (g : Model B) (hM : g.M = fixedMod B y) (i : Fin g.n) :
    g.q i ∈ freePrimes B y := by
  rw [← freePrimes_eq g hM]
  have hd : g.q i ∣ g.N := (show g.q i ∣ block g i from
    by unfold block; simpa using pow_dvd_pow (g.q i) (show 1 ≤ g.e i from g.he i)).trans (block_dvd g i)
  exact Nat.mem_primeFactors.mpr ⟨g.hq i,hd,NeZero.ne _⟩

private def primeIndex {B y : ℕ} (g : Model B) (hM : g.M = fixedMod B y) :
    Fin g.n ≃ (freePrimes B y : Type) := by
  apply Equiv.ofBijective (fun i => ⟨g.q i,q_mem_free g hM i⟩)
  constructor
  · intro i j h; exact g.hi (congrArg Subtype.val h)
  · intro p
    have hp : p.val ∈ g.N.primeFactors := by rw [freePrimes_eq g hM]; exact p.property
    obtain ⟨i,hi⟩ := g.free_index p.val (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨i,Subtype.ext hi⟩

private def support {B : ℕ} (g : Model B) (y R : ℕ) : Finset (Fin g.n) :=
  Finset.univ.filter (fun i => g.q i ∈ (roughPart y R).primeFactors)

private theorem support_card {B y R : ℕ} (g : Model B) (hM : g.M = fixedMod B y)
    (hR : 2 ≤ R) (hRB : R ≤ B) : (support g y R).card = (roughPart y R).primeFactors.card := by
  classical
  have hsubset := primeFactors_subset_of_dvd' (rough_dvd_free g hM hR hRB) (NeZero.ne g.N)
  have he : (support g y R).image g.q = (roughPart y R).primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      have hpN := hsubset hp
      obtain ⟨i,hi⟩ := g.free_index p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hpN)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hi]⟩,hi⟩
  rw [← he,Finset.card_image_of_injective _ g.hi]

private theorem support_empty_rough_one {B y R : ℕ} (g : Model B) (hM : g.M = fixedMod B y)
    (hR : 2 ≤ R) (hRB : R ≤ B) (h : support g y R = ∅) : roughPart y R = 1 := by
  have hc := support_card g hM hR hRB
  rw [h,Finset.card_empty] at hc
  have he : (roughPart y R).primeFactors = ∅ := Finset.card_eq_zero.mp hc.symm
  have hh := Nat.prod_factorization_pow_eq_self (rough_pos y R).ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors,he,Finset.prod_empty] at hh
  exact hh.symm

/-- A compatible class for a fully fixed original witness would have a
    nonsquare at a prime where the fixing was chosen to be square. -/
private theorem fully_fixed_es_empty {B y R z : ℕ} (hR : 2 ≤ R) (hRB : R ≤ B)
    (hz : z ∈ fixingResidues B y) (hsR : smallPart y R = R) :
    compatible esFamily y R z = ∅ := by
  classical
  letI : NeZero R := ⟨by omega⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hu' := Finset.mem_filter.mp hu
  have hz' := Finset.mem_filter.mp hz
  have hval : u.val < R := ZMod.val_lt _
  have hmem : (u.val : ZMod R) ∈ esFamily R := by simpa using hu'.1
  have hmod : u.val = z % R := by
    have h := hu'.2
    rw [hsR,Nat.mod_eq_of_lt hval] at h
    exact h
  by_cases he : Even R
  · rw [es_barrier.1 R hR he] at hmem
    exact Finset.notMem_empty _ hmem
  · have ho : Odd R := Nat.not_even_iff_odd.mp he
    have hj := (es_barrier.2 R u.val hR ho hval hmem).2
    obtain ⟨p,hp,hpR,hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
    have hdM : R ∣ fixedMod B y := by rw [← hsR]; exact small_dvd_fixed hR hRB
    have hpM : p ∈ (fixedMod B y).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,hpR.trans hdM,(smallPart_pos y _).ne'⟩
    have hp2 : p ≠ 2 := by
      intro h; subst p
      exact he (even_iff_two_dvd.mpr hpR)
    obtain ⟨b,hb⟩ := hz'.2.2.2 p hpM hp2
    have huMod : u.val % p = z % p := by rw [hmod,Nat.mod_mod_of_dvd _ hpR]
    have hb' : (b*b)%p = u.val%p := hb.trans huMod.symm
    letI : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (u.val : ZMod p) := (qrAt_iff_isSquare p u.val hp).mp ⟨b,hb'⟩
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg
    simpa only [Int.cast_natCast] using hsq

/-- The augmented 840 family is also empty whenever a modulus has no free
    support. The extra classes at 840 disagree with the fixed base 1. -/
private theorem fully_fixed_with840_empty {B y R z : ℕ} (hR : 2 ≤ R) (hRB : R ≤ B)
    (hz : z ∈ fixingResidues B y) (hsR : smallPart y R = R) :
    compatible (with840 esFamily) y R z = ∅ := by
  classical
  by_cases h : R = 840
  · subst R
    have hbase := (Finset.mem_filter.mp hz).2.2.1
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hmod := hu'.2
    rw [hsR,Nat.mod_eq_of_lt (ZMod.val_lt u),hbase] at hmod
    have hh : u ∈ with840 esFamily 840 := hu'.1
    unfold with840 at hh
    rw [if_pos (rfl : (840:ℕ) = 840)] at hh
    rcases Finset.mem_union.mp hh with he|he
    · have hm : u ∈ compatible esFamily y 840 z := Finset.mem_filter.mpr ⟨he,hu'.2⟩
      rw [fully_fixed_es_empty hR hRB hz hsR] at hm
      exact Finset.notMem_empty _ hm
    · obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp he
      have ha' := Finset.mem_filter.mp ha
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha'.1),hmod] at hv
      exact ha'.2 hv
  · simpa [compatible,with840,h] using fully_fixed_es_empty hR hRB hz hsR

private theorem rawWeight_nonneg' (W : Family) (y : ℕ) (c : ℝ) (hc : 0 ≤ c) (R z : ℕ) :
    0 ≤ rawWeight W y c R z := by unfold rawWeight; positivity

private theorem sum_subtype' (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i : S,f i.val) = ∑ i ∈ S,f i := by
  classical
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

private theorem avg_reindex {n : ℕ} (S : Finset ℕ) (E : Fin n ≃ (S : Type)) (f : ℕ → ℝ) :
    avg (fun z => f (E z).val) = (∑ z ∈ S,f z)/(S.card:ℝ) := by
  unfold avg
  rw [E.sum_comp (fun z => f z.val),sum_subtype',Fintype.card_congr E,Fintype.card_coe]

end CRTCore

/-- Direct construction of the old CRTRealization interface. The arithmetic
    estimates are not assumptions of this theorem. -/
theorem crtRealization_with840_es : CRTRealization (with840 esFamily) := by
  classical
  intro B y c hB hy hc hne
  let W := with840 esFamily
  let Z := fixingResidues B y
  let I := Finset.Icc 2 B
  have hZ : 0 < Z.card := hne.card_pos
  let nz := Z.card-1
  let E : Fin (nz+1) ≃ (Z : Type) := (Finset.equivFinOfCardEq (s := Z) (by dsimp [nz]; omega)).symm
  let J : Fin I.card ≃ (I : Type) := I.equivFin.symm
  let zval (z : Fin (nz+1)) := (E z).val
  let Rval (i : Fin I.card) := (J i).val
  have hz (z : Fin (nz+1)) : zval z ∈ fixingResidues B y := (E z).property
  have hR (i : Fin I.card) : 2 ≤ Rval i ∧ Rval i ≤ B := Finset.mem_Icc.mp (J i).property
  obtain ⟨z0,hz0⟩ := hne
  obtain ⟨g0,hM0,_⟩ := model_of_fixingResidue hB hz0
  let g (z : Fin (nz+1)) : Model B := {g0 with
    r := zval z
    hr := by rw [hM0]; exact Finset.mem_range.mp (Finset.mem_filter.mp (hz z)).1
    hrc := by rw [hM0]; exact (Finset.mem_filter.mp (hz z)).2.1 }
  have hMg (z : Fin (nz+1)) : (g z).M = fixedMod B y := hM0
  let supp (i : Fin I.card) := CRTCore.support g0 y (Rval i)
  let wt (z : Fin (nz+1)) (i : Fin I.card) := rawWeight W y c (Rval i) (zval z)
  let dec (z : Fin (nz+1)) := CRTCore.finDecode (g z)
  let bad (z : Fin (nz+1)) (i : Fin I.card)
      (v : (q : Fin g0.n) → Fin (CRTCore.alphabet g0 q+1)) : Prop :=
    ((g z).representative ((dec z).symm v) : ZMod (Rval i)) ∈ W (Rval i)
  have hsplit (i : Fin I.card) := CRTCore.split y (Rval i) (by have := hR i; omega : Rval i ≠ 0)
  have hs (z : Fin (nz+1)) (i : Fin I.card) : smallPart y (Rval i) ∣ (g z).M := by
    rw [hMg z]; exact CRTCore.small_dvd_fixed (hR i).1 (hR i).2
  have hr (z : Fin (nz+1)) (i : Fin I.card) := CRTCore.rough_dvd_free (g z) (hMg z) (hR i).1 (hR i).2
  have hcard (i : Fin I.card) : (supp i).card = (roughPart y (Rval i)).primeFactors.card :=
    CRTCore.support_card g0 hM0 (hR i).1 (hR i).2
  let d : FixingData W B c := {
    nz := nz
    nq := g0.n
    ni := I.card
    alphabet := CRTCore.alphabet g0
    model := g
    decode := dec
    support := supp
    bad := bad
    weight := wt
    weight_nonneg := fun z i => CRTCore.rawWeight_nonneg' W y c (by linarith) (Rval i) (zval z)
    weight_zero := by
      intro z i hi
      have hr1 := CRTCore.support_empty_rough_one g0 hM0 (hR i).1 (hR i).2 hi
      have hsR := hsplit i
      rw [hr1,mul_one] at hsR
      have hempty := CRTCore.fully_fixed_with840_empty (hR i).1 (hR i).2 (hz z) hsR
      change rawWeight W y c (Rval i) (zval z) = 0
      simp [rawWeight,W,hempty]
    inflate := by
      intro z i
      have hprob := CRTCore.event_mass_le (g z) W (Rval i) (smallPart y (Rval i))
        (roughPart y (Rval i)) (by have := hR i; omega) (CRTCore.rough_pos y (Rval i))
        (hsplit i) (CRTCore.split_coprime y (Rval i)) (hs z i) (hr z i)
      have hmass := CRTCore.mass_equiv (dec z) (fun x => ((g z).representative x : ZMod (Rval i)) ∈ W (Rval i))
      change eventMass (bad z i) ≤ (1/c)^(supp i).card * wt z i
      rw [show eventMass (bad z i) = _ from hmass,hcard i]
      apply hprob.trans_eq
      change ((compatible W y (Rval i) (zval z)).card:ℝ)/((roughPart y (Rval i)).totient:ℝ) = _
      unfold wt rawWeight
      rw [one_div,inv_pow]
      have hc0 : c^(roughPart y (Rval i)).primeFactors.card ≠ 0 := pow_ne_zero _ (by linarith)
      calc
        _ = ((c^(roughPart y (Rval i)).primeFactors.card)⁻¹ * c^(roughPart y (Rval i)).primeFactors.card) *
            ((compatible W y (Rval i) (zval z)).card:ℝ)/((roughPart y (Rval i)).totient:ℝ) := by
          rw [inv_mul_cancel₀ hc0,one_mul]
        _ = _ := by ring
    locality := by
      intro z i v w hvw
      let x := (dec z).symm v
      let x' := (dec z).symm w
      have hpow : ∀ p ∈ (roughPart y (Rval i)).primeFactors, ∃ j : Fin (g z).n,
          (g z).q j = p ∧ p^(roughPart y (Rval i)).factorization p ∣ CRTCore.block (g z) j := by
        intro p hp
        have hpN := primeFactors_subset_of_dvd' (hr z i) (NeZero.ne (g z).N) hp
        obtain ⟨j,hj⟩ := (g z).free_index p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hpN)
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpR : p ∈ (Rval i).primeFactors := by
          rw [CRTCore.rough_primes] at hp
          exact (Finset.mem_filter.mp hp).1
        have hfact : (roughPart y (Rval i)).factorization p = (Rval i).factorization p := by
          change (ESCDepthCRTCounting.block (Rval i) (CRTCore.high y (Rval i))).factorization p = _
          have hpH : p ∈ CRTCore.high y (Rval i) := by
            simpa only [CRTCore.rough_primes] using hp
          rw [ESCDepthCRTCounting.block_factor _ _ (CRTCore.high_sub _ _),if_pos hpH]
        refine ⟨j,hj,?_⟩
        rw [hfact,← hj]
        exact pow_dvd_pow _ ((g z).exponent_le (Rval i) (hR i).1 (hR i).2 j)
      have hxy := CRTCore.free_modEq_of_block_agree (g z) (roughPart y (Rval i))
        (CRTCore.rough_pos y (Rval i)).ne' hpow x x' (fun j hj => by
          have hj' : j ∈ supp i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
          have hh := hvw j hj'
          change (dec z) ((dec z).symm v) j = (dec z) ((dec z).symm w) j
          rw [(dec z).apply_symm_apply v, (dec z).apply_symm_apply w]
          exact hh)
      change ((g z).representative x : ZMod (Rval i)) ∈ W (Rval i) ↔
        ((g z).representative x' : ZMod (Rval i)) ∈ W (Rval i)
      rw [CRTCore.event_iff (g z) W (Rval i) _ _ (by have := hR i; omega)
        (hsplit i) (CRTCore.split_coprime y (Rval i)) (hs z i) (hr z i) x,
        CRTCore.event_iff (g z) W (Rval i) _ _ (by have := hR i; omega)
        (hsplit i) (CRTCore.split_coprime y (Rval i)) (hs z i) (hr z i) x']
      rw [show (x : ZMod (g z).N).val % roughPart y (Rval i) =
        (x' : ZMod (g z).N).val % roughPart y (Rval i) from hxy]
    exact_avoid := by
      intro z u
      constructor
      · intro ha i
        change ((g z).representative ((dec z).symm ((dec z) u)) : ZMod (Rval i)) ∉ W (Rval i)
        simpa only [Equiv.symm_apply_apply] using ha (Rval i) (hR i).1 (hR i).2
      · intro ha R hR0 hRB
        let i := J.symm ⟨R,Finset.mem_Icc.mpr ⟨hR0,hRB⟩⟩
        have hi : Rval i = R := congrArg Subtype.val (J.apply_symm_apply _)
        have hh := ha i
        change ((g z).representative ((dec z).symm ((dec z) u)) : ZMod (Rval i)) ∉ W (Rval i) at hh
        have hh' : ((g z).representative u : ZMod (Rval i)) ∉ W (Rval i) := by
          simpa only [Equiv.symm_apply_apply] using hh
        exact (congrArg (fun r : ℕ => ((g z).representative u : ZMod r) ∉ W r) hi).mp hh' }
  refine ⟨d,fun z => hMg z,?_,?_⟩
  · have ht (z : Fin (nz+1)) : d.total z = rawTotal W B y c (zval z) := by
      change (∑ i : Fin I.card,rawWeight W y c (Rval i) (zval z)) = _
      rw [J.sum_comp (fun R => rawWeight W y c R.val (zval z))]
      exact CRTCore.sum_subtype' I (fun R => rawWeight W y c R (zval z))
    change avg (fun z => d.total z) = _
    simp_rw [ht]
    exact CRTCore.avg_reindex Z E (rawTotal W B y c)
  · intro k lam
    let P := CRTCore.primeIndex g0 hM0
    have hl (z : Fin (nz+1)) (j : Fin g0.n) : d.load z j = rawLoad W B y c (zval z) (g0.q j) := by
      change (∑ i ∈ Finset.univ.filter (fun i => j ∈ supp i),wt z i) = _
      rw [Finset.sum_filter]
      let F (R : ℕ) : ℝ := if g0.q j ∣ roughPart y R then rawWeight W y c R (zval z) else 0
      calc
        _ = ∑ i : Fin I.card, F (Rval i) := by
          apply Finset.sum_congr rfl
          intro i _
          have he : j ∈ supp i ↔ g0.q j ∣ roughPart y (Rval i) := by
            simp [supp, CRTCore.support, Nat.mem_primeFactors, g0.hq j,
              (CRTCore.rough_pos y (Rval i)).ne']
          by_cases h : j ∈ supp i
          · rw [if_pos h]
            simp [F, he.mp h, wt]
          · rw [if_neg h]
            have hn : ¬ g0.q j ∣ roughPart y (Rval i) := fun h' => h (he.mpr h')
            exact (if_neg hn).symm
        _ = ∑ R : I, F R.val := J.sum_comp (fun R : I => F R.val)
        _ = ∑ R ∈ I, F R := CRTCore.sum_subtype' I F
        _ = _ := by unfold rawLoad I F; rw [Finset.sum_filter]
    let F (q : ℕ) := rawMean B y (fun z => (rawLoad W B y c z q / lam)^k)
    calc
      _ = ∑ j : Fin g0.n, F (g0.q j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp_rw [hl]
        exact CRTCore.avg_reindex Z E (fun z : ℕ => (rawLoad W B y c z (g0.q j) / lam)^k)
      _ = ∑ q : freePrimes B y, F q.val := P.sum_comp (fun q : freePrimes B y => F q.val)
      _ = _ := CRTCore.sum_subtype' (freePrimes B y) F

/-- Drop the CRTRealization premise from the v11.2 endpoint. The separate
    arithmetic branch still has to supply its deterministic arithmetic theorem. -/
theorem es_counting_one_quarter_mod840_of_arithmetic_only
    (hGRH : ESCDepthMain.DirichletGRH)
    (hArithmetic : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ArithmeticBounds (with840 esFamily) (3+ε))
    (α : ℝ) (hα : 0 < α) (hα' : α < 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(4+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((4+ε)*α)) ≤
          (((esGoodPrimes α X).filter (fun p => p % 840 = 1)).card:ℝ) :=
  es_counting_one_quarter_mod840_of_inputs hGRH hArithmetic crtRealization_with840_es α hα hα'

end
end PrimeAvoidanceV11
