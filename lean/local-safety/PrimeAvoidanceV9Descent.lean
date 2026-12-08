import PrimeAvoidanceV9StateBridge
import GeneralCRTFinite
import CRTNoncover.WeightedLocalSafetyDescent
import Mathlib.Data.Fintype.EquivFin

/-! Saturated CRT refinement with arbitrary locally safe sets. -/
namespace PrimeAvoidanceV9
open ESCDepthStretched ESCDepthCRTCounting
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

namespace SafetyDescent

private theorem mem_reduced (n r : ℕ) : r ∈ reducedRange n ↔ r < n ∧ Nat.Coprime r n := by
  simp [reducedRange]

private theorem modulus_dvd_lcm {B R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    R ∣ Nat.lcmUpto B := by
  obtain ⟨hR2,hRB⟩ := Finset.mem_Icc.mp hR
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,hRB⟩)

private theorem prime_mem_lcm {B q : ℕ} (hq : q ∈ (Nat.lcmUpto B).primeFactors) : q ≤ B := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hf := hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero B) (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.factorization_lcmUpto B hp] at hf
  by_contra! h
  simp [Nat.log_of_lt h] at hf

private theorem fiber_card_real (B M a : ℕ) (hM : 0 < M)
    (hd : M ∣ Nat.lcmUpto B) (ha : a ∈ reducedRange M) :
    ((residueSpace B M a).card : ℝ) = ((Nat.lcmUpto B).totient:ℝ)/(M.totient:ℝ) := by
  have he : residueSpace B M a = (reducedRange (Nat.lcmUpto B)).filter (fun r => r%M=a) := by
    ext r; simp [residueSpace,reducedRange,and_assoc]
  have hh := reduced_fiber_ratio (Nat.lcmUpto B) M a (Nat.lcmUpto_pos B) hM hd ha
  rw [← he] at hh
  have hL : 0 < ((Nat.lcmUpto B).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hφ : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  apply (eq_div_iff hφ.ne').mpr
  rw [inv_eq_one_div] at hh
  have h := (div_eq_div_iff hL.ne' hφ.ne').mp hh
  simpa using h

private theorem fiber_nonempty (B M a : ℕ) (hM : 0 < M)
    (hd : M ∣ Nat.lcmUpto B) (ha : a ∈ reducedRange M) : (residueSpace B M a).Nonempty := by
  apply Finset.card_pos.mp
  have h := fiber_card_real B M a hM hd ha
  have hL : 0 < ((Nat.lcmUpto B).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hφ : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hp : 0 < ((residueSpace B M a).card:ℝ) := by rw [h]; positivity
  exact_mod_cast hp

private theorem fiber_average (B M : ℕ) (hM : 0 < M) (hd : M ∣ Nat.lcmUpto B)
    (A : Finset ℕ) (hA : A ⊆ reducedRange M) (hn : A.Nonempty) (P : ℕ → Prop) :
    let U := (reducedRange (Nat.lcmUpto B)).filter (fun r => r%M ∈ A)
    (∑ a ∈ A, (((residueSpace B M a).filter P).card:ℝ)/((residueSpace B M a).card:ℝ))/(A.card:ℝ) =
      ((U.filter P).card:ℝ)/(U.card:ℝ) := by
  classical
  dsimp only
  let L := Nat.lcmUpto B
  let U := (reducedRange L).filter (fun r => r%M ∈ A)
  let c : ℝ := (L.totient:ℝ)/(M.totient:ℝ)
  have hc : 0 < c := by
    dsimp [c,L]
    exact div_pos (by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B))
      (by exact_mod_cast Nat.totient_pos.mpr hM)
  have ha0 : 0 < (A.card:ℝ) := by exact_mod_cast hn.card_pos
  have hcard (P : ℕ → Prop) :
      (∑ a ∈ A, ((residueSpace B M a).filter P).card) = (U.filter P).card := by
    let T := (reducedRange L).filter P
    have hh := Finset.sum_card_fiberwise_eq_card_filter T A (fun r => r%M)
    have he (a : ℕ) : (residueSpace B M a).filter P = T.filter (fun r => r%M=a) := by
      ext r; simp [residueSpace,T,reducedRange,L]; tauto
    have hu : U.filter P = T.filter (fun r => r%M ∈ A) := by
      ext r; simp [U,T]; tauto
    simpa only [he,hu] using hh
  have htotal : (U.card:ℝ) = (A.card:ℝ)*c := by
    have h := hcard (fun _ => True)
    simp only [Finset.filter_true] at h
    have hh : (∑ a ∈ A, ((residueSpace B M a).card:ℝ)) = (U.card:ℝ) := by exact_mod_cast h
    rw [Finset.sum_congr rfl (fun a ha => fiber_card_real B M a hM hd (hA ha))] at hh
    simpa [c,L,nsmul_eq_mul] using hh.symm
  rw [Finset.sum_congr rfl (fun a ha => by rw [fiber_card_real B M a hM hd (hA ha)])]
  rw [← Finset.sum_div]
  have hs : (∑ a ∈ A, (((residueSpace B M a).filter P).card:ℝ)) = ((U.filter P).card:ℝ) := by exact_mod_cast hcard P
  rw [hs,htotal]
  change ((U.filter P).card:ℝ) / c / (A.card:ℝ) = ((U.filter P).card:ℝ) / ((A.card:ℝ)*c)
  rw [div_div,mul_comm c]

private theorem block_log (B : ℕ) (F : Finset ℕ) (hF : F ⊆ (Nat.lcmUpto B).primeFactors) :
    Real.log (block (Nat.lcmUpto B) F:ℝ) ≤ (F.card:ℝ)*Real.log (B:ℝ) := by
  unfold block
  rw [Nat.cast_prod,Real.log_prod]
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors (hF hq)
    rw [Nat.factorization_lcmUpto B hp]
    have hB0 : B ≠ 0 := by
      intro h
      have hh := hF hq
      subst B
      simp [Nat.lcmUpto] at hh
    exact Real.log_le_log (by exact_mod_cast (pow_pos hp.pos (Nat.log q B))) (by exact_mod_cast Nat.pow_log_le_self q hB0)
  · intro q hq
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hF hq)).ne_zero

private abbrev L (B : ℕ) := Nat.lcmUpto B
private abbrev primes (B : ℕ) := (L B).primeFactors

private structure State (B : ℕ) (S : SafetyFamily) where
  fixed : Finset ℕ
  hfixed : fixed ⊆ primes B
  a : ℕ
  ha : a ∈ reducedRange (block (L B) fixed)
  hsafe : ∀ q ∈ fixed, a % q ∈ S q

private def State.M {B S} (s : State B S) : ℕ := block (L B) s.fixed

private theorem State.pos {B S} (s : State B S) : 0 < s.M :=
  block_pos _ _ s.hfixed

private theorem State.dvd {B S} (s : State B S) : s.M ∣ L B :=
  ⟨block (L B) (primes B \ s.fixed), (block_split _ (Nat.lcmUpto_ne_zero B) _ s.hfixed).symm⟩

private theorem State.factors {B S} (s : State B S) : s.M.primeFactors = s.fixed :=
  block_primeFactors _ _ s.hfixed

private def event (W : Family) (R r : ℕ) : Prop := (r : ZMod R) ∈ W R

private def State.mass {B S} (s : State B S) (W : Family) (R : ℕ) : ℝ :=
  (((residueSpace B s.M s.a).filter (event W R)).card : ℝ) /
    ((residueSpace B s.M s.a).card : ℝ)

private def State.free {B S} (s : State B S) (R : ℕ) : Finset ℕ :=
  R.primeFactors \ s.fixed

private def State.pot {B S} (s : State B S) (W : Family) (c : ℝ) : ℝ :=
  ∑ R ∈ Finset.Icc 2 B, c^(s.free R).card * s.mass W R

private def State.load {B S} (s : State B S) (W : Family) (c : ℝ) (q : ℕ) : ℝ :=
  ∑ R ∈ (Finset.Icc 2 B).filter (fun R => q ∈ s.free R), c^(s.free R).card * s.mass W R

private theorem State.mass_nonneg {B S} (s : State B S) (W : Family) (R : ℕ) : 0 ≤ s.mass W R :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem State.pot_nonneg {B S} (s : State B S) (W : Family) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ s.pot W c :=
  Finset.sum_nonneg fun R _ => mul_nonneg (pow_nonneg hc _) (s.mass_nonneg W R)

private def initial (B : ℕ) (S : SafetyFamily) : State B S where
  fixed := ∅
  hfixed := Finset.empty_subset _
  a := 0
  ha := by simp [block, reducedRange]
  hsafe := by simp

private theorem initial_mass {B R : ℕ} {W : Family} {S : SafetyFamily}
    (hBarrier : SafetyBarrier W S) (hR : R ∈ Finset.Icc 2 B) :
    (initial B S).mass W R = ((W R).card : ℝ) / (R.totient : ℝ) := by
  classical
  obtain ⟨hR2,hRB⟩ := Finset.mem_Icc.mp hR
  have hRpos : 0 < R := by omega
  let : NeZero R := ⟨hRpos.ne'⟩
  have hspace : residueSpace B (initial B S).M (initial B S).a = reducedRange (L B) := by
    ext r
    simp [initial, State.M, block, residueSpace, reducedRange, Nat.mod_one]
  have hmod (r : ℕ) : event W R (r % R) ↔ event W R r := by
    simp only [event, ZMod.natCast_mod]
  have himage : (reducedRange R).filter (event W R) = (W R).image ZMod.val := by
    ext r
    simp only [Finset.mem_filter, mem_reduced, Finset.mem_image]
    constructor
    · rintro ⟨⟨hr,_⟩,hw⟩
      exact ⟨(r : ZMod R),hw,by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr]⟩
    · rintro ⟨x,hx,rfl⟩
      have hlt := ZMod.val_lt x
      have hw : event W R x.val := by simpa only [event, ZMod.natCast_zmod_val] using hx
      exact ⟨⟨hlt,(hBarrier R x.val hR2 hlt hw).1⟩,hw⟩
  have hcard : ((reducedRange R).filter (event W R)).card = (W R).card := by
    rw [himage, Finset.card_image_of_injective _ (ZMod.val_injective R)]
  unfold State.mass
  rw [hspace,reducedRange_card]
  simpa only [hmod, hcard] using reduced_uniform_projection (L B) R (Nat.lcmUpto_pos B)
    hRpos (modulus_dvd_lcm hR) (event W R)

private theorem initial_pot {B : ℕ} {W : Family} {S : SafetyFamily}
    (hBarrier : SafetyBarrier W S) (c : ℝ) :
    (initial B S).pot W c = density W c B := by
  unfold State.pot
  change _ = ∑ R ∈ Finset.Icc 2 B, c^R.primeFactors.card * ((W R).card:ℝ) / (R.totient:ℝ)
  apply Finset.sum_congr rfl
  intro R hR
  rw [initial_mass hBarrier hR]
  simp [State.free, initial, mul_div_assoc]

private theorem event_mod (W : Family) (R r : ℕ) : event W R (r%R) ↔ event W R r := by
  simp only [event, ZMod.natCast_mod]

/-- Uniform event mass does not change when an independent coordinate is fixed:
the event depends only on the complement of the newly fixed coordinate. -/
private theorem mass_constant {B R M a D N m b : ℕ} (W : Family)
    (hD : 0 < D) (hN : 0 < N) (hDN : N*D = L B) (hND : N.Coprime D)
    (hM : M ∣ N) (hm : m = M*D) (hbase : b % M = a)
    (_ha : a ∈ reducedRange M) (hb : b ∈ reducedRange m)
    (hR : R ∣ N) :
    (((residueSpace B m b).filter (event W R)).card:ℝ) /
        ((residueSpace B m b).card:ℝ) =
      (((residueSpace B M a).filter (event W R)).card:ℝ) /
        ((residueSpace B M a).card:ℝ) := by
  classical
  change N*D = Nat.lcmUpto B at hDN
  let A := (reducedRange N).filter (fun n => n % M = a)
  let A' := A.filter (event W R)
  let T := reducedRange D
  let T' : Finset ℕ := {b%D}
  have hMD : M.Coprime D := (hND.symm.coprime_dvd_right hM).symm
  have hd : D ∣ m := by rw [hm]; exact dvd_mul_left _ _
  have hmd : M ∣ m := by rw [hm]; exact dvd_mul_right _ _
  have hmodR (x : ℕ) : event W R (x%N) ↔ event W R x := by
    rw [← event_mod W R (x%N), Nat.mod_mod_of_dvd x hR, event_mod]
  have hcopB : Nat.Coprime (b%D) D :=
    (GeneralCRTProof.CRTState.mod_coprime b D).mpr (Nat.Coprime.coprime_dvd_right hd ((mem_reduced _ _).mp hb).2)
  have hrect : residueSpace B M a = pair N D A T := by
    ext r
    rw [mem_pair]
    simp only [residueSpace, A, T, Finset.mem_filter, Finset.mem_range, mem_reduced]
    rw [← hDN, Nat.mod_mod_of_dvd r hM,
      GeneralCRTProof.CRTState.mod_coprime, GeneralCRTProof.CRTState.mod_coprime]
    constructor
    · rintro ⟨hr,hco,hrM⟩
      exact ⟨hr,⟨⟨Nat.mod_lt _ hN,hco.coprime_dvd_right (dvd_mul_right N D)⟩,hrM⟩,
        Nat.mod_lt _ hD,hco.coprime_dvd_right (dvd_mul_left D N)⟩
    · rintro ⟨hr,⟨⟨_,hcN⟩,hrM⟩,_,hcD⟩
      exact ⟨hr,hcN.mul_right hcD,hrM⟩
  have hrect' : residueSpace B m b = pair N D A T' := by
    ext r
    rw [mem_pair]
    simp only [residueSpace, A, T', Finset.mem_filter, Finset.mem_range, mem_reduced,
      Finset.mem_singleton]
    rw [← hDN, Nat.mod_mod_of_dvd r hM,GeneralCRTProof.CRTState.mod_coprime]
    constructor
    · rintro ⟨hr,hco,hrb⟩
      exact ⟨hr,⟨⟨Nat.mod_lt _ hN,hco.coprime_dvd_right (dvd_mul_right N D)⟩,by
        rw [← Nat.mod_mod_of_dvd r hmd,hrb,hbase]⟩,by
        rw [← Nat.mod_mod_of_dvd r hd,hrb]⟩
    · rintro ⟨hr,⟨⟨_,hcN⟩,hra⟩,hrb⟩
      have hcD : r.Coprime D := (GeneralCRTProof.CRTState.mod_coprime r D).mp (hrb ▸ hcopB)
      refine ⟨hr,hcN.mul_right hcD,?_⟩
      have he : r ≡ b [MOD M*D] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hMD).mp ⟨hra.trans hbase.symm,hrb⟩
      have hlt := ((mem_reduced _ _).mp hb).1
      rw [← hm] at he
      exact (show r % m = b % m from he).trans (Nat.mod_eq_of_lt hlt)
  have hit_eq (Q : Finset ℕ) :
      (pair N D A Q).filter (event W R) = pair N D A' Q := by
    ext r
    rw [Finset.mem_filter,mem_pair,mem_pair]
    simp only [A',Finset.mem_filter,hmodR]
    tauto
  have hA (r : ℕ) (hr : r ∈ A) : r < N := ((mem_reduced _ _).mp (Finset.mem_filter.mp hr).1).1
  have hA' (r : ℕ) (hr : r ∈ A') : r < N := hA r (Finset.mem_filter.mp hr).1
  have hT (r : ℕ) (hr : r ∈ T) : r < D := ((mem_reduced _ _).mp hr).1
  have hT' (r : ℕ) (hr : r ∈ T') : r < D := by
    rw [show r = b%D from Finset.mem_singleton.mp hr]
    exact Nat.mod_lt _ hD
  rw [hrect,hrect',hit_eq,hit_eq,pair_card _ _ hN hD hND A' T' hA' hT',
    pair_card _ _ hN hD hND A T' hA hT',pair_card _ _ hN hD hND A' T hA' hT,
    pair_card _ _ hN hD hND A T hA hT]
  have hTc : (T.card : ℝ) ≠ 0 := by
    change ((reducedRange D).card : ℝ) ≠ 0
    rw [reducedRange_card]
    exact_mod_cast (Nat.totient_pos.mpr hD).ne'
  simp only [T', Finset.card_singleton, mul_one, Nat.cast_mul]
  rw [mul_div_mul_right _ _ hTc]

private theorem lifted_safe_density {D q : ℕ} (hD : 0 < D) (hq : q.Prime)
    (hqd : q ∣ D) {S : SafetyFamily} {η : ℝ} (hSafety : LocalSafety S η) :
    η * ((reducedRange D).card : ℝ) ≤
      (((reducedRange D).filter (fun r => r % q ∈ S q)).card : ℝ) := by
  classical
  let P : ℕ → Prop := fun r => r ∈ S q
  have hSub (k : DecidablePred P) : @Finset.filter ℕ P k (reducedRange q) = S q := by
    ext r
    simp only [Finset.mem_filter, mem_reduced,P]
    exact ⟨fun h => h.2, fun h => ⟨(hSafety q hq).1 r h,h⟩⟩
  have h := reduced_uniform_projection D q hD hq.pos hqd P
  rw [hSub, ← reducedRange_card D] at h
  rw [Nat.totient_prime hq] at h
  push_cast [show 1 ≤ q by exact hq.one_lt.le] at h
  have hq0 : 0 < (q : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast hq.one_lt)
  have hDc : 0 < ((reducedRange D).card : ℝ) := by
    rw [reducedRange_card]
    exact_mod_cast Nat.totient_pos.mpr hD
  apply (le_div_iff₀ hDc).1
  have hg : (((reducedRange D).filter (fun r => r%q ∈ S q)).card : ℝ) /
      ((reducedRange D).card : ℝ) = (S q).card / ((q:ℝ)-1) := by
    convert h using 4
    ext r
    simp [P]
  rw [hg]
  exact (le_div_iff₀ hq0).2 (hSafety q hq).2

private theorem step {W : Family} {S : SafetyFamily} {η c : ℝ}
    (hSafety : LocalSafety S η) (hη : 0 < η) (hc : 0 < c)
    {B : ℕ} (s : State B S) {q : ℕ} (hq : q ∈ primes B \ s.fixed) :
    ∃ t : State B S, t.fixed = insert q s.fixed ∧ t.a % s.M = s.a ∧
      (1 - 1/(c*η)) * s.load W c q ≤ s.pot W c - t.pot W c := by
  classical
  obtain ⟨hqL,hqfree⟩ := Finset.mem_sdiff.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqL
  have hSub : ({q} : Finset ℕ) ⊆ primes B := by simpa using hqL
  let D := block (L B) {q}
  let N := block (L B) (primes B \ {q})
  have hD : 0 < D := block_pos _ _ hSub
  have hN : 0 < N := block_pos _ _ Finset.sdiff_subset
  have hDN : D*N = L B := block_split _ (Nat.lcmUpto_ne_zero B) _ hSub
  have hND : N.Coprime D := (block_coprime _ _ hSub).symm
  have hqD : q ∣ D := Nat.dvd_of_mem_primeFactors (by
    change q ∈ (block (L B) {q}).primeFactors
    rw [block_primeFactors _ _ hSub]; simp)
  have hMdiv : s.M ∣ N := by
    apply dvd_block (L B) s.M (Nat.lcmUpto_ne_zero B) s.pos.ne' s.dvd _ Finset.sdiff_subset
    rw [s.factors]
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨s.hfixed hp,?_⟩
    rintro h
    have hpq := Finset.mem_singleton.mp h
    exact hqfree (hpq ▸ hp)
  have hMD := (hND.symm.coprime_dvd_right hMdiv).symm
  let m := s.M*D
  have hM : 0 < m := Nat.mul_pos s.pos hD
  have hsM : s.M ∣ m := dvd_mul_right _ _
  have hDm : D ∣ m := dvd_mul_left _ _
  let F := insert q s.fixed
  have hF : F ⊆ primes B := Finset.insert_subset hqL s.hfixed
  have hFM : block (L B) F = m := by
    simp [F, m, State.M, D, block, Finset.prod_insert hqfree, mul_comm]
  have hmL : m ∣ L B := by
    rw [← hFM]
    exact ⟨block (L B) (primes B \ F), (block_split _ (Nat.lcmUpto_ne_zero B) _ hF).symm⟩
  let A0 := (reducedRange m).filter (fun a => a % s.M = s.a)
  let A := A0.filter (fun a => a%q ∈ S q)
  let V := (reducedRange D).filter (fun a => a%q ∈ S q)
  have hA0 : A0 ⊆ reducedRange m := Finset.filter_subset _ _
  have hA : A ⊆ A0 := Finset.filter_subset _ _
  have hA0rect : A0 = pair s.M D {s.a} (reducedRange D) := by
    ext a
    rw [mem_pair]
    simp only [A0,Finset.mem_filter,mem_reduced,Finset.mem_singleton,GeneralCRTProof.CRTState.mod_coprime]
    change (a < s.M*D ∧ Nat.Coprime a (s.M*D)) ∧ a%s.M=s.a ↔ _
    constructor
    · rintro ⟨⟨ha,hc⟩,hm⟩
      exact ⟨ha,hm,Nat.mod_lt _ hD,Nat.Coprime.coprime_dvd_right hDm hc⟩
    · rintro ⟨ha,hm,_,hd⟩
      have hca : Nat.Coprime a s.M := (GeneralCRTProof.CRTState.mod_coprime a s.M).mp (by
        rw [hm]; exact ((mem_reduced _ _).mp s.ha).2)
      exact ⟨⟨ha,hca.mul_right hd⟩,hm⟩
  have hArect : A = pair s.M D {s.a} V := by
    ext a
    simp only [A,V,hA0rect,Finset.mem_filter,mem_pair,Nat.mod_mod_of_dvd _ hqD]
    tauto
  have hcard0 : A0.card=(reducedRange D).card := by
    rw [hA0rect,pair_singleton_card s.M D s.pos hD hMD s.a ((mem_reduced _ _).mp s.ha).1 _
      (fun r hr => ((mem_reduced D r).mp hr).1)]
  have hcardA : A.card=V.card := by
    rw [hArect,pair_singleton_card s.M D s.pos hD hMD s.a ((mem_reduced _ _).mp s.ha).1 _
      (fun r hr => ((mem_reduced D r).mp (Finset.mem_filter.mp hr).1).1)]
  have hdensity : η * (A0.card : ℝ) ≤ A.card := by
    rw [hcard0,hcardA]
    exact lifted_safe_density hD hqp hqD hSafety
  have hA0n : A0.Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard0,reducedRange_card]
    exact Nat.totient_pos.mpr hD
  have hAn : A.Nonempty := by
    apply Finset.card_pos.mp
    have hpositive : 0 < (A0.card : ℝ) := by exact_mod_cast hA0n.card_pos
    exact_mod_cast (mul_pos hη hpositive).trans_le hdensity
  let f (R a : ℕ) : ℝ := (((residueSpace B m a).filter (event W R)).card:ℝ) /
      ((residueSpace B m a).card:ℝ)
  have hU : (reducedRange (L B)).filter (fun r => r%m ∈ A0) = residueSpace B s.M s.a := by
    ext r
    simp only [Finset.mem_filter,A0,mem_reduced,residueSpace,Finset.mem_range]
    rw [Nat.mod_mod_of_dvd _ hsM,GeneralCRTProof.CRTState.mod_coprime]
    constructor
    · rintro ⟨⟨hr,hco'⟩,⟨_,_⟩,ha⟩; exact ⟨hr,hco',ha⟩
    · rintro ⟨hr,hco',ha⟩
      exact ⟨⟨hr,hco'⟩,⟨Nat.mod_lt _ hM,Nat.Coprime.coprime_dvd_right hmL hco'⟩,ha⟩
  have hmean (R : ℕ) : (∑ a ∈ A0, f R a) = (A0.card:ℝ)*s.mass W R := by
    have hv := fiber_average B m hM hmL A0 hA0 hA0n (event W R)
    dsimp only at hv
    rw [hU] at hv
    have hne : (A0.card : ℝ) ≠ 0 := by exact_mod_cast hA0n.card_ne_zero
    have hcast := (div_eq_iff hne).mp hv
    simpa only [f,State.mass,mul_comm] using hcast
  have hconst (R : ℕ) (hR : R ∈ Finset.Icc 2 B)
      (hqr : q ∉ s.free R) (a : ℕ) (ha : a ∈ A) : f R a = s.mass W R := by
    have hR0 : R ≠ 0 := by have := (Finset.mem_Icc.mp hR).1; omega
    have hRL := modulus_dvd_lcm hR
    have hRN : R ∣ N := by
      apply dvd_block (L B) R (Nat.lcmUpto_ne_zero B) hR0 hRL _ Finset.sdiff_subset
      intro p hp
      refine Finset.mem_sdiff.mpr ⟨GeneralCRTProof.CRTState.primeFactors_subset_of_dvd
        (Nat.lcmUpto_ne_zero B) hRL hp, ?_⟩
      intro hpq
      have he := Finset.mem_singleton.mp hpq
      exact hqr (Finset.mem_sdiff.mpr ⟨he ▸ hp,hqfree⟩)
    exact mass_constant W hD hN (by rw [mul_comm]; exact hDN) hND hMdiv rfl
      (Finset.mem_filter.mp (hA ha)).2 s.ha (hA0 (hA ha)) hRN
  obtain ⟨a,ha,hdrop⟩ := CRTNoncover.weighted_local_safety_descent A0 A hA hAn
    (Finset.Icc 2 B) (fun R => q ∈ s.free R) c η hc hη hdensity
    (fun R => c^(s.free R).card) (s.mass W) f
    (fun _ _ => pow_nonneg hc.le _) (fun R _ => s.mass_nonneg W R)
    (fun _ _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun R _ => hmean R) hconst
  let t : State B S := {
    fixed := F, hfixed := hF, a := a
    ha := by rw [hFM]; exact hA0 (hA ha)
    hsafe := by
      intro p hp
      rcases Finset.mem_insert.mp hp with hpq | hpold
      · subst p
        exact (Finset.mem_filter.mp ha).2
      · have hpd : p ∣ s.M := Nat.dvd_of_mem_primeFactors (by rw [s.factors]; exact hpold)
        rw [← Nat.mod_mod_of_dvd a hpd, (Finset.mem_filter.mp (hA ha)).2]
        exact s.hsafe p hpold }
  have htM : t.M = m := hFM
  have htMass (R : ℕ) : t.mass W R = f R a := by simp only [State.mass, htM, f]; rfl
  have htFree (R : ℕ) : t.free R = (s.free R).erase q := by
    ext p
    simp [State.free,t,F,and_left_comm,and_assoc,ne_comm]
  have htPow (R : ℕ) : c^(t.free R).card =
      if q ∈ s.free R then c^(s.free R).card / c else c^(s.free R).card := by
    rw [htFree]
    split_ifs with h
    · rw [Finset.card_erase_of_mem h]
      have hp : 0 < (s.free R).card := Finset.card_pos.mpr ⟨q,h⟩
      apply (eq_div_iff hc.ne').2
      rw [← pow_succ, Nat.sub_add_cancel hp]
    · rw [Finset.erase_eq_of_notMem h]
  refine ⟨t,rfl,(Finset.mem_filter.mp (hA ha)).2,?_⟩
  unfold State.pot State.load
  have htEq : (∑ R ∈ Finset.Icc 2 B, c^(t.free R).card * t.mass W R) =
      ∑ R ∈ Finset.Icc 2 B, (if q ∈ s.free R then c^(s.free R).card / c else c^(s.free R).card) * f R a :=
    Finset.sum_congr rfl (fun R _ => by rw [htPow,htMass])
  rw [htEq]
  linarith

private abbrev State.remaining {B S} (s : State B S) := primes B \ s.fixed

private def State.index {B S} (s : State B S) : Fin s.remaining.card ≃ (s.remaining : Type) :=
  (Finset.equivFinOfCardEq (s := s.remaining) rfl).symm

private def State.toCRT {B S} (s : State B S) : CRTState B := by
  classical
  let q (i : Fin s.remaining.card) := (s.index i).val
  have hqL (i : Fin s.remaining.card) : q i ∈ primes B :=
    (Finset.mem_sdiff.mp (s.index i).property).1
  have hqM (i : Fin s.remaining.card) : q i ∉ s.fixed :=
    (Finset.mem_sdiff.mp (s.index i).property).2
  have hq (i : Fin s.remaining.card) : (q i).Prime := Nat.prime_of_mem_primeFactors (hqL i)
  have hinj : Function.Injective q := fun i j hj => s.index.injective (Subtype.ext hj)
  have hp : (∏ i, q i ^ Nat.log (q i) B) = block (L B) s.remaining := by
    have he (i : Fin s.remaining.card) : Nat.log (q i) B = (L B).factorization (q i) :=
      (Nat.factorization_lcmUpto B (hq i)).symm
    simp_rw [he]
    calc
      _ = ∏ p : (s.remaining : Type), p.val^(L B).factorization p.val :=
        Equiv.prod_comp s.index (fun p : (s.remaining : Type) => p.val^(L B).factorization p.val)
      _ = _ := Finset.prod_coe_sort s.remaining (fun p : ℕ => p^(L B).factorization p)
  exact {
    M := s.M, a := s.a, n := s.remaining.card, q := q
    hM := s.pos, ha := ((mem_reduced _ _).mp s.ha).1, hcop := ((mem_reduced _ _).mp s.ha).2
    hprime := hq, hqB := fun i => prime_mem_lcm (hqL i), hinj := hinj
    hprod := by rw [hp]; exact block_split _ (Nat.lcmUpto_ne_zero B) _ s.hfixed
    hcopBlock := fun i => (((hq i).coprime_iff_not_dvd.mpr (fun hd =>
      hqM i (s.factors ▸ Nat.mem_primeFactors.mpr ⟨hq i,hd,s.pos.ne'⟩))).pow_left _).symm
    hpair := fun i j hij => Nat.coprime_pow_primes _ _ (hq i) (hq j) (fun he => hij (hinj he)) }

private theorem State.support_map {B S} (s : State B S) {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) :
    (s.toCRT.support R).map ⟨s.toCRT.q,s.toCRT.hinj⟩ = s.free R := by
  classical
  have hR0 : R ≠ 0 := by have := (Finset.mem_Icc.mp hR).1; omega
  have hRL := modulus_dvd_lcm hR
  ext q
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, CRTState.support, Finset.mem_filter,
    Finset.mem_univ, true_and, State.free, Finset.mem_sdiff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨s.toCRT.hprime i,hi,hR0⟩,
      (Finset.mem_sdiff.mp (s.index i).property).2⟩
  · rintro ⟨hq,hqfree⟩
    have hqL := GeneralCRTProof.CRTState.primeFactors_subset_of_dvd
      (Nat.lcmUpto_ne_zero B) hRL hq
    let i := s.index.symm ⟨q,Finset.mem_sdiff.mpr ⟨hqL,hqfree⟩⟩
    have he : s.toCRT.q i = q := by
      change (s.index i).val = q
      simp [i]
    exact ⟨i,he.symm ▸ Nat.dvd_of_mem_primeFactors hq,he⟩

private theorem State.crt_weight {B S} (s : State B S) (W : Family) (c : ℝ)
    {R : ℕ} (hR : R ∈ Finset.Icc 2 B) : s.toCRT.weight W c R = c^(s.free R).card * s.mass W R := by
  have hsize := congrArg Finset.card (s.support_map hR)
  rw [Finset.card_map] at hsize
  unfold CRTState.weight
  rw [hsize]
  simp only [CRTState.prob, State.mass, show s.toCRT.M = s.M from rfl,
    show s.toCRT.a = s.a from rfl]
  apply congrArg (fun (T : Finset ℕ) =>
    c^(s.free R).card * ((T.card : ℝ) / (residueSpace B s.M s.a).card))
  ext r
  simp [event]

private theorem State.crt_load {B S} (s : State B S) (W : Family) (c : ℝ)
    (i : Fin s.toCRT.n) : s.toCRT.load W c i = s.load W c (s.toCRT.q i) := by
  unfold CRTState.load State.load
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro R hR
  rw [s.crt_weight W c hR]
  have hm : s.toCRT.q i ∈ s.free R ↔ i ∈ s.toCRT.support R := by
    rw [← s.support_map hR]
    exact Finset.mem_map' (f := ⟨s.toCRT.q,s.toCRT.hinj⟩)
  simp only [hm]

private def Move {B S} (s t : State B S) : Prop :=
  ∃ q ∈ s.remaining, t.fixed = insert q s.fixed

private theorem fixed_card_of_chain {B S} {n : ℕ} {s t : State B S}
    (h : CRTNoncover.DescentChain Move n s t) : t.fixed.card = s.fixed.card+n := by
  induction h with
  | nil _ => simp
  | cons hm _ ih =>
    obtain ⟨q,hq,he⟩ := hm
    rw [ih,he,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2]
    omega

/-- General weighted CRT descent with constant threshold, preserving the
given local safety sets without a fixed initial progression. -/
theorem weighted_local_safety_descent : WeightedLocalSafetyDescent := by
  intro W S η c ell hη _hη1 hcη hell hSafety hBarrier
  have hδ : 0 < (1 - 1/(c*η)) := by
    have hp : 0 < c*η := by linarith
    exact sub_pos.mpr ((div_lt_iff₀ hp).2 (by simpa using hcη))
  have hc : 0 < c := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hη.le
    linarith
  let k := (1 - 1/(c*η))*ell
  have hk : 0 < k := mul_pos hδ hell
  let C := max 1 (1/k)
  refine ⟨C,le_max_left _ _,?_⟩
  intro B H hB hH hDensity
  let s0 := initial B S
  have h0 : s0.pot W c ≤ H := by rw [show s0.pot W c = density W c B from initial_pot hBarrier c]; exact hDensity
  let move' (s t : State B S) : Prop := Move s t ∧ t.pot W c ≤ s.pot W c
  obtain ⟨j,t,htchain,htstop,htcount⟩ := CRTNoncover.fixed_coordinate_load_bound move'
    (fun (s : State B S) => s.remaining) (fun s q => s.load W c q)
    (fun s => s.pot W c) s0 c η ell H hcη hell
    (fun s => s.pot_nonneg W c hc.le) h0
    (by
      intro s q hq hload
      obtain ⟨t,hfix,_,hd⟩ := step hSafety hη hc s hq
      have hpos := mul_pos hδ (hell.trans hload)
      exact ⟨t,⟨⟨q,hq,hfix⟩,by linarith⟩,hd⟩)
  have hChain {j : ℕ} {a b : State B S} (ch : CRTNoncover.DescentChain move' j a b) :
      CRTNoncover.DescentChain Move j a b ∧ b.pot W c ≤ a.pot W c := by
    induction ch with
    | nil a => exact ⟨.nil a,le_rfl⟩
    | cons h _ ih => exact ⟨.cons h.1 ih.1,ih.2.trans h.2⟩
  have htcard : t.fixed.card=j := by simpa [s0,initial] using fixed_card_of_chain (hChain htchain).1
  have htH : t.pot W c ≤ H := (hChain htchain).2.trans h0
  have htspace := fiber_nonempty B t.M t.a t.pos t.dvd t.ha
  have hsafe : ∀ q : ℕ, q.Prime → q ∣ t.toCRT.M → t.toCRT.a % q ∈ S q := by
    intro q hq hd
    apply t.hsafe
    rw [← t.factors]
    exact Nat.mem_primeFactors.mpr ⟨hq,hd,t.pos.ne'⟩
  refine ⟨{
    state := t.toCRT
    hspace := htspace
    hsafe := hsafe
    hsum := (Finset.sum_congr rfl (fun R hR => t.crt_weight W c hR)).le.trans htH
    hload := fun i => (t.crt_load W c i) ▸ htstop _ (t.index i).property
    hzero := fun R hR hs => prob_zero_of_safe_fixed t.toCRT hBarrier hsafe hR hs
    hlogM := ?_ }⟩
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hlog : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg hB1
  have hCj : (j:ℝ) ≤ C*H := by
    apply htcount.trans
    rw [div_eq_mul_inv, mul_comm]
    have hi : ((1 - 1/(c*η))*ell)⁻¹ ≤ C := by
      simpa only [one_div, k, C] using le_max_right (1:ℝ) (1/k)
    exact mul_le_mul_of_nonneg_right hi (by linarith)
  calc
    Real.log (t.toCRT.M:ℝ) ≤ (t.fixed.card:ℝ)*Real.log (B:ℝ) := block_log B _ t.hfixed
    _ ≤ C*H*Real.log (B:ℝ) := by rw [htcard]; exact mul_le_mul_of_nonneg_right hCj hlog
    _ ≤ C*H*logScale B := by
      apply mul_le_mul_of_nonneg_left (by unfold logScale; linarith)
      exact mul_nonneg (by dsimp [C]; linarith [le_max_left 1 (1/k)]) (by linarith)

/-- Begin with the four saturated CRT blocks above 840. The occupied
class has constant mass 1 / phi(840), regardless of the block sizes. -/
private theorem initial840 {B : ℕ} {W : Family} {S : SafetyFamily} {c : ℝ}
    (hB : 840 ≤ B) (hc : 1 ≤ c) (hBarrier : SafetyBarrier W S)
    (hOne : ∀ q ∈ (840:ℕ).primeFactors, 1 ∈ S q) :
    ∃ s : State B S, 840 ∣ s.M ∧ s.a % 840 = 1 ∧ s.fixed.card ≤ 4 ∧
      s.pot W c ≤ 192*density W c B := by
  classical
  have h840L : 840 ∣ L B := modulus_dvd_lcm (Finset.mem_Icc.mpr ⟨by decide,hB⟩)
  let F := (840:ℕ).primeFactors
  have hF : F ⊆ primes B := fun _ hq => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
    (Nat.dvd_of_mem_primeFactors hq).trans h840L,Nat.lcmUpto_ne_zero B⟩
  let M := block (L B) F
  have hM : 0 < M := block_pos _ _ hF
  have hML : M ∣ L B := ⟨block (L B) (primes B \ F),
    (block_split _ (Nat.lcmUpto_ne_zero B) _ hF).symm⟩
  have h840M : 840 ∣ M :=
    dvd_block (L B) 840 (Nat.lcmUpto_ne_zero B) (by decide) h840L F hF (fun _ h => h)
  have hFc : F.card ≤ 4 := by
    have h2 : Nat.Prime 2 := by norm_num
    have h3 : Nat.Prime 3 := by norm_num
    have h5 : Nat.Prime 5 := by norm_num
    have h7 : Nat.Prime 7 := by norm_num
    change (Nat.primeFactors (((2:ℕ)^3*3)*5*7)).card ≤ 4
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), h2.primeFactors,h3.primeFactors,h5.primeFactors,h7.primeFactors]
    decide
  let A := (reducedRange M).filter (fun a => a%840=1)
  have hA : A ⊆ reducedRange M := Finset.filter_subset _ _
  have hn : A.Nonempty := by
    refine ⟨1,Finset.mem_filter.mpr ⟨(mem_reduced M 1).mpr ⟨?_,by simp⟩,by decide⟩⟩
    have h := Nat.le_of_dvd hM h840M
    omega
  have hbase (a : ℕ) (ha : a ∈ A) : a % 840 = 1 := (Finset.mem_filter.mp ha).2
  let mk (a : ℕ) (ha : a ∈ A) : State B S :=
    { fixed := F, hfixed := hF, a := a, ha := hA ha
      hsafe := by
        intro q hq
        have hq1 := (Nat.prime_of_mem_primeFactors hq).one_lt
        rw [← Nat.mod_mod_of_dvd a (Nat.dvd_of_mem_primeFactors hq),hbase a ha,
          Nat.mod_eq_of_lt hq1]
        exact hOne q hq }
  let f (R a : ℕ) : ℝ := (((residueSpace B M a).filter (event W R)).card:ℝ) /
    ((residueSpace B M a).card:ℝ)
  have hU : (reducedRange (L B)).filter (fun r => r%M ∈ A) = residueSpace B 840 1 := by
    ext r
    simp only [Finset.mem_filter,A,mem_reduced,residueSpace,Finset.mem_range]
    rw [Nat.mod_mod_of_dvd _ h840M]
    constructor
    · rintro ⟨⟨hr,hco⟩,⟨_,_⟩,ha⟩; exact ⟨hr,hco,ha⟩
    · rintro ⟨hr,hco,ha⟩
      exact ⟨⟨hr,hco⟩,⟨Nat.mod_lt _ hM,(GeneralCRTProof.CRTState.mod_coprime r M).2 (Nat.Coprime.coprime_dvd_right hML hco)⟩,ha⟩
  have hφ : (((840:ℕ).totient:ℕ):ℝ) = 192 := by
    have ht : (840:ℕ).totient = 192 := by
      change (((2:ℕ)^3*3)*5*7).totient = 192
      rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_mul (by decide),
        Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2,
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 5),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
      norm_num
    exact_mod_cast ht
  have hunit : 1 ∈ reducedRange 840 := (mem_reduced _ _).mpr ⟨by decide,by decide⟩
  have hcard := fiber_card_real B 840 1 (by decide) h840L hunit
  rw [hφ] at hcard
  have hLpos : 0 < ((L B).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hmean (R : ℕ) (hR : R ∈ Finset.Icc 2 B) :
      (∑ a ∈ A, f R a)/(A.card:ℝ) ≤ 192*(((W R).card:ℝ)/(R.totient:ℝ)) := by
    have hv := fiber_average B M hM hML A hA hn (event W R)
    dsimp only at hv
    change (∑ a ∈ A, f R a)/(A.card:ℝ) = _ at hv
    rw [hv,hU,hcard]
    have hs : ((residueSpace B 840 1).filter (event W R)).card ≤
        ((residueSpace B (initial B S).M (initial B S).a).filter (event W R)).card := by
      apply Finset.card_le_card
      intro r hr
      simp only [Finset.mem_filter,residueSpace,Finset.mem_range] at hr ⊢
      exact ⟨⟨hr.1.1,hr.1.2.1,by simp [initial, State.M,block,Nat.mod_one]⟩,hr.2⟩
    have he := initial_mass hBarrier hR
    have hs' : ((residueSpace B (initial B S).M (initial B S).a).card:ℝ) = ((L B).totient:ℝ) := by
      have hh := fiber_card_real B (initial B S).M (initial B S).a
        (initial B S).pos (initial B S).dvd (initial B S).ha
      simpa [initial,State.M,block] using hh
    unfold State.mass at he
    rw [hs'] at he
    calc
      _ ≤ (((residueSpace B (initial B S).M (initial B S).a).filter (event W R)).card:ℝ) /
          (((L B).totient:ℝ)/192) := by gcongr
      _ = _ := by rw [← he]; ring
  let p (a : ℕ) : ℝ := ∑ R ∈ Finset.Icc 2 B, c^R.primeFactors.card * f R a
  have hpot : (∑ a ∈ A, p a)/(A.card:ℝ) ≤ 192*density W c B := by
    simp only [p]
    rw [Finset.sum_comm,Finset.sum_div]
    unfold density PrimeCongruenceAvoidanceV8.density
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro R hR
    rw [← Finset.mul_sum, mul_div_assoc]
    calc
      _ ≤ c^R.primeFactors.card * (192 * (((W R).card:ℝ)/(R.totient:ℝ))) :=
        mul_le_mul_of_nonneg_left (hmean R hR) (pow_nonneg (by linarith) _)
      _ = _ := by ring
  have hex : ∃ a ∈ A, p a ≤ 192*density W c B := by
    by_contra! hh
    have hlt := Finset.sum_lt_sum_of_nonempty hn (fun a ha => hh a ha)
    have hle := (div_le_iff₀ (show 0 < (A.card:ℝ) by exact_mod_cast hn.card_pos)).mp hpot
    simp only [Finset.sum_const,nsmul_eq_mul] at hlt
    linarith
  obtain ⟨a,ha,hpa⟩ := hex
  refine ⟨mk a ha,h840M,hbase a ha,hFc,?_⟩
  apply le_trans _ hpa
  unfold State.pot p
  apply Finset.sum_le_sum
  intro R _
  apply mul_le_mul_of_nonneg_right _ ((mk a ha).mass_nonneg W R)
  exact pow_le_pow_right₀ hc (Finset.card_le_card Finset.sdiff_subset)


theorem weighted_local_safety_descent840 (W : Family) (S : SafetyFamily)
    (η c ell : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hcη : 1 < c*η)
    (hell : 0 < ell) (hSafety : LocalSafety S η) (hBarrier : SafetyBarrier W S)
    (hOne : ∀ q ∈ (840:ℕ).primeFactors, 1 ∈ S q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : ℕ) (H : ℝ), 840 ≤ B →
      1 ≤ H → 192*density W c B ≤ H →
      ∃ d : DescentResult W S B c ell H C, 840 ∣ d.state.M ∧ d.state.a % 840 = 1 := by
  have hδ : 0 < (1 - 1/(c*η)) := by
    have hp : 0 < c*η := by linarith
    exact sub_pos.mpr ((div_lt_iff₀ hp).2 (by simpa using hcη))
  have hc : 0 < c := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hη.le
    linarith
  let k := (1 - 1/(c*η))*ell
  have hk : 0 < k := mul_pos hδ hell
  let C := 4 + max 1 (1/k)
  refine ⟨C,by dsimp [C]; linarith [le_max_left (1:ℝ) (1/k)],?_⟩
  intro B H hB hH hDensity
  have hc1 : 1 ≤ c := by
    have h := mul_le_mul_of_nonneg_left hη1 hc.le
    linarith
  obtain ⟨s0,hsM,hsA,hsCard,hsPot⟩ := initial840 hB hc1 hBarrier hOne
  have h0 := hsPot.trans hDensity
  let move' (s t : State B S) : Prop := Move s t ∧ t.pot W c ≤ s.pot W c ∧
    s.M ∣ t.M ∧ t.a % s.M = s.a
  obtain ⟨j,t,htchain,htstop,htcount⟩ := CRTNoncover.fixed_coordinate_load_bound move'
    (fun (s : State B S) => s.remaining) (fun s q => s.load W c q)
    (fun s => s.pot W c) s0 c η ell H hcη hell
    (fun s => s.pot_nonneg W c hc.le) h0
    (by
      intro s q hq hload
      obtain ⟨t,hfix,hmod,hd⟩ := step hSafety hη hc s hq
      have hpos := mul_pos hδ (hell.trans hload)
      have hDiv : s.M ∣ t.M := by
        unfold State.M
        apply dvd_block (L B) s.M (Nat.lcmUpto_ne_zero B) s.pos.ne' s.dvd _ t.hfixed
        rw [s.factors,hfix]
        exact Finset.subset_insert _ _
      exact ⟨t,⟨⟨q,hq,hfix⟩,by linarith,hDiv,hmod⟩,hd⟩)
  have hChain {j : ℕ} {a b : State B S} (ch : CRTNoncover.DescentChain move' j a b) :
      CRTNoncover.DescentChain Move j a b ∧ b.pot W c ≤ a.pot W c ∧ a.M ∣ b.M ∧ b.a % a.M = a.a := by
    induction ch with
    | nil a => exact ⟨.nil a,le_rfl,dvd_rfl,Nat.mod_eq_of_lt ((mem_reduced _ _).mp a.ha).1⟩
    | cons h _ ih => exact ⟨.cons h.1 ih.1,ih.2.1.trans h.2.1,h.2.2.1.trans ih.2.2.1,by
      rw [← Nat.mod_mod_of_dvd _ h.2.2.1,ih.2.2.2,h.2.2.2]⟩
  have htcard := fixed_card_of_chain (hChain htchain).1
  have htH : t.pot W c ≤ H := (hChain htchain).2.1.trans h0
  have htspace := fiber_nonempty B t.M t.a t.pos t.dvd t.ha
  have hsafe : ∀ q : ℕ, q.Prime → q ∣ t.toCRT.M → t.toCRT.a % q ∈ S q := by
    intro q hq hd
    apply t.hsafe
    rw [← t.factors]
    exact Nat.mem_primeFactors.mpr ⟨hq,hd,t.pos.ne'⟩
  refine ⟨{
    state := t.toCRT
    hspace := htspace
    hsafe := hsafe
    hsum := (Finset.sum_congr rfl (fun R hR => t.crt_weight W c hR)).le.trans htH
    hload := fun i => (t.crt_load W c i) ▸ htstop _ (t.index i).property
    hzero := fun R hR hs => prob_zero_of_safe_fixed t.toCRT hBarrier hsafe hR hs
    hlogM := ?_ }, hsM.trans (hChain htchain).2.2.1, ?_⟩
  swap
  · change t.a % 840 = 1
    rw [← Nat.mod_mod_of_dvd _ hsM,(hChain htchain).2.2.2,hsA]
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hlog : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg hB1
  have hCj : (j:ℝ) ≤ max 1 (1/k)*H := by
    apply htcount.trans
    rw [div_eq_mul_inv, mul_comm]
    have hi : ((1 - 1/(c*η))*ell)⁻¹ ≤ max 1 (1/k) := by
      simpa only [one_div, k] using le_max_right (1:ℝ) (1/k)
    exact mul_le_mul_of_nonneg_right hi (by linarith)
  calc
    Real.log (t.toCRT.M:ℝ) ≤ (t.fixed.card:ℝ)*Real.log (B:ℝ) := block_log B _ t.hfixed
    _ ≤ C*H*Real.log (B:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      have hsCard' : (s0.fixed.card:ℝ) ≤ 4 := by exact_mod_cast hsCard
      rw [htcard,Nat.cast_add]
      dsimp [C]
      nlinarith
    _ ≤ C*H*logScale B := by
      apply mul_le_mul_of_nonneg_left (by unfold logScale; linarith)
      exact mul_nonneg (by dsimp [C]; linarith [le_max_left 1 (1/k)]) (by linarith)

end SafetyDescent

/-- The arithmetic CRT descent interface is proved without auxiliary hypotheses. -/
theorem local_safety_descent_complete : WeightedLocalSafetyDescent :=
  SafetyDescent.weighted_local_safety_descent

#print axioms local_safety_descent_complete

end
end PrimeAvoidanceV9
