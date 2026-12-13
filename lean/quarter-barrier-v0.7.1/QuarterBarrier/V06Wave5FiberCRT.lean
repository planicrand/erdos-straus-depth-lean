import Mathlib.NumberTheory.Chebyshev
import QuarterBarrier.V06Wave4LowerCRT
import QuarterBarrier.Manuscript.Jacobi
import QuarterBarrier.Manuscript.SandwichClosure
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.NumberTheory.PrimeCounting

/-! CRT geometry of the actual conditional unit law in the lower-bound certificate. -/
open scoped BigOperators
namespace QuarterBarrier.Manuscript.LowerCRT
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma sf_mono {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hd : n ∣ m) (y : ℕ) :
    smoothPart y n ∣ smoothPart y m := by
  have hmono := (Nat.factorization_le_iff_dvd hn hm).mpr hd
  unfold smoothPart
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter (fun p => p ≤ y) (Nat.primeFactors_mono hd hm)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p (hmono p)

private lemma sf_prod {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma sf_self {n : ℕ} (hn : n ≠ 0) (y : ℕ) : smoothPart y n ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset (fun p => p ≤ y) n.primeFactors)).trans (sf_prod hn).dvd

private lemma sf_rf {n : ℕ} (hn : n ≠ 0) (y : ℕ) :
    smoothPart y n * roughPart y n = n := Nat.mul_div_cancel' (sf_self hn y)

private lemma rf_self {n : ℕ} (hn : n ≠ 0) (y : ℕ) : roughPart y n ∣ n :=
  (dvd_mul_left _ _).trans (sf_rf hn y).dvd

private lemma sf_bound {p n y : ℕ} (hp : p.Prime) (hd : p ∣ smoothPart y n) : p ≤ y := by
  by_contra h
  apply hp.coprime_iff_not_dvd.mp _ hd
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq,hqy⟩ := Finset.mem_filter.mp hq
  exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr
    (by omega)).pow_right _

private lemma rf_bound {p n y : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ roughPart y n) :
    y < p := by
  have hn' : roughPart y n =
      ∏ q ∈ n.primeFactors.filter (fun q => ¬q ≤ y), q ^ n.factorization q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn (sf_self hn y)))
    rw [sf_rf hn, smoothPart, Finset.prod_filter_mul_prod_filter_not, sf_prod hn]
  rw [hn'] at hd
  by_contra h
  apply hp.coprime_iff_not_dvd.mp _ hd
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq,hqy⟩ := Finset.mem_filter.mp hq
  exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr
    (by omega)).pow_right _

private lemma cross_cop {n : ℕ} (hn : n ≠ 0) (m y : ℕ) :
    (roughPart y n).Coprime (smoothPart y m) := by
  apply Nat.coprime_of_dvd
  intro p hp hd h
  exact (rf_bound hn hp hd).not_ge (sf_bound hp h)

private lemma wi_ne {B : ℕ} (i : WitnessIndex B) : i.val ≠ 0 := by
  have := (Finset.mem_Icc.mp i.property).1
  omega

private lemma wi_dvd {B : ℕ} (i : WitnessIndex B) : i.val ∣ witnessLevel B := by
  obtain ⟨h,h'⟩ := Finset.mem_Icc.mp i.property
  exact witness_dvd_level (by omega) h'

theorem support_range {B y p : ℕ} {i : WitnessIndex B} (hp : p ∈ support B y i) :
    p.Prime ∧ y < p ∧ p ≤ B := by
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨h,rf_bound (wi_ne i) h d, (Nat.le_of_dvd (Nat.pos_of_ne_zero (wi_ne i))
    (d.trans (rf_self (wi_ne i) y))).trans (Finset.mem_Icc.mp i.property).2⟩

theorem omega_smooth_le (B y : ℕ) :
    omega (smoothPart y (witnessLevel B)) ≤ Nat.primeCounting y := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨sf_bound h d,h⟩

private lemma sf_eq {n y : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p ≤ y) :
    smoothPart y n = n := by
  rw [smoothPart, Finset.filter_eq_self.mpr h, sf_prod hn]

theorem prog_smooth {B y : ℕ} (hB : 840 ≤ B) (hy : 7 ≤ y) :
    840 ∣ smoothPart y (witnessLevel B) := by
  have hh := sf_mono (by decide : 840 ≠ 0) (NeZero.ne _) (witness_dvd_level (by decide) hB) y
  suffices he : smoothPart y 840 = 840 by rwa [he] at hh
  apply sf_eq (by decide)
  intro p hp
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  rw [show 840 = 2^3 * 3 * 5 * 7 by decide] at d
  rcases h.dvd_mul.mp d with d | d
  · rcases h.dvd_mul.mp d with d | d
    · rcases h.dvd_mul.mp d with d | d
      · exact (Nat.le_of_dvd (by decide) (h.dvd_of_dvd_pow d)).trans (by omega)
      · exact (Nat.le_of_dvd (by decide) d).trans (by omega)
    · exact (Nat.le_of_dvd (by decide) d).trans (by omega)
  · exact (Nat.le_of_dvd (by decide) d).trans hy

/-- An empty rough support precludes a witness on a fixed square fiber. -/
theorem load_empty {B y z : ℕ}
    (hz : z ∈ fixedSquareClasses (smoothPart y (witnessLevel B)) y)
    (c : ℝ) (i : WitnessIndex B) (hi : support B y i = ∅) : load B y z c i = 0 := by
  have hr : roughPart y i.val = 1 := (Nat.primeFactors_eq_empty.mp hi).resolve_left
    (ne_zero_of_dvd_ne_zero (wi_ne i) (rf_self (wi_ne i) y))
  have hs := sf_rf (wi_ne i) y
  rw [hr,mul_one] at hs
  suffices hem : ((witnessClasses i.val).filter
      (fun w => w ≡ z [MOD smoothPart y i.val])) = ∅ by simp [load,hem]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw,hwz⟩ := Finset.mem_filter.mp hw
  rw [hs] at hwz
  have h := (witnessAt_modEq hwz).mp (Finset.mem_filter.mp hw).2
  refine jacobi_obstruction_proved.2 i.val z ?_ h
  intro p hp hpr
  have hpy := sf_bound hpr (show p ∣ smoothPart y i.val by rwa [hs])
  have ho : Odd p := by
    rcases hpr.eq_two_or_odd with rfl|he
    · obtain ⟨a,b,t,_,_,_,hf,_⟩ := h
      have hd : 2 ∣ i.val + 1 := ⟨2*a*b*t, by rw [hf]; ring⟩
      omega
    · exact Nat.odd_iff.mpr he
  obtain ⟨u,hu,huz⟩ := (Finset.mem_filter.mp hz).2.2.2 p hpr ho hpy
  refine ⟨u,Nat.isCoprime_iff_coprime.mpr hu,?_⟩
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub ((u:ℤ)^2) z p).mp
    (by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr huz.symm)

#print axioms support_range
#print axioms omega_smooth_le
#print axioms prog_smooth
#print axioms load_empty

/-- An invariant finite law pushes forward to Haar even if it is unnormalized. -/
private lemma invariant_push {U V : Type} [Group U] [Group V] [Fintype U] [Fintype V]
    [DecidableEq V] (π : U →* V) (w : U → ℝ)
    (hl : ∀ v, ∃ u, π u = v ∧ ∀ x, w (u*x) = w x) (v : V) :
    (∑ x, if π x = v then w x else 0) = (∑ x, w x) / (Fintype.card V : ℝ) := by
  let f := fun a => ∑ x, if π x = a then w x else 0
  have h (a : V) : f a = f v := by
    obtain ⟨u,hu,hw⟩ := hl (v*a⁻¹)
    unfold f
    rw [← Equiv.sum_comp (Equiv.mulLeft u) (fun x => if π x = v then w x else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = if π (u*x) = v then w (u*x) else 0
    simp only [map_mul, hu, hw, mul_assoc, mul_eq_left, inv_mul_eq_one]
    simp [eq_comm]
  have ht : (∑ a, f a) = ∑ x, w x := by
    unfold f
    rw [Finset.sum_comm]
    simp
  rw [← ht]
  change f v = _
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma cast_val {N d : ℕ} [NeZero N] (hd : d ∣ N) (u : (ZMod N)ˣ) :
    (ZMod.unitsMap hd u).val = (u.val.val : ZMod d) := by
  rw [ZMod.unitsMap_val, ZMod.natCast_val]

theorem fiber_mass {B y z : ℕ} (hz : z ∈ fixedSquareClasses (smoothPart y (witnessLevel B)) y) :
    sliceMass B y z = ((smoothPart y (witnessLevel B)).totient : ℝ)⁻¹ := by
  let M := smoothPart y (witnessLevel B)
  have hd : M ∣ witnessLevel B := sf_self (NeZero.ne _) y
  let : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) hd⟩
  obtain ⟨hl,hzM,_⟩ := Finset.mem_filter.mp hz
  let v : (ZMod M)ˣ := ZMod.unitOfCoprime z hzM
  have he (x : G B) : ZMod.unitsMap hd x = v ↔ label B y x = z := by
    rw [← Units.val_inj,cast_val,ZMod.coe_unitOfCoprime,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hl)]
    rfl
  have h := invariant_push (ZMod.unitsMap hd) weight (by
    intro a
    obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd a
    exact ⟨u,hu,fun _ => rfl⟩) v
  simp_rw [he] at h
  rw [weight_total, ZMod.card_units_eq_totient,one_div] at h
  exact h

theorem density_of_half {B y : ℕ} {Z : Finset ℕ} (hy : y ≤ B)
    (h840 : 840 ∣ smoothPart y (witnessLevel B))
    (hZ : Z ⊆ fixedSquareClasses (smoothPart y (witnessLevel B)) y)
    (hhalf : (fixedSquareClasses (smoothPart y (witnessLevel B)) y).card ≤ 2*Z.card) :
    (1680 * (2:ℝ)^omega (smoothPart y (witnessLevel B)))⁻¹ ≤ ∑ z ∈ Z, sliceMass B y z := by
  let M := smoothPart y (witnessLevel B)
  have hM : M ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne _) (sf_self (NeZero.ne _) y)
  have h1 : 1 < M := lt_of_lt_of_le (by decide : 1 < 840) (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h840)
  have hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M := by
    intro p hp hpy
    have h := sf_mono hp.ne_zero (NeZero.ne (witnessLevel B))
      (witness_dvd_level hp.pos (hpy.trans hy)) y
    have hp' : smoothPart y p = p := sf_eq hp.ne_zero (by simpa [hp.primeFactors])
    rwa [hp'] at h
  have hun : 1 ∈ fixedSquareClasses M y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1,Nat.coprime_one_left _,by decide,?_⟩
    intro p _ _ _
    exact ⟨1,Nat.coprime_one_left _,by simp [Nat.ModEq]⟩
  have hc := WaveCRT.one_class_bound hM h840 hpr (dvd_refl M) {1}
    (Finset.singleton_subset_iff.mpr hun) (by simp [Nat.ModEq])
  rw [Finset.card_singleton,one_mul] at hc
  have h : (M.totient : ℝ) ≤ (840 * (2:ℝ)^omega M)*(2*Z.card) := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left _ hhalf)
  have hpos : 0 < (M.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM)
  rw [Finset.sum_congr rfl (fun z hz => fiber_mass (hZ hz)),Finset.sum_const,nsmul_eq_mul]
  change (1680*(2:ℝ)^omega M)⁻¹ ≤ (Z.card : ℝ) * (M.totient : ℝ)⁻¹
  rw [← div_eq_mul_inv, ← one_div,div_le_div_iff₀ (by positivity) hpos]
  linarith

#print axioms fiber_mass
#print axioms density_of_half

/-- CRT translation: prescribe one unit modulo r and the identity modulo d.
The modulus r*d need not exhaust the witness level. -/
private lemma crt_translate {B r d : ℕ} (hr : r ∣ witnessLevel B) (hd : d ∣ witnessLevel B)
    (hc : r.Coprime d) (v : (ZMod r)ˣ) :
    ∃ u : G B, ZMod.unitsMap hr u = v ∧ u.val.val ≡ 1 [MOD d] := by
  let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) hr⟩
  have h := hc.mul_dvd_of_dvd_of_dvd hr hd
  let n := Nat.chineseRemainder hc v.val.val 1
  have h₁ : n.val.Coprime r := n.property.1.gcd_eq.trans (ZMod.val_coe_unit_coprime v)
  have h₂ : n.val.Coprime d := n.property.2.gcd_eq.trans (Nat.coprime_one_left _)
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective h (ZMod.unitOfCoprime n.val (h₁.mul_right h₂))
  rw [← Units.val_inj, cast_val,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff] at hu
  refine ⟨u,?_, (hu.of_dvd (dvd_mul_left _ _)).trans n.property.2⟩
  rw [← Units.val_inj,cast_val]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((hu.of_dvd (dvd_mul_right _ _)).trans n.property.1)).trans (ZMod.natCast_zmod_val _)

private lemma trivial_mul {B d : ℕ} (hd : d ∣ witnessLevel B) {u : G B}
    (hu : u.val.val ≡ 1 [MOD d]) (x : G B) : (u*x).val.val ≡ x.val.val [MOD d] := by
  have hv : ZMod.unitsMap hd u = 1 := by
    rw [← Units.val_inj,cast_val,Units.val_one]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hu).trans Nat.cast_one
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← cast_val hd,← cast_val hd,map_mul,hv,one_mul]

private lemma nonneighbor_coprime {B y : ℕ} {i j : WitnessIndex B}
    (hj : j ≠ i ∧ j ∉ neighbors B y i) :
    (roughPart y i.val).Coprime j.val := by
  have hc : (roughPart y i.val).Coprime (roughPart y j.val) := by
    apply Nat.coprime_of_dvd
    intro p hp hi hd
    exact hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.1.symm,p,
      Nat.mem_primeFactors.mpr ⟨hp,hi,ne_zero_of_dvd_ne_zero (wi_ne i) (rf_self (wi_ne i) y)⟩,
      Nat.mem_primeFactors.mpr ⟨hp,hd,ne_zero_of_dvd_ne_zero (wi_ne j) (rf_self (wi_ne j) y)⟩⟩)
  exact (sf_rf (wi_ne j) y) ▸ ((cross_cop (wi_ne i) j.val y).mul_right hc)

private def compatible (B y z : ℕ) (i : WitnessIndex B) :=
  (witnessClasses i.val).filter (fun w => w ≡ z [MOD smoothPart y i.val])

private def hitset (B y z : ℕ) (i : WitnessIndex B) [NeZero (roughPart y i.val)] :
    Finset (ZMod (roughPart y i.val))ˣ :=
  Finset.univ.filter fun u => u.val ∈ (compatible B y z i).image (fun w : ℕ => (w : ZMod (roughPart y i.val)))

private lemma hitset_bound (B y z : ℕ) (i : WitnessIndex B) [NeZero (roughPart y i.val)] :
    (hitset B y z i).card ≤ (compatible B y z i).card := by
  refine le_trans (Finset.card_le_card_of_injOn Units.val
    (fun u hu => (Finset.mem_filter.mp hu).2) (fun _ _ _ _ e => Units.ext e)) Finset.card_image_le

private lemma hitset_iff {B y z : ℕ} (i : WitnessIndex B) [NeZero (roughPart y i.val)]
    (x : G B) (hx : label B y x = z) :
    x ∈ bad B i ↔ ZMod.unitsMap ((rf_self (wi_ne i) y).trans (wi_dvd i)) x ∈ hitset B y z i := by
  have hs : x.val.val ≡ z [MOD smoothPart y i.val] := by
    rw [← hx]
    exact (Nat.mod_modEq _ _).symm.of_dvd (sf_mono (wi_ne i) (NeZero.ne _) (wi_dvd i) y)
  simp only [hitset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cast_val]
  constructor
  · intro h
    have hw := Nat.mod_modEq x.val.val i.val
    refine ⟨x.val.val % i.val,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (wi_ne i))),
        (witnessAt_modEq hw).mpr h⟩, (hw.of_dvd (sf_self (wi_ne i) y)).trans hs⟩,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hw.of_dvd (rf_self (wi_ne i) y))⟩
  · rintro ⟨w,hw,hwe⟩
    obtain ⟨hw,hwz⟩ := Finset.mem_filter.mp hw
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (cross_cop (wi_ne i) i.val y).symm).mp
      ⟨hwz.trans hs.symm, (ZMod.natCast_eq_natCast_iff _ _ _).mp hwe⟩
    rw [sf_rf (wi_ne i)] at h
    exact (witnessAt_modEq h).mp (Finset.mem_filter.mp hw).2

/-- Count rough hits exactly, even after restricting to any intersection of
non-neighbour events. The proof translates only the rough coordinate of i. -/
private lemma joint_event {B y z : ℕ} (i : WitnessIndex B) [NeZero (roughPart y i.val)]
    (S : Finset (WitnessIndex B)) (hS : ∀ j ∈ S, j ≠ i ∧ j ∉ neighbors B y i) :
    eventProb (law B y z) (bad B i ∩ {x | ∀ j ∈ S, x ∈ bad B j}) =
      ((hitset B y z i).card : ℝ) / (roughPart y i.val).totient *
        eventProb (law B y z) {x | ∀ j ∈ S, x ∈ bad B j} := by
  let M := smoothPart y (witnessLevel B)
  let L := insert M (S.image Subtype.val)
  let D := L.lcm id
  have hd : D ∣ witnessLevel B := by
    apply Finset.lcm_dvd
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact sf_self (NeZero.ne _) y
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    exact wi_dvd j
  have hm : M ∣ D := Finset.dvd_lcm (f := id) (Finset.mem_insert_self ..)
  have hj : ∀ j ∈ S, j.val ∣ D := by
    intro j hj
    exact Finset.dvd_lcm (f := id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
  have hc : (roughPart y i.val).Coprime D := by
    apply Nat.Coprime.of_dvd_right (L.lcm_dvd_prod id)
    apply Nat.Coprime.prod_right
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact cross_cop (wi_ne i) _ _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact nonneighbor_coprime (hS j hj)
  let A := {x | ∀ j ∈ S, x ∈ bad B j}
  let w := fun x : G B => @ite ℝ (x ∈ A) (Classical.propDecidable _) (law B y z x) 0
  let π := ZMod.unitsMap ((rf_self (wi_ne i) y).trans (wi_dvd i))
  have hv : ∀ v, ∃ u, π u = v ∧ ∀ x, w (u*x) = w x := by
    intro v
    obtain ⟨u,hu,huD⟩ := crt_translate ((rf_self (wi_ne i) y).trans (wi_dvd i)) hd hc v
    refine ⟨u,hu,?_⟩
    intro x
    have hx := trivial_mul hd huD x
    have hl : label B y (u*x) = label B y x := hx.of_dvd hm
    have he : u*x ∈ A ↔ x ∈ A := by
      have he' : ∀ j ∈ S, u*x ∈ bad B j ↔ x ∈ bad B j :=
        fun j hj' => witnessAt_modEq (hx.of_dvd (hj j hj'))
      exact ⟨fun h j h' => (he' j h').mp (h j h'), fun h j h' => (he' j h').mpr (h j h')⟩
    simp only [w,he,law,slice,hl,weight]
    split_ifs <;> rfl
  calc
    _ = ∑ x, if π x ∈ hitset B y z i then w x else 0 := by
      unfold eventProb
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : label B y x = z
      · have h : x ∈ bad B i ↔ π x ∈ hitset B y z i := hitset_iff i x hx
        simp only [Set.mem_inter_iff,h,w,A,ite_and]
        split_ifs <;> rfl
      · simp [w,law,slice,hx]
    _ = ∑ v ∈ hitset B y z i, ∑ x, if π x = v then w x else 0 := by
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      simp_rw [invariant_push π w hv]
      rw [Finset.sum_const,nsmul_eq_mul,ZMod.card_units_eq_totient]
      change _ = _ * ∑ x, w x
      ring

private lemma fiber_prob {B y z : ℕ} (hm : 0 < sliceMass B y z) :
    eventProb (law B y z) Set.univ = 1 := by
  simp only [eventProb,Set.mem_univ,ite_true,law]
  rw [← Finset.sum_div]
  exact div_self hm.ne'

private lemma single_event {B y z : ℕ} (hm : 0 < sliceMass B y z)
    (i : WitnessIndex B) [NeZero (roughPart y i.val)] :
    eventProb (law B y z) (bad B i) = ((hitset B y z i).card : ℝ) / (roughPart y i.val).totient := by
  simpa [fiber_prob hm] using joint_event (y := y) (z := z) i ∅ (by simp)

/-- Exact dependency graph independence for the normalized conditional law. -/
theorem fiber_independent {B y z : ℕ} (hm : 0 < sliceMass B y z) :
    outsideIndependent (law B y z) (bad B) (neighbors B y) := by
  intro i S hS
  let : NeZero (roughPart y i.val) :=
    ⟨ne_zero_of_dvd_ne_zero (wi_ne i) (rf_self (wi_ne i) y)⟩
  rw [single_event hm i]
  exact joint_event i S hS

/-- The one-event cost is controlled by compatible classes only. -/
theorem fiber_hit {B y z : ℕ} {c : ℝ} (hc : 1 ≤ c) (hm : 0 < sliceMass B y z)
    (i : WitnessIndex B) :
    eventProb (law B y z) (bad B i) ≤ load B y z c i * (c ^ (support B y i).card)⁻¹ := by
  let : NeZero (roughPart y i.val) :=
    ⟨ne_zero_of_dvd_ne_zero (wi_ne i) (rf_self (wi_ne i) y)⟩
  rw [single_event hm i]
  have h : (0 : ℝ) < c ^ omega (roughPart y i.val) := pow_pos (by linarith) _
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hitset_bound B y z i))
    (Nat.cast_nonneg _)) ?_
  change _ ≤ (c ^ omega (roughPart y i.val) / ((roughPart y i.val).totient : ℝ)) *
    ((compatible B y z i).card : ℝ) * (c ^ omega (roughPart y i.val))⁻¹
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact le_of_eq (by
    rw [mul_assoc, mul_assoc, ← mul_assoc, mul_comm (c ^ _), mul_assoc, mul_left_comm (c ^ _),
      mul_inv_cancel₀ h.ne', mul_one,mul_comm])

#print axioms fiber_independent
#print axioms fiber_hit

/-- All deterministic certificate obligations from the prime and total load bounds.
Individual smallness follows from the prime sums unless the support is empty,
in which case the Jacobi obstruction forces load zero. -/
theorem certificate_of_half {B y : ℕ} {c D T : ℝ} {Z : Finset ℕ}
    (hy : y ≤ B) (hc : 1 ≤ c) (hprog : 840 ∣ smoothPart y (witnessLevel B))
    (helig : Z ⊆ fixedSquareClasses (smoothPart y (witnessLevel B)) y)
    (hhalf : (fixedSquareClasses (smoothPart y (witnessLevel B)) y).card ≤ 2*Z.card)
    (hD : Real.log 1680 + (Nat.primeCounting y : ℝ) * Real.log 2 ≤ D)
    (hprime : ∀ z ∈ Z, ∀ p,
      (∑ j ∈ Finset.univ.filter (fun j => p ∈ support B y j), load B y z c j) ≤ Real.log c / 2)
    (hc2 : c ≤ 2) (htotal : ∀ z ∈ Z, ∑ i, load B y z c i ≤ T) :
    Certificate B y c D T Z := by
  refine ⟨hc,hprog,helig,?_,fun _ _ => fiber_independent,fun _ _ => fiber_hit hc,?_,hprime,htotal⟩
  · refine le_trans ?_ (density_of_half hy hprog helig hhalf)
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity), ← Real.log_le_log_iff
      (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    refine le_trans ?_ hD
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (omega_smooth_le B y))
      (Real.log_nonneg (by norm_num))) _
  · intro z hz i
    by_cases h : support B y i = ∅
    · rw [load_empty (helig hz) c i h]; norm_num
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hn : ∀ j, 0 ≤ load B y z c j := by intro j; unfold load aWeight; positivity
    refine le_trans ?_ ((hprime z hz p).trans ?_)
    · exact Finset.single_le_sum (fun j _ => hn j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < c)]

#print axioms certificate_of_half

open Filter

/-- The cost of fixing the small prime coordinates is cubic, uniformly up to
the full cut-off K·L³·log L. -/
theorem prime_cost {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ B : ℕ in atTop, ∀ y : ℕ, (y:ℝ) ≤ K*(logB B)^3 * Real.log (logB B) →
      Real.log 1680 + (Nat.primeCounting y:ℝ)*Real.log 2 ≤ (Real.log 1680 + 4*K)*(logB B)^3 := by
  have ht : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  filter_upwards [ht.eventually (eventually_ge_atTop x₀),ht.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with B hx hB hlog
  intro y hy
  let L := logB B
  let X := K*L^3*Real.log L
  change 1 ≤ Real.log L at hlog
  have hL : 1 ≤ L := le_trans (by norm_num : (1:ℝ) ≤ 2) hB
  have h₃ : 1 ≤ L^3 := one_le_pow₀ hL
  have hle : L ≤ X := calc
    _ ≤ L^3 := le_self_pow₀ hL (by decide)
    _ = 1 * L^3 * 1 := by ring
    _ ≤ _ := by unfold X; gcongr
  have hlogX : Real.log L ≤ Real.log X := Real.log_le_log (by linarith) hle
  have h1 : (Nat.primeCounting y : ℝ) ≤ 4*K*L^3 := by
    have hfloor : y ≤ ⌊X⌋₊ := Nat.le_floor hy
    refine (Nat.cast_le.mpr (Nat.monotone_primeCounting hfloor)).trans
      ((hx₀ X (hx.trans hle)).trans ?_)
    rw [div_le_iff₀ (by linarith : 0 < Real.log X)]
    calc
      _ ≤ 4*X := by
        have h : Real.log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
        exact mul_le_mul_of_nonneg_right h (by linarith)
      _ = 4*K*L^3*Real.log L := by unfold X; ring
      _ ≤ _ := by gcongr
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) h₃) ?_
  exact (mul_le_of_le_one_right (by positivity) (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : Real.log 2 ≤ 1)).trans h1

#print axioms prime_cost

end
end QuarterBarrier.Manuscript.LowerCRT
