import QuarterBarrier.Manuscript.Spectral
import QuarterBarrier.Manuscript.CongruenceProof
import QuarterBarrier.Density
import QuarterBarrier.Manuscript.NarrowProof
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.BigOperators

open scoped BigOperators Function
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem selected_prime {B q : ℕ} (h : q ∈ selected B) : q.Prime :=
  (Finset.mem_filter.mp h).2.1

theorem selected_le {B q : ℕ} (h : q ∈ selected B) : q ≤ B :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

theorem selected_dvd_level {B q : ℕ} (h : q ∈ selected B) : q ∣ witnessLevel B :=
  witness_dvd_level (selected_prime h).pos (selected_le h)

theorem selected_square_gt {B q : ℕ} (hB : 2 ≤ B) (hq : q ∈ selected B) : B < q^2 := by
  have hBase : (1:ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hL : (B : ℝ)^(1/2 : ℝ) < q :=
    (Real.rpow_lt_rpow_of_exponent_lt hBase (by norm_num : (1/2 : ℝ) < 3/4)).trans_le
      (Finset.mem_filter.mp hq).2.2.1
  have hp : (0:ℝ) < (B:ℝ)^(1/2 : ℝ) := by positivity
  have hsq := pow_lt_pow_left₀ hL hp.le (by decide : 2 ≠ 0)
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq
  exact_mod_cast hsq

theorem selected_square_not_dvd {B q : ℕ} (hB : 2 ≤ B) (hq : q ∈ selected B) :
    ¬ q^2 ∣ witnessLevel B := by
  have hp := selected_prime hq
  have hE : (witnessLevel B).factorization q ≤ 1 := by
    unfold witnessLevel
    rw [Finset.factorization_lcm (fun n hn => Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]
    apply Finset.sup_le
    intro n hn
    change n.factorization q ≤ 1
    by_contra! he
    have hn0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    have hqd := (hp.pow_dvd_iff_le_factorization hn0).mpr (show 2 ≤ n.factorization q by omega)
    have hle : q^2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqd
    exact (not_le_of_gt (selected_square_gt hB hq)) (hle.trans (Finset.mem_Icc.mp hn).2)
  intro hd
  have hx := (hp.pow_dvd_iff_le_factorization (NeZero.ne (witnessLevel B))).mp hd
  omega

def selectedProd (B : ℕ) : ℕ := ∏ q ∈ selected B, q

theorem selected_prod_dvd (B : ℕ) : selectedProd B ∣ witnessLevel B := by
  have hsub : selected B ⊆ (witnessLevel B).primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨selected_prime hq,selected_dvd_level hq,NeZero.ne _⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)

theorem outside_times_selected (B : ℕ) : outsideLevel B * selectedProd B = witnessLevel B :=
  Nat.div_mul_cancel (selected_prod_dvd B)

theorem outside_pos (B : ℕ) : 0 < outsideLevel B := by
  have hp : 0 < outsideLevel B * selectedProd B := by rw [outside_times_selected]; exact NeZero.pos _
  exact Nat.pos_of_ne_zero (fun h => by simp [h] at hp)

theorem selected_not_dvd_outside {B q : ℕ} (hB : 2 ≤ B) (hq : q ∈ selected B) :
    ¬ q ∣ outsideLevel B := by
  intro h
  have ht : q ∣ selectedProd B := Finset.dvd_prod_of_mem id hq
  have hh := Nat.mul_dvd_mul h ht
  rw [outside_times_selected B, ← pow_two] at hh
  exact selected_square_not_dvd hB hq hh

theorem outside_coprime_selected {B : ℕ} (hB : 2 ≤ B) :
    (outsideLevel B).Coprime (selectedProd B) :=
  Nat.Coprime.prod_right (fun _ hq => ((selected_prime hq).coprime_iff_not_dvd.mpr
    (selected_not_dvd_outside hB hq)).symm)

theorem small_dvd_outside {B s : ℕ} (hs : 0 < s) (hsB : s ≤ B)
    (h : ∀ q ∈ selected B, s < q) : s ∣ outsideLevel B := by
  have hp : s.Coprime (selectedProd B) :=
    Nat.Coprime.prod_right fun _ hq => ((selected_prime hq).coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (h _ hq)) (Nat.le_of_dvd hs hd))).symm
  have hd : s ∣ outsideLevel B * selectedProd B := by
    rw [outside_times_selected]
    exact witness_dvd_level hs hsB
  exact hp.dvd_of_dvd_mul_right hd

theorem selected_distinct_coprime (B : ℕ) :
    Pairwise (Nat.Coprime on (Subtype.val : Pick B → ℕ)) := by
  intro a b h
  exact (selected_prime a.property).coprime_iff_not_dvd.mpr fun hd => h (Subtype.ext
    (((selected_prime b.property).dvd_iff_eq (selected_prime a.property).ne_one).mp hd).symm)

def selectedRing (B : ℕ) :
    ZMod (selectedProd B) ≃+* (∀ q : Pick B, ZMod q.val) :=
  (ZMod.ringEquivCongr (show selectedProd B = ∏ q : Pick B, q.val from
    (Finset.prod_coe_sort (selected B) id).symm)).trans
    (ZMod.prodEquivPi Subtype.val (selected_distinct_coprime B))

def selectedRingFull {B : ℕ} (hB : 2 ≤ B) :
    RingResidue B ≃+* ZMod (outsideLevel B) × (∀ q : Pick B, ZMod q.val) :=
  ((ZMod.ringEquivCongr (outside_times_selected B).symm).trans
    (ZMod.chineseRemainder (outside_coprime_selected hB))).trans
      ((RingEquiv.refl _).prodCongr (selectedRing B))

/-- Actual CRT decomposition into the exterior unit group and precisely the
selected prime unit groups, with each selected prime to exponent one. -/
def selectedUnitEquiv {B : ℕ} (hB : 2 ≤ B) :
    G B ≃* (ZMod (outsideLevel B))ˣ × FiberPoint B :=
  (Units.mapEquiv (selectedRingFull hB).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.piUnits))

theorem outside_dvd_level (B : ℕ) : outsideLevel B ∣ witnessLevel B :=
  (dvd_mul_right _ (selectedProd B)).trans (dvd_of_eq (outside_times_selected B))

theorem outside_val_eq_cast {B : ℕ} (hB : 2 ≤ B) (x : G B) :
    (selectedUnitEquiv hB x).1.val =
      ZMod.castHom (outside_dvd_level B) (ZMod (outsideLevel B)) x.val := by
  change ((RingHom.fst _ _).comp (selectedRingFull hB).toRingHom) x.val = _
  exact congrArg (fun f : RingResidue B →+* ZMod (outsideLevel B) => f x.val)
    (Subsingleton.elim _ _)

theorem selected_val_eq_cast {B : ℕ} (hB : 2 ≤ B) (x : G B) (q : Pick B) :
    ((selectedUnitEquiv hB x).2 q).val =
      ZMod.castHom (selected_dvd_level q.property) (ZMod q.val) x.val := by
  change (((Pi.evalRingHom (fun q : Pick B => ZMod q.val) q).comp
    (RingHom.snd _ _)).comp (selectedRingFull hB).toRingHom) x.val = _
  exact congrArg (fun f : RingResidue B →+* ZMod q.val => f x.val)
    (Subsingleton.elim _ _)

#print axioms selected_square_not_dvd
#print axioms selectedUnitEquiv
#print axioms outside_val_eq_cast
#print axioms selected_val_eq_cast

theorem actual_witness_from_selected_coordinate {δ : ℝ} {B : ℕ}
    (hB : 2 ≤ B) (hδ : δ < 1/100) (x : G B) (q : Pick B)
    (hh : (((selectedUnitEquiv hB x).2 q).val).val ∈
      narrowForbidden δ B q.val ((selectedUnitEquiv hB x).1.val).val) :
    TypeIIWitness B (x.val.val : ℤ) := by
  obtain ⟨_,a,t,s,htr,hsz,hqr⟩ := Finset.mem_filter.mp hh
  obtain ⟨hq,hs,hsδ,_,ha,ht,_,b,hb,hR⟩ := htr
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB₁ : (1:ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hsB : s ≤ B := by
    have ht : (B : ℝ)^(δ/10) ≤ (B : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB₁.le (show δ/10 ≤ 1 by linarith)
    exact_mod_cast hsδ.trans ht
  have hsmall (p : ℕ) (hp : p ∈ selected B) : s < p := by
    have hp₀ : (B : ℝ)^(3/4 : ℝ) ≤ p := (Finset.mem_filter.mp hp).2.2.1
    exact_mod_cast hsδ.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hB₁
      (show δ/10 < 3/4 by linarith)).trans_le hp₀)
  have hq' := selected_prime hq
  have hqR : q.val.Coprime s :=
    hq'.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt (hsmall _ hq)) (Nat.le_of_dvd hs h)
  have hRB : q.val*s ≤ B := by
    have hqq : (q.val : ℝ) ≤ (B : ℝ)^(7/8 : ℝ) := (Finset.mem_filter.mp hq).2.2.2
    have hm : ((q.val : ℝ)*s) ≤ (B : ℝ)^((7/8 : ℝ)+δ/10) := by
      rw [Real.rpow_add hB₀]
      exact mul_le_mul hqq hsδ (by positivity) (by positivity)
    have hM : (B : ℝ)^((7/8 : ℝ)+δ/10) ≤ (B : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB₁.le (show (7/8 : ℝ)+δ/10 ≤ 1 by linarith)
    exact_mod_cast hm.trans hM
  have ha₀ : 0 < a := by
    exact_mod_cast (Real.rpow_pos_of_pos hB₀ (δ/2)).trans_le ha.1
  have ht₀ : 0 < t := by
    exact_mod_cast (Real.rpow_pos_of_pos hB₀ (δ/2)).trans_le ht.1
  let r := (((selectedUnitEquiv hB x).2 q).val).val
  let z := ((selectedUnitEquiv hB x).1.val).val
  have hr : x.val.val ≡ r [MOD q.val] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := congrArg (ZMod.castHom (selected_dvd_level q.property) (ZMod q.val))
      (ZMod.natCast_zmod_val x.val)
    rw [map_natCast] at hh
    exact hh.trans ((selected_val_eq_cast hB x q).symm.trans (ZMod.natCast_zmod_val _).symm)
  have hz : x.val.val ≡ z [MOD s] := by
    have hso := small_dvd_outside hs hsB hsmall
    haveI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have he := congrArg (ZMod.castHom hso (ZMod s)) (outside_val_eq_cast hB x)
    have hZ : (↑z : ZMod (outsideLevel B)) = (selectedUnitEquiv hB x).1.val :=
      ZMod.natCast_zmod_val _
    rw [← hZ, map_natCast, ← ZMod.natCast_zmod_val x.val, map_natCast, map_natCast] at he
    exact he.symm
  exact witness_from_two_residues hq' hs hqR ha₀ hb ht₀ hR hRB hr hz hqr hsz

#print axioms actual_witness_from_selected_coordinate

def actualBad (δ : ℝ) (B z : ℕ) (q : Pick B) (x : FiberUnit q) : Bool :=
  decide (x.val.val ∈ narrowForbidden δ B q.val z)

theorem local_probability_eq_narrow (δ : ℝ) (B z : ℕ) (q : Pick B) :
    localProb (fun i : Pick B => (weight : FiberUnit i → ℝ)) (actualBad δ B z) q =
      narrowProb δ B q.val z := by
  let V := (Finset.univ : Finset (FiberUnit q)).filter (fun u =>
    u.val.val ∈ narrowForbidden δ B q.val z)
  let g : V → ↥(narrowForbidden δ B q.val z) :=
    fun u => ⟨u.val.val.val,(Finset.mem_filter.mp u.property).2⟩
  have hib : Function.Bijective g := by
    constructor
    · intro u v h
      have hv : u.val.val.val = v.val.val.val := congrArg Subtype.val h
      exact Subtype.ext (Units.ext (ZMod.val_injective q.val hv))
    · intro u
      have hp := selected_prime q.property
      have hr := Finset.mem_Icc.mp (Finset.mem_filter.mp u.property).1
      have hrq : u.val < q.val := by have := hp.pos; omega
      have hc : u.val.Coprime q.val := (hp.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt hrq) (Nat.le_of_dvd hr.1 hd))).symm
      let U : FiberUnit q := ZMod.unitOfCoprime u.val hc
      have hU : U.val.val = u.val := by
        exact (congrArg ZMod.val (ZMod.coe_unitOfCoprime u.val hc)).trans
          (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt hrq])
      have hmem : U ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU ▸ u.property⟩
      exact ⟨⟨U,hmem⟩,Subtype.ext hU⟩
  have hcard : V.card = (narrowForbidden δ B q.val z).card := by
    simpa using Fintype.card_congr (Equiv.ofBijective g hib)
  have htot : Fintype.card (FiberUnit q) = q.val-1 :=
    (ZMod.card_units_eq_totient _).trans (Nat.totient_prime (selected_prime q.property))
  unfold localProb narrowProb
  simp only [actualBad, decide_eq_true_eq]
  rw [← Finset.sum_filter]
  change (∑ u ∈ V, weight u) = _
  simp [weight, htot, hcard, nsmul_eq_mul, div_eq_mul_inv]

/-- The manuscript's actual CRT density upper bound on the full group,
conditional only on the summed local-mass estimate (not a CRT assumption). -/
theorem sharp_upper_from_cubic_mass {δ c : ℝ} {B : ℕ} (hB : 2 ≤ B) (hδ : δ < 1/100)
    (hmass : ∀ z : ℕ, z.Coprime (outsideLevel B) → c*(logB B)^3 ≤
       ∑ q ∈ selected B, narrowProb δ B q z) :
    mass B ≤ Real.exp (-c*(logB B)^3) := by
  letI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
  let e := (selectedUnitEquiv hB).toEquiv
  let W := (ZMod (outsideLevel B))ˣ
  let f : W × FiberPoint B → ℝ := fun x => F B false (e.symm x)
  have hm : mass B = avg f := by
    unfold mass avg integral
    apply Fintype.sum_equiv e
    intro x
    rw [equiv_weight e x]
    simp [f]
  have hlocal (z : W) :
      integral (fun x : FiberPoint B => ∏ i, weight (x i)) (fun x => f (z,x)) ≤
        Real.exp (-(c*(logB B)^3)) := by
    apply density_upper_from_independence (fun i : Pick B => (weight : FiberUnit i → ℝ))
      (actualBad δ B z.val.val) (fun _ => weight_nonneg) (fun _ => weight_total)
    · intro x
      by_cases h : Construction.badPattern (actualBad δ B z.val.val) x = ∅
      · unfold Construction.allGood
        rw [if_pos h]
        unfold f F avoidance
        split_ifs <;> norm_num
      · obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have hh := (Finset.mem_filter.mp hq).2
        simp only [actualBad, decide_eq_true_eq] at hh
        have hw : TypeIIWitness B ((e.symm (z,x)).val.val : ℤ) := by
          apply actual_witness_from_selected_coordinate hB hδ (e.symm (z,x)) q
          simpa [show selectedUnitEquiv hB (e.symm (z,x)) = (z,x) from e.apply_symm_apply _] using hh
        have hzero : f (z,x) = 0 := by
          unfold f F
          rw [if_neg (by simp)]
          exact if_pos hw
        rw [hzero]
        unfold Construction.allGood
        rw [if_neg h]
    · change _ ≤ ∑ q : Pick B, localProb (fun i : Pick B => (weight : FiberUnit i → ℝ))
          (actualBad δ B z.val.val) q
      simp_rw [local_probability_eq_narrow]
      rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z.val.val)]
      exact hmass z.val.val (ZMod.val_coe_unit_coprime z)
  rw [hm]
  unfold avg integral
  rw [Fintype.sum_prod_type]
  simp only [weight_split, mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ z : W, weight z * Real.exp (-(c*(logB B)^3)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlocal z) (weight_nonneg z)
    _ = _ := by rw [← Finset.sum_mul, weight_total, one_mul]; ring_nf

#print axioms sharp_upper_from_cubic_mass
#print axioms local_probability_eq_narrow

def outsideH (B : ℕ) (hd : 840 ∣ outsideLevel B) : Subgroup (ZMod (outsideLevel B))ˣ :=
  (ZMod.unitsMap hd).ker

noncomputable instance (B : ℕ) (hd : 840 ∣ outsideLevel B) : Fintype (outsideH B hd) := by
  letI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
  exact Fintype.ofFinite _

theorem selected_outsideProg_iff {B : ℕ} (hB : 2 ≤ B) (h : 840 ≤ B)
    (hd : 840 ∣ outsideLevel B) (x : G B) :
    x ∈ H B h ↔ (selectedUnitEquiv hB x).1 ∈ outsideH B hd := by
  have he : (selectedUnitEquiv hB x).1 = ZMod.unitsMap (outside_dvd_level B) x :=
    Units.ext (outside_val_eq_cast hB x)
  change ZMod.unitsMap (witness_dvd_level (by decide : 1 ≤ 840) h) x = 1 ↔
    ZMod.unitsMap hd (selectedUnitEquiv hB x).1 = 1
  rw [he, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]

def selectedProgEquiv {B : ℕ} (hB : 2 ≤ B) (h : 840 ≤ B) (hd : 840 ∣ outsideLevel B) :
    H B h ≃ outsideH B hd × FiberPoint B where
  toFun x :=
    (⟨(selectedUnitEquiv hB x.val).1,
      (selected_outsideProg_iff hB h hd x.val).mp x.property⟩,(selectedUnitEquiv hB x.val).2)
  invFun y :=
    ⟨(selectedUnitEquiv hB).symm (y.1.val,y.2),
      (selected_outsideProg_iff hB h hd _).mpr (by
        rw [MulEquiv.apply_symm_apply]; exact y.1.property)⟩
  left_inv x := Subtype.ext ((selectedUnitEquiv hB).symm_apply_apply x.val)
  right_inv y := by
    have he := (selectedUnitEquiv hB).apply_symm_apply (y.1.val,y.2)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst he
    · change (selectedUnitEquiv hB ((selectedUnitEquiv hB).symm (y.1.val,y.2))).2 = y.2
      exact congrArg Prod.snd he

/-- Under the actual 840 restriction, the selected coordinates remain
independent whenever 840 divides the exterior modulus. -/
theorem sharp_upper_840_from_cubic_mass {δ c : ℝ} {B : ℕ}
    (h : 840 ≤ B) (hd : 840 ∣ outsideLevel B) (hδ : δ < 1/100)
    (hmass : ∀ z : ℕ, z.Coprime (outsideLevel B) →
      c*(logB B)^3 ≤ ∑ q ∈ selected B, narrowProb δ B q z) :
    condMass B h ≤ Real.exp (-c*(logB B)^3) := by
  let hB : 2 ≤ B := (by decide : 2 ≤ 840).trans h
  letI : NeZero (outsideLevel B) := ⟨(outside_pos B).ne'⟩
  let e := selectedProgEquiv hB h hd
  let W := outsideH B hd
  let f : W × FiberPoint B → ℝ := fun x => F B false (e.symm x).val
  have hm : condMass B h = avg f := by
    unfold condMass avg integral
    apply Fintype.sum_equiv e
    intro x
    rw [equiv_weight e x]
    simp [f]
  have hlocal (z : W) :
      integral (fun x : FiberPoint B => ∏ i, weight (x i)) (fun x => f (z,x)) ≤
        Real.exp (-(c*(logB B)^3)) := by
    apply density_upper_from_independence (fun i : Pick B => (weight : FiberUnit i → ℝ))
      (actualBad δ B z.val.val.val) (fun _ => weight_nonneg) (fun _ => weight_total)
    · intro x
      by_cases hb : Construction.badPattern (actualBad δ B z.val.val.val) x = ∅
      · unfold Construction.allGood
        rw [if_pos hb]
        unfold f F avoidance
        split_ifs <;> norm_num
      · obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hb
        have hh := (Finset.mem_filter.mp hq).2
        simp only [actualBad, decide_eq_true_eq] at hh
        have hcoord : selectedUnitEquiv hB (e.symm (z,x)).val = (z.val,x) :=
          (selectedUnitEquiv hB).apply_symm_apply _
        have hw : TypeIIWitness B ((e.symm (z,x)).val.val.val : ℤ) := by
          apply actual_witness_from_selected_coordinate hB hδ (e.symm (z,x)).val q
          simpa [hcoord] using hh
        have hzero : f (z,x) = 0 := by
          unfold f F
          rw [if_neg (by simp)]
          exact if_pos hw
        rw [hzero]
        unfold Construction.allGood
        rw [if_neg hb]
    · change _ ≤ ∑ q : Pick B, localProb (fun i : Pick B => (weight : FiberUnit i → ℝ))
          (actualBad δ B z.val.val.val) q
      simp_rw [local_probability_eq_narrow]
      rw [Finset.sum_coe_sort (selected B) (fun q => narrowProb δ B q z.val.val.val)]
      exact hmass z.val.val.val (ZMod.val_coe_unit_coprime z.val)
  rw [hm]
  unfold avg integral
  rw [Fintype.sum_prod_type]
  simp only [weight_split, mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ z : W, weight z * Real.exp (-(c*(logB B)^3)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hlocal z) (weight_nonneg z)
    _ = _ := by rw [← Finset.sum_mul, weight_total, one_mul]; ring_nf

/-- Upper-density half of the sharp CRT theorem for both groups, as an
implication from the paper's narrow independent mass theorem. -/
theorem sharp_density_upper_from_narrow_mass (hm : UnconditionalIndependentMass) :
    ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
      mass B ≤ Real.exp (-c*(logB B)^3) ∧
      ∀ h : 840 ≤ B, condMass B h ≤ Real.exp (-c*(logB B)^3) := by
  obtain ⟨δ,c,C,_,hδ,hc,_,B₁,hB₁⟩ := hm
  let B₀ := max B₁ (840^2)
  have hB₀ : 840 ≤ B₀ := (by decide : 840 ≤ 840^2).trans (le_max_right _ _)
  refine ⟨c,hc,B₀,hB₀,?_⟩
  intro B hB
  have hB' : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB'' : 840 ≤ B := hB₀.trans hB
  have h₂ : 2 ≤ B := (by decide : 2 ≤ 840).trans hB''
  have hprod : 840 ∣ outsideLevel B := by
    apply small_dvd_outside (by decide) hB''
    intro q hq
    have hsq := selected_square_gt h₂ hq
    have hx : 840^2 ≤ B := (le_max_right _ _).trans hB
    nlinarith
  have hmass z hz := (hB₁ B hB' z hz).1
  exact ⟨sharp_upper_from_cubic_mass h₂ hδ hmass,
    fun h => sharp_upper_840_from_cubic_mass h hprod hδ hmass⟩

#print axioms sharp_density_upper_from_narrow_mass
#print axioms selectedProgEquiv
#print axioms sharp_upper_840_from_cubic_mass
end
end QuarterBarrier.Manuscript
