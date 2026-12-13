import QuarterBarrier.Manuscript.CRTProof
import QuarterBarrier.Manuscript.BudgetClosure
import QuarterBarrier.V06BoxProbabilities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open scoped BigOperators Function
open QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.BoxCRT
noncomputable section
attribute [local instance] Classical.propDecidable

variable {K : Finset Box}

abbrev Pick (K : Finset Box) (B : ℕ) := ↥(boxSelected K B)
instance {B : ℕ} (q : Pick K B) : NeZero q.val :=
  ⟨(Finset.mem_filter.mp q.property).2.1.ne_zero⟩
abbrev FiberUnit {B : ℕ} (q : Pick K B) := (ZMod q.val)ˣ
abbrev FiberPoint (K : Finset Box) (B : ℕ) := ∀ q : Pick K B, FiberUnit q

def forbidden (K : Finset Box) (B q z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a

theorem selected_prime {B q : ℕ} (h : q ∈ boxSelected K B) : q.Prime :=
  (Finset.mem_filter.mp h).2.1

theorem selected_le {B q : ℕ} (h : q ∈ boxSelected K B) : q ≤ B :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2

theorem selected_dvd_level {B q : ℕ} (h : q ∈ boxSelected K B) : q ∣ witnessLevel B :=
  witness_dvd_level (selected_prime h).pos (selected_le h)


theorem selected_square_gt {B q : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (hq : q ∈ boxSelected K B) : B < q^2 := by
  have hBase : (1:ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  obtain ⟨b,hb,hu⟩ := (Finset.mem_filter.mp hq).2.2
  have hl := (lt_div_iff₀ (show 0 < logB B from Real.log_pos hBase)).mp ((hv.1 _ hb).1.trans_le hu.1)
  have hx := Real.exp_lt_exp.mpr (show logB B < logB q + logB q by linarith)
  rw [Real.exp_add, logB, logB, Real.exp_log (by positivity : 0 < (B:ℝ)),
    Real.exp_log (by exact_mod_cast (selected_prime hq).pos : 0 < (q:ℝ)), ← pow_two] at hx
  exact_mod_cast hx

theorem selected_square_not_dvd {B q : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (hq : q ∈ boxSelected K B) :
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
    exact (not_le_of_gt (selected_square_gt hv hB hq)) (hle.trans (Finset.mem_Icc.mp hn).2)
  intro hd
  have hx := (hp.pow_dvd_iff_le_factorization (NeZero.ne (witnessLevel B))).mp hd
  omega

def selectedProd (K : Finset Box) (B : ℕ) : ℕ := ∏ q ∈ boxSelected K B, q

theorem selected_prod_dvd (K : Finset Box) (B : ℕ) : selectedProd K B ∣ witnessLevel B := by
  have hsub : boxSelected K B ⊆ (witnessLevel B).primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨selected_prime hq,selected_dvd_level hq,NeZero.ne _⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)

theorem outside_times_selected (K : Finset Box) (B : ℕ) : boxOutside K B * selectedProd K B = witnessLevel B :=
  Nat.div_mul_cancel (selected_prod_dvd K B)

theorem outside_pos (K : Finset Box) (B : ℕ) : 0 < boxOutside K B := by
  have hp : 0 < boxOutside K B * selectedProd K B := by rw [outside_times_selected]; exact NeZero.pos _
  exact Nat.pos_of_ne_zero (fun h => by simp [h] at hp)

theorem selected_not_dvd_outside {B q : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (hq : q ∈ boxSelected K B) :
    ¬ q ∣ boxOutside K B := by
  intro h
  have ht : q ∣ selectedProd K B := Finset.dvd_prod_of_mem id hq
  have hh := Nat.mul_dvd_mul h ht
  rw [outside_times_selected K B, ← pow_two] at hh
  exact selected_square_not_dvd hv hB hq hh

theorem outside_coprime_selected {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) :
    (boxOutside K B).Coprime (selectedProd K B) :=
  Nat.Coprime.prod_right (fun _ hq => ((selected_prime hq).coprime_iff_not_dvd.mpr
    (selected_not_dvd_outside hv hB hq)).symm)

theorem small_dvd_outside {B s : ℕ} (hs : 0 < s) (hsB : s ≤ B)
    (h : ∀ q ∈ boxSelected K B, s < q) : s ∣ boxOutside K B := by
  have hp : s.Coprime (selectedProd K B) :=
    Nat.Coprime.prod_right fun _ hq => ((selected_prime hq).coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt (h _ hq)) (Nat.le_of_dvd hs hd))).symm
  have hd : s ∣ boxOutside K B * selectedProd K B := by
    rw [outside_times_selected]
    exact witness_dvd_level hs hsB
  exact hp.dvd_of_dvd_mul_right hd

theorem selected_distinct_coprime (K : Finset Box) (B : ℕ) :
    Pairwise (Nat.Coprime on (Subtype.val : Pick K B → ℕ)) := by
  intro a b h
  exact (selected_prime a.property).coprime_iff_not_dvd.mpr fun hd => h (Subtype.ext
    (((selected_prime b.property).dvd_iff_eq (selected_prime a.property).ne_one).mp hd).symm)

def selectedRing (K : Finset Box) (B : ℕ) :
    ZMod (selectedProd K B) ≃+* (∀ q : Pick K B, ZMod q.val) :=
  (ZMod.ringEquivCongr (show selectedProd K B = ∏ q : Pick K B, q.val from
    (Finset.prod_coe_sort (boxSelected K B) id).symm)).trans
    (ZMod.prodEquivPi Subtype.val (selected_distinct_coprime K B))

def selectedRingFull {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) :
    RingResidue B ≃+* ZMod (boxOutside K B) × (∀ q : Pick K B, ZMod q.val) :=
  ((ZMod.ringEquivCongr (outside_times_selected K B).symm).trans
    (ZMod.chineseRemainder (outside_coprime_selected hv hB))).trans
      ((RingEquiv.refl _).prodCongr (selectedRing K B))

/-- Actual CRT decomposition into the exterior unit group and precisely the
selected prime unit groups, with each selected prime to exponent one. -/
def selectedUnitEquiv {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) :
    G B ≃* (ZMod (boxOutside K B))ˣ × FiberPoint K B :=
  (Units.mapEquiv (selectedRingFull hv hB).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.piUnits))

theorem outside_dvd_level (K : Finset Box) (B : ℕ) : boxOutside K B ∣ witnessLevel B :=
  (dvd_mul_right _ (selectedProd K B)).trans (dvd_of_eq (outside_times_selected K B))

theorem outside_val_eq_cast {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (x : G B) :
    (selectedUnitEquiv hv hB x).1.val =
      ZMod.castHom (outside_dvd_level K B) (ZMod (boxOutside K B)) x.val := by
  change ((RingHom.fst _ _).comp (selectedRingFull hv hB).toRingHom) x.val = _
  exact congrArg (fun f : RingResidue B →+* ZMod (boxOutside K B) => f x.val)
    (Subsingleton.elim _ _)

theorem selected_val_eq_cast {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) (x : G B) (q : Pick K B) :
    ((selectedUnitEquiv hv hB x).2 q).val =
      ZMod.castHom (selected_dvd_level q.property) (ZMod q.val) x.val := by
  change (((Pi.evalRingHom (fun q : Pick K B => ZMod q.val) q).comp
    (RingHom.snd _ _)).comp (selectedRingFull hv hB).toRingHom) x.val = _
  exact congrArg (fun f : RingResidue B →+* ZMod q.val => f x.val)
    (Subsingleton.elim _ _)


theorem actual_witness_from_selected_coordinate {B : ℕ}
    (hv : validUnion K) (hB : 2 ≤ B) (x : G B) (q : Pick K B)
    (hh : (((selectedUnitEquiv hv hB x).2 q).val).val ∈
      forbidden K B q.val ((selectedUnitEquiv hv hB x).1.val).val) :
    TypeIIWitness B (x.val.val : ℤ) := by
  obtain ⟨_,a,t,s,htr,hsz,hqr⟩ := Finset.mem_filter.mp hh
  obtain ⟨hq',hs,_,ha₀,ht₀,_,hRB,_,b,hb,hR⟩ := htr
  have hsB : s ≤ B := (Nat.le_mul_of_pos_left _ hq'.pos).trans hRB
  have hsmall (p : ℕ) (hp : p ∈ boxSelected K B) : s < p := by
    by_contra! h
    have h1 := selected_square_gt hv hB hp
    have h2 := selected_square_gt hv hB q.property
    rcases le_total q.val p with e|e
    · nlinarith [Nat.mul_le_mul_left q.val (e.trans h)]
    · nlinarith [Nat.mul_le_mul e h]
  have hqR : q.val.Coprime s :=
    hq'.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt (hsmall _ q.property)) (Nat.le_of_dvd hs h)
  let r := (((selectedUnitEquiv hv hB x).2 q).val).val
  let z := ((selectedUnitEquiv hv hB x).1.val).val
  have hr : x.val.val ≡ r [MOD q.val] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := congrArg (ZMod.castHom (selected_dvd_level q.property) (ZMod q.val))
      (ZMod.natCast_zmod_val x.val)
    rw [map_natCast] at hh
    exact hh.trans ((selected_val_eq_cast hv hB x q).symm.trans (ZMod.natCast_zmod_val _).symm)
  have hz : x.val.val ≡ z [MOD s] := by
    have hso := small_dvd_outside hs hsB hsmall
    have : NeZero (boxOutside K B) := ⟨(outside_pos K B).ne'⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have he := congrArg (ZMod.castHom hso (ZMod s)) (outside_val_eq_cast hv hB x)
    have hZ : (↑z : ZMod (boxOutside K B)) = (selectedUnitEquiv hv hB x).1.val :=
      ZMod.natCast_zmod_val _
    rw [← hZ, map_natCast, ← ZMod.natCast_zmod_val x.val, map_natCast, map_natCast] at he
    exact he.symm
  exact witness_from_two_residues hq' hs hqR ha₀ hb ht₀ hR hRB hr hz hqr hsz

def actualBad (K : Finset Box) (B z : ℕ) (q : Pick K B) (x : FiberUnit q) : Bool :=
  decide (x.val.val ∈ forbidden K B q.val z)

theorem local_probability_eq_box  (B z : ℕ) (q : Pick K B) :
    localProb (fun i : Pick K B => (weight : FiberUnit i → ℝ)) (actualBad K B z) q =
      boxLocalProb K B q.val z := by
  let V := (Finset.univ : Finset (FiberUnit q)).filter (fun u =>
    u.val.val ∈ forbidden K B q.val z)
  let g : V → ↥(forbidden K B q.val z) :=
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
  have hcard : V.card = (forbidden K B q.val z).card := by
    simpa using Fintype.card_congr (Equiv.ofBijective g hib)
  have htot : Fintype.card (FiberUnit q) = q.val-1 :=
    (ZMod.card_units_eq_totient _).trans (Nat.totient_prime (selected_prime q.property))
  unfold localProb boxLocalProb
  change _ = ((forbidden K B q.val z).card : ℝ) / ((q.val-1:ℕ):ℝ)
  simp only [actualBad, decide_eq_true_eq]
  rw [← Finset.sum_filter]
  change (∑ u ∈ V, weight u) = _
  simp [weight, htot, hcard, nsmul_eq_mul, div_eq_mul_inv]


theorem full_mass_le_box_fiber {B : ℕ} (hv : validUnion K) (hB : 2 ≤ B) :
    ∃ z : ℕ, z.Coprime (boxOutside K B) ∧ mass B ≤ boxFiberMass K B z := by
  let : NeZero (boxOutside K B) := ⟨(outside_pos K B).ne'⟩
  let e := (selectedUnitEquiv hv hB).toEquiv
  let W := (ZMod (boxOutside K B))ˣ
  let f : W × FiberPoint K B → ℝ := fun x => F B false (e.symm x)
  have hm : mass B = avg f := by
    unfold mass avg integral
    apply Fintype.sum_equiv e
    intro x
    rw [equiv_weight e x]
    simp [f]

  have hlocal (z : W) :
      integral (fun x : FiberPoint K B => ∏ i, weight (x i)) (fun x => f (z,x)) ≤
        boxFiberMass K B z.val.val := by
    have hfg : ∀ x, f (z,x) ≤ Construction.allGood (actualBad K B z.val.val) x := by
      intro x
      by_cases h : Construction.badPattern (actualBad K B z.val.val) x = ∅
      · unfold Construction.allGood
        rw [ite_eq_left h]
        unfold f F avoidance
        split_ifs <;> norm_num
      · obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have hh := (Finset.mem_filter.mp hq).2
        simp only [actualBad, decide_eq_true_eq] at hh
        have hw : TypeIIWitness B ((e.symm (z,x)).val.val : ℤ) := by
          apply actual_witness_from_selected_coordinate hv hB (e.symm (z,x)) q
          simpa [show selectedUnitEquiv hv hB (e.symm (z,x)) = (z,x) from e.apply_symm_apply _] using hh
        have hzero : f (z,x) = 0 := by
          unfold f F
          rw [ite_eq_right (by simp)]
          exact ite_eq_left hw
        rw [hzero]
        unfold Construction.allGood
        rw [ite_eq_right h]

    refine le_trans (b := integral (fun x : FiberPoint K B => ∏ i, weight (x i))
      (Construction.allGood (actualBad K B z.val.val))) ?_ (le_of_eq ?_)
    · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x)
        (Finset.prod_nonneg fun i _ => weight_nonneg _)
    rw [independent_density (fun i : Pick K B => (weight : FiberUnit i → ℝ)) _ (fun _ => weight_total)]
    change (∏ q : Pick K B, (1 - localProb (fun i : Pick K B => (weight : FiberUnit i → ℝ))
          (actualBad K B z.val.val) q)) = _
    simp_rw [local_probability_eq_box]
    exact Finset.prod_coe_sort (boxSelected K B) (fun q => 1 - boxLocalProb K B q z.val.val)
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset W)
    (fun z => boxFiberMass K B z.val.val) Finset.univ_nonempty
  refine ⟨z.val.val, ZMod.val_coe_unit_coprime z, ?_⟩
  rw [hm]
  unfold avg integral
  rw [Fintype.sum_prod_type]
  simp only [weight_split, mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ w : W, weight w * boxFiberMass K B z.val.val :=
      Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ((hlocal w).trans (hz w hw)) (weight_nonneg w)
    _ = _ := by rw [← Finset.sum_mul, weight_total, one_mul]

#print axioms full_mass_le_box_fiber
end
end QuarterBarrier.PaperV06.BoxCRT
