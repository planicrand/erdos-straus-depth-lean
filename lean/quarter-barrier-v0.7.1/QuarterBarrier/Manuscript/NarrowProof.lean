import QuarterBarrier.Manuscript.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Two reduced residues coming from the same witness pair (a,t) are equal. -/
theorem narrow_residue_unique {q r r' a t : ℕ}
    (hq : q.Prime) (hr : r < q) (hr' : r' < q) (ht : 0 < t) (htq : t < q)
    (h : q ∣ r*t+a) (h' : q ∣ r'*t+a) : r = r' := by
  have hc : q.Coprime t := hq.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt htq) (Nat.le_of_dvd ht hd)
  have he : r*t+a ≡ r'*t+a [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm
  exact ((he.add_right_cancel' a).cancel_right_of_coprime hc).eq_of_lt_of_lt hr hr'

theorem narrow_card_upper {δ : ℝ} {B q z : ℕ} (hB : 2 ≤ B)
    (hδ : 0 < δ) (hδ' : δ < 3/4) (hq : q ∈ selected B) :
    ((narrowForbidden δ B q z).card : ℝ) ≤ (B : ℝ)^(2*δ) := by
  classical
  let T : ℕ := ⌊(B : ℝ)^δ⌋₊
  have hB0 : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB1 : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  obtain ⟨_,hp,hqlo,_⟩ := Finset.mem_filter.mp hq
  have hT : (T : ℝ) ≤ (B : ℝ)^δ := Nat.floor_le (by positivity)
  have hTq : T < q := by
    exact_mod_cast hT.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hB1 hδ').trans_le hqlo)
  have hsel (r : ↥(narrowForbidden δ B q z)) : ∃ a t : ℕ,
      (1 ≤ a ∧ a ≤ T) ∧ (1 ≤ t ∧ t ≤ T) ∧ q ∣ r.val*t+a := by
    obtain ⟨_,a,t,s,hh,_,h⟩ := Finset.mem_filter.mp r.property
    obtain ⟨_,_,_,_,ha,ht,_,_⟩ := hh
    have hhpos : 0 < (B : ℝ)^(δ/2) := Real.rpow_pos_of_pos hB0 _
    have ha0 : 0 < a := by exact_mod_cast hhpos.trans_le ha.1
    have ht0 : 0 < t := by exact_mod_cast hhpos.trans_le ht.1
    refine ⟨a,t,⟨ha0,Nat.le_floor ha.2⟩,⟨ht0,Nat.le_floor ht.2⟩,h⟩
  choose a t ha ht hrel using hsel
  let e : ↥(narrowForbidden δ B q z) → ↥(Finset.Icc 1 T ×ˢ Finset.Icc 1 T) :=
    fun r => ⟨(a r,t r), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (ha r), Finset.mem_Icc.mpr (ht r)⟩⟩
  have he : Function.Injective e := by
    intro r r' hh
    have hpair : (a r,t r) = (a r',t r') := congrArg Subtype.val hh
    have ha' : a r = a r' := (Prod.mk.inj hpair).1
    have ht' : t r = t r' := (Prod.mk.inj hpair).2
    apply Subtype.ext
    have hr := (Finset.mem_Icc.mp (Finset.mem_filter.mp r.property).1).2
    have hr' := (Finset.mem_Icc.mp (Finset.mem_filter.mp r'.property).1).2
    refine narrow_residue_unique hp (by omega) (by omega) ((ht r).1)
      ((ht r).2.trans_lt hTq) (hrel r) ?_
    simpa [ha',ht'] using hrel r'
  have hcard := Finset.card_le_card_of_injective he
  rw [Finset.card_product, Nat.card_Icc] at hcard
  have hcard' : ((narrowForbidden δ B q z).card : ℝ) ≤ (T : ℝ)*(T : ℝ) := by
    have hh : T+1-1 = T := by omega
    rw [hh] at hcard
    exact_mod_cast hcard
  calc
    _ ≤ (T : ℝ)*(T : ℝ) := hcard'
    _ ≤ (B : ℝ)^δ*(B : ℝ)^δ := mul_le_mul hT hT (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hB0]; congr 1; ring

/-- The maximal local forbidden probability from the manuscript's narrow family.
The cubic lower and sum upper bounds remain separate analytic obligations. -/
theorem narrow_local_upper {δ : ℝ} {B q z : ℕ} (hB : 2 ≤ B)
    (hδ : 0 < δ) (hδ' : δ < 3/4) (hq : q ∈ selected B) :
    narrowProb δ B q z ≤ 2*(B : ℝ)^(2*δ-3/4) := by
  have hB0 : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  obtain ⟨_,hp,hqlo,_⟩ := Finset.mem_filter.mp hq
  have hq2 := hp.two_le
  have hq0 : (0 : ℝ) < (q-1 : ℕ) := by exact_mod_cast (by omega : 0 < q-1)
  have hqhalf : (B : ℝ)^(3/4 : ℝ)/2 ≤ (q-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  unfold narrowProb
  calc
    _ ≤ (B : ℝ)^(2*δ) / (q-1 : ℕ) :=
      div_le_div_of_nonneg_right (narrow_card_upper hB hδ hδ' hq) hq0.le
    _ ≤ (B : ℝ)^(2*δ) / ((B : ℝ)^(3/4 : ℝ)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hqhalf
    _ = _ := by
      rw [div_div_eq_mul_div, Real.rpow_sub hB0]
      ring

#print axioms narrow_local_upper

/-- Unique reduced residue for a small positive coprime witness pair. -/
theorem residue_exists_of_pair {q a t : ℕ} (hq : q.Prime) (ha : 0 < a) (haq : a < q)
    (ht : 0 < t) (htq : t < q) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ q-1 ∧ q ∣ r*t+a := by
  letI : Fact q.Prime := ⟨hq⟩
  have hqa : (a : ZMod q) ≠ 0 := by
    intro hn
    have he := congrArg ZMod.val hn
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt haq, ZMod.val_zero, ha.ne'] using he
  have hqt : (t : ZMod q) ≠ 0 := by
    intro hn
    have he := congrArg ZMod.val hn
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt htq, ZMod.val_zero, ht.ne'] using he
  let y : ZMod q := -(a : ZMod q) / (t : ZMod q)
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hqa) hqt
  let r := y.val
  have hr : 0 < r := Nat.pos_of_ne_zero (by
    intro hn
    apply hy
    rw [← ZMod.natCast_zmod_val y, show y.val = 0 from hn, Nat.cast_zero])
  have hrq : r < q := ZMod.val_lt y
  refine ⟨r,hr,by omega,?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val y]
  unfold y
  rw [div_mul_cancel₀ _ hqt, neg_add_cancel]

/-- Equality of local residues forces equality of the two small primitive
pairs, by determinant cancellation, with no primality estimate. -/
theorem determinant_from_residue {q r a t a' t' : ℕ} (hq : q.Prime)
    (ha : 0 < a) (ha' : 0 < a') (h : a.Coprime t) (h' : a'.Coprime t')
    (hQ : a*t' < q) (hQ' : a'*t < q) (hn : q ∣ r*t+a) (hn' : q ∣ r*t'+a') :
    a = a' ∧ t = t' := by
  apply primitive_pair_no_collision h h' ha ha' hQ hQ'
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr hn).mul_right t'
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr hn').mul_right t
  have he : r*t*t'+a*t' ≡ r*t*t'+a'*t [MOD q] := by
    rw [← add_mul, show r*t*t' = r*t'*t by ring, ← add_mul]
    simpa using h₁.trans (by simpa using h₂.symm)
  exact he.add_left_cancel' _

/-- The short multiplier s is also unique once q,a,t are fixed. -/
theorem narrow_s_unique {q s s' a t : ℕ}
    (hq : q.Prime) (hs : s < 4*a*t) (hs' : s' < 4*a*t)
    (h : 4*a*t ∣ q*s+1) (h' : 4*a*t ∣ q*s'+1) :
    s = s' := by
  have hc : q.Coprime (4*a*t) := hq.coprime_iff_not_dvd.mpr (by
    intro hqM
    have hh := hqM.trans h
    have h1 := (Nat.dvd_add_iff_right (dvd_mul_right q s)).mpr hh
    exact hq.not_dvd_one h1)
  have he : q*s+1 ≡ q*s'+1 [MOD (4*a*t)] :=
    (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm
  exact ((he.add_right_cancel' 1).cancel_left_of_coprime hc.symm).eq_of_lt_of_lt hs hs'

#print axioms residue_exists_of_pair
#print axioms determinant_from_residue
#print axioms narrow_s_unique

/-- Join the two reduced tests at q and s to produce a genuine witness at q*s. -/
theorem witness_from_two_residues {B q s a b t x r z : ℕ}
    (hq : q.Prime) (hs : 0 < s) (hc : q.Coprime s)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hR : q*s+1 = 4*a*b*t) (hB : q*s ≤ B)
    (hr : x ≡ r [MOD q]) (hz : x ≡ z [MOD s])
    (hqr : q ∣ r*t+a) (hsz : s ∣ z*t+a) :
    TypeIIWitness B (x : ℤ) := by
  have hqX : x*t+a ≡ 0 [MOD q] :=
    ((hr.mul_right t).add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hqr)
  have hsX : x*t+a ≡ 0 [MOD s] :=
    ((hz.mul_right t).add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hsz)
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hqX,hsX⟩
  have hd : q*s ∣ x*t+a := Nat.modEq_zero_iff_dvd.mp hmod
  have hR2 : 2 ≤ q*s := by nlinarith [hq.two_le]
  refine ⟨a,b,t,q*s,ha,hb,ht,hR2,hB,hR,?_⟩
  exact_mod_cast hd

#print axioms witness_from_two_residues

def compatibleTriples (δ : ℝ) (B q z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let U := Finset.Icc 1 B
  (U ×ˢ (U ×ˢ U)).filter fun r =>
    narrowTriple δ B q r.2.2 r.1 r.2.1 ∧ r.2.2 ∣ z*r.2.1+r.1

theorem card_narrow_eq_compatible {δ : ℝ} {B q z : ℕ} (hB : 2 ≤ B)
    (hδ : 0 < δ) (hδ' : 2*δ < 3/4) (hq₀ : q ∈ selected B) :
    (narrowForbidden δ B q z).card = (compatibleTriples δ B q z).card := by
  classical
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨_,hq,hQ,_⟩ := Finset.mem_filter.mp hq₀
  have hTq : (B : ℝ)^δ < q :=
    (Real.rpow_lt_rpow_of_exponent_lt hB1 (by linarith)).trans_le hQ
  have hT2q : (B : ℝ)^δ*(B : ℝ)^δ < q := by
    rw [← Real.rpow_add hB0]
    exact (Real.rpow_lt_rpow_of_exponent_lt hB1 (by linarith)).trans_le hQ
  have nat_bound {y : ℕ} {e : ℝ} (he : e ≤ 1) (hy : (y : ℝ) ≤ (B : ℝ)^e) : y ≤ B := by
    have hm : (B : ℝ)^e ≤ (B : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hB1.le he
    exact_mod_cast hy.trans hm
  have hin (s a t : ℕ) (h : narrowTriple δ B q s a t) :
      (a,t,s) ∈ Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B) := by
    obtain ⟨_,hs₀,hs₁,_,ha,ht,_,_⟩ := h
    have hp := Real.rpow_pos_of_pos hB0 (δ/2)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.trans_le ha.1,
      nat_bound (by linarith) ha.2⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨by exact_mod_cast hp.trans_le ht.1,nat_bound (by linarith) ht.2⟩,
      Finset.mem_Icc.mpr ⟨hs₀,nat_bound (by linarith) hs₁⟩⟩⟩
  have hsmall {s a t : ℕ} (h : narrowTriple δ B q s a t) : s < 4*a*t := by
    obtain ⟨_,_,hs,_,ha,ht,_,_⟩ := h
    have hP : (B : ℝ)^δ ≤ (a : ℝ)*t := by
      rw [show δ = δ/2+δ/2 by ring, Real.rpow_add hB0]
      exact mul_le_mul ha.1 ht.1 (by positivity) (by positivity)
    have hs' : (s : ℝ) < (B : ℝ)^δ :=
      hs.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hB1 (by linarith))
    have hlast : (a : ℝ)*t ≤ (4 : ℝ)*a*t := by nlinarith
    exact_mod_cast (hs'.trans_le (hP.trans hlast))
  have hd4 {s a t : ℕ} (h : narrowTriple δ B q s a t) : 4*a*t ∣ q*s+1 := by
    obtain ⟨_,_,_,_,_,_,_,b,_,hb⟩ := h
    exact ⟨b, by rw [hb]; ring⟩
  have rowRes (v : ↥(compatibleTriples δ B q z)) : ∃ r : ℕ,
      r ∈ narrowForbidden δ B q z ∧ q ∣ r*v.val.2.1+v.val.1 := by
    obtain ⟨hm,htr,hzs⟩ := Finset.mem_filter.mp v.property
    have hp := Real.rpow_pos_of_pos hB0 (δ/2)
    obtain ⟨r,hr₀,hr₁,hr⟩ := residue_exists_of_pair hq
      (by exact_mod_cast hp.trans_le htr.2.2.2.2.1.1)
      (by exact_mod_cast htr.2.2.2.2.1.2.trans_lt hTq)
      (by exact_mod_cast hp.trans_le htr.2.2.2.2.2.1.1)
      (by exact_mod_cast htr.2.2.2.2.2.1.2.trans_lt hTq)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr₀,hr₁⟩,
      v.val.1,v.val.2.1,v.val.2.2,htr,hzs,hr⟩, hr⟩
  choose r hr hd using rowRes
  let E : ↥(compatibleTriples δ B q z) → ↥(narrowForbidden δ B q z) := fun v => ⟨r v,hr v⟩
  have hbij : Function.Bijective E := by
    constructor
    · intro v v' h
      have hrr : r v = r v' := congrArg Subtype.val h
      obtain ⟨_,hv,_⟩ := Finset.mem_filter.mp v.property
      obtain ⟨_,hv',_⟩ := Finset.mem_filter.mp v'.property
      have hpos := Real.rpow_pos_of_pos hB0 (δ/2)
      obtain ⟨ha,ht⟩ := determinant_from_residue hq
        (by exact_mod_cast hpos.trans_le hv.2.2.2.2.1.1)
        (by exact_mod_cast hpos.trans_le hv'.2.2.2.2.1.1)
        hv.2.2.2.2.2.2.1 hv'.2.2.2.2.2.2.1
        (by exact_mod_cast (mul_le_mul hv.2.2.2.2.1.2 hv'.2.2.2.2.2.1.2 (by positivity)
          (by positivity)).trans_lt hT2q)
        (by exact_mod_cast (mul_le_mul hv'.2.2.2.2.1.2 hv.2.2.2.2.2.1.2 (by positivity)
          (by positivity)).trans_lt hT2q)
        (hd v) (by rw [hrr]; exact hd v')
      have hs := narrow_s_unique hq (hsmall hv) (by simpa [ha,ht] using hsmall hv')
        (hd4 hv) (by simpa [ha,ht] using hd4 hv')
      exact Subtype.ext (Prod.ext ha (Prod.ext ht hs))
    · intro x
      obtain ⟨_,a,t,s,hh,hzs,hqX⟩ := Finset.mem_filter.mp x.property
      let v : ↥(compatibleTriples δ B q z) :=
        ⟨(a,t,s), Finset.mem_filter.mpr ⟨hin s a t hh,hh,hzs⟩⟩
      refine ⟨v, Subtype.ext ?_⟩
      change r v = x.val
      have hqp := hq.pos
      have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1).2
      have hv := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hr v)).1).2
      have hp := Real.rpow_pos_of_pos hB0 (δ/2)
      exact narrow_residue_unique hq (by omega) (by omega)
        (by exact_mod_cast hp.trans_le hh.2.2.2.2.2.1.1)
        (by exact_mod_cast hh.2.2.2.2.2.1.2.trans_lt hTq) (hd v) hqX
  simpa using (Fintype.card_congr (Equiv.ofBijective E hbij)).symm

#print axioms card_narrow_eq_compatible

def witnessBox (B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)

def primeFiberWeight (δ : ℝ) (B z : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  ∑ q ∈ selected B,
    if v ∈ compatibleTriples δ B q z then ((q-1 : ℕ) : ℝ)⁻¹ else 0

/-- Exact interchange of the local forbidden-residue sum and the reciprocal
prime sums over compatible triples. This step is unconditional. -/
theorem narrow_mass_double_count {δ : ℝ} {B z : ℕ}
    (hB : 2 ≤ B) (hδ : 0 < δ) (hδ' : 2*δ < 3/4) :
    (∑ q ∈ selected B, narrowProb δ B q z) =
      ∑ v ∈ witnessBox B, primeFiberWeight δ B z v := by
  unfold primeFiberWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  unfold narrowProb
  rw [card_narrow_eq_compatible hB hδ hδ' hq, ← Finset.sum_filter]
  have he : (witnessBox B).filter (· ∈ compatibleTriples δ B q z) =
      compatibleTriples δ B q z := by
    ext v
    constructor
    · exact fun hh => (Finset.mem_filter.mp hh).2
    · intro hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hv⟩
  rw [he]
  simp [div_eq_mul_inv, nsmul_eq_mul]

/-- Reduces the two cubic mass estimates to explicit, finite reciprocal-prime
and harmonic-triple estimates. In the lower comparison K may omit the
exceptional prime from the proof of the analytic input. -/
theorem narrow_mass_from_prime_sums {δ : ℝ} {B z : ℕ}
    (hB : 2 ≤ B) (hδ : 0 < δ) (hδ' : 2*δ < 3/4)
    (K : Finset (ℕ × ℕ × ℕ)) (hsub : K ⊆ witnessBox B)
    (lo hi : (ℕ × ℕ × ℕ) → ℝ) (c C : ℝ)
    (hlo : ∀ v ∈ K, lo v ≤ primeFiberWeight δ B z v)
    (hhi : ∀ v ∈ witnessBox B, primeFiberWeight δ B z v ≤ hi v)
    (hlower : c*(logB B)^3 ≤ ∑ v ∈ K, lo v)
    (hupper : (∑ v ∈ witnessBox B, hi v) ≤ C*(logB B)^3) :
    c*(logB B)^3 ≤ (∑ q ∈ selected B, narrowProb δ B q z) ∧
      (∑ q ∈ selected B, narrowProb δ B q z) ≤ C*(logB B)^3 := by
  rw [narrow_mass_double_count hB hδ hδ']
  refine ⟨hlower.trans ((Finset.sum_le_sum hlo).trans ?_), (Finset.sum_le_sum hhi).trans hupper⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro v _ _
  unfold primeFiberWeight
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

#print axioms narrow_mass_double_count
#print axioms narrow_mass_from_prime_sums
end
end QuarterBarrier.Manuscript
