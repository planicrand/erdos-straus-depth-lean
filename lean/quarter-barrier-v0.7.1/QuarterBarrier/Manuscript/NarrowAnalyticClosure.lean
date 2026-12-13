import QuarterBarrier.Manuscript.ScaleProof
import QuarterBarrier.Manuscript.CRTProof
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The lattice restrictions that do not depend on the large prime. -/
def narrowLattice (δ : ℝ) (B z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (witnessBox B).filter fun v =>
    (v.2.2 : ℝ) ≤ (B : ℝ)^(δ/10) ∧ Odd v.2.2 ∧
    rangePow B v.1 (δ/2) δ ∧ rangePow B v.2.1 (δ/2) δ ∧
    v.1.Coprime v.2.1 ∧ v.2.2 ∣ z*v.2.1 + v.1

theorem compatible_mem_iff_lattice {δ : ℝ} {B q z : ℕ}
    (hq : q ∈ selected B) (v : ℕ × ℕ × ℕ) :
    v ∈ compatibleTriples δ B q z ↔
      v ∈ narrowLattice δ B z ∧ 4*v.1*v.2.1 ∣ q*v.2.2+1 := by
  rcases v with ⟨a,t,s⟩
  unfold compatibleTriples narrowLattice
  simp only [Finset.mem_filter, narrowTriple, witnessBox, hq, true_and]
  constructor
  · rintro ⟨hbox,⟨_,hs,hsodd,ha,ht,hat,b,hb,he⟩,hcon⟩
    refine ⟨⟨hbox,hs,hsodd,ha,ht,hat,hcon⟩,b,?_⟩
    rw [he]
    ring
  · rintro ⟨⟨hbox,hs,hsodd,ha,ht,hat,hcon⟩,b,hb⟩
    have hs₀ : 1 ≤ s := (Finset.mem_Icc.mp
      (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2).1
    have hb₀ : 0 < b := by
      by_contra! h
      have hz : b = 0 := by omega
      simp [hz] at hb
    refine ⟨hbox,⟨hs₀,hs,hsodd,ha,ht,hat,b,hb₀,?_⟩,hcon⟩
    rw [hb]
    ring

/-- Compatibility and a primitive pair force the first two variables to
be reduced modulo the short multiplier. -/
theorem primitive_lattice_coprime {s z a t : ℕ} (hz : z.Coprime s) (hat : a.Coprime t)
    (h : s ∣ z*t+a) : a.Coprime s ∧ t.Coprime s := by
  have ht : t.Coprime s := Nat.coprime_of_dvd fun p hp hpt hps => by
    have hpa : p ∣ a := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpt z)).mpr (hps.trans h)
    exact (hp.coprime_iff_not_dvd.mp (hat.coprime_dvd_left hpa)) hpt
  refine ⟨Nat.coprime_of_dvd (fun p hp hpa hps => ?_), ht⟩
  have hpzt : p ∣ z*t :=
    (Nat.dvd_add_iff_left hpa).mpr (hps.trans h)
  rcases hp.dvd_mul.mp hpzt with hpz | hpt
  · exact (hp.coprime_iff_not_dvd.mp (hz.symm.coprime_dvd_left hps)) hpz
  · exact (hp.coprime_iff_not_dvd.mp (ht.symm.coprime_dvd_left hps)) hpt

theorem narrow_lattice_reduced {δ : ℝ} {B z a t s : ℕ} (hB : 2 ≤ B)
    (hδ : δ < 1/100) (hz : z.Coprime (outsideLevel B))
    (h : (a,t,s) ∈ narrowLattice δ B z) : s.Coprime (4*a*t) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  obtain ⟨hbox,hs,ho,_,_,hat,hc⟩ := Finset.mem_filter.mp h
  have hs₀ : 0 < s := (Finset.mem_Icc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2).1
  have hsB : s ≤ B := (Finset.mem_Icc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2).2
  have hsq (q : ℕ) (hq : q ∈ selected B) : s < q := by
    have hlo := (Finset.mem_filter.mp hq).2.2.1
    have hr := Real.rpow_lt_rpow_of_exponent_lt hB1 (by linarith : δ/10 < (3/4 : ℝ))
    exact_mod_cast hs.trans_lt (hr.trans_le hlo)
  have hsz := hz.coprime_dvd_right (small_dvd_outside hs₀ hsB hsq)
  obtain ⟨ha,ht⟩ := primitive_lattice_coprime hsz hat hc
  have h4 : s.Coprime 4 := by
    rw [show 4 = (2:ℕ)^2 by norm_num]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm).pow_right _
  exact (h4.mul_right ha.symm).mul_right ht.symm

/-- The reduced residue class `-s⁻¹` modulo `m`. -/
def narrowAPResidue {s m : ℕ} (h : s.Coprime m) : ℕ :=
  ((-((ZMod.unitOfCoprime s h)⁻¹ : (ZMod m)ˣ)).val : ZMod m).val

theorem narrowAPResidue_coprime {s m : ℕ} (h : s.Coprime m) :
    (narrowAPResidue h).Coprime m :=
  ZMod.val_coe_unit_coprime _

theorem div_mul_add_one_iff_narrowAP {s m q : ℕ} (hm : 0 < m) (h : s.Coprime m) :
    m ∣ q*s+1 ↔ q ≡ narrowAPResidue h [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime s h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    ← ZMod.natCast_eq_natCast_iff]
  change (q : ZMod m)*(s : ZMod m)+1 = 0 ↔ (q : ZMod m) = ↑(narrowAPResidue h)
  have hs : u.val = (s : ZMod m) := rfl
  change _ ↔ (q : ZMod m) = ((-u⁻¹).val.val : ZMod m)
  rw [ZMod.natCast_zmod_val, ← hs, Units.val_neg]
  constructor
  · intro hh
    have hh' : (q : ZMod m)*u.val = -1 := eq_neg_of_add_eq_zero_left hh
    calc
      (q : ZMod m) = ((q : ZMod m)*u.val)*(u⁻¹).val := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = -((u⁻¹).val) := by rw [hh', neg_one_mul]
  · intro hh
    rw [hh, neg_mul, Units.inv_mul, neg_add_cancel]

/-- Exact reciprocal-prime mass in a reduced progression, on the large
prime interval from the manuscript. -/
def narrowReciprocalAP (B m r : ℕ) : ℝ :=
  ∑ q ∈ (selected B).filter (fun q => q ≡ r [MOD m]), ((q-1 : ℕ) : ℝ)⁻¹

theorem prime_fiber_weight_eq_ap {δ : ℝ} {B z a t s : ℕ}
    (h : (a,t,s) ∈ narrowLattice δ B z) (hc : s.Coprime (4*a*t)) :
    primeFiberWeight δ B z (a,t,s) =
      narrowReciprocalAP B (4*a*t) (narrowAPResidue hc) := by
  have hv := (Finset.mem_filter.mp h).1
  have ha : 0 < a := (Finset.mem_Icc.mp (Finset.mem_product.mp hv).1).1
  have ht : 0 < t := (Finset.mem_Icc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp hv).2).1).1
  unfold primeFiberWeight narrowReciprocalAP
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  have he := (compatible_mem_iff_lattice hq (a,t,s)).trans
    (and_iff_right h)
  simp only [he, div_mul_add_one_iff_narrowAP (by positivity : 0 < 4*a*t) hc]

theorem prime_fiber_weight_eq_zero {δ : ℝ} {B z : ℕ} {v : ℕ × ℕ × ℕ}
    (h : v ∉ narrowLattice δ B z) : primeFiberWeight δ B z v = 0 := by
  unfold primeFiberWeight
  apply Finset.sum_eq_zero
  intro q hq
  simp [compatible_mem_iff_lattice hq, h]

/-- A finite weighted bound for the AP-independent primitive lattice. -/
theorem narrow_mass_eq_lattice_ap {δ : ℝ} {B z : ℕ}
    (hB : 2 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1/100) (hz : z.Coprime (outsideLevel B)) :
    (∑ q ∈ selected B, narrowProb δ B q z) =
      ∑ v ∈ (narrowLattice δ B z).attach,
        narrowReciprocalAP B (4*v.1.1*v.1.2.1)
          (narrowAPResidue (narrow_lattice_reduced hB hδ' hz v.2)) := by
  rw [narrow_mass_double_count hB hδ (by linarith)]
  calc
    _ = ∑ v ∈ narrowLattice δ B z, primeFiberWeight δ B z v := by
      unfold narrowLattice
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hs : v ∈ narrowLattice δ B z
      · have hc := (Finset.mem_filter.mp hs).2
        rw [if_pos hc]
      · have hc := fun hh => hs (Finset.mem_filter.mpr ⟨hv,hh⟩)
        rw [if_neg hc, prime_fiber_weight_eq_zero hs]
    _ = _ := by
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl (fun ⟨⟨a,t,s⟩,hm⟩ _ =>
        prime_fiber_weight_eq_ap hm (narrow_lattice_reduced hB hδ' hz hm))

/-- Count disjoint lattice rectangles with the correct reciprocal totient
weight: in `[A,2A) × [T,2T)` each term is at least `1/(16*A*T)`. -/
theorem narrow_rectangle_weight {S : Finset (ℕ × ℕ × ℕ)} {A T : ℕ}
    (hA : 0 < A) (hT : 0 < T)
    (hS : ∀ v ∈ S, A ≤ v.1 ∧ v.1 < 2*A ∧ T ≤ v.2.1 ∧ v.2.1 < 2*T) :
    (S.card : ℝ)/(16*(A:ℝ)*(T:ℝ)) ≤
      ∑ v ∈ S, ((4*v.1*v.2.1).totient : ℝ)⁻¹ := by
  calc
    _ = ∑ v ∈ S, (16*(A:ℝ)*(T:ℝ))⁻¹ := by
      simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun v hv => by
      obtain ⟨ha,ha',ht,ht'⟩ := hS v hv
      have ha0 : 0 < v.1 := hA.trans_le ha
      have ht0 : 0 < v.2.1 := hT.trans_le ht
      apply inv_anti₀ (by
        exact_mod_cast Nat.totient_pos.mpr (by positivity : 0 < 4*v.1*v.2.1))
      have hv' := Nat.totient_le (4*v.1*v.2.1)
      have hv'' : 4*v.1*v.2.1 ≤ 16*A*T := by
        calc
          _ ≤ 4*(2*A)*(2*T) := by gcongr
          _ = _ := by ring
      exact_mod_cast hv'.trans hv''

def oddRange (N : ℕ) := (Finset.Icc 1 N).filter fun s => Odd s

def oddHarmonic (N : ℕ) : ℝ := ∑ s ∈ oddRange N, (s : ℝ)⁻¹

theorem sub_sum_le_prod_sub {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr ha1.2)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hs i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg ha1.1 hsum]

theorem odd_reciprocal_multiples_le (N p : ℕ) (hp : 0 < p) :
    (∑ s ∈ (oddRange N).filter (fun s => p ∣ s), (s:ℝ)⁻¹)
      ≤ (p:ℝ)⁻¹ * oddHarmonic N := by
  unfold oddHarmonic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun s => s/p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro s hs t ht he
    have hds := (Finset.mem_filter.mp hs).2
    have hdt := (Finset.mem_filter.mp ht).2
    change s/p = t/p at he
    exact (Nat.div_mul_cancel hds).symm.trans ((congrArg (· * p) he).trans (Nat.div_mul_cancel hdt))
  · intro m hm
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hso,hd⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsn,hodd⟩ := Finset.mem_filter.mp hso
    obtain ⟨hs₀,hsN⟩ := Finset.mem_Icc.mp hsn
    have he := Nat.div_mul_cancel hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (Nat.div_le_self s p).trans hsN⟩, ?_⟩
    · by_contra! hk
      have hk' : s/p = 0 := Nat.lt_one_iff.mp hk
      simp [hk'] at he
      omega
    · rw [← he, Nat.odd_mul] at hodd
      exact hodd.1
  · intro s hs
    have hd := (Finset.mem_filter.mp hs).2
    calc
      (s:ℝ)⁻¹ = (((s/p : ℕ):ℝ)*(p:ℝ))⁻¹ := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
      _ ≤ _ := by rw [mul_inv, mul_comm]

theorem sum_inverse_squares_from_three (N : ℕ) :
    (∑ p ∈ Finset.Icc 3 N, ((p:ℝ)⁻¹)^2) ≤ 1/2 := by
  let f : ℕ → ℝ := fun i => -((i:ℝ)+2)⁻¹
  have hs : (∑ p ∈ Finset.Icc 3 N, ((p:ℝ)⁻¹)^2) ≤
      ∑ i ∈ Finset.range N, (f (i+1) - f i) := by
    refine Finset.sum_le_sum_of_injOn (fun p => p-3) ?_ ?_ ?_ ?_
    · intro a ha b hb he
      have ha' := (Finset.mem_Icc.mp ha).1
      have hb' := (Finset.mem_Icc.mp hb).1
      change a-3 = b-3 at he
      omega
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      have := Finset.mem_Icc.mp hp
      exact Finset.mem_range.mpr (by omega)
    · intro p hp
      have hp' := (Finset.mem_Icc.mp hp).1
      have hp₀ : (3 : ℝ) ≤ p := by exact_mod_cast hp'
      have hpc : ((p-3 : ℕ) : ℝ) = (p:ℝ)-3 := Nat.cast_sub hp'
      dsimp [f]
      rw [Nat.cast_succ, hpc]
      have hp1 : 0 < (p:ℝ)-3+1+2 := by linarith
      have hp2 : 0 < (p:ℝ)-3+2 := by linarith
      field_simp
      nlinarith
    · intro i _ _
      dsimp [f]
      rw [Nat.cast_succ]
      have ha : 0 < (i:ℝ)+2 := by positivity
      have hb : (i:ℝ)+2 ≤ (i:ℝ)+1+2 := by linarith
      have hh := inv_anti₀ ha hb
      linarith
  rw [Finset.sum_range_sub] at hs
  refine hs.trans ?_
  dsimp [f]
  norm_num
  have h : 0 ≤ ((N:ℝ)+2)⁻¹ := by positivity
  linarith

theorem odd_totient_harmonic_ge_half (N : ℕ) :
    oddHarmonic N/2 ≤ ∑ s ∈ oddRange N, (s.totient:ℝ)/(s:ℝ)^2 := by
  classical
  let P := Finset.Icc 3 N
  have hsubset (s : ℕ) (hs : s ∈ oddRange N) : s.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hsi,hodd⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsp,hsN⟩ := Finset.mem_Icc.mp hsi
    have hne : p ≠ 2 := fun he => hodd.not_two_dvd_nat (he ▸ hpd)
    refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_of_dvd hsp hpd).trans hsN⟩
    have := hp'.two_le
    omega
  have hterm (s : ℕ) (hs : s ∈ oddRange N) :
      (s:ℝ)⁻¹ - ∑ p ∈ P, (if p ∣ s then (p:ℝ)⁻¹*(s:ℝ)⁻¹ else 0)
        ≤ (s.totient:ℝ)/(s:ℝ)^2 := by
    have hsi : 0 < s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    have hsR : 0 < (s:ℝ) := by exact_mod_cast hsi
    have hp (p : ℕ) (hp : p ∈ s.primeFactors) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1 := by
      refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le
    have htot : (s.totient : ℝ) = (s:ℝ)*∏ p ∈ s.primeFactors, (1-(p:ℝ)⁻¹) := by
      have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors s)
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
        Rat.cast_inv] using h
    have hed :
        (s:ℝ)⁻¹-(∑ p ∈ s.primeFactors, (p:ℝ)⁻¹)*(s:ℝ)⁻¹ ≤
          (s.totient:ℝ)/(s:ℝ)^2 := by
      have hx := mul_le_mul_of_nonneg_right (sub_sum_le_prod_sub _ _ hp) (inv_nonneg.mpr hsR.le)
      rw [sub_mul, one_mul] at hx
      convert hx using 1
      rw [htot]
      field_simp
    refine le_trans ?_ hed
    apply sub_le_sub_left
    rw [Finset.sum_mul]
    have hfilter : (P.filter (fun p => p ∣ s)).filter Nat.Prime = s.primeFactors := by
      ext p
      constructor
      · intro hh
        obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hh
        exact Nat.mem_primeFactors.mpr ⟨hp,(Finset.mem_filter.mp hx).2,hsi.ne'⟩
      · intro hh
        obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsubset s hs hh,hpd⟩,hp⟩
    rw [← Finset.sum_filter, ← hfilter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hbad :
      (∑ s ∈ oddRange N, ∑ p ∈ P, (if p ∣ s then (p:ℝ)⁻¹*(s:ℝ)⁻¹ else 0))
        ≤ oddHarmonic N/2 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ p ∈ P, ((p:ℝ)⁻¹)^2 * oddHarmonic N := Finset.sum_le_sum fun p hp => by
        have hp' : 0 < p := (show 3 ≤ p from (Finset.mem_Icc.mp hp).1).trans_lt' (by decide)
        rw [← Finset.sum_filter, ← Finset.mul_sum, pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (odd_reciprocal_multiples_le N p hp') (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hodd : 0 ≤ oddHarmonic N := Finset.sum_nonneg fun _ _ => by positivity
        have := mul_le_mul_of_nonneg_right (sum_inverse_squares_from_three N) hodd
        linarith
  have hterms := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hterms
  change oddHarmonic N - _ ≤ _ at hterms
  linarith

theorem harmonic_eq_sum_Icc_real (N : ℕ) :
    (harmonic N : ℝ) = ∑ s ∈ Finset.Icc 1 N, (s:ℝ)⁻¹ := by
  unfold harmonic
  push_cast
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro a _ b _ he
    omega
  · intro s hs
    have := Finset.mem_Icc.mp hs
    exact ⟨s-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    norm_cast

theorem odd_harmonic_ge_half (N : ℕ) : (harmonic N : ℝ)/2 ≤ oddHarmonic N := by
  have he :
      (∑ s ∈ (Finset.Icc 1 N).filter (fun s => ¬ Odd s), (s:ℝ)⁻¹) ≤ oddHarmonic N := by
    unfold oddHarmonic
    refine Finset.sum_le_sum_of_injOn (fun s => s-1) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro a ha b hb h
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      change a-1 = b-1 at h
      omega
    · intro n hn
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hsi,hsO⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs₀,hsN⟩ := Finset.mem_Icc.mp hsi
      obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hsO
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),?_⟩
      refine ⟨a-1,by omega⟩
    · intro s hs
      obtain ⟨hsi,hsO⟩ := Finset.mem_filter.mp hs
      have hs₀ := (Finset.mem_Icc.mp hsi).1
      obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hsO
      exact inv_anti₀ (by exact_mod_cast (show 0 < s-1 by omega))
        (by exact_mod_cast Nat.sub_le s 1)
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun s => Odd s) (fun s => (s:ℝ)⁻¹)
  change oddHarmonic N + _ = _ at hsplit
  rw [harmonic_eq_sum_Icc_real, ← hsplit]
  linarith

/-- The last multiplier sum in the narrow-family lower bound is genuinely
logarithmic, with a uniform explicit constant. -/
theorem narrow_multiplier_totient_lower {B : ℕ} (hB : 0 < B) (δ : ℝ) :
    (δ/40) * logB B ≤
      ∑ s ∈ oddRange ⌊(B:ℝ)^(δ/10)⌋₊, (s.totient:ℝ)/(s:ℝ)^2 := by
  let x : ℝ := (B:ℝ)^(δ/10)
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hlog := log_le_harmonic_floor x (by positivity)
  have h1 := odd_harmonic_ge_half ⌊x⌋₊
  have h2 := odd_totient_harmonic_ge_half ⌊x⌋₊
  change Real.log ((B:ℝ)^(δ/10)) ≤ (harmonic ⌊x⌋₊ : ℝ) at hlog
  rw [Real.log_rpow hB'] at hlog
  change (δ/40)*Real.log (B:ℝ) ≤ _
  linarith

/-- Convert the two substantive lower inputs to the exact cubic mass.
`S (A,T) s` can omit the exceptional prime, and the lower reciprocal-prime
bound is needed only on these retained rows, not on the whole lattice. -/
theorem narrow_mass_lower_from_rectangles {δ κ η θ : ℝ} {B z : ℕ}
    (hB : 2 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hz : z.Coprime (outsideLevel B))
    (J : Finset (ℕ × ℕ)) (S : (ℕ × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ))
    (hJ : θ*(logB B)^2 ≤ (J.card : ℝ))
    (hJpos : ∀ i ∈ J, 0 < i.1 ∧ 0 < i.2)
    (hdisj : (↑(J ×ˢ oddRange ⌊(B:ℝ)^(δ/10)⌋₊) : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint S)
    (hS : ∀ i ∈ J ×ˢ oddRange ⌊(B:ℝ)^(δ/10)⌋₊, ∀ v ∈ S i,
      v ∈ narrowLattice δ B z ∧
      i.1.1 ≤ v.1 ∧ v.1 < 2*i.1.1 ∧ i.1.2 ≤ v.2.1 ∧ v.2.1 < 2*i.1.2)
    (hcount : ∀ i ∈ J ×ˢ oddRange ⌊(B:ℝ)^(δ/10)⌋₊,
      κ*(i.1.1 : ℝ)*(i.1.2 : ℝ)*((i.2.totient:ℝ)/(i.2:ℝ)^2) ≤ ((S i).card:ℝ))
    (hprime : ∀ i ∈ J ×ˢ oddRange ⌊(B:ℝ)^(δ/10)⌋₊, ∀ v ∈ S i,
      ∀ hv : v ∈ narrowLattice δ B z,
      η*((4*v.1*v.2.1).totient : ℝ)⁻¹ ≤
        narrowReciprocalAP B (4*v.1*v.2.1)
          (narrowAPResidue (narrow_lattice_reduced hB hδ' hz hv))) :
    (η*κ*θ*δ/640)*(logB B)^3 ≤ ∑ q ∈ selected B, narrowProb δ B q z := by
  let O := oddRange ⌊(B:ℝ)^(δ/10)⌋₊
  let I := J ×ˢ O
  have hsub : I.biUnion S ⊆ witnessBox B := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp (hS i hi v hv).1).1
  have hsum :
      (∑ i ∈ I, η*(κ/16)*((i.2.totient:ℝ)/(i.2:ℝ)^2))
        ≤ ∑ v ∈ I.biUnion S, primeFiberWeight δ B z v := by
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hiJ,_⟩ := Finset.mem_product.mp hi
    obtain ⟨hiA,hiT⟩ := hJpos i.1 hiJ
    have hrec := narrow_rectangle_weight hiA hiT
      (fun v hv => (hS i hi v hv).2)
    have hden : 0 < (16:ℝ)*(i.1.1:ℝ)*(i.1.2:ℝ) := by positivity
    have hs₁ := div_le_div_of_nonneg_right (hcount i hi) hden.le
    have hre :
        κ*(i.1.1:ℝ)*(i.1.2:ℝ)*((i.2.totient:ℝ)/(i.2:ℝ)^2) /
            (16*(i.1.1:ℝ)*(i.1.2:ℝ)) = (κ/16)*((i.2.totient:ℝ)/(i.2:ℝ)^2) := by
      have ha : (i.1.1:ℝ) ≠ 0 := by positivity
      have ht : (i.1.2:ℝ) ≠ 0 := by positivity
      field_simp
    rw [hre] at hs₁
    calc
      η*(κ/16)*((i.2.totient:ℝ)/(i.2:ℝ)^2) = η*((κ/16)*((i.2.totient:ℝ)/(i.2:ℝ)^2)) := by ring
      _ ≤ η*(∑ v ∈ S i, ((4*v.1*v.2.1).totient : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (hs₁.trans hrec) hη
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        rintro ⟨a,t,s⟩ hv
        have hm := (hS i hi (a,t,s) hv).1
        rw [prime_fiber_weight_eq_ap hm (narrow_lattice_reduced hB hδ' hz hm)]
        exact hprime i hi _ hv hm
  rw [narrow_mass_double_count hB hδ (by linarith)]
  refine le_trans ?_ (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_))
  · unfold I
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hL : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
    have hφ := narrow_multiplier_totient_lower (by omega : 0 < B) δ
    calc
      _ = ((η*(κ/16))*(θ*(logB B)^2)) * ((δ/40)*logB B) := by ring
      _ ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hJ (by positivity)) hφ
          (by positivity) (by positivity)
  · intro v _ _
    unfold primeFiberWeight
    apply Finset.sum_nonneg
    intro q hq
    split <;> positivity

/-- Half-open dyadic interval estimates from a logarithmically weighted prime
count can be combined without losing a logarithm: there are `θ log B`
disjoint intervals and each contributes `κ/(φ(m) log B)`. The assertion
does not assume GRH or any analytic prime distribution as an axiom. -/
theorem narrow_reciprocal_ap_lower_from_log_counts {I : Type*} [DecidableEq I]
    {B m r : ℕ} (hB : 2 ≤ B) (hm : 0 < m)
    {κ θ : ℝ} (hκ : 0 ≤ κ) (J : Finset I) (Q : I → Finset ℕ) (X : I → ℝ)
    (hJ : θ * logB B ≤ (J.card : ℝ))
    (hdisj : (↑J : Set I).PairwiseDisjoint Q)
    (hQ : ∀ i ∈ J, Q i ⊆ (selected B).filter (fun q => q ≡ r [MOD m]))
    (hX : ∀ i ∈ J, 0 < X i)
    (hqX : ∀ i ∈ J, ∀ q ∈ Q i, (q:ℝ) ≤ X i)
    (hc : ∀ i ∈ J, κ * X i / (m.totient:ℝ) ≤ ∑ q ∈ Q i, Real.log q) :
    (θ*κ)/(m.totient:ℝ) ≤ narrowReciprocalAP B m r := by
  let L := logB B
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hmφ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hlocal (i : I) (hi : i ∈ J) :
      κ / ((m.totient:ℝ)*L) ≤ ∑ q ∈ Q i, ((q-1:ℕ):ℝ)⁻¹ := by
    have hd : 0 < X i * L := mul_pos (hX i hi) hL
    have hw : (κ * X i / (m.totient:ℝ))/(X i*L) = κ / ((m.totient:ℝ)*L) := by
      field_simp [(hX i hi).ne',hmφ.ne',hL.ne']
    rw [← hw]
    refine (div_le_div_of_nonneg_right (hc i hi) hd.le).trans ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    have hqsel := (Finset.mem_filter.mp (hQ i hi hq)).1
    have hq2 := (selected_prime hqsel).two_le
    have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq₁ : 0 < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
    have hlog : Real.log (q:ℝ) ≤ L := Real.log_le_log hq₀ (by exact_mod_cast (selected_le hqsel) : (q:ℝ) ≤ (B:ℝ))
    have hqp : ((q-1:ℕ):ℝ) ≤ X i :=
      (by exact_mod_cast Nat.sub_le q 1 : ((q-1:ℕ):ℝ) ≤ q).trans (hqX i hi q hq)
    apply (div_le_iff₀ hd).mpr
    calc
      Real.log (q:ℝ) ≤ L := hlog
      _ ≤ X i / ((q-1:ℕ):ℝ) * L := by
        have hratio : 1 ≤ X i / ((q-1:ℕ):ℝ) := (one_le_div hq₁).mpr hqp
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio hL.le
      _ = (((q-1:ℕ):ℝ)⁻¹) * (X i*L) := by ring
  have hcomp : J.biUnion Q ⊆ (selected B).filter (fun q => q ≡ r [MOD m]) := by
    intro q hq
    obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
    exact hQ i hi hqi
  unfold narrowReciprocalAP
  calc
    _ = (θ*L)*(κ / ((m.totient:ℝ)*L)) := by field_simp [hmφ.ne',hL.ne']
    _ ≤ (J.card : ℝ)*(κ / ((m.totient:ℝ)*L)) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = ∑ i ∈ J, κ / ((m.totient:ℝ)*L) := by simp [nsmul_eq_mul]
    _ ≤ ∑ q ∈ J.biUnion Q, ((q-1:ℕ):ℝ)⁻¹ := by
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum hlocal
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcomp (fun _ _ _ => by positivity)

#print axioms primitive_lattice_coprime
#print axioms narrow_lattice_reduced
#print axioms prime_fiber_weight_eq_ap
#print axioms narrow_mass_eq_lattice_ap
#print axioms narrow_rectangle_weight
#print axioms odd_totient_harmonic_ge_half
#print axioms narrow_multiplier_totient_lower
#print axioms narrow_mass_lower_from_rectangles
#print axioms narrow_reciprocal_ap_lower_from_log_counts
end
end QuarterBarrier.Manuscript
