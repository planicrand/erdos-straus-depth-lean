import QuarterBarrier.Manuscript.NarrowAnalyticClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators
open Filter Asymptotics
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem wide_card_upper {B q z : ℕ} (hB : 2 ≤ B)
    (hq : q ∈ selected B) :
    ((independentForbidden B q z).card : ℝ) ≤ (B : ℝ)^(1/6 : ℝ) := by
  classical
  let T : ℕ := ⌊(B : ℝ)^(1/12 : ℝ)⌋₊
  have hB0 : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB1 : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  obtain ⟨_,hp,hqlo,_⟩ := Finset.mem_filter.mp hq
  have hT : (T : ℝ) ≤ (B : ℝ)^(1/12 : ℝ) := Nat.floor_le (by positivity)
  have hTq : T < q := by
    exact_mod_cast hT.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num : (1/12 : ℝ) < 3/4)).trans_le hqlo)
  have hsel (r : ↥(independentForbidden B q z)) : ∃ a t : ℕ,
      (1 ≤ a ∧ a ≤ T) ∧ (1 ≤ t ∧ t ≤ T) ∧ q ∣ r.val*t+a := by
    obtain ⟨_,a,t,s,hh,_,h⟩ := Finset.mem_filter.mp r.property
    obtain ⟨_,_,_,_,ha,ht,_,_⟩ := hh
    have hhpos : 0 < (B : ℝ)^(1/16 : ℝ) := Real.rpow_pos_of_pos hB0 _
    have ha0 : 0 < a := by exact_mod_cast hhpos.trans_le ha.1
    have ht0 : 0 < t := by exact_mod_cast hhpos.trans_le ht.1
    refine ⟨a,t,⟨ha0,Nat.le_floor ha.2⟩,⟨ht0,Nat.le_floor ht.2⟩,h⟩
  choose a t ha ht hrel using hsel
  let e : ↥(independentForbidden B q z) → ↥(Finset.Icc 1 T ×ˢ Finset.Icc 1 T) :=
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
  have hcard' : ((independentForbidden B q z).card : ℝ) ≤ (T : ℝ)*(T : ℝ) := by
    have hh : T+1-1 = T := by omega
    rw [hh] at hcard
    exact_mod_cast hcard
  calc
    _ ≤ (T : ℝ)*(T : ℝ) := hcard'
    _ ≤ (B : ℝ)^(1/12 : ℝ)*(B : ℝ)^(1/12 : ℝ) := mul_le_mul hT hT (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hB0]; norm_num

/-- The maximal local forbidden probability from the manuscript's wide family.
The cubic lower and sum upper bounds remain separate analytic obligations. -/
theorem wide_local_upper {B q z : ℕ} (hB : 2 ≤ B)
    (hq : q ∈ selected B) :
    independentProb B q z ≤ 2*(B : ℝ)^(-(7/12) : ℝ) := by
  have hB0 : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  obtain ⟨_,hp,hqlo,_⟩ := Finset.mem_filter.mp hq
  have hq2 := hp.two_le
  have hq0 : (0 : ℝ) < (q-1 : ℕ) := by exact_mod_cast (by omega : 0 < q-1)
  have hqhalf : (B : ℝ)^(3/4 : ℝ)/2 ≤ (q-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  unfold independentProb
  calc
    _ ≤ (B : ℝ)^(1/6 : ℝ) / (q-1 : ℕ) :=
      div_le_div_of_nonneg_right (wide_card_upper hB hq) hq0.le
    _ ≤ (B : ℝ)^(1/6 : ℝ) / ((B : ℝ)^(3/4 : ℝ)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hqhalf
    _ = _ := by
      rw [div_div_eq_mul_div, show (-(7/12) : ℝ) = 1/6 - 3/4 by norm_num, Real.rpow_sub hB0]
      ring

#print axioms wide_local_upper

def wideCompatibleTriples (B q z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let U := Finset.Icc 1 B
  (U ×ˢ (U ×ˢ U)).filter fun r =>
    independentTriple B q r.2.2 r.1 r.2.1 ∧ r.2.2 ∣ z*r.2.1+r.1

set_option maxHeartbeats 800000 in
theorem wide_card_eq_compatible {B q z : ℕ} (hB : 2 ≤ B)
    (hq₀ : q ∈ selected B) :
    (independentForbidden B q z).card = (wideCompatibleTriples B q z).card := by
  classical
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨_,hq,hQ,_⟩ := Finset.mem_filter.mp hq₀
  have hTq : (B : ℝ)^(1/12 : ℝ) < q :=
    (Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num)).trans_le hQ
  have hT2q : (B : ℝ)^(1/12 : ℝ)*(B : ℝ)^(1/12 : ℝ) < q := by
    rw [← Real.rpow_add hB0]
    exact (Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num)).trans_le hQ
  have nat_bound {y : ℕ} {e : ℝ} (he : e ≤ 1) (hy : (y : ℝ) ≤ (B : ℝ)^e) : y ≤ B := by
    have hm : (B : ℝ)^e ≤ (B : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hB1.le he
    exact_mod_cast hy.trans hm
  have hin (s a t : ℕ) (h : independentTriple B q s a t) :
      (a,t,s) ∈ Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B) := by
    obtain ⟨_,hs₀,hs₁,_,ha,ht,_,_⟩ := h
    have hp := Real.rpow_pos_of_pos hB0 (1/16 : ℝ)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.trans_le ha.1,
      nat_bound (by norm_num) ha.2⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨by exact_mod_cast hp.trans_le ht.1,nat_bound (by norm_num) ht.2⟩,
      Finset.mem_Icc.mpr ⟨hs₀,nat_bound (by norm_num) hs₁⟩⟩⟩
  have hsmall {s a t : ℕ} (h : independentTriple B q s a t) : s < 4*a*t := by
    obtain ⟨_,_,hs,_,ha,ht,_,_⟩ := h
    have hP : (B : ℝ)^(1/8 : ℝ) ≤ (a : ℝ)*t := by
      rw [show (1/8 : ℝ) = 1/16+1/16 by norm_num, Real.rpow_add hB0]
      exact mul_le_mul ha.1 ht.1 (by positivity) (by positivity)
    have hs' : (s : ℝ) < (B : ℝ)^(1/8 : ℝ) :=
      hs.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num))
    have hlast : (a : ℝ)*t ≤ (4 : ℝ)*a*t := by nlinarith
    exact_mod_cast (hs'.trans_le (hP.trans hlast))
  have hd4 {s a t : ℕ} (h : independentTriple B q s a t) : 4*a*t ∣ q*s+1 := by
    obtain ⟨_,_,_,_,_,_,_,b,_,hb⟩ := h
    exact ⟨b, by rw [hb]; ring⟩
  have rowRes (v : ↥(wideCompatibleTriples B q z)) : ∃ r : ℕ,
      r ∈ independentForbidden B q z ∧ q ∣ r*v.val.2.1+v.val.1 := by
    obtain ⟨hm,htr,hzs⟩ := Finset.mem_filter.mp v.property
    have hp := Real.rpow_pos_of_pos hB0 (1/16 : ℝ)
    obtain ⟨r,hr₀,hr₁,hr⟩ := residue_exists_of_pair hq
      (by exact_mod_cast hp.trans_le htr.2.2.2.2.1.1)
      (by exact_mod_cast htr.2.2.2.2.1.2.trans_lt hTq)
      (by exact_mod_cast hp.trans_le htr.2.2.2.2.2.1.1)
      (by exact_mod_cast htr.2.2.2.2.2.1.2.trans_lt hTq)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr₀,hr₁⟩,
      v.val.1,v.val.2.1,v.val.2.2,htr,hzs,hr⟩, hr⟩
  choose r hr hd using rowRes
  let E : ↥(wideCompatibleTriples B q z) → ↥(independentForbidden B q z) := fun v => ⟨r v,hr v⟩
  have hbij : Function.Bijective E := by
    constructor
    · intro v v' h
      have hrr : r v = r v' := congrArg Subtype.val h
      obtain ⟨_,hv,_⟩ := Finset.mem_filter.mp v.property
      obtain ⟨_,hv',_⟩ := Finset.mem_filter.mp v'.property
      have hpos := Real.rpow_pos_of_pos hB0 (1/16 : ℝ)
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
      let v : ↥(wideCompatibleTriples B q z) :=
        ⟨(a,t,s), Finset.mem_filter.mpr ⟨hin s a t hh,hh,hzs⟩⟩
      refine ⟨v, Subtype.ext ?_⟩
      change r v = x.val
      have hqp := hq.pos
      have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1).2
      have hv := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hr v)).1).2
      have hp := Real.rpow_pos_of_pos hB0 (1/16 : ℝ)
      exact narrow_residue_unique hq (by omega) (by omega)
        (by exact_mod_cast hp.trans_le hh.2.2.2.2.2.1.1)
        (by exact_mod_cast hh.2.2.2.2.2.1.2.trans_lt hTq) (hd v) hqX
  simpa using (Fintype.card_congr (Equiv.ofBijective E hbij)).symm

#print axioms wide_card_eq_compatible

def widePrimeFiberWeight (B z : ℕ) (v : ℕ × ℕ × ℕ) : ℝ :=
  ∑ q ∈ selected B,
    if v ∈ wideCompatibleTriples B q z then ((q-1 : ℕ) : ℝ)⁻¹ else 0

/-- Exact interchange of the local forbidden-residue sum and the reciprocal
prime sums over compatible triples. This step is unconditional. -/
theorem wide_mass_double_count {B z : ℕ}
    (hB : 2 ≤ B) :
    (∑ q ∈ selected B, independentProb B q z) =
      ∑ v ∈ witnessBox B, widePrimeFiberWeight B z v := by
  unfold widePrimeFiberWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  unfold independentProb
  rw [wide_card_eq_compatible hB hq, ← Finset.sum_filter]
  have he : (witnessBox B).filter (· ∈ wideCompatibleTriples B q z) =
      wideCompatibleTriples B q z := by
    ext v
    constructor
    · exact fun hh => (Finset.mem_filter.mp hh).2
    · intro hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hv⟩
  rw [he]
  simp [div_eq_mul_inv, nsmul_eq_mul]


/-- Exact cardinality of a modular residue in an arbitrary half-open interval;
the shift is positive even for residue zero. -/
theorem ap_interval_card (A U m r : ℕ) (hm : 0 < m) :
    ((Finset.Ico A (A+U)).filter fun n => n ≡ r [MOD m]).card =
      (A + (m-r%m) - 1 + U)/m - (A + (m-r%m) - 1)/m := by
  let c := m-r%m
  let L := A+c-1
  have hc : 0 < c := Nat.sub_pos_of_lt (Nat.mod_lt _ hm)
  have hr : r+c ≡ 0 [MOD m] := by
    have he : r % m + c = m := by
      dsimp [c]; omega
    unfold Nat.ModEq
    rw [← Nat.mod_add_mod, he, Nat.mod_self, Nat.zero_mod]
  have hiff (n : ℕ) : n ≡ r [MOD m] ↔ m ∣ n+c := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (h.add_right c).trans hr, fun h => (h.trans hr.symm).add_right_cancel' c⟩
  let F := fun x => (Finset.Ioc 0 x).filter (fun n => m ∣ n)
  have hEq : (Finset.Ioc L (L+U)).filter (fun n => m ∣ n) = F (L+U) \ F L := by
    ext n
    simp only [F, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    omega
  change _ = (L+U)/m - L/m
  rw [← Nat.Ioc_filter_dvd_card_eq_div (L+U) m, ← Nat.Ioc_filter_dvd_card_eq_div L m]
  have hSub : F L ⊆ F (L+U) := by
    intro n hn
    simp only [F, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    omega
  rw [← Finset.card_sdiff_of_subset hSub, ← hEq]
  refine Finset.card_bij' (fun n _ => n+c) (fun n _ => n-c) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hA,hU⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by dsimp [L]; omega),(hiff n).mp hd⟩
  · intro n hn
    obtain ⟨hn,hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hA,hU⟩ := Finset.mem_Ioc.mp hn
    have hnc : n-c+c=n := by dsimp [L] at hA; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by dsimp [L] at *; omega),
      (hiff _).mpr (by rw [hnc]; exact hd)⟩
  · intro n hn
    omega
  · intro n hn
    have hnl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    dsimp [L] at hnl
    omega

/-- Uniform discrepancy at most one, without a coprimality premise. -/
theorem ap_interval_card_estimate (A U m r : ℕ) (hm : 0 < m) :
    let n := (((Finset.Ico A (A+U)).filter fun n => n ≡ r [MOD m]).card : ℝ)
    |n - (U:ℝ)/m| ≤ 1 := by
  dsimp
  rw [ap_interval_card A U m r hm]
  let L := A+(m-r%m)-1
  change |(((L+U)/m - L/m : ℕ) : ℝ) - (U:ℝ)/m| ≤ 1
  have hd : L/m ≤ (L+U)/m := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [Nat.cast_sub hd, abs_le]
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hu (n : ℕ) : ((n/m : ℕ):ℝ) * m ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n m
  have hl (n : ℕ) : (n:ℝ) < (((n/m:ℕ):ℝ)+1)*m := by
    have hn : n < (n/m+1)*m := by
      have h := Nat.mod_add_div n m
      have hp := Nat.mod_lt n hm
      rw [Nat.add_mul, one_mul, mul_comm (n/m) m]
      omega
    exact_mod_cast hn
  have hlu := hl (L+U)
  have hull := hu L
  have hulu := hu (L+U)
  have hll := hl L
  push_cast at hlu hulu
  constructor
  ·
    -- Move the single denominator without combining floor operations.
    have hc : (U:ℝ) ≤ ((((L+U)/m:ℕ):ℝ)-((L/m:ℕ):ℝ)+1)*m := by linarith
    have hc' := (div_le_iff₀ hmR).mpr hc
    linarith
  · have hc : ((((L+U)/m:ℕ):ℝ)-((L/m:ℕ):ℝ)-1)*m ≤ U := by linarith
    have hc' := (le_div_iff₀ hmR).mpr hc
    linarith


private theorem congr_neg_mul (s z t a : ℕ) (hs : 0 < s) :
    s ∣ z*t+a ↔ a ≡ s-(z*t)%s [MOD s] := by
  let r := s-(z*t)%s
  have hr : r + z*t ≡ 0 [MOD s] := by
    have hr' : (z*t)%s + r = s := by
      dsimp [r]; have := Nat.mod_lt (z*t) hs; omega
    unfold Nat.ModEq
    rw [add_comm, ← Nat.mod_add_mod, hr', Nat.mod_self, Nat.zero_mod]
  rw [← Nat.modEq_zero_iff_dvd, add_comm (z*t) a]
  exact ⟨fun h => (h.trans hr.symm).add_right_cancel' _, fun h => (h.add_right _).trans hr⟩

private theorem crt_modEq_dvd {s d : ℕ} (hc : s.Coprime d) (r x : ℕ) :
    x ≡ r [MOD s] ∧ d ∣ x ↔ x ≡ (Nat.chineseRemainder hc r 0).1 [MOD s*d] := by
  let y := Nat.chineseRemainder hc r 0
  have hs : x ≡ r [MOD s] ↔ x ≡ y.1 [MOD s] :=
    ⟨fun h => h.trans y.2.1.symm, fun h => h.trans y.2.1⟩
  have hd : d ∣ x ↔ x ≡ y.1 [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans y.2.2.symm, fun h => h.trans y.2.2⟩
  rw [hs, hd, Nat.modEq_and_modEq_iff_modEq_mul hc]

def latticeTRows (T U s d : ℕ) :=
  (Finset.Ico T (T+U)).filter fun t => s.Coprime t ∧ d ∣ t

theorem latticeTRows_card_estimate (T U s d : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hc : s.Coprime d) :
    |((latticeTRows T U s d).card:ℝ) - (s.totient:ℝ)*((U:ℝ)/(s*d:ℕ))| ≤ s.totient := by
  let R := (Finset.range s).filter (s.Coprime ·)
  let F := fun r : ℕ => (Finset.Ico T (T+U)).filter fun t => t ≡ r [MOD s] ∧ d ∣ t
  have hR : R.card = s.totient := (Nat.totient_eq_card_coprime s).symm
  have ht : latticeTRows T U s d = R.biUnion F := by
    ext t
    simp only [latticeTRows, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range, R, F, Finset.mem_Ico]
    constructor
    · rintro ⟨hT,ht,hd⟩
      refine ⟨t%s,⟨Nat.mod_lt _ hs,?_⟩,hT,?_,hd⟩
      · rw [Nat.Coprime, Nat.gcd_comm s (t%s), ← Nat.gcd_rec]
        exact ht
      · unfold Nat.ModEq
        rw [Nat.mod_mod]
    · rintro ⟨r,⟨hr,hr'⟩,hT,htr,hd⟩
      refine ⟨hT, ?_,hd⟩
      rw [Nat.Coprime, Nat.gcd_rec]
      have he : t%s = r := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using htr
      rw [he, Nat.gcd_comm]
      exact hr'
  have hdisj : (↑R : Set ℕ).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro t hta htb
    have hra : a < s := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hrb : b < s := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he := (Finset.mem_filter.mp hta).2.1.symm.trans (Finset.mem_filter.mp htb).2.1
    exact hab (he.eq_of_lt_of_lt hra hrb)
  have hF (r : ℕ) :
      |((F r).card:ℝ) - ((U:ℝ)/(s*d:ℕ))| ≤ 1 := by
    have hF' : F r = (Finset.Ico T (T+U)).filter fun t =>
        t ≡ (Nat.chineseRemainder hc r 0).1 [MOD s*d] := by
      ext t
      simp only [F, Finset.mem_filter, crt_modEq_dvd hc]
    rw [hF']
    exact ap_interval_card_estimate T U (s*d) _ (by positivity)
  rw [ht, Finset.card_biUnion hdisj, Nat.cast_sum, ← hR, ← nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := R) (fun r _ => hF r)
  simpa using h

def latticeARows (A W s z t d : ℕ) :=
  (Finset.Ico A (A+W)).filter fun a => s ∣ z*t+a ∧ d ∣ a

theorem latticeARows_card_estimate (A W s z t d : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hc : s.Coprime d) :
    |((latticeARows A W s z t d).card:ℝ) - ((W:ℝ)/(s*d:ℕ))| ≤ 1 := by
  have h : latticeARows A W s z t d = (Finset.Ico A (A+W)).filter fun a =>
      a ≡ (Nat.chineseRemainder hc (s-(z*t)%s) 0).1 [MOD s*d] := by
    ext a
    simp only [latticeARows, Finset.mem_filter, congr_neg_mul s z t a hs, crt_modEq_dvd hc]
  rw [h]
  exact ap_interval_card_estimate A W (s*d) _ (by positivity)

def latticePairs (A W T U s z d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico A (A+W)) ×ˢ (Finset.Ico T (T+U))).filter
    fun at' => s.Coprime at'.2 ∧ s ∣ z*at'.2+at'.1 ∧ d ∣ at'.1 ∧ d ∣ at'.2

theorem latticePairs_card (A W T U s z d : ℕ) :
    (latticePairs A W T U s z d).card =
      ∑ t ∈ latticeTRows T U s d, (latticeARows A W s z t d).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun v _ => ⟨v.2,v.1⟩) (fun w _ => (w.2,w.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a,t⟩ hm
    obtain ⟨hdom,hct,hst,hdA,hdT⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hdom
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨ht,hct,hdT⟩,
      Finset.mem_filter.mpr ⟨ha,hst,hdA⟩⟩
  · rintro ⟨t,a⟩ hm
    obtain ⟨ht,ha⟩ := Finset.mem_sigma.mp hm
    obtain ⟨ht,hct,hdT⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hst,hdA⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,ht⟩,hct,hst,hdA,hdT⟩
  · rintro ⟨a,t⟩ _
    rfl
  · rintro ⟨t,a⟩ _
    rfl

theorem latticePairs_card_upper (A W T U s z d : ℕ)
    (hs : 0 < s) (hd : 0 < d) (hc : s.Coprime d) :
    ((latticePairs A W T U s z d).card:ℝ) ≤
      (s.totient:ℝ)*((W:ℝ)/(s*d:ℕ)+1)*((U:ℝ)/(s*d:ℕ)+1) := by
  rw [latticePairs_card, Nat.cast_sum]
  have hm : (latticeTRows T U s d).card ≤ (s.totient:ℝ)*((U:ℝ)/(s*d:ℕ)+1) := by
    have h := (abs_le.mp (latticeTRows_card_estimate T U s d hs hd hc)).2
    linarith
  calc
    _ ≤ ∑ _t ∈ latticeTRows T U s d, ((W:ℝ)/(s*d:ℕ)+1) := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      have h := (abs_le.mp (latticeARows_card_estimate A W s z t d hs hd hc)).2
      linarith
    _ = ((latticeTRows T U s d).card:ℝ)*((W:ℝ)/(s*d:ℕ)+1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (W:ℝ)/(s*d:ℕ)+1)

theorem latticePairs_card_lower (A W T U s z d : ℕ)
    (hs : 0 < s) (hd : 0 < d) (hc : s.Coprime d) (hW : s*d ≤ W) :
    (s.totient:ℝ)*((W:ℝ)/(s*d:ℕ)-1)*((U:ℝ)/(s*d:ℕ)-1) ≤
      ((latticePairs A W T U s z d).card:ℝ) := by
  rw [latticePairs_card, Nat.cast_sum]
  have hd' : 0 < ((s*d:ℕ):ℝ) := by positivity
  have hW' : 0 ≤ (W:ℝ)/(s*d:ℕ)-1 := sub_nonneg.mpr ((one_le_div hd').mpr (by exact_mod_cast hW))
  have hm : (s.totient:ℝ)*((U:ℝ)/(s*d:ℕ)-1) ≤ (latticeTRows T U s d).card := by
    have h := (abs_le.mp (latticeTRows_card_estimate T U s d hs hd hc)).1
    linarith
  calc
    _ ≤ ((latticeTRows T U s d).card:ℝ)*((W:ℝ)/(s*d:ℕ)-1) := by
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hm hW'
    _ = ∑ _t ∈ latticeTRows T U s d, ((W:ℝ)/(s*d:ℕ)-1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      have h := (abs_le.mp (latticeARows_card_estimate A W s z t d hs hd hc)).1
      linarith

private theorem sum_inverse_squares_from_two {N : ℕ} (hN : 2 ≤ N) :
    (∑ p ∈ Finset.Icc 2 N, ((p:ℝ)⁻¹)^2) ≤ 3/4 := by
  have he : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [he, Finset.sum_insert (by simp)]
  norm_num
  have h := sum_inverse_squares_from_three N
  simp only [inv_pow] at h
  linarith

def primitiveLatticePairs (A T s z : ℕ) :=
  (latticePairs A A T T s z 1).filter fun v => v.1.Coprime v.2

/-- A uniform elementary rectangle estimate for primitive pairs, obtained
by union-bounding all common divisors rather than truncating a Möbius sum.
The lower main constant is explicit and independent of the exterior row. -/
theorem primitive_lattice_rect_lower (A T s z : ℕ) (hs : 0 < s) (hA : s ≤ A) (hT : s ≤ T) :
    let x := (A:ℝ)/s
    let y := (T:ℝ)/s
    let D := min (2*A) (2*T)
    (s.totient:ℝ)*(x*y/4 - (x+y)*(2+Real.log D) - D) ≤
      ((primitiveLatticePairs A T s z).card:ℝ) := by
  dsimp only
  let x := (A:ℝ)/s
  let y := (T:ℝ)/s
  let D := min (2*A) (2*T)
  let Q := Finset.Icc 2 D
  let R := latticePairs A A T T s z 1
  let P := primitiveLatticePairs A T s z
  let E := fun d => latticePairs A A T T s z d
  let H := fun d : ℕ => (d:ℝ)⁻¹
  let φ := (s.totient:ℝ)
  change φ*(x*y/4 - (x+y)*(2+Real.log D) - D) ≤ (P.card:ℝ)
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hφ : 0 ≤ φ := by dsimp [φ]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hsubset : R ⊆ P ∪ Q.biUnion E := by
    rintro ⟨a,t⟩ hv
    obtain ⟨hm,hct,hst,_,_⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hm
    apply Finset.mem_union.mpr
    by_cases hc : a.Coprime t
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv,hc⟩)
    · right
      let d := a.gcd t
      have hda : d ∣ a := Nat.gcd_dvd_left _ _
      have hdt : d ∣ t := Nat.gcd_dvd_right _ _
      obtain ⟨ha₀,ha₁⟩ := Finset.mem_Ico.mp ha
      obtain ⟨ht₀,ht₁⟩ := Finset.mem_Ico.mp ht
      have hd₀ : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
      have hd₁ : d ≠ 1 := hc
      have hda' := Nat.le_of_dvd (by omega : 0 < a) hda
      have hdt' := Nat.le_of_dvd (by omega : 0 < t) hdt
      refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_Icc.mpr ?_, ?_⟩
      · dsimp [D]; omega
      · exact Finset.mem_filter.mpr ⟨hm,hct,hst,hda,hdt⟩
  have hcard : (R.card:ℝ) ≤ P.card + (∑ d ∈ Q, (E d).card : ℕ) := by
    exact_mod_cast (Finset.card_le_card hsubset).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  push_cast at hcard
  have hraw : φ*(x-1)*(y-1) ≤ (R.card:ℝ) := by
    simpa [φ,x,y,R] using latticePairs_card_lower A A T T s z 1 hs (by decide)
      (Nat.coprime_one_right s) (by simpa using hA)
  have hEach : ∀ p ∈ Q, ((E p).card:ℝ) ≤ φ*(x*y*(H p)^2+(x+y)*H p+1) := by
    intro p hp
    have hp' := (Finset.mem_Icc.mp hp).1
    have hp0 : 0 < p := by omega
    by_cases hcp : s.Coprime p
    · have hh := latticePairs_card_upper A A T T s z p hs hp0 hcp
      refine hh.trans_eq ?_
      dsimp [φ,x,y,H]
      push_cast
      ring
    · have hZ : E p = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨_,hc,_,_,hd⟩ := Finset.mem_filter.mp hv
        exact hcp (hc.coprime_dvd_right hd)
      rw [hZ, Finset.card_empty, Nat.cast_zero]
      apply mul_nonneg hφ
      positivity
  have hquad : (∑ p ∈ Q, (H p)^2) ≤ 3/4 := sum_inverse_squares_from_two hD
  have hlin : (∑ p ∈ Q, H p) ≤ 1+Real.log D := by
    refine le_trans ?_ (harmonic_le_one_add_log D)
    rw [harmonic_eq_sum_Icc_real]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp₀,hp₁⟩ := Finset.mem_Icc.mp hp
      exact Finset.mem_Icc.mpr ⟨by omega,hp₁⟩
    · intro p _ _
      positivity
  have hconst : (Q.card:ℝ) ≤ D := by
    dsimp [Q]
    rw [Nat.card_Icc]
    exact_mod_cast (show D+1-2 ≤ D by omega)
  have hbad := Finset.sum_le_sum hEach
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hbad
  have hs1 := mul_le_mul_of_nonneg_left hquad (show 0 ≤ x*y by positivity)
  have hs2 := mul_le_mul_of_nonneg_left hlin (show 0 ≤ x+y by positivity)
  have hs3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs1 hs2) hconst) hφ
  have hbad' :
      (∑ p ∈ Q, ((E p).card:ℝ)) ≤ φ*(x*y*(3/4) + (x+y)*(1+Real.log D) + D) :=
    hbad.trans hs3
  have hid : φ*(x*y/4 - (x+y)*(2+Real.log D) - D) =
      φ*(x-1)*(y-1) - φ*(x*y*(3/4) + (x+y)*(1+Real.log D) + D) - φ := by ring
  rw [hid]
  linarith

/-- Quantitative lattice lower bound for all sufficiently large cutoffs,
uniform in the rectangle and the exterior coordinate. Both the originally
wide and the new narrow exponent ranges satisfy `2*σ < μ`. -/
theorem primitive_lattice_rect_eventually {σ μ ν : ℝ}
    (hσ : 0 ≤ σ) (hsmall : 2*σ < μ) (hν : 0 ≤ ν) :
    ∀ᶠ B : ℕ in atTop, ∀ A T s z : ℕ, 0 < s →
      (s:ℝ) ≤ (B:ℝ)^σ →
      (B:ℝ)^μ ≤ (A:ℝ) → (B:ℝ)^μ ≤ (T:ℝ) →
      (A:ℝ) ≤ (B:ℝ)^ν → (T:ℝ) ≤ (B:ℝ)^ν →
      (1/8:ℝ)*(A:ℝ)*(T:ℝ)*((s.totient:ℝ)/(s:ℝ)^2) ≤
        ((primitiveLatticePairs A T s z).card:ℝ) := by
  have hsμ : 0 < μ-σ := by linarith
  have hsμ' : 0 < μ-2*σ := by linarith
  have hlim1 :
      Tendsto (fun B : ℝ => Real.log B / B^(μ-σ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hsμ).tendsto_div_nhds_zero
  have hlim2 : Tendsto (fun B : ℝ => B^(-(μ-2*σ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hsμ'
  have hlim :
      Tendsto (fun B : ℝ => (2*(4+ν))*(Real.log B / B^(μ-σ)) + 2*B^(-(μ-2*σ))) atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := (2*(4+ν):ℝ))).mul hlim1).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul hlim2)
    simpa using h
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  have htlim := (hlim.comp hnat).eventually_le_const (by norm_num : (0:ℝ)<1/8)
  filter_upwards [eventually_ge_atTop (2:ℕ), hlog.eventually_ge_atTop 1, htlim]
    with B hB hLB hsmallB A T s z hs hsB hAB hTB hAν hTν
  let b : ℝ := B
  let L : ℝ := b^μ
  let S : ℝ := b^σ
  let x : ℝ := (A:ℝ)/s
  let y : ℝ := (T:ℝ)/s
  let D : ℕ := min (2*A) (2*T)
  have hbR : 1 ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ B by omega)
  have hb : 0 < b := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hsL : (s:ℝ) ≤ L := hsB.trans (Real.rpow_le_rpow_of_exponent_le hbR (by linarith))
  have hA : s ≤ A := by exact_mod_cast hsL.trans hAB
  have hT : s ≤ T := by exact_mod_cast hsL.trans hTB
  have hD₂ : 2 ≤ D := by dsimp [D]; omega
  have hD₀ : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hDL : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hD_le : (D:ℝ) ≤ 2*(A:ℝ) := by
    dsimp [D]
    exact_mod_cast min_le_left (2*A) (2*T)
  have hD_log : 2+Real.log D ≤ (4+ν)*Real.log b := by
    have hh := Real.log_le_log hD₀ (hD_le.trans (mul_le_mul_of_nonneg_left hAν (by norm_num)))
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos hb ν).ne',
      Real.log_rpow hb] at hh
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hLB' : 1 ≤ Real.log b := hLB
    linarith
  have hxy : 0 ≤ x*y := by dsimp [x,y]; positivity
  have hPrim := primitive_lattice_rect_lower A T s z hs hA hT
  change (s.totient:ℝ)*(x*y/4 - (x+y)*(2+Real.log D) - D) ≤ _ at hPrim
  have hRatioT : 1 ≤ (T:ℝ)/L := (one_le_div hL).mpr hTB
  have hRatioA : 1 ≤ (A:ℝ)/L := (one_le_div hL).mpr hAB
  have h1x : x ≤ x*y*((s:ℝ)/L) := by
    have he : x*y*((s:ℝ)/L) = x*((T:ℝ)/L) := by
      dsimp only [y]
      field_simp [hsR.ne',hL.ne']
    rw [he]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatioT (by dsimp [x]; positivity)
  have h1y : y ≤ x*y*((s:ℝ)/L) := by
    have he : x*y*((s:ℝ)/L) = y*((A:ℝ)/L) := by
      dsimp only [x]
      field_simp [hsR.ne',hL.ne']
      <;> ring
    rw [he]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatioA (by dsimp [y]; positivity)
  have h1 : (x+y)*(2+Real.log D) ≤
      x*y*((2*(4+ν))*(Real.log b/b^(μ-σ))) := by
    have hle : x+y ≤ x*y*(2*(S/L)) := by
      have h := (add_le_add h1x h1y).trans
        (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsB hL.le) hxy)
                    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsB hL.le) hxy))
      linarith only [h]
    calc
      _ ≤ (x*y*(2*(S/L)))*((4+ν)*Real.log b) :=
        mul_le_mul hle hD_log (by positivity) (by dsimp [S,L]; positivity)
      _ = _ := by
        dsimp [S,L]
        rw [Real.rpow_sub hb, div_div_eq_mul_div]
        ring
  have h2 : (D:ℝ) ≤ x*y*(2*b^(-(μ-2*σ))) := by
    have he : x*y*(2*((s:ℝ)^2/L)) = (2*(A:ℝ))*((T:ℝ)/L) := by
      dsimp [x,y]
      field_simp [hsR.ne',hL.ne']
      <;> ring
    have hn : (2*(A:ℝ)) ≤ x*y*(2*((s:ℝ)^2/L)) := by
      rw [he]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatioT (by positivity)
    refine hD_le.trans (hn.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hxy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hS : (s:ℝ)^2 ≤ S^2 := by gcongr
    refine (div_le_div_of_nonneg_right hS hL.le).trans_eq ?_
    dsimp [S,L]
    rw [pow_two, ← Real.rpow_add hb, show -(μ-2*σ)=σ+σ-μ by ring, Real.rpow_sub hb]
  have herr : (x+y)*(2+Real.log D) + D ≤ x*y/8 := by
    have hh := (add_le_add h1 h2).trans_eq
      (mul_add (x*y) ((2*(4+ν))*(Real.log b/b^(μ-σ))) (2*b^(-(μ-2*σ)))).symm
    have hsmallB' : (2*(4+ν))*(Real.log b/b^(μ-σ)) + 2*b^(-(μ-2*σ)) ≤ 1/8 := hsmallB
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hsmallB' hxy)
    linarith only [hh']
  refine le_trans ?_ hPrim
  have hx : (1/8:ℝ)*(A:ℝ)*(T:ℝ)*((s.totient:ℝ)/(s:ℝ)^2) =
      (s.totient:ℝ)*(x*y/8) := by
    dsimp [x,y]
    field_simp [hsR.ne']
    <;> ring
  rw [hx]
  exact mul_le_mul_of_nonneg_left (by linarith only [herr]) (by positivity)


def dyadicIndices (B : ℕ) (μ ν : ℝ) : Finset ℕ :=
  Finset.Ico ⌈μ*logB B / Real.log 2⌉₊ ⌊ν*logB B / Real.log 2⌋₊

theorem dyadic_index_bounds {B : ℕ} {μ ν : ℝ} (hB : 2 ≤ B) (hν : 0 ≤ ν)
    {i : ℕ} (hi : i ∈ dyadicIndices B μ ν) :
    (B:ℝ)^μ ≤ ((2:ℕ)^i:ℕ) ∧ ((2:ℕ)^(i+1):ℕ) ≤ (B:ℝ)^ν := by
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hLB : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  have hl' := Nat.ceil_le.mp hl
  have hu' : i+1 ≤ ⌊ν*logB B / Real.log 2⌋₊ := by omega
  have hcast : (((i+1):ℕ):ℝ) ≤ (⌊ν*logB B / Real.log 2⌋₊:ℕ) := by exact_mod_cast hu'
  have hh := hcast.trans (Nat.floor_le (show 0 ≤ ν*logB B / Real.log 2 by positivity))
  push_cast
  constructor
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hB0 _) (by positivity)).mp
    rw [Real.log_rpow hB0, Real.log_pow]
    exact (div_le_iff₀ h2).mp hl'
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hB0 _)).mp
    rw [Real.log_rpow hB0, Real.log_pow]
    exact (le_div_iff₀ h2).mp hh

theorem dyadic_indices_card_eventually {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ < ν) :
    ∀ᶠ B : ℕ in atTop,
      ((ν-μ)/(2*Real.log 2))*logB B ≤ ((dyadicIndices B μ ν).card:ℝ) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hgap : 0 < ν-μ := sub_pos.mpr hμν
  have hν : 0 ≤ ν := hμ.trans hμν.le
  have hlog : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hlog.eventually_ge_atTop (4*Real.log 2/(ν-μ))] with B hB hlarge
  have hL : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  let u : ℝ := μ*logB B / Real.log 2
  let v : ℝ := ν*logB B / Real.log 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hlu := Nat.ceil_lt_add_one hu
  have hv := Nat.lt_floor_add_one v
  have hdiff : 4 ≤ v-u := by
    have hh := (div_le_iff₀ hgap).mp hlarge
    rw [show v-u = logB B*(ν-μ)/Real.log 2 by dsimp [u,v]; field_simp]
    apply (le_div_iff₀ h2).mpr
    linarith
  have hfu : ⌈u⌉₊ ≤ ⌊v⌋₊ := by
    have hh : ((⌈u⌉₊:ℕ):ℝ) ≤ (⌊v⌋₊:ℕ) := by linarith
    exact_mod_cast hh
  unfold dyadicIndices
  change _ ≤ ((Finset.Ico ⌈u⌉₊ ⌊v⌋₊).card:ℝ)
  rw [Nat.card_Ico, Nat.cast_sub hfu]
  have he : (ν-μ)/(2*Real.log 2)*logB B = (v-u)/2 := by
    dsimp [u,v]
    field_simp
    <;> ring
  rw [he]
  linarith

private theorem dyadic_index_unique {i j n : ℕ}
    (hi : n ∈ Finset.Ico (2^i) (2^i + 2^i))
    (hj : n ∈ Finset.Ico (2^j) (2^j + 2^j)) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  rcases lt_trichotomy i j with h | h | h
  · have hle := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ, Nat.mul_two] at hle
    omega
  · exact h
  · have hle := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ, Nat.mul_two] at hle
    omega

/-- Exact row lattice after separating off the large-prime congruence. -/
def exponentLattice (σ μ ν : ℝ) (B z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (witnessBox B).filter fun v =>
    (v.2.2 : ℝ) ≤ (B:ℝ)^σ ∧ Odd v.2.2 ∧
    rangePow B v.1 μ ν ∧ rangePow B v.2.1 μ ν ∧
    v.1.Coprime v.2.1 ∧ v.2.2 ∣ z*v.2.1+v.1

private def boxWithMultiplier (z : ℕ) (i : (ℕ × ℕ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (primitiveLatticePairs (2^i.1.1) (2^i.1.2) i.2 z).map
    ⟨fun p : ℕ × ℕ => (p.1,p.2,i.2),fun _ _ h => Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ => p.1) h)
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h)⟩

/-- The whole harmonic lattice lower bound, with no remaining
primitive-count, box-number, or multiplier harmonic hypothesis. -/
theorem exponent_lattice_harmonic_eventually {σ μ ν : ℝ}
    (hσ : 0 < σ) (hsmall : 2*σ < μ) (hμν : μ < ν) (hν : ν ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, ∀ z : ℕ,
      c*(logB B)^3 ≤ ∑ v ∈ exponentLattice σ μ ν B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹ := by
  let c := (ν-μ)/(2*Real.log 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos (sub_pos.mpr hμν) (by positivity)
  have hμ : 0 ≤ μ := by linarith
  have hν₀ : 0 ≤ ν := by linarith
  refine ⟨c^2*σ/512,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    dyadic_indices_card_eventually hμ hμν,
    primitive_lattice_rect_eventually hσ.le hsmall hν₀] with B hB hJ hP z
  let J := dyadicIndices B μ ν
  let O := oddRange ⌊(B:ℝ)^σ⌋₊
  let I := (J ×ˢ J) ×ˢ O
  let F := boxWithMultiplier z
  let w := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
  let h := fun s : ℕ => (s.totient:ℝ)/(s:ℝ)^2
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hB0 : (0:ℝ) < B := by linarith
  have hL : 0 ≤ logB B := Real.log_nonneg hB1
  have hLattice (i : (ℕ × ℕ) × ℕ) (hi : i ∈ I) (v : ℕ × ℕ × ℕ) (hv : v ∈ F i) :
      v ∈ exponentLattice σ μ ν B z ∧
      v.1 ∈ Finset.Ico (2^i.1.1) (2^i.1.1+2^i.1.1) ∧
      v.2.1 ∈ Finset.Ico (2^i.1.2) (2^i.1.2+2^i.1.2) ∧ v.2.2 = i.2 := by
    obtain ⟨hij,hio⟩ := Finset.mem_product.mp hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hij
    obtain ⟨hig,hodd⟩ := Finset.mem_filter.mp hio
    obtain ⟨hs₀,hs₁⟩ := Finset.mem_Icc.mp hig
    have hsB : (i.2:ℝ) ≤ (B:ℝ)^σ :=
      (by exact_mod_cast hs₁ : (i.2:ℝ) ≤ (⌊(B:ℝ)^σ⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
    have hsBoundR : (i.2:ℝ) ≤ (B:ℝ) := hsB.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hB1 (show σ ≤ (1:ℝ) by linarith))
    have hsBound : i.2 ≤ B := by exact_mod_cast hsBoundR
    dsimp only [F,boxWithMultiplier] at hv
    obtain ⟨⟨a,t⟩,hat,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hat,hcop⟩ := Finset.mem_filter.mp hat
    obtain ⟨hab,_,hcon,_,_⟩ := Finset.mem_filter.mp hat
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hab
    have ha₁ := (Finset.mem_Ico.mp ha).1
    have ha₂ := (Finset.mem_Ico.mp ha).2
    have ht₁ := (Finset.mem_Ico.mp ht).1
    have ht₂ := (Finset.mem_Ico.mp ht).2
    have hh1 := dyadic_index_bounds hB hν₀ hi1
    have hh2 := dyadic_index_bounds hB hν₀ hi2
    have hR1 : rangePow B a μ ν := by
      refine ⟨hh1.1.trans (by exact_mod_cast ha₁), ?_⟩
      apply le_trans ?_ hh1.2
      exact_mod_cast (show a ≤ 2^(i.1.1+1) from by rw [pow_succ, Nat.mul_two]; exact ha₂.le)
    have hR2 : rangePow B t μ ν := by
      refine ⟨hh2.1.trans (by exact_mod_cast ht₁), ?_⟩
      apply le_trans ?_ hh2.2
      exact_mod_cast (show t ≤ 2^(i.1.2+1) from by rw [pow_succ, Nat.mul_two]; exact ht₂.le)
    have hN : (B:ℝ)^ν ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 hν
    have haB : a ≤ B := by exact_mod_cast hR1.2.trans hN
    have htB : t ≤ B := by exact_mod_cast hR2.2.trans hN
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha₁
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht₁
    refine ⟨Finset.mem_filter.mpr ⟨?_,hsB,hodd,hR1,hR2,hcop,hcon⟩,ha,ht,rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha0,haB⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht0,htB⟩,Finset.mem_Icc.mpr ⟨hs₀,hsBound⟩⟩⟩
  have hdisj : (↑I : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨_,ha,ht,hs⟩ := hLattice i hi v hvi
    obtain ⟨_,ha',ht',hs'⟩ := hLattice j hj v hvj
    exact hij (Prod.ext (Prod.ext (dyadic_index_unique ha ha') (dyadic_index_unique ht ht'))
      (hs.symm.trans hs'))
  have hsub : I.biUnion F ⊆ exponentLattice σ μ ν B z := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact (hLattice i hi v hv).1
  have hbox (i : (ℕ × ℕ) × ℕ) (hi : i ∈ I) :
      h i.2 / 128 ≤ ∑ v ∈ F i, w v := by
    obtain ⟨hiJ,hiO⟩ := Finset.mem_product.mp hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hiJ
    obtain ⟨hiO,_⟩ := Finset.mem_filter.mp hiO
    obtain ⟨hiO₀,hiO₁⟩ := Finset.mem_Icc.mp hiO
    have hsB : (i.2:ℝ) ≤ (B:ℝ)^σ :=
      (by exact_mod_cast hiO₁ : (i.2:ℝ) ≤ (⌊(B:ℝ)^σ⌋₊:ℕ)).trans (Nat.floor_le (by positivity))
    let A := (2:ℕ)^i.1.1
    let T := (2:ℕ)^i.1.2
    have hA : 0 < A := by dsimp [A]; positivity
    have hT : 0 < T := by dsimp [T]; positivity
    have hiA := dyadic_index_bounds hB hν₀ hi1
    have hiT := dyadic_index_bounds hB hν₀ hi2
    have hAν : (A:ℝ) ≤ (B:ℝ)^ν := (by
      exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.le_succ i.1.1)) :
        (A:ℝ) ≤ ((2:ℕ)^(i.1.1+1):ℕ)).trans hiA.2
    have hTν : (T:ℝ) ≤ (B:ℝ)^ν := (by
      exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.le_succ i.1.2)) :
        (T:ℝ) ≤ ((2:ℕ)^(i.1.2+1):ℕ)).trans hiT.2
    have hp := hP A T i.2 z hiO₀ hsB hiA.1 hiT.1 hAν hTν
    have hwall := narrow_rectangle_weight hA hT (S := F i) (fun v hv => by
      obtain ⟨_,ha,ht,_⟩ := hLattice i hi v hv
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Ico.mp ha
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_Ico.mp ht
      refine ⟨ha₁,?_,ht₁,?_⟩
      · simpa [A, two_mul] using ha₂
      · simpa [T, two_mul] using ht₂)
    refine le_trans ?_ hwall
    rw [show (F i).card = (primitiveLatticePairs A T i.2 z).card by
      simp only [F, boxWithMultiplier, Finset.card_map, A,T]]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<16*(A:ℝ)*(T:ℝ))).mpr
    change ((h i.2)/128)*(16*(A:ℝ)*(T:ℝ)) ≤ _
    convert hp using 1
    dsimp [h]
    ring
  have hh := Finset.sum_le_sum (s := I) hbox
  rw [← Finset.sum_biUnion hdisj] at hh
  refine le_trans ?_ (hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)))
  have hsSum : σ/4*logB B ≤ ∑ s ∈ O, h s := by
    have hσ10 := narrow_multiplier_totient_lower (by omega : 0 < B) (10*σ)
    have he : 10*σ/10 = σ := by ring
    rw [he] at hσ10
    convert hσ10 using 1
    ring
  have hhK : (c*logB B)^2 ≤ ((J ×ˢ J).card:ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
    have he := mul_le_mul hJ hJ (show 0 ≤ c*logB B by positivity) (by positivity : 0 ≤ (J.card:ℝ))
    simpa [pow_two] using he
  dsimp only [I]
  rw [Finset.sum_product]
  change _ ≤ ∑ _i ∈ J ×ˢ J, ∑ y ∈ O, h y / 128
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  have hM := mul_le_mul hhK (div_le_div_of_nonneg_right hsSum (by norm_num : (0:ℝ)≤128))
    (by positivity : 0 ≤ σ/4*logB B /128) (by positivity)
  convert hM using 1
  ring

#print axioms wide_mass_double_count
#print axioms ap_interval_card_estimate
#print axioms latticePairs_card_upper
#print axioms latticePairs_card_lower
#print axioms primitive_lattice_rect_lower
#print axioms primitive_lattice_rect_eventually
#print axioms exponent_lattice_harmonic_eventually
end
end QuarterBarrier.Manuscript
