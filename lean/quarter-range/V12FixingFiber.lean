import V11AtomMoments
import ESCDepthCRTCounting
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Induction

/-! Eliminate FixingFiberBound using the actual natural residue distribution.
    Only the square test modulo a prime is used, not square lifting. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open ESCDepthCRTCounting
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def qrAt (p z : ℕ) : Prop := ∃ b : ℕ, (b*b) % p = z % p

def qrRange (m : ℕ) : Finset ℕ :=
  (reducedRange m).filter (fun z => ∀ p ∈ m.primeFactors, p ≠ 2 → qrAt p z)

theorem mem_reducedRange' {m z : ℕ} : z ∈ reducedRange m ↔ z < m ∧ z.Coprime m := by
  simp [reducedRange]

theorem mem_qrRange {m z : ℕ} : z ∈ qrRange m ↔
    z < m ∧ z.Coprime m ∧ ∀ p ∈ m.primeFactors, p ≠ 2 → qrAt p z := by
  simp [qrRange, reducedRange, and_assoc]

theorem qrAt_mod {p m : ℕ} (h : p ∣ m) (z : ℕ) : qrAt p (z % m) ↔ qrAt p z := by
  unfold qrAt
  rw [Nat.mod_mod_of_dvd _ h]

theorem primeFactors_subset_of_dvd' {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    m.primeFactors ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpp,hpd.trans h,hn⟩

theorem primeFactors_disjoint_of_coprime' {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.primeFactors n.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hp hn
  obtain ⟨hpp,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  have hpn := (Nat.mem_primeFactors.mp hn).2.1
  have hh : p ∣ m.gcd n := Nat.dvd_gcd hpm hpn
  rw [show m.gcd n = 1 from h] at hh
  exact hpp.not_dvd_one hh

theorem primeFactors_card_mul_of_coprime' {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.Coprime n) :
    (m*n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
  rw [Nat.primeFactors_mul hm hn, Finset.card_union_of_disjoint (primeFactors_disjoint_of_coprime' h)]

/-- CRT product identity, including empty prime support at modulus one. -/
theorem qrRange_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : m.Coprime n) :
    qrRange (m*n) = pair m n (qrRange m) (qrRange n) := by
  ext z
  rw [mem_qrRange, mem_pair, mem_qrRange, mem_qrRange,
    Nat.primeFactors_mul hm.ne' hn.ne']
  constructor
  · rintro ⟨hz,hcop,hqr⟩
    have hcm : z.Coprime m := hcop.coprime_dvd_right (dvd_mul_right m n)
    have hcn : z.Coprime n := hcop.coprime_dvd_right (dvd_mul_left n m)
    refine ⟨hz,⟨Nat.mod_lt _ hm,(ZMod.coprime_mod_iff_coprime _ _).mpr hcm,?_⟩,
      ⟨Nat.mod_lt _ hn,(ZMod.coprime_mod_iff_coprime _ _).mpr hcn,?_⟩⟩
    · intro p hp hp2
      exact (qrAt_mod (Nat.mem_primeFactors.mp hp).2.1 z).mpr
        (hqr p (Finset.mem_union_left _ hp) hp2)
    · intro p hp hp2
      exact (qrAt_mod (Nat.mem_primeFactors.mp hp).2.1 z).mpr
        (hqr p (Finset.mem_union_right _ hp) hp2)
  · rintro ⟨hz,⟨_,hcm,hqm⟩,⟨_,hcn,hqn⟩⟩
    have hc₁ := (ZMod.coprime_mod_iff_coprime _ _).mp hcm
    have hc₂ := (ZMod.coprime_mod_iff_coprime _ _).mp hcn
    refine ⟨hz,hc₁.mul_right hc₂,?_⟩
    intro p hp hp2
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (qrAt_mod (Nat.mem_primeFactors.mp hp).2.1 z).mp (hqm p hp hp2)
    · exact (qrAt_mod (Nat.mem_primeFactors.mp hp).2.1 z).mp (hqn p hp hp2)

theorem qrRange_card_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : m.Coprime n) :
    (qrRange (m*n)).card = (qrRange m).card * (qrRange n).card := by
  rw [qrRange_pair hm hn hco]
  exact pair_card m n hm hn hco _ _
    (fun z hz => (mem_qrRange.mp hz).1) (fun z hz => (mem_qrRange.mp hz).1)

/-- Modulo a prime, a natural square test is exactly a field square test. -/
theorem qrAt_iff_isSquare (p z : ℕ) (hp : p.Prime) :
    qrAt p z ↔ IsSquare (z : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨b,hb⟩
    have h := congrArg (fun a : ℕ => (a : ZMod p)) hb
    simp only [ZMod.natCast_mod, Nat.cast_mul] at h
    exact ⟨(b : ZMod p), h.symm⟩
  · rintro ⟨b,hb⟩
    refine ⟨b.val,?_⟩
    have he : ((b.val*b.val : ℕ) : ZMod p) = (z : ZMod p) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val he

private theorem legendre_qrAt (m p z : ℕ) (hp : p.Prime) (hd : p ∣ m)
    (hz : z.Coprime m) : @legendreSym p ⟨hp⟩ z = 1 ↔ qrAt p z := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz' := hz.coprime_dvd_right hd
  have hne : (z : ZMod p) ≠ 0 := by
    have hu := (ZMod.isUnit_iff_coprime z p).mpr hz'
    exact hu.ne_zero
  exact (legendreSym.eq_one_iff' (p := p) hne).trans (qrAt_iff_isSquare p z hp).symm

/-- Translation by one nonsquare sends every nonsquare unit injectively
    into square units. This is the finite half-density bound. -/
theorem qrAt_half (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    (reducedRange m).card ≤ 2*((reducedRange m).filter (qrAt p)).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let A := reducedRange m
  let S := A.filter (qrAt p)
  let T := A.filter (fun z => ¬ qrAt p z)
  have hsum : S.card + T.card = A.card := Finset.card_filter_add_card_filter_not (s := A) (qrAt p)
  have hneg (r : ℕ) (hr : r ∈ T) : legendreSym p r = -1 := by
    have hco := (mem_reducedRange'.mp (Finset.mem_filter.mp hr).1).2
    apply (legendreSym.eq_neg_one_iff' (p := p)).mpr
    intro hs
    exact (Finset.mem_filter.mp hr).2 ((qrAt_iff_isSquare p r hp).mpr hs)
  have hTS : T.card ≤ S.card := by
    by_cases hT : T.Nonempty
    · obtain ⟨c,hc⟩ := hT
      have hcc := (mem_reducedRange'.mp (Finset.mem_filter.mp hc).1).2
      apply Finset.card_le_card_of_injOn (fun r => (c*r)%m)
      · intro r hr
        have hrc := (mem_reducedRange'.mp (Finset.mem_filter.mp hr).1).2
        apply Finset.mem_filter.mpr
        refine ⟨mem_reducedRange'.mpr ⟨Nat.mod_lt _ hm,
          (ZMod.coprime_mod_iff_coprime _ _).mpr ((hcc.symm.mul_right hrc.symm).symm)⟩,?_⟩
        apply (qrAt_mod hd (c*r)).mpr
        have hcop : (c*r).Coprime m := (hcc.symm.mul_right hrc.symm).symm
        apply (legendre_qrAt m p (c*r) hp hd hcop).mp
        rw [show ((c*r:ℕ):ℤ) = (c:ℤ)*(r:ℤ) from Nat.cast_mul c r, legendreSym.mul, hneg c hc, hneg r hr]
        norm_num
      · intro r hr v hv he
        have he' : c*r ≡ c*v [MOD m] := he
        have h := Nat.ModEq.cancel_left_of_coprime (show m.gcd c = 1 from hcc.symm) he'
        exact h.eq_of_lt_of_lt (mem_reducedRange'.mp (Finset.mem_filter.mp hr).1).1
          (mem_reducedRange'.mp (Finset.mem_filter.mp hv).1).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp
  change A.card ≤ 2*S.card
  omega

/-- The denominator on any saturated block costs at most 2 per prime. -/
theorem qrRange_card_lower (m : ℕ) : m.totient ≤ 2^m.primeFactors.card * (qrRange m).card := by
  classical
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    by_cases he : e = 0
    · subst e; simp [qrRange,reducedRange]
    · rw [Nat.primeFactors_prime_pow he hp, Finset.card_singleton, pow_one]
      by_cases hp2 : p = 2
      · have hqr : qrRange (p^e) = reducedRange (p^e) := by
          ext z
          unfold qrRange
          rw [Nat.primeFactors_prime_pow he hp]
          simp [hp2]
        rw [hqr,reducedRange_card]; omega
      · have hqr : qrRange (p^e) = (reducedRange (p^e)).filter (qrAt p) := by
          ext z
          simp [qrRange, Nat.primeFactors_prime_pow he hp, hp2]
        rw [hqr,← reducedRange_card]
        have hdiv : p ∣ p^e := (Nat.dvd_prime_pow hp).mpr ⟨1, by omega, by simp⟩
        exact qrAt_half (p^e) p (pow_pos hp.pos _) hp hdiv
  | coprime m n hm hn hco ihm ihn =>
    have hm0 : 0 < m := by omega
    have hn0 : 0 < n := by omega
    rw [Nat.totient_mul hco, primeFactors_card_mul_of_coprime' hm0.ne' hn0.ne' hco,
      qrRange_card_mul hm0 hn0 hco, pow_add]
    calc
      _ ≤ (2^m.primeFactors.card * (qrRange m).card) *
          (2^n.primeFactors.card * (qrRange n).card) := Nat.mul_le_mul ihm ihn
      _ = _ := by ring

/-- Filter a rectangle by a condition on its first coordinate. -/
theorem pair_filter_left (m n : ℕ) (S T : Finset ℕ) (P : ℕ → Prop) :
    (pair m n S T).filter (fun z => P (z % m)) = pair m n (S.filter P) T := by
  ext z; simp only [Finset.mem_filter, mem_pair]; tauto

/-- Unrestricted reduced fibers have at most the uniform fraction 1/φ(d),
    even for b not a reduced class. The cross-multiplied form avoids zero
    denominators in intermediate cardinal inequalities. -/
theorem reduced_fiber_card_le (m d b : ℕ) (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) :
    ((reducedRange m).filter (fun z => z%d = b%d)).card * d.totient ≤ m.totient := by
  classical
  let S := (reducedRange d).filter (fun z => z = b%d)
  have hS : S ⊆ {b%d} := by intro z hz; simpa [S] using (Finset.mem_filter.mp hz).2
  have hc : S.card ≤ 1 := (Finset.card_le_card hS).trans (by simp)
  have h := reduced_uniform_projection m d hm hd hdiv (fun z => z = b%d)
  have hmφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hdφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have h' := (div_eq_div_iff hmφ.ne' hdφ.ne').mp h
  have h'' : (((reducedRange m).filter (fun z => z%d = b%d)).card:ℝ)*(d.totient:ℝ) =
      (S.card:ℝ)*(m.totient:ℝ) := by
    unfold S
    convert h' using 4 <;> (ext z; simp)
  have hh : ((S.card:ℝ)*(m.totient:ℝ)) ≤ (m.totient:ℝ) := by
    have hc' : (S.card:ℝ) ≤ 1 := by exact_mod_cast hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') hmφ.le]
  exact_mod_cast h''.le.trans hh

/-- Separate all primes dividing d from the other coordinates. The other
    QR restrictions cancel exactly, rather than incurring a factor 2^ω(m). -/
theorem qr_fiber_card_bound (m d b : ℕ) (hm : 0 < m) (hd : d ∣ m) :
    ((qrRange m).filter (fun z => z%d = b%d)).card * d.totient ≤
      2^d.primeFactors.card * (qrRange m).card := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  let F := d.primeFactors
  have hF : F ⊆ m.primeFactors := primeFactors_subset_of_dvd' hd hm.ne'
  let D := block m F
  let N := block m (m.primeFactors \ F)
  have hD : 0 < D := block_pos m F hF
  have hN : 0 < N := block_pos m _ Finset.sdiff_subset
  have he : D*N = m := block_split m hm.ne' F hF
  have hco : D.Coprime N := block_coprime m F hF
  have hdD : d ∣ D := dvd_block m d hm.ne' hd0.ne' hd F hF (by rfl)
  have hDF : D.primeFactors = F := block_primeFactors m F hF
  let S := (qrRange D).filter (fun z => z%d = b%d)
  have hS : S ⊆ (reducedRange D).filter (fun z => z%d = b%d) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
      (Finset.mem_filter.mp hz).2⟩
  have hc := Nat.mul_le_mul_right d.totient (Finset.card_le_card hS)
  have hred := reduced_fiber_card_le D d b hD hd0 hdD
  have hlow := qrRange_card_lower D
  rw [hDF] at hlow
  have hh : S.card * d.totient ≤ 2^F.card * (qrRange D).card := hc.trans (hred.trans hlow)
  have hrect : (qrRange m).filter (fun z => z%d = b%d) = pair D N S (qrRange N) := by
    rw [← he, qrRange_pair hD hN hco]
    unfold S
    ext z
    simp only [Finset.mem_filter, mem_pair, Nat.mod_mod_of_dvd _ hdD]
    tauto
  rw [hrect, pair_card D N hD hN hco _ _
    (fun z hz => (mem_qrRange.mp (Finset.mem_filter.mp hz).1).1)
    (fun z hz => (mem_qrRange.mp hz).1), ← he, qrRange_card_mul hD hN hco]
  change (S.card * (qrRange N).card)*d.totient ≤ 2^F.card*((qrRange D).card*(qrRange N).card)
  calc
    _ = (S.card*d.totient)*(qrRange N).card := by ring
    _ ≤ (2^F.card*(qrRange D).card)*(qrRange N).card := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

/-- Conditioning on 1 modulo 840 costs at most φ(840) (hence at most 840).
    Split off the complete prime-power blocks of 2,3,5,7; the chosen base
    residue automatically satisfies their QR conditions. -/
theorem qr_base_card_bound (m : ℕ) (hm : 0 < m) (h840 : 840 ∣ m) :
    (qrRange m).card ≤ 840 * ((qrRange m).filter (fun z => z % 840 = 1)).card := by
  classical
  let F := (840:ℕ).primeFactors
  have hF : F ⊆ m.primeFactors := primeFactors_subset_of_dvd' h840 hm.ne'
  let D := block m F
  let N := block m (m.primeFactors \ F)
  have hD : 0 < D := block_pos m F hF
  have hN : 0 < N := block_pos m _ Finset.sdiff_subset
  have he : D*N = m := block_split m hm.ne' F hF
  have hco : D.Coprime N := block_coprime m F hF
  have hdD : 840 ∣ D := dvd_block m 840 hm.ne' (by decide) h840 F hF (by rfl)
  have hDF : D.primeFactors = F := block_primeFactors m F hF
  let S := (reducedRange D).filter (fun z => z % 840 = 1)
  have hS : S = (qrRange D).filter (fun z => z % 840 = 1) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzr,hzb⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzr,?_⟩,hzb⟩
      intro p hp _
      have hp' : p ∈ F := by rwa [← hDF]
      have hd : p ∣ 840 := (Nat.mem_primeFactors.mp hp').2.1
      refine ⟨1,?_⟩
      rw [← Nat.mod_mod_of_dvd z hd,hzb]
    · intro hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
        (Finset.mem_filter.mp hz).2⟩
  have hproj := reduced_fiber_ratio D 840 1 hD (by decide) hdD
    (show 1 ∈ reducedRange 840 by simp [reducedRange])
  have hDφ : 0 < (D.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
  have h840φ : 0 < ((840:ℕ).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < (840:ℕ))
  have hproj' : (S.card:ℝ) * ((840:ℕ).totient:ℝ) = (D.totient:ℝ) := by
    rw [← one_div] at hproj
    exact (div_eq_div_iff hDφ.ne' h840φ.ne').mp hproj |>.trans (by ring)
  have hcard : D.totient = S.card * (840:ℕ).totient := by exact_mod_cast hproj'.symm
  have hqr : (qrRange D).card ≤ D.totient := by
    rw [← reducedRange_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hh : (qrRange D).card ≤ 840*S.card := by
    calc
      _ ≤ D.totient := hqr
      _ = (840:ℕ).totient*S.card := by rw [hcard]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.totient_le _)
  have hrect : (qrRange m).filter (fun z => z % 840 = 1) = pair D N S (qrRange N) := by
    rw [← he, qrRange_pair hD hN hco, hS]
    ext z
    simp only [Finset.mem_filter, mem_pair, Nat.mod_mod_of_dvd _ hdD]
    tauto
  rw [hrect, pair_card D N hD hN hco _ _
    (fun z hz => (mem_reducedRange'.mp (Finset.mem_filter.mp hz).1).1)
    (fun z hz => (mem_qrRange.mp hz).1), ← he, qrRange_card_mul hD hN hco]
  exact (Nat.mul_le_mul_right (qrRange N).card hh).trans_eq (by ring)

theorem fixedMod_dvd_lcm (B y : ℕ) : fixedMod B y ∣ Nat.lcmUpto B :=
  smallPart_dvd y _ (Nat.lcmUpto_ne_zero B)

theorem fixedMod_840_dvd (B y : ℕ) (hB : 840 ≤ B) (hy : 7 ≤ y) : 840 ∣ fixedMod B y := by
  classical
  have hlcm : 840 ∣ Nat.lcmUpto B := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by decide,hB⟩)
  have hF : (Nat.lcmUpto B).primeFactors.filter (fun q => q ≤ y) ⊆
      (Nat.lcmUpto B).primeFactors := Finset.filter_subset _ _
  apply dvd_block (Nat.lcmUpto B) 840 (Nat.lcmUpto_ne_zero B) (by decide) hlcm _ hF
  intro p hp
  refine Finset.mem_filter.mpr ⟨primeFactors_subset_of_dvd' hlcm (Nat.lcmUpto_ne_zero B) hp,?_⟩
  have hp7 : p ≤ 7 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ (8*3*5*7 : ℕ) := by simpa using (Nat.mem_primeFactors.mp hp).2.1
    rcases hprime.dvd_mul.mp hpd with h | h
    · rcases hprime.dvd_mul.mp h with h | h
      · rcases hprime.dvd_mul.mp h with h | h
        · have h8 := Nat.le_of_dvd (by decide : 0 < (8:ℕ)) h
          by_contra hn
          have he : p = 8 := by omega
          subst p
          norm_num at hprime
        · exact (Nat.le_of_dvd (by decide : 0 < (3:ℕ)) h).trans (by decide)
      · exact (Nat.le_of_dvd (by decide : 0 < (5:ℕ)) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide : 0 < (7:ℕ)) h
  exact hp7.trans hy

theorem fixingResidues_eq_qr (B y : ℕ) :
    fixingResidues B y = (qrRange (fixedMod B y)).filter (fun z => z%840=1) := by
  classical
  ext z
  simp only [fixingResidues, Finset.mem_filter, Finset.mem_range, mem_qrRange, qrAt]
  tauto

/-- The concrete, formerly assumed, single-class bound. -/
theorem fixingFiberBound_proved (B y : ℕ) (hB : 840 ≤ B) (hy : 7 ≤ y) : FixingFiberBound B y := by
  classical
  intro d hd b
  let m := fixedMod B y
  have hm : 0 < m := smallPart_pos y _
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  let Z := fixingResidues B y
  have h840 := fixedMod_840_dvd B y hB hy
  have hm1 : 1 < m := by have hh := Nat.le_of_dvd hm h840; omega
  have hZ : 0 < (Z.card:ℝ) := by exact_mod_cast (fixingResidues_nonempty B y hm1).card_pos
  have hbase := qr_base_card_bound m hm h840
  rw [← fixingResidues_eq_qr B y] at hbase
  have hsub : Z.filter (fun z => z%d=b%d) ⊆ (qrRange m).filter (fun z => z%d=b%d) := by
    intro z hz
    obtain ⟨hz,hf⟩ := Finset.mem_filter.mp hz
    have hz' : z ∈ (qrRange m).filter (fun z => z%840=1) := by
      change z ∈ fixingResidues B y at hz
      simpa only [fixingResidues_eq_qr B y] using hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1,hf⟩
  have hnum := (Nat.mul_le_mul_right d.totient (Finset.card_le_card hsub)).trans
    (qr_fiber_card_bound m d b hm hd)
  have hh := hnum.trans (Nat.mul_le_mul_left (2^d.primeFactors.card) hbase)
  have hh' : ((Z.filter (fun z => z%d=b%d)).card:ℝ)*(d.totient:ℝ) ≤
      2^d.primeFactors.card*(840*(Z.card:ℝ)) := by exact_mod_cast hh
  have hs : (∑ z ∈ Z, atom d b z) = ((Z.filter (fun z => z%d=b%d)).card:ℝ) := by
    calc
      _ = ∑ z ∈ Z.filter (fun z => z%d=b%d), (1:ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        simp [atom]
      _ = _ := by simp
  change (∑ z ∈ Z, atom d b z)/(Z.card:ℝ) ≤ _
  rw [hs]
  apply (div_le_div_iff₀ hZ hφ).mpr
  nlinarith only [hh']

end
end PrimeAvoidanceV11
