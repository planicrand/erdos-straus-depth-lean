import PrimeAvoidanceV9Spec

/-! Arithmetic consequences of a safely fixed CRT state. These are not
assumptions on the law of the unfixed coordinates. -/
namespace PrimeAvoidanceV9
open ESCDepthStretched
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem fixed_divisor_of_empty_support {B R q : ℕ} (s : CRTState B) (hRB : R ≤ B)
    (hR : 2 ≤ R) (hq : q.Prime) (hqd : q ∣ R) (hs : s.support R = ∅) : q ∣ s.M := by
  have hRL : R ∣ Nat.lcmUpto B := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,hRB⟩)
  have hqprod : q ∣ s.M * ∏ i, s.q i ^ Nat.log (s.q i) B := by
    rw [s.hprod]
    exact hqd.trans hRL
  rcases (hq.dvd_mul.mp hqprod) with h | h
  · exact h
  · exfalso
    have hc : q.Coprime (∏ i, s.q i ^ Nat.log (s.q i) B) := by
      apply Nat.Coprime.prod_right
      intro i _
      apply Nat.Coprime.pow_right
      apply hq.coprime_iff_not_dvd.mpr
      intro hqi
      have eq : q = s.q i := (Nat.prime_dvd_prime_iff_eq hq (s.hprime i)).mp hqi
      have hi : i ∈ s.support R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hqd⟩
      simp [hs] at hi
    exact (hq.coprime_iff_not_dvd.mp hc) h

/-- The zero-support obligation follows from local safety and the barrier,
for the candidate's actual stream of reduced natural CRT representatives. -/
theorem prob_zero_of_safe_fixed {B R : ℕ} (s : CRTState B) {W : Family} {S : SafetyFamily}
    (hBarrier : SafetyBarrier W S) (hSafe : ∀ q, q.Prime → q ∣ s.M → s.a % q ∈ S q)
    (hR : R ∈ Finset.Icc 2 B) (hs : s.support R = ∅) : s.prob W R = 0 := by
  have he : (residueSpace B s.M s.a).filter (fun (r : ℕ) => (r:ZMod R) ∈ W R) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hm := Finset.mem_filter.mp hr
    have hfix := hm.1
    simp only [residueSpace, Finset.mem_filter, Finset.mem_range] at hfix
    have ha : r % s.M = s.a := hfix.2.2
    have hpos : 0 < R := by have := (Finset.mem_Icc.mp hR).1; omega
    have hw : (r % R : ℕ) ∈ (Finset.range R) := Finset.mem_range.mpr (Nat.mod_lt _ hpos)
    have hw' : ((r % R : ℕ) : ZMod R) ∈ W R := by simpa only [ZMod.natCast_mod] using hm.2
    obtain ⟨_,q,hq,hqd,hn⟩ := hBarrier R (r%R) (Finset.mem_Icc.mp hR).1 (Finset.mem_range.mp hw) hw'
    have hqM := fixed_divisor_of_empty_support s (Finset.mem_Icc.mp hR).2
      (Finset.mem_Icc.mp hR).1 hq hqd hs
    apply hn
    rw [Nat.mod_mod_of_dvd _ hqd, ← Nat.mod_mod_of_dvd r hqM, ha]
    exact hSafe q hq hqM
  unfold CRTState.prob
  rw [he, Finset.card_empty, Nat.cast_zero, zero_div]

#print axioms prob_zero_of_safe_fixed

end
end PrimeAvoidanceV9
