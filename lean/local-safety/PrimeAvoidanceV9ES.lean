import PrimeAvoidanceV9
import ESCDensityShifted

/-! Optional ES specialization. The shifted mean input is explicit here;
users of the V8 Rankin library can pass ESCShiftedRankin.shifted_mean.
This module is not required by the general V9 theorem. -/
namespace PrimeAvoidanceV9
open ESCDepthMain ESCDensityK7 ESCDensityShifted
open ESCDepthCRTCounting
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Use Jacobi sign +1; the definition also works at q=2. -/
def squareSafety (q : ℕ) : Finset ℕ :=
  (reducedRange q).filter (fun r => jacobiSym (r:ℤ) q = 1)

private theorem mem_reduced (q r : ℕ) : r ∈ reducedRange q ↔ r < q ∧ r.Coprime q := by
  simp [reducedRange]

private theorem jacobi_congr_nat (q r a : ℕ) (h : r ≡ a [MOD q]) :
    jacobiSym (r:ℤ) q = jacobiSym (a:ℤ) q := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show r%q=a%q from h)

/-- Multiplication by one sign-minus unit injects the complement into
sign-plus units. The proof is adapted from V7 square_half. -/
theorem square_safety (q : ℕ) (hq : q.Prime) :
    (reducedRange q).card ≤ 2*(squareSafety q).card := by
  classical
  let A := reducedRange q
  let S := squareSafety q
  let T := A.filter (fun (r : ℕ) => jacobiSym (r:ℤ) q ≠ 1)
  have hsum : S.card+T.card=A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun (r : ℕ) => jacobiSym (r:ℤ) q=1)
  have hneg (r : ℕ) (hr : r ∈ T) : jacobiSym (r:ℤ) q = -1 := by
    have hco := ((mem_reduced q r).mp (Finset.mem_filter.mp hr).1).2
    have hg : (r:ℤ).gcd (q:ℤ)=1 := by simpa [Nat.Coprime,Int.gcd_natCast_natCast] using hco
    exact (jacobiSym.eq_one_or_neg_one hg).resolve_left (Finset.mem_filter.mp hr).2
  have hTS : T.card ≤ S.card := by
    by_cases hn : T.Nonempty
    · obtain ⟨c,hc⟩ := hn
      have hcc := ((mem_reduced q c).mp (Finset.mem_filter.mp hc).1).2
      apply Finset.card_le_card_of_injOn (fun r => (c*r)%q)
      · intro r hr
        have hrc := ((mem_reduced q r).mp (Finset.mem_filter.mp hr).1).2
        apply Finset.mem_filter.mpr
        refine ⟨(mem_reduced q _).mpr ⟨Nat.mod_lt _ hq.pos,
          (ESCDepthStretched.CRTState.mod_coprime _ _).mpr ((hcc.symm.mul_right hrc.symm).symm)⟩,?_⟩
        have hm : (c*r)%q ≡ c*r [MOD q] := by simp [Nat.ModEq]
        rw [jacobi_congr_nat q _ _ hm,Nat.cast_mul,jacobiSym.mul_left,hneg c hc,hneg r hr]
        norm_num
      · intro r hr v hv he
        have hm : c*r ≡ c*v [MOD q] := he
        have h := Nat.ModEq.cancel_left_of_coprime (show q.gcd c=1 from hcc.symm) hm
        exact h.eq_of_lt_of_lt ((mem_reduced q r).mp (Finset.mem_filter.mp hr).1).1
          ((mem_reduced q v).mp (Finset.mem_filter.mp hv).1).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp
  change A.card ≤ 2*S.card
  omega

theorem square_local_safety : LocalSafety squareSafety (1/2) := by
  intro q hq
  refine ⟨?_,?_⟩
  · intro r hr
    exact (mem_reduced q r).mp (Finset.mem_filter.mp hr).1
  · have h := square_safety q hq
    rw [reducedRange_card,Nat.totient_prime hq] at h
    have hr : ((q-1:ℕ):ℝ) ≤ 2*((squareSafety q).card:ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one] at hr
    linarith

theorem es_safety_barrier : SafetyBarrier esFamily squareSafety := by
  intro R r hR hr hm
  letI : NeZero R := ⟨by omega⟩
  have hw := (mem_esFamily R r (by omega)).mp hm
  have hj := witness_jacobi r R hw
  have hc : r.Coprime R := by
    by_contra hn
    have hz : jacobiSym (r:ℤ) R = 0 := by
      apply jacobiSym.eq_zero_iff_not_coprime.mpr
      simpa [Nat.Coprime,Int.gcd_natCast_natCast] using hn
    rw [hj] at hz
    norm_num at hz
  obtain ⟨q,hq,hd,hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  refine ⟨hc,q,hq,hd,?_⟩
  intro hs
  have hs' : jacobiSym ((r%q:ℕ):ℤ) q = 1 := (Finset.mem_filter.mp hs).2
  have hmod : r%q ≡ r [MOD q] := by simp [Nat.ModEq]
  rw [jacobi_congr_nat q _ _ hmod,hneg] at hs'
  norm_num at hs'

theorem es_counting_one_sixth (lib : Libraries) (hGRH : DirichletGRH)
    (hmean : ShiftedMeanInput) (α : ℝ) (hα : 0 < α) (hα' : α < 1/6) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α < 1/(6+ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^((5+ε)*α)) ≤ (esGoodPrimes α X).card := by
  let ε := (1-6*α)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 := by dsimp [ε]; linarith
  have ha1 : α ≤ 1 := by linarith
  have hprod : α*ε ≤ ε := by simpa using mul_le_mul_of_nonneg_right ha1 he.le
  have ha : α < 1/(6+ε) := by
    apply (lt_div_iff₀ (show 0 < 6+ε by linarith)).mpr
    have hh : 6*α+ε < 1 := by dsimp [ε]; linarith
    nlinarith only [hprod,hh]
  let c := 2+ε
  have hc : 2 < c := by dsimp [c]; linarith
  have hc3 : c ≤ 3 := by dsimp [c]; linarith
  have hden : DensityBound esFamily c (4+ε) := by
    have hd := es_density_shifted c hc (hmean c hc hc3)
    simpa only [show c+2=4+ε by dsimp [c]; ring] using hd
  have hαmax : α < 1/(max (4+ε) 1+2) := by
    rw [max_eq_left (by linarith : (1:ℝ) ≤ 4+ε), show 4+ε+2=6+ε by ring]
    exact ha
  have h := local_safety_noncovering lib esFamily squareSafety (1/2) c (4+ε) α
    hGRH (by norm_num) (by simpa using hc) (by linarith) hα hαmax
    square_local_safety es_safety_barrier hden
  refine ⟨ε,he,he1,ha,?_⟩
  unfold CountingConclusion at h
  simpa only [show (4+ε)+1=5+ε by ring, goodPrimes, es_goodPrimes_eq] using h

#print axioms square_local_safety
#print axioms es_safety_barrier
#print axioms es_counting_one_sixth
end
end PrimeAvoidanceV9
