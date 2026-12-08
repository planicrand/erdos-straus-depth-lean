import CRTNoncover.NestedCRTIntervalEncoding

/-! Exact alignment of the arithmetic decoder with the lower-digit-first
intervals and dyadic prefixes used by the proposed v9 encoding. -/
namespace PrimeAvoidanceV9
open CRTNoncover.NestedCRTIntervalEncoding
noncomputable section

private def dyadicRank {N t : ℕ} (hN : 0 < N) (j : Fin ((2:ℕ)^t)) : Fin N := by
  have hD : 0 < (2:ℕ)^t := pow_pos (by decide) _
  refine ⟨j.val*N/(2:ℕ)^t,(Nat.div_lt_iff_lt_mul hD).mpr ?_⟩
  rw [mul_comm N]
  exact Nat.mul_lt_mul_of_pos_right j.isLt hN

/-- Decode a fine bit address at its left endpoint, via the integer rank
floor(j·φ(q^a)/2^t). -/
def dyadicDecode {q n t : ℕ} (hq : q.Prime) (j : Fin ((2:ℕ)^t)) : UnitRep q n :=
  (rankEquiv hq).symm (dyadicRank (Nat.totient_pos.mpr (pow_pos hq.pos _)) j)

theorem dyadicDecode_mem_interval {q n t : ℕ} (hq : q.Prime) (j : Fin ((2:ℕ)^t)) :
    (j.val:ℝ)/(2:ℝ)^t ∈ Set.Ico
      (leftEndpoint (dyadicDecode (n:=n) hq j))
      (rightEndpoint (dyadicDecode (n:=n) hq j)) := by
  let N := Nat.totient (q^(n+1))
  let D := (2:ℕ)^t
  have hD : 0 < D := pow_pos (by decide) _
  have hN : 0 < N := Nat.totient_pos.mpr (pow_pos hq.pos _)
  have he : rank q n (dyadicDecode (n:=n) hq j).val.val = j.val*N/D := by
    change ((rankUnit hq) (dyadicDecode (n:=n) hq j)).val = _
    rw [← rankEquiv_apply]
    unfold dyadicDecode
    rw [Equiv.apply_symm_apply]
    rfl
  have hlow : (j.val*N/D)*D ≤ j.val*N := Nat.div_mul_le_self _ _
  have hu : j.val*N < (j.val*N/D+1)*D :=
    (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  rw [Set.mem_Ico, leftEndpoint, rightEndpoint,he]
  have hDcoe : (D:ℝ) = (2:ℝ)^t := by norm_num [D]
  rw [← hDcoe]
  change ((j.val*N/D:ℕ):ℝ)/(N:ℝ) ≤ (j.val:ℝ)/(D:ℝ) ∧
    (j.val:ℝ)/(D:ℝ) < (((j.val*N/D:ℕ):ℝ)+1)/(N:ℝ)
  exact ⟨(div_le_div_iff₀ hNr hDr).mpr (by exact_mod_cast hlow),
    (div_lt_div_iff₀ hDr hNr).mpr (by exact_mod_cast hu)⟩

/-- Every genuinely forbidden arithmetic residue hits the prescribed
outer prefix set at the matching coarse depth. -/
theorem dyadicDecode_hits_prefix {q n k t : ℕ} (hq : q.Prime) (r : UnitRep q n)
    (β : ℝ) (j : Fin ((2:ℕ)^(coverDepth (Nat.totient (q^(n+1))) β + t)))
    (hbad : (dyadicDecode (n:=n+k) hq j).val.val % q^(n+1) = r.val.val) :
    let d := coverDepth (Nat.totient (q^(n+1))) β
    ((j.val / (2:ℕ)^t : ℕ) : ℤ) ∈ Set.Ico
      (firstCell d (leftEndpoint r)) (beyondCell d (rightEndpoint r)) :=
  bit_prefix_mem_of_residue (t:=t) hq r (dyadicDecode hq j) β hbad
    (dyadicDecode_mem_interval hq j)

#print axioms dyadicDecode_mem_interval
#print axioms dyadicDecode_hits_prefix
end
end PrimeAvoidanceV9
