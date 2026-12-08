import WeightedCRT.DirectSwitchingCertificate

/-! Direct nonuniform switching theorem, without parity substitution or LMN.
The proof sums all finite decoded support sets, not just one encoder fiber.
It has no assumed encoder, decoder, roundtrip, or probability bound. -/
namespace WeightedCRT.DirectSwitching
open scoped BigOperators
open SwitchingLemma
noncomputable section
set_option maxHeartbeats 2000000
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def coverAt {n : ℕ} (F : DNF n) (t k : ℕ) (s : R n) : Finset (R n) :=
  ((codes F k s).filter (fun U => t ≤ U.card ∧ ∀ i ∈ U, s i ≠ none)).image (fun U => clear U s)

theorem tilt_eq {n : ℕ} (p : Fin n → ℝ) (U : S n) :
    tiltWeight p U = (2:ℝ)^U.card * ∏ i ∈ U, odds (p i) := by
  unfold tiltWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem clear_mass_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100)
    (s : R n) (U : S n) (t : ℕ) (ht : t ≤ U.card) (hfixed : ∀ i ∈ U, s i ≠ none) :
    (2:ℝ)^t * restrictionMass p (clear U s) ≤ restrictionMass p s * tiltWeight p U := by
  have h := restrictionMass_fix p (fun i => by linarith [(hp i).2]) (clear U s) s U (by
    intro i hi
    refine ⟨by simp [clear,hi],?_⟩
    cases he : s i with
    | none => exact ((hfixed i hi) he).elim
    | some b => exact ⟨b,rfl⟩) (by intro i hi; simp [clear,hi])
  rw [h,tilt_eq]
  have hmass := restrictionMass_nonneg p (fun i => (hp i).1) (fun i => by linarith [(hp i).2]) s
  have hprod : 0 ≤ ∏ i ∈ U, odds (p i) := Finset.prod_nonneg (fun i _ => odds_nonneg (hp i).1 (by linarith [(hp i).2]))
  calc
    _ = (2:ℝ)^t * (restrictionMass p s * ∏ i ∈ U, odds (p i)) := rfl
    _ ≤ (2:ℝ)^U.card * (restrictionMass p s * ∏ i ∈ U, odds (p i)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (mul_nonneg hmass hprod)
    _ = _ := by ring

theorem coverAt_mass {n : ℕ} (F : DNF n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100)
    (hwidth : ∀ C ∈ F.terms, (∑ i ∈ termVars C, p i) ≤ 1/100)
    (t k : ℕ) (s : R n) :
    (∑ r ∈ coverAt F t k s, (2:ℝ)^t * restrictionMass p r) ≤ restrictionMass p s * (1/2:ℝ)^k := by
  let mass := fun r : R n => (2:ℝ)^t * restrictionMass p r
  let A := (codes F k s).filter (fun U => t ≤ U.card ∧ ∀ i ∈ U, s i ≠ none)
  have hm (r : R n) : 0 ≤ restrictionMass p r := restrictionMass_nonneg p (fun i => (hp i).1) (fun i => by linarith [(hp i).2]) r
  have hm' (r : R n) : 0 ≤ mass r := mul_nonneg (by positivity) (hm r)
  change (∑ r ∈ A.image (fun U => clear U s), mass r) ≤ _
  calc
    _ ≤ ∑ U ∈ A, mass (clear U s) := sum_image_le' _ _ _ hm'
    _ ≤ ∑ U ∈ A, restrictionMass p s * tiltWeight p U := by
      apply Finset.sum_le_sum
      intro U hU
      have h := (Finset.mem_filter.mp hU).2
      exact clear_mass_le p hp s U t h.1 h.2
    _ = restrictionMass p s * ∑ U ∈ A, tiltWeight p U := by rw [Finset.mul_sum]
    _ ≤ restrictionMass p s * (1/2:ℝ)^k := by
      exact mul_le_mul_of_nonneg_left ((sum_filter_le' _ _ _ (tilt_nonneg p hp)).trans (codes_mass F p hp hwidth k s)) (hm s)

def covered {n : ℕ} (F : DNF n) (t : ℕ) : Finset (R n) :=
  (Finset.univ : Finset (R n)).biUnion fun s =>
    (Finset.range n).biUnion fun j => coverAt F t (j+1) s

theorem codes_zero_eq {n : ℕ} (F : DNF n) (s : R n) (U : S n)
    (h : U ∈ codes F 0 s) : U = ∅ := by simpa [codes] using h

theorem bad_mem_covered {n : ℕ} (F : DNF n)
    (hnd : ∀ C ∈ F.terms, ∀ a ∈ C, ∀ b ∈ C, a.var=b.var → a=b)
    (t : ℕ) (ht : 0 < t) (r : R n) (hbad : t ≤ dtDepth (restrictFn F.eval r)) :
    r ∈ covered F t := by
  obtain ⟨s,U,k,hU,hcode,hk,hd⟩ := canonical_certificate F hnd r
  have hcard : t ≤ U.card := hbad.trans ((canonicalDTree_depth_ge F r).trans hd)
  have hkpos : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    subst k
    have hu := codes_zero_eq F s U hcode
    simp [hu] at hcard
    omega
  have hkN : k ≤ n := hk.trans (by simpa using Finset.card_le_univ U)
  have hmem : r ∈ coverAt F t k s := by
    apply Finset.mem_image.mpr
    exact ⟨U,Finset.mem_filter.mpr ⟨hcode,hcard,fun i hi => (hU.1 i hi).2⟩,hU.clear_eq⟩
  unfold covered
  apply Finset.mem_biUnion.mpr
  refine ⟨s,Finset.mem_univ _,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨k-1,Finset.mem_range.mpr (by omega),?_⟩
  simpa only [show k-1+1=k by omega] using hmem

/-- Direct switching theorem for heterogeneous Bernoulli restrictions.
The all-zero and empty-variable cases are included. The distinct-literal
hypothesis ensures consistency of satisfying directions; literal Nodup is
not required by this set-based proof. -/
theorem weighted_switching {n : ℕ} (F : DNF n) (p : Fin n → ℝ) (t : ℕ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100)
    (hwidth : ∀ C ∈ F.terms, (∑ i ∈ termVars C, p i) ≤ 1/100)
    (hnd : ∀ C ∈ F.terms, ∀ a ∈ C, ∀ b ∈ C, a.var=b.var → a=b) :
    (∑ r ∈ (Finset.univ : Finset (R n)).filter
      (fun r => t ≤ dtDepth (restrictFn F.eval r)), restrictionMass p r) ≤ (1/2:ℝ)^t := by
  let bad := (Finset.univ : Finset (R n)).filter (fun r => t ≤ dtDepth (restrictFn F.eval r))
  have hm (r : R n) : 0 ≤ restrictionMass p r := restrictionMass_nonneg p (fun i => (hp i).1) (fun i => by linarith [(hp i).2]) r
  change (∑ r ∈ bad, restrictionMass p r) ≤ _
  by_cases ht : t = 0
  · calc
      _ ≤ ∑ r : R n, restrictionMass p r := sum_filter_le' _ _ _ hm
      _ = _ := by rw [restrictionMass_total,ht,pow_zero]
  have ht' : 0 < t := Nat.pos_of_ne_zero ht
  let mass := fun r : R n => (2:ℝ)^t * restrictionMass p r
  have hmass (r : R n) : 0 ≤ mass r := mul_nonneg (by positivity) (hm r)
  have hsub : bad ⊆ covered F t := by
    intro r hr
    exact bad_mem_covered F hnd t ht' r (Finset.mem_filter.mp hr).2
  have h : (2:ℝ)^t * (∑ r ∈ bad, restrictionMass p r) ≤ 1 := by
    rw [Finset.mul_sum]
    change (∑ r ∈ bad, mass r) ≤ 1
    calc
      _ ≤ ∑ r ∈ covered F t, mass r := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hmass r)
      _ ≤ ∑ s : R n, ∑ r ∈ (Finset.range n).biUnion (fun j => coverAt F t (j+1) s), mass r :=
        sum_biUnion_le' _ _ _ hmass
      _ ≤ ∑ s : R n, ∑ j ∈ Finset.range n, ∑ r ∈ coverAt F t (j+1) s, mass r :=
        Finset.sum_le_sum (fun s _ => sum_biUnion_le' _ _ _ hmass)
      _ ≤ ∑ s : R n, ∑ j ∈ Finset.range n, restrictionMass p s * (1/2:ℝ)^(j+1) :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun j _ => coverAt_mass F p hp hwidth t (j+1) s))
      _ ≤ ∑ s : R n, restrictionMass p s := by
        apply Finset.sum_le_sum
        intro s hs
        rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left (geometric_half_sum n) (hm s)
      _ = 1 := restrictionMass_total p
  calc
    _ ≤ 1/(2:ℝ)^t := (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
    _ = _ := by rw [div_pow,one_pow]

end
end WeightedCRT.DirectSwitching
