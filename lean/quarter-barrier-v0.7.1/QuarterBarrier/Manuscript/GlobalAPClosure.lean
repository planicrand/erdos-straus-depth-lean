import QuarterBarrier.Manuscript.CubicClosure
import QuarterBarrier.Manuscript.PrimeDistributionClosure
open scoped BigOperators
open Filter Finset
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Prime-weighted counting in an arithmetic progression with inclusive endpoint. -/
def globalAPTheta (X m r : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q.Prime ∧ q ≡ r [MOD m]), Real.log q

def dyadicAPPrimes (i m r : ℕ) : Finset ℕ :=
  (Finset.Ioc (2^i) (2^(i+1))).filter (fun q => q.Prime ∧ q ≡ r [MOD m])

theorem globalAPTheta_dyadic (i m r : ℕ) :
    globalAPTheta (2^(i+1)) m r =
      globalAPTheta (2^i) m r + ∑ q ∈ dyadicAPPrimes i m r, Real.log q := by
  classical
  unfold globalAPTheta dyadicAPPrimes
  rw [← Finset.sum_union]
  · congr 1
    ext q
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    have : (2^i:ℕ) ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1 ≤ (2:ℕ)^i := Nat.one_le_pow i 2 (by decide)
    constructor
    · rintro ⟨⟨hq1,hq2⟩,hp,hr⟩
      by_cases hqy : q ≤ (2:ℕ)^i
      · exact Or.inl ⟨⟨hq1,hqy⟩,hp,hr⟩
      · exact Or.inr ⟨⟨by omega,hq2⟩,hp,hr⟩
    · rintro (⟨⟨hq1,hq2⟩,hp,hr⟩ | ⟨⟨hq1,hq2⟩,hp,hr⟩)
      · exact ⟨⟨hq1,by omega⟩,hp,hr⟩
      · exact ⟨⟨by omega,hq2⟩,hp,hr⟩
  · rw [Finset.disjoint_left]
    intro q ha hb
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc] at ha hb
    omega

theorem globalAPTheta_nonneg (X m r : ℕ) : 0 ≤ globalAPTheta X m r := by
  unfold globalAPTheta
  exact Finset.sum_nonneg (fun q hq =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1))

private theorem dyadicAP_disjoint (m r : ℕ) :
    Set.PairwiseDisjoint Set.univ (fun i => dyadicAPPrimes i m r) := by
  intro i _ j _ hij
  change Disjoint (dyadicAPPrimes i m r) (dyadicAPPrimes j m r)
  rw [Finset.disjoint_left]
  intro q hqi hqj
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hqi).1
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hqj).1
  rcases lt_or_gt_of_ne hij with hl|hl
  · have hh : 2^(i+1) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hh : 2^(j+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem narrow_ap_lower_from_global {B m r : ℕ} (hB : 2 ≤ B) (hm : 0 < m)
    (hcard : ((7/8:ℝ)-3/4)/(2*Real.log 2) * logB B ≤
      ((dyadicIndices B (3/4) (7/8)).card:ℝ))
    (hmain : ∀ X : ℕ, (B:ℝ)^(3/4:ℝ) ≤ X → (X:ℝ) ≤ (B:ℝ)^(7/8:ℝ) →
      |globalAPTheta X m r - (X:ℝ)/(m.totient:ℝ)| ≤ (X:ℝ)/(4*(m.totient:ℝ))) :
    (1/(128*Real.log 2))/(m.totient:ℝ) ≤ narrowReciprocalAP B m r := by
  classical
  let J := dyadicIndices B (3/4) (7/8)
  let Q : ℕ → Finset ℕ := fun i => dyadicAPPrimes i m r
  let X : ℕ → ℝ := fun i => ((2^(i+1):ℕ):ℝ)
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hQ : ∀ i ∈ J, Q i ⊆ (selected B).filter (fun q => q ≡ r [MOD m]) := by
    intro i hi q hq
    obtain ⟨hq,hp,hcon⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Ioc.mp hq
    obtain ⟨hlo,hhi⟩ := dyadic_index_bounds hB (by norm_num : (0:ℝ)≤7/8) hi
    have hu : (q:ℝ) ≤ (B:ℝ)^(7/8:ℝ) := (by exact_mod_cast hq₂ : (q:ℝ) ≤ (2^(i+1):ℕ)).trans hhi
    have hqB : q ≤ B := by
      have he := hu.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hB1 (show (7/8:ℝ)≤1 by norm_num))
      exact_mod_cast he
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp, hlo.trans (by exact_mod_cast hq₁.le), hu⟩,hcon⟩
  have hX : ∀ i ∈ J, 0 < X i := by intro i _; dsimp [X]; positivity
  have hqX : ∀ i ∈ J, ∀ q ∈ Q i, (q:ℝ) ≤ X i := by
    intro i _ q hq
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    dsimp [X]
    exact_mod_cast h
  have hc : ∀ i ∈ J, (1/8:ℝ)*X i/(m.totient:ℝ) ≤ ∑ q ∈ Q i, Real.log q := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := dyadic_index_bounds hB (by norm_num : (0:ℝ)≤7/8) hi
    have hpow : (2^i:ℕ) ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpR : ((2^i:ℕ):ℝ) ≤ (2^(i+1):ℕ) := by exact_mod_cast hpow
    have h₁ := (abs_le.mp (hmain _ hlo (hpR.trans hhi))).2
    have h₂ := (abs_le.mp (hmain _ (hlo.trans hpR) hhi)).1
    have he := globalAPTheta_dyadic i m r
    change (1/8:ℝ)*((2^(i+1):ℕ):ℝ)/(m.totient:ℝ) ≤ ∑ q ∈ dyadicAPPrimes i m r, Real.log q
    have ha : ((2^(i+1):ℕ):ℝ) = 2*((2^i:ℕ):ℝ) := by rw [pow_succ,Nat.cast_mul]; ring
    rw [ha] at h₂ ⊢
    let t : ℝ := ((2^i:ℕ):ℝ)/(m.totient:ℝ)
    have h₁' : globalAPTheta (2^i) m r - t ≤ t/4 := by
      convert h₁ using 1
      dsimp [t]
      ring
    have h₂' : -(t/2) ≤ globalAPTheta (2^(i+1)) m r - 2*t := by
      convert h₂ using 1 <;> dsimp [t] <;> ring
    calc
      _ = t/4 := by dsimp [t]; ring
      _ ≤ _ := by linarith only [h₁',h₂',he]
  have hd : (↑J : Set ℕ).PairwiseDisjoint Q := fun i _ j _ hij =>
    dyadicAP_disjoint m r (Set.mem_univ i) (Set.mem_univ j) hij
  have h := narrow_reciprocal_ap_lower_from_log_counts (κ:=1/8) hB hm
    (by norm_num) J Q X hcard hd hQ hX hqX hc
  convert h using 1
  ring

private theorem selected_log_lower {B q : ℕ} (hB : 2 ≤ B) (hq : q ∈ selected B) :
    (3/4:ℝ)*logB B ≤ Real.log (q:ℝ) := by
  have hlo := (Finset.mem_filter.mp hq).2.2.1
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have h := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hlo
  rw [Real.log_rpow hB0] at h
  simpa [logB] using h

theorem narrow_ap_upper_from_global {B m r : ℕ} {K : ℝ}
    (hB : 2 ≤ B) (hm : 0 < m) (hK : 0 ≤ K)
    (hmain : ∀ X : ℕ, (B:ℝ)^(3/4:ℝ) ≤ X → X ≤ 2*B →
        globalAPTheta X m r ≤ K*(X:ℝ)/(m.totient:ℝ)) :
    narrowReciprocalAP B m r ≤ (16*K/Real.log 2)/(m.totient:ℝ) := by
  classical
  let J := Finset.range (Nat.log 2 B + 1)
  let S := (selected B).filter (fun q => q ≡ r [MOD m])
  let F := fun i => S.filter (fun q => Nat.log 2 q = i)
  let w := fun q : ℕ => ((q-1:ℕ):ℝ)⁻¹
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog2 : 0 < Real.log 2 := by positivity
  have hmφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hcover : S = J.biUnion F := by
    ext q
    constructor
    · intro hq
      have hqB := selected_le (Finset.mem_filter.mp hq).1
      have hlog := Nat.log_mono_right (b:=2) hqB
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
    · intro hq
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hi).1
  have hdisj : (↑J : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro q hqi hqj
    exact hij ((Finset.mem_filter.mp hqi).2.symm.trans (Finset.mem_filter.mp hqj).2)
  have hlocal (i : ℕ) (hi : i ∈ J) :
      ∑ q ∈ F i, w q ≤ (16/3:ℝ)*K/((m.totient:ℝ)*logB B) := by
    by_cases hne : (F i).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
      positivity
    obtain ⟨q₀,hq₀⟩ := hne
    have hq₀sel := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀).1).1
    have hq₀log := (Finset.mem_filter.mp hq₀).2
    let X := (2:ℕ)^(i+1)
    have hq₀lt : q₀ < X := by
      dsimp [X]
      rw [← hq₀log]
      exact Nat.lt_pow_succ_log_self (b:=2) (by decide) q₀
    have hlow : (B:ℝ)^(3/4:ℝ) ≤ X :=
      (Finset.mem_filter.mp hq₀sel).2.2.1.trans (by exact_mod_cast hq₀lt.le)
    have hXB : X ≤ 2*B := by
      have h := Nat.pow_log_le_self 2 (show B ≠ 0 by omega)
      have hi' : i ≤ Nat.log 2 B := by simpa [J, Nat.lt_succ_iff] using hi
      have h' := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi').trans h
      simpa [X,pow_succ,mul_comm 2] using Nat.mul_le_mul_left 2 h'
    have hsub : F i ⊆ (Finset.Icc 1 X).filter (fun q => q.Prime ∧ q ≡ r [MOD m]) := by
      intro q hq
      obtain ⟨hqS,hlog⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqsel,hr⟩ := Finset.mem_filter.mp hqS
      have hqhi : q < X := by
        dsimp [X]
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (b:=2) (by decide) q
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(selected_prime hqsel).pos,hqhi.le⟩,selected_prime hqsel,hr⟩
    have hX : 0 < (X:ℝ) := by dsimp [X]; positivity
    have hfactor : 0 ≤ (16/3:ℝ)/((X:ℝ)*logB B) := by positivity
    calc
      _ ≤ ∑ q ∈ F i, ((16/3:ℝ)/((X:ℝ)*logB B))*Real.log q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqS,hlog⟩ := Finset.mem_filter.mp hq
        have hqsel := (Finset.mem_filter.mp hqS).1
        have hq2 := (selected_prime hqsel).two_le
        have hr₁ : (X:ℝ) ≤ 2*(q:ℝ) := by
          have h := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
          rw [hlog] at h
          dsimp [X]
          rw [pow_succ,mul_comm]
          exact_mod_cast Nat.mul_le_mul_left 2 h
        have hr₂ : (q:ℝ) ≤ 2*((q-1:ℕ):ℝ) := by
          exact_mod_cast (show q ≤ 2*(q-1) by omega)
        have hqL := selected_log_lower hB hqsel
        have hd : 0 < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
        dsimp [w]
        rw [inv_eq_one_div, div_mul_eq_mul_div]
        apply (div_le_div_iff₀ hd (mul_pos hX hL)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hr₁ hL.le,
          mul_le_mul_of_nonneg_right hr₂ hL.le, mul_le_mul_of_nonneg_left hqL hd.le]
      _ = ((16/3:ℝ)/((X:ℝ)*logB B)) * ∑ q ∈ F i,Real.log q := by rw [Finset.mul_sum]
      _ ≤ ((16/3:ℝ)/((X:ℝ)*logB B)) * globalAPTheta X m r := by
        apply mul_le_mul_of_nonneg_left _ hfactor
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1))
      _ ≤ ((16/3:ℝ)/((X:ℝ)*logB B)) * (K*(X:ℝ)/(m.totient:ℝ)) :=
        mul_le_mul_of_nonneg_left (hmain X hlow hXB) hfactor
      _ = _ := by field_simp [hX.ne',hL.ne',hmφ.ne']
  have hJ : (J.card:ℝ) ≤ 3*logB B/Real.log 2 := by
    have h := Nat.pow_log_le_self 2 (show B ≠ 0 by omega)
    have hc : (2:ℝ)^(Nat.log 2 B) ≤ B := by exact_mod_cast h
    have hl := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at hl
    change (Nat.log 2 B:ℝ)*Real.log 2 ≤ logB B at hl
    have h2L : Real.log 2 ≤ logB B :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hB)
    simp only [J,Finset.card_range,Nat.cast_add,Nat.cast_one]
    apply (le_div_iff₀ hlog2).mpr
    linarith
  change ∑ q ∈ S, w q ≤ _
  rw [hcover,Finset.sum_biUnion hdisj]
  calc
    _ ≤ ∑ _i ∈ J, (16/3:ℝ)*K/((m.totient:ℝ)*logB B) :=
      Finset.sum_le_sum hlocal
    _ = (J.card:ℝ) * ((16/3:ℝ)*K/((m.totient:ℝ)*logB B)) := by simp [nsmul_eq_mul]
    _ ≤ (3*logB B/Real.log 2) * ((16/3:ℝ)*K/((m.totient:ℝ)*logB B)) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by field_simp [hlog2.ne',hL.ne',hmφ.ne']

#print axioms narrow_ap_lower_from_global
#print axioms narrow_ap_upper_from_global
end
end QuarterBarrier.Manuscript
