import QuarterBarrier.Manuscript.TotientUpperClosure
import QuarterBarrier.Manuscript.NarrowInputClosure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem upper_dyadic_unique {i j n : ℕ}
    (hi : n ∈ Finset.Ico (2^i) (2^i + 2^i)) (hj : n ∈ Finset.Ico (2^j) (2^j + 2^j)) :
    i = j := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  rcases lt_trichotomy i j with h | h | h
  · have he := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ,Nat.mul_two] at he
    omega
  · exact h
  · have he := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ,Nat.mul_two] at he
    omega

private def upperBox (z : ℕ) (i : (ℕ × ℕ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (primitiveLatticePairs (2^i.1.1) (2^i.1.2) i.2 z).map
    ⟨fun p : ℕ × ℕ => (p.1,p.2,i.2),fun _ _ h => Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ => p.1) h)
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h)⟩

private theorem upperBox_axes (z : ℕ) (i : (ℕ × ℕ) × ℕ) (v : ℕ × ℕ × ℕ)
    (hv : v ∈ upperBox z i) :
    v.1 ∈ Finset.Ico (2^i.1.1) (2^i.1.1+2^i.1.1) ∧
    v.2.1 ∈ Finset.Ico (2^i.1.2) (2^i.1.2+2^i.1.2) ∧ v.2.2 = i.2 := by
  unfold upperBox at hv
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hv
  have hbox := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  exact ⟨hbox.1,hbox.2,rfl⟩

/-- The full elementary cubic upper lattice sum, using an exact dyadic
cover of all admissible rows and the uniform residue-weight bound of v0.8. -/
theorem narrow_lattice_totient_upper {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
       (∑ v ∈ narrowLattice δ B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹) ≤ C*(logB B)^3 := by
  let C := 4*(Real.exp 1)^2*(1+1/(Real.log 2))^2*(1+δ/10)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [primitive_rectangle_totient_eventually hδ,
    eventually_ge_atTop (840:ℕ)] with B hrect hB z hz
  have hB2 : 2 ≤ B := by omega
  have hB1 : (1:ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hB0 : (0:ℝ) < B := by linarith
  have hL : 1 ≤ logB B := (Real.le_log_iff_exp_le hB0).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ B)))
  let N := ⌊(B:ℝ)^(δ/10)⌋₊
  let L := Finset.range (Nat.log 2 B+1)
  let J := L.filter fun i => (B:ℝ)^(δ/2) ≤ (2:ℝ)*((2^i:ℕ):ℝ)
  let S := Finset.Icc 1 N
  let I := (J ×ˢ J) ×ˢ S
  let F := upperBox z
  let w := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
  have hpow (a : ℕ) (ha : 0 < a) :
      a ∈ Finset.Ico (2^Nat.log 2 a) (2^Nat.log 2 a+2^Nat.log 2 a) := by
    refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 ha.ne',?_⟩
    have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    rw [Nat.succ_eq_add_one,pow_succ,Nat.mul_two] at hk
    exact hk
  have hJ (a : ℕ) (ha : 0 < a) (haB : a ≤ B) (haL : (B:ℝ)^(δ/2) ≤ a) :
      Nat.log 2 a ∈ J := by
    have hi := (Finset.mem_Ico.mp (hpow a ha)).2
    have hia : (a:ℝ) ≤ (2:ℝ)*((2^Nat.log 2 a:ℕ):ℝ) := by
      have ht : a ≤ 2*(2^Nat.log 2 a) := by omega
      exact_mod_cast ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right haB)),haL.trans hia⟩
  have hsub : narrowLattice δ B z ⊆ I.biUnion F := by
    rintro ⟨a,t,s⟩ hv
    obtain ⟨hbox,hs,_,ha,ht,hat,hcon⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha₀,haB⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hbox).1
    obtain ⟨ht₀,htB⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).1
    have hs₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2).1
    let i := ((Nat.log 2 a,Nat.log 2 t),s)
    have hi : i ∈ I := Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hJ a ha₀ haB ha.1,hJ t ht₀ htB ht.1⟩,Finset.mem_Icc.mpr ⟨hs₀,Nat.le_floor hs⟩⟩
    have hts : s.Coprime t := by
      apply Nat.coprime_of_dvd
      intro p hp hps hpt
      have hpa : p ∣ a := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpt z)).mpr (hps.trans hcon)
      exact (hp.coprime_iff_not_dvd.mp (hat.coprime_dvd_left hpa)) hpt
    refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_map.mpr ⟨(a,t),?_,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpow a ha₀,hpow t ht₀⟩,hts,hcon,one_dvd _,one_dvd _⟩,hat⟩
  have hdis : (↑I : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨ha,ht,hs⟩ := upperBox_axes z i v hvi
    obtain ⟨ha',ht',hs'⟩ := upperBox_axes z j v hvj
    exact hij (Prod.ext (Prod.ext (upper_dyadic_unique ha ha') (upper_dyadic_unique ht ht')) (hs.symm.trans hs'))
  have hAx (i : ℕ) (hi : i ∈ J) : (2:ℕ)^i ≤ B := by
    have h₁ := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have h₂ : i ≤ Nat.log 2 B := by omega
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h₂).trans (Nat.pow_log_le_self 2 (by omega))
  have hnum (i : (ℕ × ℕ) × ℕ) (hi : i ∈ I) :
      (∑ v ∈ F i,w v) ≤ 4*(Real.exp 1)^2/(i.2:ℝ) := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hiA,hiT⟩ := Finset.mem_product.mp hi₁
    obtain ⟨hs₀,hsN⟩ := Finset.mem_Icc.mp hi₂
    have hsB : (i.2:ℝ) ≤ (B:ℝ)^(δ/10) :=
      (by exact_mod_cast hsN : (i.2:ℝ) ≤ (N:ℝ)).trans (Nat.floor_le (by positivity))
    have hsB' : (i.2:ℝ) ≤ B := hsB.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1.le (show δ/10 ≤ (1:ℝ) by linarith))
    have hsmall (q : ℕ) (hq : q ∈ selected B) : i.2 < q := by
      have he := hsB.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hB1 (by linarith : δ/10 < (3/4:ℝ)))
      exact_mod_cast (he.trans_le (Finset.mem_filter.mp hq).2.2.1)
    have hcop := hz.coprime_dvd_right (small_dvd_outside hs₀ (by exact_mod_cast hsB') hsmall)
    unfold F upperBox
    rw [Finset.sum_map]
    exact hrect _ _ _ _ (by positivity) (by positivity) hs₀ (hAx _ hiA) (hAx _ hiT)
      hcop hsB (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiT).2
  have hcard : (J.card:ℝ) ≤ (1+1/(Real.log 2))*logB B := by
    have hJL : J ⊆ L := by intro i hi; exact (Finset.mem_filter.mp hi).1
    have hj := Finset.card_le_card hJL
    have hcr : (J.card:ℝ) ≤ (Nat.log 2 B:ℝ)+1 := by
      exact_mod_cast (by simpa [L] using hj : J.card ≤ Nat.log 2 B+1)
    have hlo := Real.natLog_le_logb B 2
    rw [Real.logb] at hlo
    have hh : logB B/Real.log 2 + 1 ≤ (1+1/(Real.log 2))*logB B := by
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]; linarith
    exact hcr.trans ((add_le_add hlo (le_refl _)).trans hh)
  have hN₀ : 1 ≤ (B:ℝ)^(δ/10) := Real.one_le_rpow hB1.le (by positivity)
  have hNs : (∑ s ∈ S,(s:ℝ)⁻¹) ≤ (1+δ/10)*logB B := by
    have hh := harmonic_floor_le_one_add_log _ hN₀
    rw [Real.log_rpow hB0] at hh
    change (∑ s ∈ Finset.Icc 1 N,(s:ℝ)⁻¹) ≤ _
    rw [← harmonic_eq_sum_Icc_real]
    exact hh.trans (by dsimp [logB] at hL ⊢; linarith)
  calc
    _ ≤ ∑ v ∈ I.biUnion F,w v := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro v _ _; dsimp [w]; positivity)
    _ = ∑ i ∈ I,∑ v ∈ F i,w v := Finset.sum_biUnion hdis
    _ ≤ ∑ i ∈ I, 4*(Real.exp 1)^2/(i.2:ℝ) := Finset.sum_le_sum hnum
    _ = (J.card:ℝ)^2 * (4*(Real.exp 1)^2*(∑ s ∈ S,(s:ℝ)⁻¹)) := by
      unfold I
      rw [Finset.sum_product]
      simp only [div_eq_mul_inv,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul,pow_two]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ J.card) hcard 2)
        (mul_le_mul_of_nonneg_left hNs (by positivity : 0 ≤ 4*(Real.exp 1)^2))
        (by positivity) (by positivity)
      exact hh.trans_eq (by dsimp [C]; ring)

#print axioms narrow_lattice_totient_upper
end
end QuarterBarrier.Manuscript
