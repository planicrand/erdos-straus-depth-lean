import QuarterBarrier.V06WaveRough

/-! # Exceptional CRT moments by splitting the unit translations into sign fibers -/

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

namespace WaveCRT

private lemma unit_mod {a M : ℕ} (h : a.Coprime M) : (a % M).Coprime M :=
  (Nat.mod_modEq a M).gcd_eq.trans h

private lemma unit_change {a b M : ℕ} (hab : a ≡ b [MOD M]) (h : b.Coprime M) :
    a.Coprime M := hab.gcd_eq.trans h

private lemma prime_nz {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p) : (a:ZMod p) ≠ 0 :=
  fun he => (hp.coprime_iff_not_dvd.mp ha.symm) ((ZMod.natCast_eq_zero_iff _ _).mp he)

private lemma square_of_like {p a b : ℕ} (hp : p.Prime) (ha : a.Coprime p) (hb : b.Coprime p)
    (hs : IsSquare (a:ZMod p) ↔ IsSquare (b:ZMod p)) : IsSquare ((a*b : ℕ):ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : IsSquare (a:ZMod p)
  · rw [Nat.cast_mul]; exact h.mul (hs.mp h)
  apply (legendreSym.eq_one_iff' p (prime_nz hp (ha.mul_left hb))).mp
  rw [Nat.cast_mul, legendreSym.mul, (legendreSym.eq_neg_one_iff' p).mpr h,
    (legendreSym.eq_neg_one_iff' p).mpr (mt hs.mpr h)]
  norm_num

private lemma square_witness {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p)
    (hs : IsSquare (a:ZMod p)) : ∃ u : ℕ, u.Coprime p ∧ a ≡ u^2 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hs
  have hn : r ≠ 0 := fun he => prime_nz hp ha (by rw [hr, he, zero_mul])
  refine ⟨r.val, Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_),
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · intro hd
    exact hn (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd)
  · rw [Nat.cast_pow,ZMod.natCast_zmod_val,pow_two,hr]

/-- Lift an arbitrary unit modulo d to a unit modulo M while setting every
coordinate outside the support of d equal to 1 modulo its prime. -/
private lemma lifts {d M : ℕ} (hM : M ≠ 0) :
    ∃ L : ℕ → ℕ, (∀ u, L u ≡ u [MOD d]) ∧
      (∀ u, d.Coprime u → (L u).Coprime M) ∧
      (∀ u p, p.Prime → p ∣ M → ¬p ∣ d → L u ≡ 1 [MOD p]) := by
  let T := M.primeFactors.filter (fun p => ¬p ∣ d)
  let N := ∏ p ∈ T, p
  have hN : d.Coprime N := Nat.Coprime.prod_right fun p hp =>
    ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
      (Finset.mem_filter.mp hp).2).symm
  let L := fun u => (Nat.chineseRemainder hN u 1).val
  have hd (u : ℕ) : L u ≡ u [MOD d] := (Nat.chineseRemainder hN u 1).property.1
  have hout : ∀ u p, p.Prime → p ∣ M → ¬p ∣ d → L u ≡ 1 [MOD p] := by
    intro u p hp hpm hpd
    have hpt : p ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpm,hM⟩,hpd⟩
    exact Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hpt)
      (Nat.chineseRemainder hN u 1).property.2
  refine ⟨L,hd,?_,hout⟩
  intro u hu
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpm
  by_cases hpd : p ∣ d
  · exact hp.coprime_iff_not_dvd.mp ((unit_change (hd u) hu.symm).of_dvd_right hpd).symm
  · exact hp.coprime_iff_not_dvd.mp (unit_change (hout u p hp hpm hpd)
      (Nat.coprime_one_left _)).symm

private def tag (d a : ℕ) : Fin 840 × (↥d.primeFactors → Bool) :=
  (⟨a%840,Nat.mod_lt _ (by decide)⟩,fun p => decide (IsSquare (a:ZMod p.val)))

private def adjust (v : ℕ) := v * (v^(Nat.totient 840 - 1))^2

private lemma adjust_unit {v M : ℕ} (h : v.Coprime M) : (adjust v).Coprime M :=
  h.mul_left ((h.pow_left _).pow_left _)

private lemma adjust_one {v : ℕ} (h : v.Coprime 840) : v*adjust v ≡ 1 [MOD 840] := by
  have he : 1 ≤ Nat.totient 840 := Nat.totient_pos.mpr (by decide)
  have hpow : v*(v^(Nat.totient 840-1)) = v^Nat.totient 840 := by
    rw [← pow_succ',Nat.sub_add_cancel he]
  have hp := (Nat.ModEq.pow_totient h).pow 2
  rw [one_pow,←hpow] at hp
  convert hp using 1
  unfold adjust
  ring

private lemma translate {y d M a b z : ℕ} (hd : d ≠ 0) (hM : M ≠ 0) (h840 : 840 ∣ M)
    (hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M)
    (ha : a.Coprime M) (hb : b.Coprime M)
    (hout : ∀ p : ℕ, p.Prime → p ∣ M → ¬p ∣ d → a ≡ 1 [MOD p] ∧ b ≡ 1 [MOD p])
    (ht : tag d a = tag d b) (hz : z ∈ fixedSquareClasses M y) :
    (z * (a * adjust b)) % M ∈ fixedSquareClasses M y := by
  obtain ⟨_,hzM,hz8,hzs⟩ := Finset.mem_filter.mp hz
  have hc := unit_mod (hzM.mul_left (ha.mul_left (adjust_unit hb)))
  have hmod := Nat.mod_modEq (z * (a * adjust b)) M
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hM)),hc,?_,?_⟩
  · have h1 : z ≡ 1 [MOD 840] := hz8
    have h2 : a ≡ b [MOD 840] :=
      congrArg (fun w : Fin 840 × (↥d.primeFactors → Bool) => w.1.val) ht
    have h3 := (h2.mul_right (adjust b)).trans (adjust_one (hb.of_dvd_right h840))
    have he := (hmod.of_dvd h840).trans (h1.mul h3)
    exact he
  · intro p hp hodd hle
    have hpm := hpr p hp hle
    obtain ⟨r,_,hr⟩ := hzs p hp hodd hle
    have hsq : IsSquare (a:ZMod p) ↔ IsSquare (b:ZMod p) := by
      by_cases hpd : p ∣ d
      · let q : ↥d.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩⟩
        have he := congrArg (fun w : Fin 840 × (↥d.primeFactors → Bool) => w.2 q) ht
        simpa [tag,q] using he
      · obtain ⟨hu,hv⟩ := hout p hp hpm hpd
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu.trans hv.symm)]
    have hs := square_of_like hp (ha.of_dvd_right hpm) (hb.of_dvd_right hpm) hsq
    apply square_witness hp (hc.of_dvd_right hpm)
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hpm)]
    rw [adjust,←mul_assoc a b, Nat.cast_mul, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr,
      Nat.cast_mul (a*b), Nat.cast_pow, Nat.cast_pow]
    exact (IsSquare.sq _).mul (hs.mul (IsSquare.sq _))

private lemma count_tags {β : Type} [Fintype β] [DecidableEq β] (g : ℕ → β) (U : Finset ℕ) (A B : ℕ)
    (hf : ∀ t, A * (U.filter (fun u => g u = t)).card ≤ B) :
    A * U.card ≤ Fintype.card β * B := by
  have hmap : Set.MapsTo g (↑U) ↑(Finset.univ : Finset β) := fun u _ => Finset.mem_univ (g u)
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hf t)).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- For every subset of one residue class modulo d, prove the exact probability
bound by packing its translates into the fixed square classes. -/
theorem one_class_bound {y d M : ℕ} (hM : M ≠ 0) (h840 : 840 ∣ M)
    (hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M) (hdM : d ∣ M)
    (A : Finset ℕ) (hA : A ⊆ fixedSquareClasses M y)
    (hclass : ∀ z ∈ A, ∀ z' ∈ A, z ≡ z' [MOD d]) :
    A.card * d.totient ≤ (840 * 2^omega d) * (fixedSquareClasses M y).card := by
  let S := fixedSquareClasses M y
  let U := (Finset.range d).filter (fun u => d.Coprime u)
  obtain ⟨L,hl,hu,ho⟩ := lifts (d := d) hM
  let g := fun u => tag d (L u)
  have ht : Fintype.card (Fin 840 × (↥d.primeFactors → Bool)) = 840 * 2^omega d := by simp [omega]
  have hp : ∀ v ∈ U, (L v).Coprime M := fun v hv => hu v (Finset.mem_filter.mp hv).2
  have hfiber (t : Fin 840 × (↥d.primeFactors → Bool)) :
      A.card * (U.filter (fun u => g u = t)).card ≤ S.card := by
    let V := U.filter (fun u => g u = t)
    rcases V.eq_empty_or_nonempty with h|⟨v,hv⟩
    · change A.card * V.card ≤ S.card
      simp [h]
    let b := L v
    have hb : b.Coprime M := hp v (Finset.mem_filter.mp hv).1
    let f := fun zu : ℕ × ℕ => zu.1 * (L zu.2 * adjust b) % M
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨z,u⟩ hzu
      obtain ⟨hz,hu'⟩ := Finset.mem_product.mp hzu
      exact translate (ne_zero_of_dvd_ne_zero hM hdM) hM h840 hpr (hp u (Finset.mem_filter.mp hu').1)
        hb (fun p hpp hpm hpd => ⟨ho u p hpp hpm hpd, ho v p hpp hpm hpd⟩)
        ((Finset.mem_filter.mp hu').2.trans (Finset.mem_filter.mp hv).2.symm) (hA hz)
    · rintro ⟨z,u⟩ hzu ⟨z',u'⟩ hzu' he
      obtain ⟨hz,hu'⟩ := Finset.mem_product.mp hzu
      obtain ⟨hz',hu''⟩ := Finset.mem_product.mp hzu'
      have e : z * (L u * adjust b) ≡ z' * (L u' * adjust b) [MOD M] := he
      have hzM := (Finset.mem_filter.mp (hA hz)).2.1
      have hzz := hclass z hz z' hz'
      have e' := (e.of_dvd hdM).trans (hzz.symm.mul_right (L u' * adjust b))
      have e₂ := Nat.ModEq.cancel_left_of_coprime (hzM.of_dvd_right hdM).symm e'
      have e₃ := Nat.ModEq.cancel_right_of_coprime ((adjust_unit hb).of_dvd_right hdM).symm e₂
      have eu := ((hl u).symm.trans (e₃.trans (hl u'))).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu'').1).1)
      subst u'
      have ez := Nat.ModEq.cancel_right_of_coprime
        ((hp u (Finset.mem_filter.mp hu').1).mul_left (adjust_unit hb)).symm e
      exact Prod.ext (ez.eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp (hA hz)).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (hA hz')).1)) rfl
  have h := count_tags g U A.card S.card hfiber
  change A.card * U.card ≤ 840 * 2^omega d * S.card
  change Fintype.card (Fin 840 × (↥d.primeFactors → Bool)) = _ at ht
  rw [← ht]
  exact h

#print axioms one_class_bound

private lemma avg_one_class {y d M : ℕ} (hM : M ≠ 0) (h840 : 840 ∣ M)
    (hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M) (hdM : d ∣ M)
    (A : Finset ℕ) (hA : A ⊆ fixedSquareClasses M y)
    (hclass : ∀ z ∈ A, ∀ z' ∈ A, z ≡ z' [MOD d]) :
    (A.card : ℝ) / (fixedSquareClasses M y).card ≤ kernel d := by
  have ht : 0 < (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hM hdM))
  unfold kernel
  by_cases hs : (fixedSquareClasses M y).card = 0
  · rw [hs,Nat.cast_zero,div_zero]
    positivity
  rw [div_le_div_iff₀ (by positivity) ht]
  exact_mod_cast one_class_bound hM h840 hpr hdM A hA hclass

attribute [local instance 2000] Fintype.decidableForallFintype
private lemma tuple_bound {y M j : ℕ} (hM : M ≠ 0) (h840 : 840 ∣ M)
    (hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M)
    (f b : Fin j → ℕ) (w : Fin j → ℝ)
    (hd : ∀ i, f i ∣ M) (hw : ∀ i, 0 ≤ w i) :
    (∑ z ∈ fixedSquareClasses M y, ∏ i, if b i ≡ z [MOD f i] then w i else 0) /
      (fixedSquareClasses M y).card ≤
    ∑ d ∈ M.divisors, kernel d * ∏ i, if f i ∣ d then w i else 0 := by
  let D := Finset.univ.lcm f
  let S := fixedSquareClasses M y
  let A := S.filter (fun z => ∀ i, b i ≡ z [MOD f i])
  have hDM : D ∣ M := Finset.lcm_dvd (fun i _ => hd i)
  have hc : ∀ z ∈ A, ∀ z' ∈ A, z ≡ z' [MOD D] := by
    intro z hz z' hz'
    have hf (i : Fin j) := ((Finset.mem_filter.mp hz).2 i).symm.trans
      ((Finset.mem_filter.mp hz').2 i)
    rcases le_total z z' with h|h
    · exact (Nat.modEq_iff_dvd' h).mpr (Finset.lcm_dvd fun i _ => (hf i).dvd')
    · exact ((Nat.modEq_iff_dvd' h).mpr (Finset.lcm_dvd fun i _ => (hf i).symm.dvd')).symm
  have ha := avg_one_class hM h840 hpr hDM A (Finset.filter_subset _ _) hc
  have hp : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun i _ => hw i
  simp only [Fintype.prod_ite_zero]
  calc
    _ = A.card / (S.card:ℝ) * ∏ i, w i := by
      rw [← Finset.sum_filter (fun z => ∀ i, b i ≡ z [MOD f i]) (fun _ => ∏ i, w i), Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
    _ ≤ kernel D * ∏ i, w i := mul_le_mul_of_nonneg_right ha hp
    _ = kernel D * (if ∀ i, f i ∣ D then ∏ i, w i else 0) := by
      rw [ite_eq_left (show ∀ i, f i ∣ D from fun i => Finset.dvd_lcm (Finset.mem_univ i))]
    _ ≤ _ := by
      refine Finset.single_le_sum (f := fun d => kernel d * (if ∀ i, f i ∣ d then ∏ i, w i else 0)) ?_ (Nat.mem_divisors.mpr ⟨hDM,hM⟩)
      intro d _
      exact mul_nonneg (by unfold kernel; positivity) (by split_ifs <;> positivity)

/-- Arbitrary weighted finite families of residue constraints, every integer moment. -/
theorem mixed_moment {α : Type} {y M : ℕ} (hM : M ≠ 0) (h840 : 840 ∣ M)
    (hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M)
    (I : Finset α) (f b : α → ℕ) (w : α → ℝ)
    (hd : ∀ i ∈ I, f i ∣ M) (hw : ∀ i ∈ I, 0 ≤ w i) (j : ℕ) :
    finiteAvg (fixedSquareClasses M y) (fun z =>
      (∑ i ∈ I, if b i ≡ z [MOD f i] then w i else 0)^j) ≤
    ∑ d ∈ M.divisors, kernel d * (∑ i ∈ I, if f i ∣ d then w i else 0)^j := by
  unfold finiteAvg
  simp only [Finset.sum_pow',Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  have hin := Fintype.mem_piFinset.mp hp
  exact tuple_bound hM h840 hpr (fun i => f (p i)) (fun i => b (p i)) (fun i => w (p i))
    (fun i => hd _ (hin i)) (fun i => hw _ (hin i))

#print axioms mixed_moment
private lemma smooth_div {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hd : n ∣ m) (y : ℕ) :
    smoothPart y n ∣ smoothPart y m := by
  have hmono := (Nat.factorization_le_iff_dvd hn hm).mpr hd
  unfold smoothPart
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter (fun p => p ≤ y) (Nat.primeFactors_mono hd hm)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p (hmono p)

private lemma smooth_self {n : ℕ} (hn : n ≠ 0) (y : ℕ) : smoothPart y n ∣ n := by
  have h : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset (fun p => p ≤ y) n.primeFactors)).trans h.dvd


private lemma prime_smooth {p y : ℕ} (hp : p.Prime) (hpy : p ≤ y) : smoothPart y p = p := by
  have h : ({p} : Finset ℕ).filter (fun q => q ≤ y) = {p} :=
    Finset.filter_eq_self.mpr fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hpy
  rw [smoothPart,hp.primeFactors,h,Finset.prod_singleton,hp.factorization_self,pow_one]

/-- The precise finite average in the manuscript, no analytic inputs. -/
theorem exceptional_CRT : ExceptionalCRTKernel := by
  intro j _ B y c _ hyB hc _ M h840 I V hI _ g X rhs
  have hM : M ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne (witnessLevel B))
    (smooth_self (NeZero.ne (witnessLevel B)) y)
  have hpr : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ M := by
    intro p hp hpy
    have h := smooth_div hp.ne_zero (NeZero.ne (witnessLevel B))
      (witness_dvd_level hp.pos (hpy.trans hyB)) y
    rwa [prime_smooth hp hpy] at h
  let J : Finset (Σ _ : ℕ, ℕ) := I.sigma V
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun i => smoothPart y i.1
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun i => g i.1
  let b : (Σ _ : ℕ, ℕ) → ℕ := fun i => i.2
  have hd : ∀ i ∈ J, f i ∣ M := by
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (hI (Finset.mem_sigma.mp hi).1)
    exact smooth_div (by omega) (NeZero.ne _) (witness_dvd_level (by omega) hu) y
  have hw : ∀ i ∈ J, 0 ≤ w i := by
    intro i _
    unfold w g aWeight
    positivity
  have hx (z : ℕ) : (∑ i ∈ J, if b i ≡ z [MOD f i] then w i else 0) = ∑ R ∈ I, X R z := by
    unfold J
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun R _ => ?_
    change (∑ v ∈ V R, if v ≡ z [MOD smoothPart y R] then g R else 0) = _
    rw [← Finset.sum_filter (fun v => v ≡ z [MOD smoothPart y R]) (fun _ => g R),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hd' (d : ℕ) : (∑ i ∈ J, if f i ∣ d then w i else 0) =
      ∑ R ∈ I.filter (fun R => smoothPart y R ∣ d), g R * (V R).card := by
    unfold J
    rw [Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    change (∑ _v ∈ V R, if smoothPart y R ∣ d then g R else 0) = _
    rw [Finset.sum_const, nsmul_eq_mul, mul_ite, mul_zero, mul_comm]
  have h := mixed_moment hM h840 hpr J f b w hd hw j
  simp only [hx,hd'] at h
  exact h

end WaveCRT

theorem wave_exceptional_residual : ExceptionalMomentResidual :=
  exceptional_residual_iff_CRT.mpr WaveCRT.exceptional_CRT

theorem wave_exceptional_moment (h : RoughAffineMean) : ExceptionalMoment :=
  (wave_exceptional_iff_CRT h).mpr WaveCRT.exceptional_CRT

#print axioms WaveCRT.exceptional_CRT
#print axioms wave_exceptional_residual
#print axioms wave_exceptional_moment
end
end QuarterBarrier.Manuscript
