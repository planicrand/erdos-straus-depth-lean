import QuarterBarrier.V06SharpFactorTwo
import QuarterBarrier.V06BoxCRT

open scoped BigOperators Topology
open Filter
namespace QuarterBarrier.PaperV06.FiberBudget
open QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The local alphabet is the reduced nonzero residue set at a selected prime.
Point masses and costs are exactly the independent-family ones. -/
def fiberStage (Q : Finset ℕ) (B : ℕ) (bad : ℕ → ℕ → Bool) : Stage where
  I := ↥Q
  finiteI := inferInstance
  decidableI := inferInstance
  Ω q := ↥(Finset.Icc 1 (q.val-1))
  finiteΩ := fun _ => inferInstance
  localWeight q _ := ((q.val-1 : ℕ) : ℝ)⁻¹
  forbidden q r := bad q.val r.val
  cost q := logB q.val
  scale := logB B

def narrowStage (δ : ℝ) (B z : ℕ) : Stage :=
  fiberStage (selected B) B (fun q r => decide (r ∈ narrowForbidden δ B q z))

def explicitStage (K : Finset Box) (B z : ℕ) : Stage :=
  fiberStage (boxSelected K B) B (fun q r => decide
    (∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a))

abbrev FiberChar (Q : Finset ℕ) := ∀ q : ↥Q, DirichletCharacter ℂ q.val
abbrev FiberPoint (Q : Finset ℕ) := ∀ q : ↥Q, ↥(Finset.Icc 1 (q.val-1))

def spectralCost (Q : Finset ℕ) (χ : FiberChar Q) : ℝ :=
  ∑ q : ↥Q, if χ q = 1 then 0 else logB q.val

def fiberCoefficient (Q : Finset ℕ) (P : FiberPoint Q → ℝ) (χ : FiberChar Q) : ℂ :=
  ∑ x : FiberPoint Q, (P x : ℂ) * ∏ q : ↥Q,
    (((q.val-1 : ℕ) : ℂ)⁻¹ * star (χ q (x q).val))

def fiberFourierBudget (Q : Finset ℕ) (D : ℝ) (P : FiberPoint Q → ℝ) : Prop :=
  ∀ χ, fiberCoefficient Q P χ ≠ 0 → spectralCost Q χ ≤ D

def fiberMinorantCost (Q : Finset ℕ) (B : ℕ) (bad : ℕ → ℕ → Bool) : ℝ :=
  let S := fiberStage Q B bad
  sInf {D : ℝ | 0 ≤ D ∧ ∃ P : FiberPoint Q → ℝ, fiberFourierBudget Q D P ∧
    (∀ x, P x ≤ S.allGood x) ∧ 0 < S.expected P}

def fiberErrorCost (Q : Finset ℕ) (B : ℕ) (bad : ℕ → ℕ → Bool) (k : ℕ) (η : ℝ) : ℝ :=
  let S := fiberStage Q B bad
  sInf {D : ℝ | 0 ≤ D ∧ ∃ P : FiberPoint Q → ℝ, fiberFourierBudget Q D P ∧
    S.expected (fun x => |P x-S.allGood x|^k) ≤ η*S.mean}

def narrowBad (δ : ℝ) (B z q r : ℕ) : Bool := decide (r ∈ narrowForbidden δ B q z)

def explicitBad (K : Finset Box) (B z q r : ℕ) : Bool := decide
  (∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a)

def FourierSupportEquivalence : Prop :=
  ∀ (Q : Finset ℕ), (∀ q ∈ Q, Nat.Prime q) → ∀ (B : ℕ) (bad : ℕ → ℕ → Bool)
    (D : ℝ) (_ : 0 ≤ D) (f : FiberPoint Q → ℝ),
    fiberFourierBudget Q D f ↔ (fiberStage Q B bad).SupportBudget D f

private abbrev Rq (q : ℕ) := ↥(Finset.Icc 1 (q-1))

private lemma rinj {q : ℕ} (hp : Nat.Prime q) :
    Function.Injective (fun x : Rq q => (x.val : ZMod q)) := by
  have hv (x : Rq q) : x.val < q := by
    have h := Finset.mem_Icc.mp x.property
    omega
  intro x y h
  exact Subtype.ext ((ZMod.val_natCast_of_lt (hv x)).symm.trans
    ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (hv y))))

private lemma runit {q : ℕ} (hp : Nat.Prime q) (x : Rq q) :
    IsUnit (x.val : ZMod q) := by
  have h := Finset.mem_Icc.mp x.property
  exact (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd h.1 hd; omega)).symm

private lemma rsum {q : ℕ} (hp : Nat.Prime q)
    (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1) :
    (∑ x : Rq q, ((q-1 : ℕ) : ℂ)⁻¹ * star (χ x.val)) = 0 := by
  letI : Fact q.Prime := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  have h : (∑ x : Rq q, χ x.val) = ∑ a, χ a := by
    apply Fintype.sum_of_injective _ (rinj hp) _ _ _ (fun _ => rfl)
    intro a ha
    apply MulChar.map_nonunit
    intro hu
    have h0 : a.val ≠ 0 := by
      intro hh
      have ha0 := ZMod.natCast_zmod_val a
      rw [hh, Nat.cast_zero] at ha0
      exact hu.ne_zero ha0.symm
    have hl := ZMod.val_lt a
    exact ha ⟨⟨a.val, Finset.mem_Icc.mpr (by omega)⟩, ZMod.natCast_zmod_val a⟩
  rw [← Finset.mul_sum, ← star_sum, h, MulChar.sum_eq_zero_of_ne_one hc, star_zero, mul_zero]

private lemma rkernel {q : ℕ} [NeZero q] (hp : Nat.Prime q) (x y : Rq q) :
    (∑ χ : DirichletCharacter ℂ q,
      (((q-1 : ℕ) : ℂ)⁻¹ * star (χ x.val)) * χ y.val) =
      if x = y then 1 else 0 := by
  have he (χ : DirichletCharacter ℂ q) : star (χ x.val) = χ ((x.val : ZMod q)⁻¹) := by
    simpa only [← ZMod.inv_coe_unit, IsUnit.unit_spec] using
      (unit_char_inverse_conj χ (runit hp x).unit).symm
  simp_rw [mul_assoc, ← Finset.mul_sum, he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (runit hp x), Nat.totient_prime hp]
  have hx : (x.val : ZMod q) = (y.val : ZMod q) ↔ x = y := (rinj hp).eq_iff
  simp only [hx]
  split
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by have := hp.two_le; omega))
  · exact mul_zero _

private lemma forward_support {Q : Finset ℕ} (hp : ∀ q ∈ Q, Nat.Prime q)
    (B : ℕ) (bad : ℕ → ℕ → Bool) {D : ℝ} (hd : 0 ≤ D)
    (f : FiberPoint Q → ℝ) (h : fiberFourierBudget Q D f) :
    (fiberStage Q B bad).SupportBudget D f := by
  letI : ∀ q : ↥Q, NeZero q.val := fun q => ⟨(hp _ q.property).ne_zero⟩
  let g (χ : FiberChar Q) (y : FiberPoint Q) := fiberCoefficient Q f χ * ∏ q : ↥Q, χ q (y q).val
  have he (y : FiberPoint Q) : (∑ χ, g χ y) = (f y : ℂ) := by
    unfold g fiberCoefficient
    simp_rw [Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single y]
    · rw [← Fintype.prod_sum (fun q : ↥Q => fun χ : DirichletCharacter ℂ q.val =>
        (((q.val-1 : ℕ) : ℂ)⁻¹ * star (χ (y q).val)) * χ (y q).val)]
      have hh (q : ↥Q) := rkernel (hp _ q.property) (y q) (y q)
      rw [Finset.prod_eq_one (fun q _ => (hh q).trans (ite_eq_left rfl)), mul_one]
    · intro x _ hxy
      rw [← Fintype.prod_sum (fun q : ↥Q => fun χ : DirichletCharacter ℂ q.val =>
        (((q.val-1 : ℕ) : ℂ)⁻¹ * star (χ (x q).val)) * χ (y q).val)]
      obtain ⟨q,hq⟩ := Function.ne_iff.mp hxy
      rw [Finset.prod_eq_zero (Finset.mem_univ q)
        ((rkernel (hp _ q.property) (x q) (y q)).trans (ite_eq_right hq)), mul_zero]
    · simp
  have he' : f = fun y => ∑ χ, (g χ y).re := by
    funext y
    rw [← Complex.re_sum, he, Complex.ofReal_re]
  rw [he']
  change AlphabetSupport (fun q : ↥Q => Rq q.val) (fun q => logB q.val) D _
  refine alphabetSupport_finset_sum Finset.univ (fun χ y => (g χ y).re) hd ?_
  intro χ _
  by_cases hz : fiberCoefficient Q f χ = 0
  · simpa [g, hz] using (alphabetSupport_const (X := fun q : ↥Q => Rq q.val)
      (m := fun q => logB q.val) 0 hd)
  let J := Finset.univ.filter fun q : ↥Q => χ q ≠ 1
  have hj : (∑ q ∈ J, logB q.val) ≤ D := by
    simpa [J, spectralCost, Finset.sum_filter, ite_not] using h χ hz
  refine alphabetSupport_of_depends hj ?_
  intro x y hxy
  have eq (q : ↥Q) : χ q (x q).val = χ q (y q).val := by
    by_cases hq : χ q = 1
    · rw [hq, MulChar.one_apply (runit (hp _ q.property) (x q)),
        MulChar.one_apply (runit (hp _ q.property) (y q))]
    rw [hxy q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)]
  simp only [g,eq]

private lemma kill {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] (σ : ∀ i, X i → ℂ) (f : (∀ i, X i) → ℝ) (i : I)
    (u : X i) (hσ : ∑ x, σ i x = 0)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    (∑ x, (f x : ℂ) * ∏ j, σ j (x j)) = 0 := by
  let e := Equiv.piSplitAt i X
  let R := fun z : ∀ j : {j // j ≠ i}, X j.val =>
    ∏ j : {j // j ≠ i}, σ j.val (z j)
  have hrest (x : ∀ j, X j) : (∏ j ∈ Finset.univ.erase i, σ j (x j)) = R (e x).2 := by
    unfold R
    exact Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (by simp) (fun j => σ j (x j))
  calc
    _ = ∑ p : X i × (∀ j : {j // j ≠ i}, X j.val),
        (f (e.symm (u,p.2)) : ℂ) * R p.2 * σ i p.1 := by
      apply Fintype.sum_equiv e
      intro x
      have hx : f x = f (e.symm (u,(e x).2)) := by
        apply hf
        intro j hj
        simp [e, Equiv.piSplitAt, hj]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hrest, ← mul_assoc, hx]
      rfl
    _ = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      change (∑ x, (f (e.symm (u,z)) : ℂ) * R z * σ i x) = 0
      rw [← Finset.mul_sum, hσ, mul_zero]

private lemma backwards_support {Q : Finset ℕ} (hp : ∀ q ∈ Q, Nat.Prime q)
    (B : ℕ) (bad : ℕ → ℕ → Bool) {D : ℝ}
    (f : FiberPoint Q → ℝ) (h : (fiberStage Q B bad).SupportBudget D f) :
    fiberFourierBudget Q D f := by
  change AlphabetSupport (fun q : ↥Q => Rq q.val) (fun q => logB q.val) D f at h
  obtain ⟨a,ha,hz,hdep⟩ := h
  intro χ hc
  by_contra! hcost
  apply hc
  unfold fiberCoefficient
  simp_rw [ha, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases hJ : D < ∑ j ∈ J, logB j.val
  · simp [hz J hJ]
  obtain ⟨i,hi,hχ⟩ : ∃ i ∉ J, χ i ≠ 1 := by
    by_contra! hh
    apply hcost.not_ge
    refine le_trans ?_ (le_of_not_gt hJ)
    unfold spectralCost
    rw [show (∑ q : ↥Q, if χ q = 1 then 0 else logB q.val) = ∑ q ∈ Finset.univ.filter (fun q : ↥Q => χ q ≠ 1), logB q.val by simp [Finset.sum_filter, ite_not]]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => by
        by_contra h
        exact (Finset.mem_filter.mp hj).2 (hh j h))
      (fun j _ _ => Real.log_nonneg (by exact_mod_cast (hp _ j.property).one_lt.le))
  have hi' := (hp _ i.property).two_le
  exact kill (X := fun q : ↥Q => Rq q.val)
    (fun q x => ((q.val-1 : ℕ) : ℂ)⁻¹ * star (χ q x.val)) (a J) i
    ⟨1,Finset.mem_Icc.mpr (by omega)⟩ (rsum (hp _ i.property) _ hχ)
    (fun x y hxy => hdep J x y fun j hj => hxy j (fun hji => hi (hji ▸ hj)))

theorem box_fourier_support : FourierSupportEquivalence :=
  fun _ hp B bad _ hd f => ⟨forward_support hp B bad hd f, backwards_support hp B bad f⟩


theorem stageProb (K : Finset Box) (B z : ℕ) (q : ↥(boxSelected K B)) :
    (explicitStage K B z).p q = boxLocalProb K B q.val z := by
  let W (r : ℕ) := ∃ a t s : ℕ, boxTriple K B q.val s a t ∧ s ∣ z*t+a ∧ q.val ∣ r*t+a
  let T := Finset.Icc 1 (q.val-1)
  change (∑ x : ↥T, if decide (W x.val) = true then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0) =
    ((T.filter W).card : ℝ) / ((q.val-1 : ℕ) : ℝ)
  have he := Finset.sum_attach T (fun x => if W x then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0)
  simp only [decide_eq_true_eq]
  rw [show (∑ x : ↥T, if W x.val then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0) =
      ∑ x ∈ T, if W x then (((q.val-1 : ℕ) : ℝ)⁻¹) else 0 from he,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem stageValid {K : Finset Box} (hv : validUnion K) {B : ℕ} (hB : 0 < logB B)
    (z : ℕ) : (explicitStage K B z).Valid (1/2) := by
  have hd (q : ↥(boxSelected K B)) : 0 < ((q.val-1 : ℕ) : ℝ) := by
    have hq := (Finset.mem_Icc.mp (Finset.mem_filter.mp q.property).1).1
    exact_mod_cast (by omega : 0 < q.val-1)
  refine ⟨hB, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨_,_,b,hb,hu⟩ := Finset.mem_filter.mp q.property
    obtain ⟨h0,_,h1,_⟩ := hv.1 b hb
    exact ⟨(le_div_iff₀ hB).mp (h0.le.trans hu.1),
      by simpa using! (div_le_iff₀ hB).mp (hu.2.trans h1).le⟩
  · intro q
    change (∑ _ : ↥(Finset.Icc 1 (q.val-1)), (((q.val-1 : ℕ) : ℝ)⁻¹)) = 1
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] using mul_inv_cancel₀ (hd q).ne'
  · exact fun i _ => inv_pos.mpr (hd i)


/-- The two numerical optima are literally the infima over the same feasible sets. -/
theorem minorant_eq {Q : Finset ℕ} (hp : ∀ q ∈ Q, Nat.Prime q) (B : ℕ)
    (bad : ℕ → ℕ → Bool) :
    fiberMinorantCost Q B bad = (fiberStage Q B bad).minorantBudget := by
  unfold fiberMinorantCost Stage.minorantBudget
  apply congrArg (sInf : Set ℝ → ℝ)
  ext D
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨hD,f,h,fle,hf⟩
  · exact ⟨hD,f,(box_fourier_support Q hp B bad D hD f).mp h,fle,hf⟩
  · exact ⟨hD,f,(box_fourier_support Q hp B bad D hD f).mpr h,fle,hf⟩

theorem error_eq {Q : Finset ℕ} (hp : ∀ q ∈ Q, Nat.Prime q) (B : ℕ)
    (bad : ℕ → ℕ → Bool) (k : ℕ) (η : ℝ) :
    fiberErrorCost Q B bad k η = (fiberStage Q B bad).errorBudget k η := by
  unfold fiberErrorCost Stage.errorBudget
  apply congrArg (sInf : Set ℝ → ℝ)
  ext D
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨hD,f,h,hf⟩
  · exact ⟨hD,f,(box_fourier_support Q hp B bad D hD f).mp h,hf⟩
  · exact ⟨hD,f,(box_fourier_support Q hp B bad D hD f).mpr h,hf⟩

#print axioms box_fourier_support
#print axioms minorant_eq
#print axioms error_eq
#print axioms stageProb
#print axioms stageValid

end
end QuarterBarrier.PaperV06.FiberBudget
