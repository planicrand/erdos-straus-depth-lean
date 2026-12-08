import WeightedCRT.CRTUniform
import WeightedCRT.DirectAlphabetSandwich

/-! Exact uniform transport and the interface for the GRH transfer. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]

/-- Product mass on a product of uniform finite alphabets is uniform. -/
theorem productMass_eq_uniform (x : ∀ i,A i) :
    productMass x = (Fintype.card (∀ i,A i):ℝ)⁻¹ := by
  simp only [productMass,uniformMass,Fintype.card_pi,Nat.cast_prod,Finset.prod_inv_distrib]

variable {N : ℕ} [NeZero N]

/-- Mean of the pullback under an actual equivalence of finite uniform spaces. -/
theorem unit_mean_eq_product (e : (ZMod N)ˣ ≃ (∀ i,A i)) (f : (∀ i,A i) → ℝ) :
    (∑ x : (ZMod N)ˣ, f (e x))/(N.totient:ℝ) = ∑ y, productMass y*f y := by
  classical
  have hc : Fintype.card (∀ i,A i) = N.totient :=
    (Fintype.card_congr e).symm.trans (ZMod.card_units_eq_totient N)
  have hs : (∑ x : (ZMod N)ˣ, f (e x)) = ∑ y, f y := by
    apply Fintype.sum_equiv e
    intro x; rfl
  rw [hs]
  simp_rw [productMass_eq_uniform, hc, ← Finset.mul_sum]
  rw [div_eq_mul_inv,mul_comm]

/-- Reindex any finite digit layout without changing the actual digits. -/
def DigitLayout.reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : DigitLayout ι) (e : κ ≃ ι) : DigitLayout κ where
  q := D.q ∘ e
  lo := D.lo ∘ e
  hi := D.hi ∘ e
  prime := fun i=>D.prime (e i)
  lt := fun i=>D.lt (e i)
  disjoint := fun i j hne he=>D.disjoint (e i) (e j) (fun h=>hne (e.injective h)) he

theorem DigitLayout.reindex_fits {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : DigitLayout ι) (e : κ ≃ ι) (hfit : D.Fits N) : (D.reindex e).Fits N := fun i=>hfit (e i)

/-- An explicit transport of the dependent product, no independent copies. -/
def DigitLayout.reindexAlphabetEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : DigitLayout ι) (e : κ ≃ ι) : (∀ i,D.Alphabet i) ≃ (∀ j,(D.reindex e).Alphabet j) :=
  Equiv.piCongrLeft' D.Alphabet e.symm

/-- The Fin-indexed layout used by the direct approximation theorem. -/
def finDyadicLayout {P : Type*} [Fintype P] [DecidableEq P]
    (q a : P→ℕ) (hq : ∀ p,(q p).Prime) (ha : ∀ p,0<a p) (hi : Function.Injective q) :
    DigitLayout (Fin (Fintype.card (DyadicIndex a))) :=
  (dyadicLayout q a hq ha hi).reindex (Fintype.equivFin (DyadicIndex a)).symm

theorem finDyadic_fits {P : Type*} [Fintype P] [DecidableEq P]
    (q a : P→ℕ) (hq : ∀ p,(q p).Prime) (ha : ∀ p,0<a p) (hi : Function.Injective q) :
    (finDyadicLayout q a hq ha hi).Fits (dyadicModulus q a) := by
  letI : NeZero (dyadicModulus q a) := ⟨(dyadicModulus_pos q a hq).ne'⟩
  exact (dyadicLayout q a hq ha hi).reindex_fits _ (dyadic_fits q a hq ha hi)

/-- A minorant on the exact product alphabet gives a sparse Dirichlet expansion
on the actual unit group. All three numerical bounds use the same d. -/
theorem DigitLayout.minorant_transfer (D : DigitLayout ι) (hfit : D.Fits N)
    (e : (ZMod N)ˣ ≃ (∀ i,D.Alphabet i)) (he : ∀ x, e x = D.decode hfit x)
    (d ε : ℝ) (F L : (∀ i,D.Alphabet i) → ℝ)
    (hL : L ∈ supportSpace D.weight d) (hF : ∀ x, 0≤F x ∧ F x≤1)
    (hle : ∀ x, L x≤F x) (hε : ε≤1)
    (herr : (∑ x, productMass x*(F x-L x))≤ε) :
    (∀ x : (ZMod N)ˣ, L (D.decode hfit x)≤F (D.decode hfit x)) ∧
    ((∑ x : (ZMod N)ˣ, (F (D.decode hfit x)-L (D.decode hfit x)))/(N.totient:ℝ)≤ε) ∧
    (∀ x : (ZMod N)ˣ, (∑ χ ∈ conductorBall N d,
        dirichletCoeff (fun y => (L (D.decode hfit y):ℂ)) χ * unitCharacter χ x) =
        (L (D.decode hfit x):ℂ)) ∧
    ((conductorBall N d).card:ℝ) ≤ Real.exp (2*d) ∧
    (∑ χ ∈ conductorBall N d, ‖dirichletCoeff (fun y => (L (D.decode hfit y):ℂ)) χ‖) ≤ 2*Real.exp (2*d) := by
  classical
  have hgap := unit_mean_eq_product e (fun x=>F x-L x)
  simp only [he] at hgap
  have habs := mean_abs_minorant Finset.univ productMass F L ε
    (fun x _=>productMass_nonneg x) productMass_total (fun x _=>hF x)
    (fun x _=>hle x) herr
  have habs' : unitMeanAbs (fun x=>L (D.decode hfit x)) ≤ 2 := by
    unfold unitMeanAbs
    have h := unit_mean_eq_product e (fun x=>|L x|)
    simp only [he] at h
    rw [h]
    exact habs.trans (by linarith)
  obtain ⟨hex,hcard,hl1⟩ := D.dirichlet_transfer_ready hfit d L hL habs'
  exact ⟨fun x=>hle _, hgap.trans_le herr,hex,hcard,hl1⟩

/-- The Fin-indexed decoder is exactly the reindexed dyadic equivalence. -/
def finDyadicDecodeEquiv {P : Type*} [Fintype P] [DecidableEq P]
    (q a : P→ℕ) (hq : ∀ p,(q p).Prime) (ha : ∀ p,0<a p) (hi : Function.Injective q)
    [NeZero (dyadicModulus q a)] :
    (ZMod (dyadicModulus q a))ˣ ≃ (∀ i,(finDyadicLayout q a hq ha hi).Alphabet i) :=
  (dyadicDecodeEquiv q a hq ha hi).trans
    ((dyadicLayout q a hq ha hi).reindexAlphabetEquiv (Fintype.equivFin (DyadicIndex a)).symm)

/-- The direct weighted approximation theorem, now on a genuine CRT unit
space, with exact uniform mean and a conductor-restricted expansion. -/
theorem fin_dyadic_dnf_transfer {P : Type*} [Fintype P] [DecidableEq P]
    (q a : P→ℕ) (hq : ∀ p,(q p).Prime) (ha : ∀ p,0<a p) (hi : Function.Injective q)
    [NeZero (dyadicModulus q a)]
    (T : List (DirectAlphabet.AlphabetTerm (finDyadicLayout q a hq ha hi).Alphabet))
    (W ε : ℝ) (hW : 0<W) (he : 0<ε) (he1 : ε≤1)
    (hm : ∀ i, 0≤(finDyadicLayout q a hq ha hi).weight i ∧ (finDyadicLayout q a hq ha hi).weight i≤W)
    (hw : ∀ C∈T, (∑ i∈C.support,(finDyadicLayout q a hq ha hi).weight i)≤W) :
    let N := dyadicModulus q a
    let D := finDyadicLayout q a hq ha hi
    let decode := D.decode (finDyadic_fits q a hq ha hi)
    let d := 2*(400*W*((DirectAlphabet.errorDepth T.length ε:ℝ)+1))+W
    let F := fun x : (ZMod N)ˣ => 1-DirectAlphabet.indicatorDNF T (decode x)
    ∃ L : (ZMod N)ˣ → ℝ,
      (∀ x, L x≤F x) ∧
      ((∑ x, (F x-L x))/(N.totient:ℝ)≤ε) ∧
      (∀ x, (∑ χ∈conductorBall N d,dirichletCoeff (fun y=>(L y:ℂ)) χ * unitCharacter χ x)=(L x:ℂ)) ∧
      ((conductorBall N d).card:ℝ)≤Real.exp (2*d) ∧
      (∑ χ∈conductorBall N d,‖dirichletCoeff (fun y=>(L y:ℂ)) χ‖)≤2*Real.exp (2*d) := by
  classical
  dsimp only
  let D := finDyadicLayout q a hq ha hi
  let hfit := finDyadic_fits q a hq ha hi
  let F := fun x : (∀ i,D.Alphabet i) => 1-DirectAlphabet.indicatorDNF T x
  let d := 2*(400*W*((DirectAlphabet.errorDepth T.length ε:ℝ)+1))+W
  obtain ⟨L,hL,hpoint,herr⟩ := DirectAlphabet.uniform_weighted_minorant_logarithmic T D.weight W ε hW hm hw he he1
  have hF (x : ∀ i,D.Alphabet i) : 0≤F x ∧ F x≤1 := by
    dsimp [F,DirectAlphabet.indicatorDNF]
    split_ifs <;> norm_num
  have htransfer := D.minorant_transfer hfit (finDyadicDecodeEquiv q a hq ha hi)
    (fun _=>rfl) d ε F L hL hF hpoint he1 herr
  exact ⟨fun x=>L (D.decode hfit x),htransfer⟩

end
end WeightedCRT
