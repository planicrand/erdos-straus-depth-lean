import QuarterBarrier.FactorTwoV06
import QuarterBarrier.V06BlockTensor

/-! Disjoint-block moment factorization on the original coordinate space.
The residual coordinates are retained even when the packing is incomplete.
Neither positivity, normalization nor nonempty alphabets are assumed. -/
open Finset
namespace QuarterBarrier.PaperV06.TensorMoment
noncomputable section
set_option maxHeartbeats 1200000

abbrev TBlock (S : Stage) (b : Finset S.I) := ∀ i : ↥b, S.Ω i.val

def TRestrict {S : Stage} (b : Finset S.I) (x : ∀ i, S.Ω i) : TBlock S b :=
  fun i => x i.val

def TResidual (S : Stage) (B : Finset (Finset S.I)) (x : ∀ i, S.Ω i) : ℝ :=
  ∏ i ∈ univ \ B.biUnion id, S.localWeight i (x i)

def TProduct (S : Stage) (B : Finset (Finset S.I))
    (σ : ∀ b, TBlock S b → ℝ) (x : ∀ i, S.Ω i) : ℝ :=
  (∏ b ∈ B, σ b (TRestrict b x)) * TResidual S B x

def blockTest (S : Stage) (χ : ∀ i, S.Ω i → ℂ) (b : Finset S.I) (y : TBlock S b) :=
  ∏ i : ↥b, χ i.val (y i)

/-- Split a coordinate product into its disjoint packets and the untouched part. -/
theorem partition_prod (S : Stage) {B : Finset (Finset S.I)}
    (hd : (↑B : Set (Finset S.I)).PairwiseDisjoint id)
    {M : Type*} [CommMonoid M] (f : S.I → M) :
    (∏ i, f i) = (∏ b : ↥B, ∏ i : ↥(b.val), f i.val) *
      (∏ i : ↥(univ \ B.biUnion id), f i.val) := by
  have h : (∏ b : ↥B, ∏ i : ↥(b.val), f i.val) = ∏ b ∈ B, ∏ i ∈ b, f i := by
    refine Eq.trans ?_ (Finset.prod_attach B (fun b => ∏ i ∈ b, f i))
    exact Finset.prod_congr rfl fun b _ => Finset.prod_attach b.val f
  have hr : (∏ i : ↥(univ \ B.biUnion id), f i.val) =
      ∏ i ∈ univ \ B.biUnion id, f i := Finset.prod_attach _ _
  rw [h,hr,mul_comm]
  erw [← Finset.prod_biUnion (f := f) hd]
  exact (Finset.prod_sdiff (Finset.subset_univ _)).symm

/-- Restriction identifies the full product with the blocks times the residual.
Injectivity and the exact product-cardinality formula suffice even for an
empty alphabet, without making any choice of a basepoint. -/
def partitionEquiv (S : Stage) {B : Finset (Finset S.I)}
    (hd : (↑B : Set (Finset S.I)).PairwiseDisjoint id) :
    (∀ i, S.Ω i) ≃ ((∀ b : ↥B, TBlock S b.val) × TBlock S (univ \ B.biUnion id)) :=
  Equiv.ofBijective (fun x => (fun b => TRestrict b.val x, TRestrict _ x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y h
      funext i
      by_cases hi : i ∈ B.biUnion id
      · obtain ⟨b,hb,hib⟩ := mem_biUnion.mp hi
        exact congrFun (congrFun (congrArg Prod.fst h) ⟨b,hb⟩) ⟨i,hib⟩
      · exact congrFun (congrArg Prod.snd h) ⟨i,mem_sdiff.mpr ⟨mem_univ i,hi⟩⟩
    · simp only [Fintype.card_prod,TBlock,Fintype.card_pi]
      exact partition_prod S hd (fun i => Fintype.card (S.Ω i)))

/-- Independence for arbitrary complex packet factors and arbitrary residual
coordinate factors. No character structure or mass conditions are needed. -/
theorem sum_factorization (S : Stage) {B : Finset (Finset S.I)}
    (hd : (↑B : Set (Finset S.I)).PairwiseDisjoint id)
    (P : ∀ b, TBlock S b → ℂ) (Q : ∀ i, S.Ω i → ℂ) :
    (∑ x : ∀ i, S.Ω i, (∏ b ∈ B, P b (TRestrict b x)) *
      (∏ i ∈ univ \ B.biUnion id, Q i (x i))) =
    (∏ b ∈ B, ∑ y, P b y) * (∏ i ∈ univ \ B.biUnion id, ∑ z, Q i z) := by
  let R := univ \ B.biUnion id
  let A := fun y : ∀ b : ↥B, TBlock S b.val => ∏ b : ↥B, P b.val (y b)
  let D := fun z : TBlock S R => ∏ i : ↥R, Q i.val (z i)
  calc
    _ = ∑ p : (∀ b : ↥B, TBlock S b.val) × TBlock S R, A p.1 * D p.2 := by
      apply Fintype.sum_equiv (partitionEquiv S hd)
      intro x
      exact congrArg₂ (· * ·) (Finset.prod_attach B (fun b => P b (TRestrict b x))).symm
        (Finset.prod_attach R (fun i => Q i (x i))).symm
    _ = (∑ y, A y) * ∑ z, D z := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      unfold A D
      rw [← Fintype.prod_sum (fun b : ↥B => P b.val),
        ← Fintype.prod_sum (fun i : ↥R => Q i.val)]
      exact congrArg₂ (· * ·) (Finset.prod_attach B (fun b => ∑ y, P b y))
        (Finset.prod_attach R (fun i => ∑ z, Q i z))

/-- Exact character moment, including all leftover one-coordinate moments. -/
theorem tproduct_moment (S : Stage) {B : Finset (Finset S.I)}
    (hd : (↑B : Set (Finset S.I)).PairwiseDisjoint id)
    (σ : ∀ b, TBlock S b → ℝ) (χ : ∀ i, S.Ω i → ℂ) :
    moment (TProduct S B σ) (fun x => ∏ i, χ i (x i)) =
      (∏ b ∈ B, moment (σ b) (blockTest S χ b)) *
        (∏ i ∈ univ \ B.biUnion id, moment (S.localWeight i) (χ i)) := by
  unfold moment
  apply Eq.trans _ (sum_factorization S hd
    (fun b y => (σ b y : ℂ) * blockTest S χ b y)
    (fun i y => (S.localWeight i y : ℂ) * χ i y))
  apply Finset.sum_congr rfl
  intro x _
  have hχ : (∏ i, χ i (x i)) =
      (∏ b ∈ B, blockTest S χ b (TRestrict b x)) *
        ∏ i ∈ univ \ B.biUnion id, χ i (x i) := by
    rw [partition_prod S hd (fun i => χ i (x i))]
    exact congrArg₂ (· * ·)
      (Finset.prod_attach B (fun b => blockTest S χ b (TRestrict b x)))
      (Finset.prod_attach (univ \ B.biUnion id) (fun i => χ i (x i)))
  simp only [TProduct,TResidual,Complex.ofReal_mul,Complex.ofReal_prod,hχ,
    Finset.prod_mul_distrib]
  ac_rfl


/-- The residual factor costs nothing if all its individual moments are
contractions. Different blocks may have different bias exponents. -/
theorem tproduct_moment_le_exp (S : Stage) {B : Finset (Finset S.I)}
    (hd : (↑B : Set (Finset S.I)).PairwiseDisjoint id)
    (σ : ∀ b, TBlock S b → ℝ) (χ : ∀ i, S.Ω i → ℂ) (A : Finset S.I → ℝ)
    (hblock : ∀ b ∈ B, ‖moment (σ b) (blockTest S χ b)‖ ≤ Real.exp (-A b))
    (hres : ∀ i ∈ univ \ B.biUnion id, ‖moment (S.localWeight i) (χ i)‖ ≤ 1) :
    ‖moment (TProduct S B σ) (fun x => ∏ i, χ i (x i))‖ ≤
      Real.exp (-(∑ b ∈ B, A b)) := by
  rw [tproduct_moment S hd σ χ,norm_mul,norm_prod,norm_prod, ← sum_neg_distrib,Real.exp_sum]
  exact (mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) hres)).trans
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) hblock)

theorem tproduct_moment_zero (S : Stage) {B : Finset (Finset S.I)}
    (hd : (↑B : Set (Finset S.I)).PairwiseDisjoint id)
    (σ : ∀ b, TBlock S b → ℝ) (χ : ∀ i, S.Ω i → ℂ)
    {b : Finset S.I} (hb : b ∈ B) (h : moment (σ b) (blockTest S χ b) = 0) :
    moment (TProduct S B σ) (fun x => ∏ i, χ i (x i)) = 0 := by
  rw [tproduct_moment S hd σ χ,prod_eq_zero hb h,zero_mul]

#print axioms tproduct_moment_le_exp
#print axioms tproduct_moment_zero

#print axioms partitionEquiv
#print axioms sum_factorization
#print axioms tproduct_moment
end
end QuarterBarrier.PaperV06.TensorMoment
