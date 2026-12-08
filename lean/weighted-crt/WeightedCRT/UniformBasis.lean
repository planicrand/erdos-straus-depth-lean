import WeightedCRT.PairSampling
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Uniform finite alphabets have a normalized real orthonormal basis with
constant first vector. The product expansion is obtained from the local
resolution of the identity. No spectral concentration is assumed here. -/
namespace WeightedCRT
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable (A : Type*) [Fintype A] [Nonempty A]

def uniformMass (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

theorem uniformMass_nonneg (a : A) : 0 ≤ uniformMass A a := by
  unfold uniformMass; positivity

theorem uniformMass_total : mean (uniformMass A) (fun _ => 1) = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, uniformMass, h]

/-- Mathlib's extension theorem applied to the singleton constant vector. -/
theorem exists_constant_basis (z : A) :
    ∃ b : OrthonormalBasis A ℝ (EuclideanSpace ℝ A),
      ∀ a : A, b z a = (Real.sqrt (Fintype.card A : ℝ))⁻¹ := by
  classical
  let u : EuclideanSpace ℝ A := WithLp.toLp 2 (fun _ : A => (Real.sqrt (Fintype.card A : ℝ))⁻¹)
  have hN : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card A : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hsq := Real.sq_sqrt hN.le
  have huu : inner ℝ u u = 1 := by
    rw [PiLp.inner_apply]
    change (∑ _ : A, (Real.sqrt (Fintype.card A : ℝ))⁻¹ * (Real.sqrt (Fintype.card A : ℝ))⁻¹) = 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hs] <;> nlinarith
  let v : A → EuclideanSpace ℝ A := fun _ => u
  let s : Set A := {z}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val=z := Set.mem_singleton_iff.mp i.property
    have hj : j.val=z := Set.mem_singleton_iff.mp j.property
    have hij : i=j := Subtype.ext (hi.trans hj.symm)
    subst j
    change inner ℝ u u = if i = i then 1 else 0
    simpa only [ite_true] using huu
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := A))
  refine ⟨b,fun a => ?_⟩
  rw [hb z (by simp [s])]

structure UniformBasis where
  zero : A
  vector : OrthonormalBasis A ℝ (EuclideanSpace ℝ A)
  constant : ∀ a, vector zero a = (Real.sqrt (Fintype.card A : ℝ))⁻¹

def UniformBasis.build : UniformBasis A := by
  classical
  let z : A := Classical.choice inferInstance
  exact ⟨z, Classical.choose (exists_constant_basis A z), Classical.choose_spec (exists_constant_basis A z)⟩

variable {A}

def UniformBasis.funval (b : UniformBasis A) (j a : A) : ℝ :=
  Real.sqrt (Fintype.card A : ℝ) * b.vector j a

theorem UniformBasis.funval_zero (b : UniformBasis A) (a : A) : b.funval b.zero a = 1 := by
  have hN : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [UniformBasis.funval,b.constant, (Real.sqrt_pos.2 hN).ne']

theorem UniformBasis.orthogonal [DecidableEq A] (b : UniformBasis A) (j k : A) :
    mean (uniformMass A) (fun x => b.funval j x * b.funval k x) = if j=k then 1 else 0 := by
  classical
  have hN : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Real.sq_sqrt hN.le
  have he (x : A) : uniformMass A x * (b.funval j x * b.funval k x) = b.vector j x * b.vector k x := by
    unfold uniformMass UniformBasis.funval
    calc
      _ = (Fintype.card A : ℝ)⁻¹ * (Real.sqrt (Fintype.card A : ℝ))^2 * (b.vector j x * b.vector k x) := by ring
      _ = _ := by rw [hs]; field_simp [hN.ne']
  unfold mean
  simp_rw [he]
  have h := b.vector.inner_eq_ite j k
  rw [PiLp.inner_apply] at h
  simpa [Real.inner_apply, mul_comm] using h

theorem UniformBasis.mean [DecidableEq A] (b : UniformBasis A) (j : A) :
    mean (uniformMass A) (b.funval j) = if j=b.zero then 1 else 0 := by
  simpa only [b.funval_zero, mul_one] using b.orthogonal j b.zero

/-- The resolution of the identity with uniform rather than counting measure. -/
theorem UniformBasis.resolve [DecidableEq A] (b : UniformBasis A) (x y : A) :
    uniformMass A y * (∑ j, b.funval j y * b.funval j x) = if y=x then 1 else 0 := by
  classical
  have hN : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Real.sq_sqrt hN.le
  have he (j : A) : uniformMass A y * (b.funval j y * b.funval j x) = b.vector j y * b.vector j x := by
    unfold uniformMass UniformBasis.funval
    calc
      _ = (Fintype.card A : ℝ)⁻¹ * (Real.sqrt (Fintype.card A : ℝ))^2 * (b.vector j y * b.vector j x) := by ring
      _ = _ := by rw [hs]; field_simp [hN.ne']
  rw [Finset.mul_sum]
  simp_rw [he]
  have h := congrArg (fun v : EuclideanSpace ℝ A => v x)
    (b.vector.sum_repr' (EuclideanSpace.single y (1:ℝ)))
  simpa [EuclideanSpace.inner_single_right, PiLp.single_apply, Real.inner_apply,
    mul_comm, eq_comm] using h

/-- A normalized coordinate basis can be bounded pointwise by sqrt(card A).
This makes it unnecessary to transfer to a complex character basis. -/
theorem UniformBasis.abs_le (b : UniformBasis A) (j x : A) :
    |b.funval j x| ≤ Real.sqrt (Fintype.card A : ℝ) := by
  have h : (∑ a : A, (b.vector j a)^2) = 1 := by
    have hh := b.vector.inner_eq_one j
    rw [PiLp.inner_apply] at hh
    simpa [Real.inner_apply,pow_two] using hh
  have hh : (b.vector j x)^2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (fun a _ => sq_nonneg (b.vector j a)) (Finset.mem_univ x)
  have ha : |b.vector j x| ≤ 1 := by
    by_contra! hn
    nlinarith [sq_abs (b.vector j x),sq_nonneg (|b.vector j x|-1)]
  unfold UniformBasis.funval
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ha

end

section Product
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]

def productMass (x : ∀ i, A i) : ℝ := ∏ i, uniformMass (A i) (x i)

def realCoeff (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ) (k : ∀ i,A i) : ℝ :=
  ∑ x, productMass x * f x * basisProd (fun i => (b i).funval) k x

private theorem factor_sum (f : ∀ i, A i → ℝ) :
    (∑ x : (∀ i,A i), ∏ i, f i (x i)) = ∏ i, ∑ a, f i a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem productMass_total : (∑ x : (∀ i,A i), productMass x) = 1 := by
  unfold productMass
  rw [factor_sum (fun i => uniformMass (A i))]
  simp [show ∀ i, (∑ a : A i, uniformMass (A i) a) = 1 from fun i => by simpa [mean] using uniformMass_total (A i)]

theorem productMass_nonneg (x : ∀ i,A i) : 0 ≤ productMass x :=
  Finset.prod_nonneg (fun i _ => uniformMass_nonneg (A i) (x i))

theorem realCoeff_inversion (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ) (x : ∀ i,A i) :
    f x = ∑ k, realCoeff b f k * basisProd (fun i => (b i).funval) k x := by
  classical
  symm
  unfold realCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (y : ∀ i,A i) :
      (∑ k, (productMass y * f y * basisProd (fun i => (b i).funval) k y) * basisProd (fun i => (b i).funval) k x) =
        if y=x then f y else 0 := by
    have hker : (∑ k, productMass y * (basisProd (fun i => (b i).funval) k y * basisProd (fun i => (b i).funval) k x)) = if y=x then 1 else 0 := by
      unfold productMass basisProd
      simp only [← Finset.prod_mul_distrib]
      rw [factor_sum (fun i j => uniformMass (A i) (y i) *
        ((b i).funval j (y i) * (b i).funval j (x i)))]
      simp_rw [← Finset.mul_sum, UniformBasis.resolve]
      by_cases he : y=x
      · subst y; simp
      · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by by_contra! hn; exact he (funext hn)
        rw [if_neg he]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    calc
      _ = f y * ∑ k, productMass y * (basisProd (fun i => (b i).funval) k y * basisProd (fun i => (b i).funval) k x) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by rw [hker]; split_ifs <;> ring
  simp_rw [h]
  simp

theorem product_orthogonal (b : ∀ i, UniformBasis (A i)) (k l : ∀ i,A i) :
    (∑ x, productMass x * basisProd (fun i => (b i).funval) k x * basisProd (fun i => (b i).funval) l x) =
      if k=l then 1 else 0 := by
  classical
  unfold productMass basisProd
  simp only [← Finset.prod_mul_distrib]
  rw [factor_sum (fun i a => uniformMass (A i) a * (b i).funval (k i) a * (b i).funval (l i) a)]
  have he (i : ι) : (∑ x : A i, uniformMass (A i) x * (b i).funval (k i) x * (b i).funval (l i) x) =
      if k i=l i then 1 else 0 := by
    simpa [mean,mul_assoc] using (b i).orthogonal (k i) (l i)
  simp_rw [he]
  by_cases h : k=l
  · subst l; simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by by_contra! hn; exact h (funext hn)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact Parseval identity for any finite expansion. -/
theorem expansion_energy (b : ∀ i, UniformBasis (A i)) (c : (∀ i,A i) → ℝ) :
    (∑ x, productMass x * (∑ k, c k * basisProd (fun i => (b i).funval) k x)^2) = ∑ k, (c k)^2 := by
  classical
  calc
    _ = ∑ k, ∑ l, c k*c l*(∑ x,productMass x*basisProd (fun i => (b i).funval) k x*basisProd (fun i => (b i).funval) l x) := by
      calc
        _ = ∑ x, ∑ k, ∑ l, c k*c l*(productMass x*basisProd (fun i => (b i).funval) k x*basisProd (fun i => (b i).funval) l x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _; ring
        _ = ∑ k, ∑ x, ∑ l, c k*c l*(productMass x*basisProd (fun i => (b i).funval) k x*basisProd (fun i => (b i).funval) l x) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [product_orthogonal b]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · simp [pow_two]
      · intro l _ hl; simp [Ne.symm hl]
      · simp

def realTruncate (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ) (m : ι → ℕ) (d : ℕ) (x : ∀ i,A i) : ℝ :=
  ∑ k, if (∑ i ∈ basisSupport (fun i => (b i).zero) k,m i) ≤ d then
    realCoeff b f k * basisProd (fun i => (b i).funval) k x else 0

theorem realTruncate_error (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ) (m : ι → ℕ) (d : ℕ) :
    (∑ x,productMass x*(f x-realTruncate b f m d x)^2) =
      ∑ k, if d < ∑ i ∈ basisSupport (fun i => (b i).zero) k,m i then (realCoeff b f k)^2 else 0 := by
  classical
  let c (k : ∀ i,A i) := if d < ∑ i ∈ basisSupport (fun i => (b i).zero) k,m i then realCoeff b f k else 0
  have he (x : ∀ i,A i) : f x-realTruncate b f m d x = ∑ k,c k*basisProd (fun i => (b i).funval) k x := by
    unfold realTruncate
    conv_lhs => rw [realCoeff_inversion b f x]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : (∑ i ∈ basisSupport (fun i => (b i).zero) k, m i) ≤ d
    · simp [c,h,Nat.not_lt.mpr h]
    · simp [c,h,Nat.lt_of_not_ge h]
  simp_rw [he]
  rw [expansion_energy]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [c]
  split_ifs <;> simp

end
end Product
end WeightedCRT
