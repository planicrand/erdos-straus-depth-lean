import QuarterBarrier.Manuscript.Bridges

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

variable {I : Type*} [Fintype I]

def matrixRow (A : I → I → ℝ) (u : I → ℝ) (i : I) : ℝ := ∑ j, A i j * u j
def quadratic (A : I → I → ℝ) (x : I → ℝ) : ℝ := ∑ i, x i * matrixRow A x i

/-- Ground-state identity. The special test vector from the paper can be
used without a Perron--Frobenius theorem for proving the sign of the form. -/
theorem ground_state_identity (A : I → I → ℝ) (u y : I → ℝ)
    (hs : ∀ i j, A i j = A j i) :
    quadratic A (fun i => u i*y i) =
      (∑ i, u i * matrixRow A u i * (y i)^2) +
      (∑ i, ∑ j, (-A i j) * u i * u j * (y i-y j)^2)/2 := by
  unfold quadratic matrixRow
  have hsym : (∑ i, ∑ j, A i j*u i*u j*(y j)^2) =
      ∑ i, ∑ j, A i j*u i*u j*(y i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
    ring
  have hrow : (∑ i, u i*(∑ j, A i j*u j)*(y i)^2) =
      ∑ i, ∑ j, A i j*u i*u j*(y i)^2 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hquad : (∑ i, u i*y i * (∑ j, A i j*(u j*y j))) =
      ∑ i, ∑ j, A i j*u i*u j*y i*y j := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have henergy : (∑ i, ∑ j, -A i j*u i*u j*(y i-y j)^2) =
      -(∑ i, ∑ j, A i j*u i*u j*(y i)^2) -
      (∑ i, ∑ j, A i j*u i*u j*(y j)^2) +
      2*(∑ i, ∑ j, A i j*u i*u j*y i*y j) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hrow,hquad,henergy,hsym]
  ring

/-- Lower coercivity directly from the sign of the paper's row identity.
The scalar eta can be the minimum of b_i/u_i over the finite state space. -/
theorem ground_state_lower (A : I → I → ℝ) (u b x : I → ℝ) (s η : ℝ)
    (hs : ∀ i j, A i j = A j i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hu : ∀ i, 0 < u i) (hrow : ∀ i, matrixRow A u i = s*b i)
    (hb : ∀ i, η*u i ≤ b i) (hη : 0 ≤ η) (hs₀ : 0 ≤ s) :
    s*η*(∑ i, (x i)^2) ≤ quadratic A x := by
  let y := fun i => x i/u i
  have he : (fun i => u i*y i) = x := by
    funext i
    unfold y
    field_simp [(hu i).ne']
  have h := ground_state_identity A u y hs
  rw [he] at h
  have hnon : 0 ≤ (∑ i, ∑ j, (-A i j)*u i*u j*(y i-y j)^2) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (hu i).le)
        (hu j).le) (sq_nonneg _)
  have hx : s*η*(∑ i, (x i)^2) ≤ ∑ i, u i*matrixRow A u i*(y i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hrow, ← congrFun he i]
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) hs₀)
      (mul_nonneg (hu i).le (sq_nonneg (y i)))
    calc
      s*η*(u i*y i)^2 = (s*(η*u i))*(u i*(y i)^2) := by ring
      _ ≤ (s*b i)*(u i*(y i)^2) := hi
      _ = _ := by ring
  linarith

theorem ground_state_test (A : I → I → ℝ) (u b : I → ℝ) (s : ℝ)
    (hrow : ∀ i, matrixRow A u i = s*b i) :
    quadratic A u = s*(∑ i, u i*b i) := by
  unfold quadratic
  simp only [hrow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms ground_state_identity
#print axioms ground_state_lower
#print axioms ground_state_test

/-- A finite symmetric Z-matrix with a positive test vector whose image is
a scalar times another positive vector has a negative direction exactly
when the scalar is negative. For the paper's matrix this gives the
strict part of the threshold once the basis compression is identified. -/
theorem ground_state_negative_iff [Nonempty I]
    (A : I → I → ℝ) (u b : I → ℝ) (s : ℝ)
    (hs : ∀ i j, A i j = A j i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hu : ∀ i, 0 < u i) (hb : ∀ i, 0 < b i)
    (hrow : ∀ i, matrixRow A u i = s*b i) :
    (∃ x : I → ℝ, quadratic A x < 0) ↔ s < 0 := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra! hn
    have h := ground_state_lower A u b x s 0 hs hoff hu hrow
      (fun i => by simpa using (hb i).le) le_rfl hn
    linarith
  · intro hs₀
    refine ⟨u,?_⟩
    rw [ground_state_test A u b s hrow]
    apply mul_neg_of_neg_of_pos hs₀
    apply Finset.sum_pos
    · exact fun i _ => mul_pos (hu i) (hb i)
    · simp

#print axioms ground_state_negative_iff
end
end QuarterBarrier.Manuscript
