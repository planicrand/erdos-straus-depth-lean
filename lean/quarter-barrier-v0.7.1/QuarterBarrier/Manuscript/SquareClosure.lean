import QuarterBarrier.Manuscript.RayleighProof
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

private theorem bernoulliWeight_nonneg {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (y : Fin n → Bool) : 0 ≤ bernoulliWeight p y := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [(hp i).1, (hp i).2]

private theorem Sval_zero_or_one_le {n : ℕ} (y : Fin n → Bool) :
    Sval y = 0 ∨ (1 : ℝ) ≤ Sval y := by
  classical
  by_cases h : ∃ i, y i = true
  · obtain ⟨i, hi⟩ := h
    right
    unfold Sval
    have he : (if y i then (1:ℝ) else 0) = 1 := by simp [hi]
    have ht := Finset.single_le_sum (f := fun j : Fin n => if y j then (1:ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    rwa [he] at ht
  · left
    unfold Sval
    apply Finset.sum_eq_zero
    intro i _
    have hi : y i = false := by cases he : y i <;> simp_all
    simp [hi]

private theorem Sval_zero_point {n : ℕ} (y : Fin n → Bool) (hy : Sval y = 0) :
    y = fun _ => false := by
  funext i
  cases he : y i
  · rfl
  · exfalso
    have hi : (1 : ℝ) ≤ Sval y := by
      unfold Sval
      have h : (if y i then (1:ℝ) else 0) = 1 := by simp [he]
      have ht := Finset.single_le_sum (f := fun j : Fin n => if y j then (1:ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      rwa [h] at ht
    linarith

private def loss {n : ℕ} (p : Fin n → ℝ) (Q : (Fin n → Bool) → ℝ) : ℝ :=
  integral (bernoulliWeight p) (fun y => (Sval y - 1)*Q y^2)

private theorem loss_eq_sub {n : ℕ} (p : Fin n → ℝ) (Q : (Fin n → Bool) → ℝ) :
    loss p Q = integral (bernoulliWeight p) (fun y => Sval y * Q y^2) -
      integral (bernoulliWeight p) (fun y => Q y^2) := by
  unfold loss integral
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem square_integral_eq_loss {n : ℕ} (p : Fin n → ℝ)
    (Q : (Fin n → Bool) → ℝ) (c : ℝ) :
    integral (bernoulliWeight p) (fun y => c*(1-Sval y)*Q y^2) = -c * loss p Q := by
  unfold loss integral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Existence of a positive square-form minorant is exactly a negative direction
for the shifted Bernoulli multiplication form. The pointwise condition adds no
constraint after rescaling, including for the empty cube. -/
theorem squareMinorant_iff_negative_loss {n k : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    squareMinorant p k ↔ ∃ Q, degreeLE k Q ∧
      integral (bernoulliWeight p) (fun y => (Sval y - 1)*Q y^2) < 0 := by
  constructor
  · rintro ⟨c,Q,hc,hQ,_,hpos⟩
    rw [square_integral_eq_loss] at hpos
    refine ⟨Q,hQ,?_⟩
    change loss p Q < 0
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith : -c ≤ 0) hn)) hpos
  · rintro ⟨Q,hQ,hneg⟩
    change loss p Q < 0 at hneg
    let z : Fin n → Bool := fun _ => false
    have hz : Q z ≠ 0 := by
      intro he
      apply (not_le_of_gt hneg)
      unfold loss integral
      apply Finset.sum_nonneg
      intro y _
      rcases Sval_zero_or_one_le y with hzero | hpos
      · have hy : y = z := Sval_zero_point y hzero
        simp [hy, he]
      · exact mul_nonneg (bernoulliWeight_nonneg p hp y)
          (mul_nonneg (by linarith) (sq_nonneg _))
    let c : ℝ := (Q z ^ 2)⁻¹
    have hc : 0 < c := inv_pos.mpr (sq_pos_of_ne_zero hz)
    refine ⟨c,Q,hc,hQ, ?_, ?_⟩
    · intro y
      apply square_scaling_bound _ _ _ (Sval_zero_or_one_le y) hc.le
      intro hy
      have hval : y = z := Sval_zero_point y hy
      subst y
      exact le_of_eq (inv_mul_cancel₀ (pow_ne_zero 2 hz))
    · rw [square_integral_eq_loss]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hneg

def squareBernoulliEval (p : ℝ) (f : Bool → ℝ) : ℝ := (1-p)*f false + p*f true

theorem squareTensorEval {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (f : ∀ i : I, Bool → ℝ) :
    integral (bernoulliWeight p) (fun y => ∏ i, f i (y i)) =
    ∏ i, squareBernoulliEval (p i) (f i) := by
  classical
  unfold integral bernoulliWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1-p i) * f i b)]
  simp [squareBernoulliEval, add_comm]

private def bit (x : Bool) : ℝ := if x then 1 else 0
private def centeredBit (p : ℝ) (x : Bool) : ℝ := (p - bit x)/(1-p)
private def basisBit (p : ℝ) (included : Prop) [Decidable included] (x : Bool) : ℝ :=
  if included then centeredBit p x else 1

private theorem localEval (p : ℝ) (hp : p < 1) (a b : Prop) [Decidable a] [Decidable b] :
    squareBernoulliEval p (fun x => basisBit p a x * basisBit p b x) =
      if a ↔ b then (if a then p/(1-p) else 1) else 0 := by
  have h : 1-p ≠ 0 := by linarith
  by_cases h1 : a <;> by_cases h2 : b <;>
    simp [h1,h2,basisBit, centeredBit, bit, squareBernoulliEval, div_self h] <;>
    field_simp <;> ring

private theorem localEvalMul (p : ℝ) (hp : p < 1) (a b : Prop)
    [Decidable a] [Decidable b] :
    squareBernoulliEval p (fun x => bit x * (basisBit p a x * basisBit p b x)) =
      if a ↔ b then p else -p := by
  have h : 1-p ≠ 0 := by linarith
  by_cases h1 : a <;> by_cases h2 : b <;>
    simp [h1,h2,basisBit, centeredBit, bit, squareBernoulliEval, div_self h] <;>
    field_simp <;> ring

def squareState {I : Type*} (p : I → ℝ) (J : Finset I) (y : I → Bool) : ℝ := by
  classical
  exact ∏ i ∈ J, centeredBit (p i) (y i)

def squareWeight {I : Type*} (p : I → ℝ) (J : Finset I) : ℝ :=
  ∏ i ∈ J, p i / (1-p i)

private theorem state_univ {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (J : Finset I) (y : I → Bool) :
    squareState p J y = ∏ i, basisBit (p i) (i ∈ J) (y i) := by
  classical
  unfold squareState basisBit
  rw [← Finset.prod_filter]
  congr
  ext i
  simp

private theorem weight_univ {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (J : Finset I) :
    squareWeight p J = ∏ i, (if i ∈ J then p i/(1-p i) else 1) := by
  classical
  unfold squareWeight
  rw [← Finset.prod_filter]
  congr
  ext i
  simp

/-- Signed volume-rescaled centered monomials are exactly orthogonal. -/
theorem squareState_orthogonal {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (hp : ∀ i, p i < 1)
    (J K : Finset I) :
    integral (bernoulliWeight p) (fun y => squareState p J y * squareState p K y) =
      if J = K then squareWeight p J else 0 := by
  classical
  have hLoc (i : I) := localEval (p i) (hp i) (i ∈ J) (i ∈ K)
  have he (y : I → Bool) : squareState p J y * squareState p K y =
      ∏ i, basisBit (p i) (i ∈ J) (y i) * basisBit (p i) (i ∈ K) (y i) := by
    rw [state_univ,state_univ,Finset.prod_mul_distrib]
  simp_rw [he]
  rw [squareTensorEval p (fun i x => basisBit (p i) (i ∈ J) x * basisBit (p i) (i ∈ K) x)]
  simp_rw [hLoc]
  split_ifs with h
  · subst K
    simpa using (weight_univ p J).symm
  · have hx : ∃ i, ¬(i ∈ J ↔ i ∈ K) := by
      by_contra! hn
      exact h (Finset.ext hn)
    obtain ⟨i,hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Single-coordinate multiplication after tensorization. If any coordinate
other than i differs, its centered factor has expectation zero. Otherwise
the sign of the coupling records whether membership at i differs. -/
theorem squareState_coordinate_gram {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i < 1) (i : I) (J K : Finset I) :
    integral (bernoulliWeight p) (fun y => bit (y i) * (squareState p J y * squareState p K y)) =
      if J.erase i = K.erase i then
        (if i ∈ J ↔ i ∈ K then p i else -p i) * squareWeight p (J.erase i)
      else 0 := by
  classical
  let f := fun j x => if j = i then bit x * (basisBit (p j) (j ∈ J) x * basisBit (p j) (j ∈ K) x)
      else basisBit (p j) (j ∈ J) x * basisBit (p j) (j ∈ K) x
  have hf (y : I → Bool) :
      (∏ j, f j (y j)) = bit (y i) * (squareState p J y * squareState p K y) := by
    have hcalc : (∏ j, f j (y j)) =
        ∏ j, (if j = i then bit (y j) else 1) *
          (basisBit (p j) (j ∈ J) (y j) * basisBit (p j) (j ∈ K) (y j)) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i <;> simp [f,h]
    rw [hcalc, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq', state_univ]
  simp_rw [← hf]
  rw [squareTensorEval]
  have hsplit : ∏ j, squareBernoulliEval (p j) (f j) =
      squareBernoulliEval (p i) (f i) * ∏ j ∈ Finset.univ.erase i, squareBernoulliEval (p j) (f j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [hsplit]
  have hf1 : squareBernoulliEval (p i) (f i) = if i ∈ J ↔ i ∈ K then p i else -p i := by
    simpa [f] using localEvalMul (p i) (hp i) (i ∈ J) (i ∈ K)
  rw [hf1]
  have hf2 (j : I) (hj : j ∈ (Finset.univ : Finset I).erase i) :
      squareBernoulliEval (p j) (f j) =
      if j ∈ J ↔ j ∈ K then (if j ∈ J then p j/(1-p j) else 1) else 0 := by
    have hn := (Finset.mem_erase.mp hj).1
    simpa [f,hn] using localEval (p j) (hp j) (j ∈ J) (j ∈ K)
  rw [Finset.prod_congr rfl hf2]
  by_cases h : J.erase i = K.erase i
  · rw [ite_eq_left h]
    congr 1
    have hsame (j : I) (hj : j ∈ (Finset.univ : Finset I).erase i) :
        (j ∈ J ↔ j ∈ K) := by
      have hn := (Finset.mem_erase.mp hj).1
      have he := congrArg (fun S : Finset I => j ∈ S) h
      simpa [Finset.mem_erase, hn] using he
    rw [Finset.prod_congr rfl (fun j hj => if_pos (hsame j hj))]
    unfold squareWeight
    rw [← Finset.prod_filter]
    congr
    ext j
    simp [and_comm]
  · rw [ite_eq_right h]
    have hx : ∃ j ∈ (Finset.univ : Finset I).erase i, ¬(j ∈ J ↔ j ∈ K) := by
      by_contra! hn
      apply h
      ext j
      by_cases he : j = i
      · simp [he]
      · simpa [Finset.mem_erase,he] using hn j (by simp [he])
    obtain ⟨j,hj,hn⟩ := hx
    rw [Finset.prod_eq_zero hj (by simp [hn]), mul_zero]

private def degrees (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun J : Finset (Fin n) => J.card ≤ k)

private theorem mem_degrees {n k : ℕ} {J : Finset (Fin n)} :
    J ∈ degrees n k ↔ J.card ≤ k := by simp [degrees]

private theorem prod_scalar_change {n k : ℕ}
    (f g : Fin n → (Fin n → Bool) → ℝ) (r s : Fin n → ℝ)
    (hf : ∀ i y, f i y = r i*g i y + s i)
    (a : Finset (Fin n) → ℝ) :
    ∃ b : Finset (Fin n) → ℝ, ∀ y : Fin n → Bool,
      (∑ J ∈ degrees n k, a J * ∏ i ∈ J, f i y) =
      ∑ K ∈ degrees n k, b K * ∏ i ∈ K, g i y := by
  classical
  let C J K := a J * (∏ i ∈ K, r i) * ∏ i ∈ J \ K, s i
  let L := degrees n k
  let b K := ∑ J ∈ L, if K ⊆ J then C J K else 0
  refine ⟨b,fun y => ?_⟩
  change (∑ J ∈ L, a J * ∏ i ∈ J, f i y) = ∑ K ∈ L, b K * ∏ i ∈ K, g i y
  have hJ (J : Finset (Fin n)) (hJL : J ∈ L) :
      a J * (∏ i ∈ J, f i y) =
      ∑ K ∈ L, (if K ⊆ J then C J K else 0) * (∏ i ∈ K, g i y) := by
    simp_rw [hf]
    rw [Finset.prod_add, Finset.mul_sum]
    have hpow : L.filter (fun K => K ⊆ J) = J.powerset := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨And.right, fun h => ⟨mem_degrees.mpr ((Finset.card_le_card h).trans
        (mem_degrees.mp hJL)), h⟩⟩
    simp_rw [ite_mul,zero_mul,← Finset.sum_filter]
    rw [hpow]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    rw [Finset.prod_mul_distrib]
    dsimp [C]
    ring
  calc
    _ = ∑ J ∈ L, ∑ K ∈ L, (if K ⊆ J then C J K else 0) * (∏ i ∈ K, g i y) :=
      Finset.sum_congr rfl hJ
    _ = _ := by rw [Finset.sum_comm]; simp_rw [b, Finset.sum_mul]

/-- Boolean coordinate degree and the degree of the centered Bernoulli
expansion agree exactly, in both directions and at every cutoff. -/
theorem degreeLE_centered_iff {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i < 1)
    (Q : (Fin n → Bool) → ℝ) :
    degreeLE k Q ↔ ∃ a : Finset (Fin n) → ℝ,
      ∀ y, Q y = ∑ J ∈ degrees n k, a J * squareState p J y := by
  let X := fun (i : Fin n) (y : Fin n → Bool) => bit (y i)
  let Y := fun (i : Fin n) (y : Fin n → Bool) => centeredBit (p i) (y i)
  have hc (i : Fin n) : 1-p i ≠ 0 := by have := hp i; linarith
  constructor
  · rintro ⟨a,ha⟩
    have hX : ∀ i y, X i y = (p i - 1)*Y i y + p i := by
      intro i y
      unfold X Y centeredBit
      field_simp [hc i]
      ring
    obtain ⟨b,hb⟩ := prod_scalar_change (k := k) X Y _ _ hX a
    exact ⟨b,fun y => (ha y).trans (hb y)⟩
  · rintro ⟨a,ha⟩
    have hY : ∀ i y, Y i y = (-1/(1-p i))*X i y + p i/(1-p i) := by
      intro i y
      unfold X Y centeredBit
      ring
    obtain ⟨b,hb⟩ := prod_scalar_change (k := k) Y X _ _ hY a
    exact ⟨b,fun y => (ha y).trans (hb y)⟩

private def squareGram {n : ℕ} (p : Fin n → ℝ) (J K : Finset (Fin n)) : ℝ :=
  integral (bernoulliWeight p) (fun y => (Sval y - 1)*(squareState p J y * squareState p K y))

private def coordinateGram {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (J K : Finset (Fin n)) :=
  integral (bernoulliWeight p) (fun y => bit (y i)*(squareState p J y * squareState p K y))

private theorem squareGram_split {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i < 1)
    (J K : Finset (Fin n)) :
    squareGram p J K = (∑ i, coordinateGram p i J K) - if J = K then squareWeight p J else 0 := by
  rw [← squareState_orthogonal p hp]
  unfold squareGram coordinateGram integral
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  unfold Sval
  change bernoulliWeight p y * (((∑ i, bit (y i))-1)*_) = _
  simp_rw [sub_mul, one_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]

private theorem squareGram_symm {n : ℕ} (p : Fin n → ℝ) (J K : Finset (Fin n)) :
    squareGram p J K = squareGram p K J := by
  unfold squareGram
  congr 1
  funext y
  rw [mul_comm (squareState p J y)]

private theorem erase_eq_same_membership {I : Type*} [DecidableEq I]
    {J K : Finset I} {i : I} (he : J.erase i = K.erase i) (hi : i ∈ J ↔ i ∈ K) :
    J = K := by
  ext j
  by_cases hj : j = i
  · simpa [hj] using hi
  · have ht := Finset.ext_iff.mp he j
    simpa [Finset.mem_erase,hj] using ht

private theorem squareWeight_pos {I : Type*} (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (J : Finset I) : 0 < squareWeight p J := by
  unfold squareWeight
  exact Finset.prod_pos (fun i _ => div_pos (hp i).1 (sub_pos.mpr (hp i).2))

private theorem squareGram_offdiag {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) {J K : Finset (Fin n)} (h : J ≠ K) :
    squareGram p J K ≤ 0 := by
  rw [squareGram_split p (fun i => (hp i).2), ite_eq_right h, sub_zero]
  apply Finset.sum_nonpos
  intro i _
  unfold coordinateGram
  rw [squareState_coordinate_gram p (fun j => (hp j).2)]
  by_cases he : J.erase i = K.erase i
  · have hn : ¬(i ∈ J ↔ i ∈ K) := fun hi => h (erase_eq_same_membership he hi)
    rw [ite_eq_left he, ite_eq_right hn]
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith [(hp i).1])
    exact (squareWeight_pos p hp _).le
  · simp [he]

private abbrev DegreeIndex (n k : ℕ) := {J // J ∈ degrees n k}

private def stateExpansion {n k : ℕ} (p : Fin n → ℝ) (x : DegreeIndex n k → ℝ)
    (y : Fin n → Bool) : ℝ := ∑ J, x J * squareState p J.1 y

private theorem stateExpansion_degree {n k : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i < 1) (x : DegreeIndex n k → ℝ) :
    degreeLE k (stateExpansion p x) := by
  classical
  apply (degreeLE_centered_iff p hp _).mpr
  let a : Finset (Fin n) → ℝ := fun J => if h : J ∈ degrees n k then x ⟨J,h⟩ else 0
  refine ⟨a, ?_⟩
  intro y
  unfold stateExpansion
  rw [← Finset.sum_coe_sort (degrees n k)]
  apply Finset.sum_congr rfl
  intro J _
  simp [a,J.2]

private theorem degree_stateExpansion {n k : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i < 1) (Q : (Fin n → Bool) → ℝ) (hQ : degreeLE k Q) :
    ∃ x : DegreeIndex n k → ℝ, Q = stateExpansion p x := by
  obtain ⟨a,ha⟩ := (degreeLE_centered_iff p hp Q).mp hQ
  refine ⟨fun J => a J.1, ?_⟩
  funext y
  rw [ha,stateExpansion]
  exact (Finset.sum_coe_sort (degrees n k) (fun J => a J * squareState p J y)).symm

private theorem stateExpansion_square_bilin {n k : ℕ} (p : Fin n → ℝ)
    (x : DegreeIndex n k → ℝ) (W : (Fin n → Bool) → ℝ) :
    integral (bernoulliWeight p) (fun y => W y * stateExpansion p x y ^ 2) =
      quadratic (fun J K : DegreeIndex n k =>
        integral (bernoulliWeight p) (fun y => W y*(squareState p J.1 y * squareState p K.1 y))) x := by
  have hterm (y : Fin n → Bool) :
      bernoulliWeight p y*(W y * stateExpansion p x y ^ 2) =
      ∑ J, ∑ K, x J * x K * (bernoulliWeight p y*(W y *
        (squareState p J.1 y * squareState p K.1 y))) := by
    unfold stateExpansion
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    apply Finset.sum_congr rfl
    intro K _
    ring
  unfold quadratic matrixRow integral
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The compressed weighted cube matrix gives the actual shifted quadratic
form on all bounded-degree polynomials. -/
theorem stateExpansion_loss {n k : ℕ} (p : Fin n → ℝ) (x : DegreeIndex n k → ℝ) :
    loss p (stateExpansion p x) =
      quadratic (fun J K : DegreeIndex n k => squareGram p J.1 K.1) x :=
  stateExpansion_square_bilin p x (fun y => Sval y - 1)

theorem stateExpansion_norm {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i < 1)
    (x : DegreeIndex n k → ℝ) :
    integral (bernoulliWeight p) (fun y => stateExpansion p x y ^ 2) =
      ∑ J, squareWeight p J.1 * (x J)^2 := by
  have h := stateExpansion_square_bilin p x (fun _ => 1)
  simp only [one_mul, squareState_orthogonal p hp] at h
  rw [h]
  unfold quadratic matrixRow
  apply Finset.sum_congr rfl
  intro J _
  classical
  have he (K : DegreeIndex n k) : J.1 = K.1 ↔ J = K := Subtype.val_inj
  simp_rw [he, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ J)]
  ring

private def switched {I : Type*} [DecidableEq I] (i : I) (J : Finset I) : Finset I :=
  if i ∈ J then J.erase i else insert i J

private theorem switched_mem {I : Type*} [DecidableEq I] (i : I) (J : Finset I) :
    i ∈ switched i J ↔ i ∉ J := by
  by_cases h : i ∈ J <;> simp [switched,h]

private theorem switched_ne {I : Type*} [DecidableEq I] (i : I) (J : Finset I) :
    switched i J ≠ J := by
  intro h
  have h1 := switched_mem i J
  rw [h] at h1
  tauto

private theorem switched_erase {I : Type*} [DecidableEq I] (i : I) (J : Finset I) :
    (switched i J).erase i = J.erase i := by
  by_cases h : i ∈ J <;> simp [switched,h]

private theorem same_erase_switched {I : Type*} [DecidableEq I] {i : I} {J K : Finset I}
    (he : J.erase i = K.erase i) : K = J ∨ K = switched i J := by
  by_cases h : i ∈ K ↔ i ∈ J
  · exact Or.inl (erase_eq_same_membership he.symm h)
  · refine Or.inr (erase_eq_same_membership (he.symm.trans (switched_erase i J).symm) ?_)
    rw [switched_mem]
    tauto

private def levelU {n : ℕ} (k : ℕ) (J : Finset (Fin n)) : ℝ :=
  ((k : ℝ)+1-J.card)

private theorem coordinate_row {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i < 1)
    (J : Finset (Fin n)) (hJ : J ∈ degrees n k) (i : Fin n) :
    (∑ K ∈ degrees n k, coordinateGram p i J K * levelU k K) =
      (if i ∈ J then 1-p i else p i) * squareWeight p J *
        (levelU k J - (if i ∈ J then (k:ℝ)+2-J.card else (k:ℝ)-J.card)) := by
  classical
  let T := switched i J
  let a := p i * squareWeight p (J.erase i)
  have hTn : T ≠ J := switched_ne i J
  have hterm (K : Finset (Fin n)) :
      coordinateGram p i J K * levelU k K =
      (if K = J then a * levelU k J else 0) +
        (if K = T then -a * levelU k T else 0) := by
    unfold coordinateGram
    rw [squareState_coordinate_gram p hp]
    by_cases hK : K = J
    · subst K
      simp [hTn.symm,a]
    by_cases hS : K = T
    · subst K
      have he : J.erase i = T.erase i := (switched_erase i J).symm
      have hn : ¬ (i ∈ J ↔ i ∈ T) := by unfold T; rw [switched_mem]; tauto
      simp [hK,he,hn,a,neg_mul]
    · have he : J.erase i ≠ K.erase i := by
        intro he
        exact (same_erase_switched he).elim hK hS
      simp [hK,hS,he]
  simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hJ]
  have ha : a = (if i ∈ J then 1-p i else p i) * squareWeight p J := by
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi]
      unfold a squareWeight
      rw [← Finset.mul_prod_erase J _ hi]
      have hc : 1-p i ≠ 0 := by linarith [hp i]
      field_simp [hc]
    · simp [a,hi,Finset.erase_eq_of_notMem]
  rw [← ha]
  by_cases hi : i ∈ J
  · have he : T = J.erase i := by simp [T,switched,hi]
    have hCard := Finset.card_erase_add_one hi
    have hmem : T ∈ degrees n k := by
      rw [he,mem_degrees]
      have := mem_degrees.mp hJ
      omega
    rw [ite_eq_left hmem,ite_eq_left hi]
    have hlevel : levelU k T = (k:ℝ)+2-J.card := by
      have hc' : ((J.erase i).card:ℝ) + 1 = J.card := by exact_mod_cast hCard
      unfold levelU
      rw [he]
      linarith
    rw [hlevel]
    ring
  · have he : T = insert i J := by simp [T,switched,hi]
    have hCard := Finset.card_insert_of_notMem hi
    have hlevel : levelU k T = (k:ℝ)-J.card := by
      simp [levelU,he,hCard]
    rw [ite_eq_right hi]
    by_cases hmem : T ∈ degrees n k
    · rw [ite_eq_left hmem,hlevel]
      ring
    · rw [ite_eq_right hmem]
      have hc' : J.card = k := by
        rw [mem_degrees, he,hCard] at hmem
        have := mem_degrees.mp hJ
        omega
      simp [hc']

private theorem squareGram_row {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i < 1)
    (J : DegreeIndex n k) :
    matrixRow (fun J K : DegreeIndex n k => squareGram p J.1 K.1)
      (fun K => levelU k K.1) J = ((∑ i, p i) - (k:ℝ)-1) * squareWeight p J.1 := by
  classical
  unfold matrixRow
  rw [Finset.sum_coe_sort (degrees n k) (fun K => squareGram p J.1 K * levelU k K)]
  simp_rw [squareGram_split p hp, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [coordinate_row p hp J.1 J.2]
  have hl : ∀ i : Fin n,
      ((if i ∈ J.1 then 1-p i else p i) * squareWeight p J.1 *
        (levelU k J.1 - (if i ∈ J.1 then (k:ℝ)+2-J.1.card else (k:ℝ)-J.1.card))) =
      (if i ∈ J.1 then p i - 1 else p i) * squareWeight p J.1 := by
    intro i
    by_cases h : i ∈ J.1 <;> simp [h,levelU] <;> ring
  simp_rw [hl]
  rw [show (∑ K ∈ degrees n k, (if J.1 = K then squareWeight p J.1 else 0) * levelU k K) =
      squareWeight p J.1 * levelU k J.1 by
    simp_rw [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq,ite_eq_left J.2]]
  rw [← Finset.sum_mul]
  rw [mul_comm (squareWeight p J.1), ← sub_mul]
  congr 1
  have he (i : Fin n) :
      (if i ∈ J.1 then p i - 1 else p i) = p i - (if i ∈ J.1 then 1 else 0) := by
    by_cases h : i ∈ J.1 <;> simp [h]
  simp_rw [he,Finset.sum_sub_distrib]
  have hc : (∑ i : Fin n, if i ∈ J.1 then (1:ℝ) else 0) = J.1.card := by
    rw [← Finset.sum_filter]
    simp
  rw [hc]
  unfold levelU
  rw [← Finset.sum_mul]
  ring

private theorem degreeIndex_nonempty (n k : ℕ) : Nonempty (DegreeIndex n k) :=
  ⟨⟨∅,mem_degrees.mpr (by simp)⟩⟩

private theorem levelU_pos {n k : ℕ} (J : DegreeIndex n k) : 0 < levelU k J.1 := by
  have h : (J.1.card : ℝ) ≤ k := by exact_mod_cast mem_degrees.mp J.2
  unfold levelU
  linarith

private theorem ground_state_weighted_lower {I : Type*} [Fintype I]
    (A : I → I → ℝ) (u b x : I → ℝ) (s U : ℝ)
    (hs : ∀ i j, A i j = A j i) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hu : ∀ i, 0 < u i ∧ u i ≤ U) (hU : 0 < U) (hb : ∀ i, 0 ≤ b i)
    (hrow : ∀ i, matrixRow A u i = s*b i) (hs₀ : 0 ≤ s) :
    s/U*(∑ i, b i * (x i)^2) ≤ quadratic A x := by
  let y := fun i => x i/u i
  have he : (fun i => u i*y i) = x := by
    funext i
    unfold y
    field_simp [(hu i).1.ne']
  have h := ground_state_identity A u y hs
  rw [he] at h
  have hnon : 0 ≤ (∑ i, ∑ j, (-A i j)*u i*u j*(y i-y j)^2) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (hu i).1.le)
        (hu j).1.le) (sq_nonneg _)
  have hx : s/U*(∑ i, b i*(x i)^2) ≤ ∑ i, u i*matrixRow A u i*(y i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hrow, ← congrFun he i]
    have hi : u i/U ≤ 1 := (div_le_one hU).mpr (hu i).2
    calc
      _ = (u i/U)*(u i*(s*b i)*(y i)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (hu i).1.le (mul_nonneg hs₀ (hb i))) (sq_nonneg _)) hi
  linarith

private def secondMoment {n : ℕ} (p : Fin n → ℝ) (Q : (Fin n → Bool) → ℝ) : ℝ :=
  integral (bernoulliWeight p) (fun y => Q y^2)

private def ratioSet {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : Set ℝ :=
  {r | ∃ Q : (Fin n → Bool) → ℝ, degreeLE k Q ∧ 0 < secondMoment p Q ∧
    r = integral (bernoulliWeight p) (fun y => Sval y * Q y^2) / secondMoment p Q}

private theorem ratioSet_bddBelow {n k : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1) : BddBelow (ratioSet p k) := by
  refine ⟨0,?_⟩
  rintro r ⟨Q,_,hQ,rfl⟩
  apply div_nonneg _ hQ.le
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg (bernoulliWeight_nonneg p (fun i => ⟨(hp i).1.le, (hp i).2.le⟩) y)
  apply mul_nonneg _ (sq_nonneg _)
  rcases Sval_zero_or_one_le y with h | h <;> linarith

private def ratio {n : ℕ} (p : Fin n → ℝ) (Q : (Fin n → Bool) → ℝ) : ℝ :=
  integral (bernoulliWeight p) (fun y => Sval y * Q y^2) / secondMoment p Q

private theorem ratio_sub_one {n : ℕ} (p : Fin n → ℝ) (Q : (Fin n → Bool) → ℝ)
    (hQ : 0 < secondMoment p Q) :
    ratio p Q - 1 = loss p Q / secondMoment p Q := by
  unfold ratio
  rw [loss_eq_sub, sub_div]
  change _ = _ - secondMoment p Q / secondMoment p Q
  rw [div_self hQ.ne']

/-- Exact sign of the Rayleigh infimum, with no eigenvector-existence premise. -/
theorem square_rho_sign {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) :
    SignType.sign (rho p k - 1) = SignType.sign ((∑ i, p i) - (k:ℝ) - 1) := by
  classical
  letI := degreeIndex_nonempty n k
  let b : DegreeIndex n k → ℝ := fun J => squareWeight p J.1
  let u : DegreeIndex n k → ℝ := fun J => levelU k J.1
  let A : DegreeIndex n k → DegreeIndex n k → ℝ := fun J K => squareGram p J.1 K.1
  let s := (∑ i, p i) - (k:ℝ) - 1
  let U : ℝ := (k:ℝ)+1
  let Q := stateExpansion p u
  have hprob (i : Fin n) := (hp i).2
  have hA (J K : DegreeIndex n k) : A J K = A K J := squareGram_symm p J.1 K.1
  have ha (J K : DegreeIndex n k) (hn : J ≠ K) : A J K ≤ 0 :=
    squareGram_offdiag p hp (fun he => hn (Subtype.ext he))
  have hu (J : DegreeIndex n k) : 0 < u J ∧ u J ≤ U := by
    refine ⟨levelU_pos J,?_⟩
    dsimp [u,U,levelU]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hU : 0 < U := by dsimp [U]; positivity
  have hb (J : DegreeIndex n k) : 0 < b J := squareWeight_pos p hp J.1
  have hrow (J : DegreeIndex n k) : matrixRow A u J = s*b J := squareGram_row p hprob J
  have hnorm : 0 < secondMoment p Q := by
    unfold secondMoment Q
    rw [stateExpansion_norm p hprob]
    apply Finset.sum_pos
    · exact fun J _ => mul_pos (hb J) (sq_pos_of_pos (hu J).1)
    · exact ⟨⟨∅,mem_degrees.mpr (by simp)⟩,Finset.mem_univ _⟩
  have hQ : ratio p Q ∈ ratioSet p k := ⟨Q,stateExpansion_degree p hprob u,hnorm,rfl⟩
  have hnon : (ratioSet p k).Nonempty := ⟨_,hQ⟩
  have hr : rho p k ≤ ratio p Q := csInf_le (ratioSet_bddBelow hp) hQ
  have ht : loss p Q = s*(∑ i, u i*b i) := by
    rw [stateExpansion_loss]
    exact ground_state_test A u b s hrow
  have hl : 0 < ∑ i, u i*b i := Finset.sum_pos (fun i _ => mul_pos (hu i).1 (hb i))
    ⟨⟨∅,mem_degrees.mpr (by simp)⟩,Finset.mem_univ _⟩
  have hbound (hs : 0 ≤ s) : 1+s/U ≤ rho p k := by
    change 1+s/U ≤ sInf (ratioSet p k)
    refine le_csInf hnon ?_
    rintro r ⟨P,hP,hn,rfl⟩
    obtain ⟨x,rfl⟩ := degree_stateExpansion p hprob P hP
    have hx := ground_state_weighted_lower A u b x s U hA ha hu hU
      (fun J => (hb J).le) hrow hs
    have hN : secondMoment p (stateExpansion p x) = ∑ i, b i * (x i)^2 :=
      stateExpansion_norm p hprob x
    rw [← hN, ← stateExpansion_loss p x] at hx
    have hv := (le_div_iff₀ hn).mpr hx
    rw [← ratio_sub_one p _ hn] at hv
    change 1 + s/U ≤ ratio p (stateExpansion p x)
    linarith
  change SignType.sign (rho p k - 1) = SignType.sign s
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have hn : loss p Q < 0 := ht ▸ mul_neg_of_neg_of_pos hs hl
    have hv := div_neg_of_neg_of_pos hn hnorm
    rw [← ratio_sub_one p Q hnorm] at hv
    rw [sign_neg (by linarith only [hr,hv]),sign_neg hs]
  · have hv : ratio p Q - 1 = 0 := by rw [ratio_sub_one p Q hnorm,ht,hs,zero_mul,zero_div]
    have he : rho p k - 1 = 0 := by
      have hh := hbound hs.ge
      rw [hs,zero_div,add_zero] at hh
      linarith only [hr,hv,hh]
    rw [hs,he]
  · have hv := hbound hs.le
    have hpos : 0 < s/U := div_pos hs hU
    rw [sign_pos (by linarith only [hv,hpos]),sign_pos hs]

private theorem squareMinorant_iff_rho_lt {n k : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    squareMinorant p k ↔ rho p k < 1 := by
  constructor
  · intro h
    obtain ⟨Q,hdegree,hn⟩ := (squareMinorant_iff_negative_loss
      (fun i => ⟨(hp i).1.le,(hp i).2.le⟩)).mp h
    change loss p Q < 0 at hn
    have h₁ : 0 ≤ integral (bernoulliWeight p) (fun y => Sval y * Q y^2) := by
      apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg (bernoulliWeight_nonneg p (fun i => ⟨(hp i).1.le,(hp i).2.le⟩) y)
        (mul_nonneg (by rcases Sval_zero_or_one_le y with h | h <;> linarith) (sq_nonneg _))
    have h₂ : 0 < secondMoment p Q := by
      rw [loss_eq_sub] at hn
      unfold secondMoment
      linarith
    have hQ : ratio p Q ∈ ratioSet p k := ⟨Q,hdegree,h₂,rfl⟩
    have hr : rho p k ≤ ratio p Q := csInf_le (ratioSet_bddBelow hp) hQ
    have hx := div_neg_of_neg_of_pos hn h₂
    rw [← ratio_sub_one p Q h₂] at hx
    linarith only [hr,hx]
  · intro h
    have hnot : ¬ ∀ r ∈ ratioSet p k, 1 ≤ r := by
      intro hall
      classical
      letI := degreeIndex_nonempty n k
      let x : DegreeIndex n k → ℝ := fun _ => 1
      let Q := stateExpansion p x
      have hnorm : 0 < secondMoment p Q := by
        unfold secondMoment Q
        rw [stateExpansion_norm p (fun i => (hp i).2)]
        exact Finset.sum_pos (fun J _ => by simpa [x] using squareWeight_pos p hp J.1)
          ⟨⟨∅,mem_degrees.mpr (by simp)⟩,Finset.mem_univ _⟩
      have hQ : ratio p Q ∈ ratioSet p k :=
        ⟨Q,stateExpansion_degree p (fun i => (hp i).2) x,hnorm,rfl⟩
      have he : 1 ≤ rho p k := le_csInf ⟨_,hQ⟩ hall
      linarith
    push_neg at hnot
    obtain ⟨r,⟨Q,hQ,hn,rfl⟩,hr⟩ := hnot
    apply (squareMinorant_iff_negative_loss (fun i => ⟨(hp i).1.le,(hp i).2.le⟩)).mpr
    refine ⟨Q,hQ,?_⟩
    change loss p Q < 0
    have hv : ratio p Q - 1 < 0 := by unfold ratio; linarith
    rw [ratio_sub_one p Q hn] at hv
    have hz := (div_lt_iff₀ hn).mp hv
    simpa using hz

theorem exact_square_threshold_proved : ExactSquareThreshold := by
  intro n p hp
  dsimp
  constructor
  · exact fun k _ => square_rho_sign p hp
  · have hNN : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => (hp i).1.le)
    have hiff (k : ℕ) : squareMinorant p k ↔ (∑ i, p i) - 1 < (k:ℝ) := by
      rw [squareMinorant_iff_rho_lt p hp]
      have h := square_rho_sign (k := k) p hp
      have hh : rho p k - 1 < 0 ↔ (∑ i, p i) - (k:ℝ) - 1 < 0 := by
        rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]
      constructor <;> intro h
      · have := hh.mp (sub_neg.mpr h)
        linarith
      · have := hh.mpr (by linarith)
        linarith
    have he : {k : ℕ | squareMinorant p k} =
        {k : ℕ | (∑ i, p i) - 1 < (k:ℝ)} := Set.ext hiff
    rw [he]
    exact least_degree_of_strict_test _ hNN

#print axioms squareMinorant_iff_negative_loss
#print axioms squareState_orthogonal
#print axioms squareState_coordinate_gram
#print axioms degreeLE_centered_iff
#print axioms stateExpansion_loss
#print axioms stateExpansion_norm
#print axioms squareGram_row
#print axioms square_rho_sign
#print axioms exact_square_threshold_proved
end
end QuarterBarrier.Manuscript
