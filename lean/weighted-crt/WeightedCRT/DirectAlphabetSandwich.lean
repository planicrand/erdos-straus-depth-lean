import WeightedCRT.DirectAlphabetFourier
import WeightedCRT.WeightedSupportSpace

/-! Real-cost spectral truncation and a public one-sided approximation
endpoint. Uses the review patch's supportSpace and Young inequality rather
than the older integer-cost/parity route. -/
namespace WeightedCRT.DirectAlphabet
open scoped BigOperators
open BooleanAnalysis
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
variable [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]

/-- Keep just the Fourier terms whose total real cost is at most D. -/
def weightedTruncate (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ)
    (m : Fin n → ℝ) (D : ℝ) (x : ∀ i,A i) : ℝ :=
  ∑ k, if (∑ i ∈ basisSupport (fun i => (b i).zero) k,m i) ≤ D then
    realCoeff b f k * basisProd (fun i => (b i).funval) k x else 0

theorem weightedTruncate_error (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ)
    (m : Fin n → ℝ) (D : ℝ) :
    (∑ x, productMass x*(f x-weightedTruncate b f m D x)^2) =
      ∑ k, if D < ∑ i ∈ basisSupport (fun i => (b i).zero) k,m i then (realCoeff b f k)^2 else 0 := by
  classical
  let c (k : ∀ i,A i) := if D < ∑ i ∈ basisSupport (fun i => (b i).zero) k,m i then realCoeff b f k else 0
  have he (x : ∀ i,A i) : f x-weightedTruncate b f m D x = ∑ k,c k*basisProd (fun i => (b i).funval) k x := by
    unfold weightedTruncate
    conv_lhs => rw [realCoeff_inversion b f x]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [c]
    by_cases hk : D < ∑ i ∈ basisSupport (fun i => (b i).zero) k, m i
    · simp [hk,not_le_of_gt hk]
    · simp [hk,le_of_not_gt hk]
  simp_rw [he]
  rw [expansion_energy]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [c]
  split_ifs <;> simp

theorem weightedTruncate_mem (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ)
    (m : Fin n → ℝ) (D : ℝ) : weightedTruncate b f m D ∈ supportSpace m D := by
  classical
  let I := (Finset.univ : Finset (∀ i,A i)).filter (fun k =>
    (∑ i ∈ basisSupport (fun i => (b i).zero) k,m i) ≤ D)
  let g (k : ∀ i,A i) := fun x => realCoeff b f k * basisProd (fun i => (b i).funval) k x
  have he : weightedTruncate b f m D = ∑ k ∈ I, g k := by
    funext x
    simp [weightedTruncate, I, g, Finset.sum_apply, Finset.sum_filter]
  rw [he]
  apply sum_local_mem_supportSpace I m D (basisSupport (fun i => (b i).zero)) g
  · intro k hk; exact (Finset.mem_filter.mp hk).2
  · intro k _ x y hxy
    dsimp [g]
    rw [basis_depends b k x y hxy]

def indicatorDNF (F : List (AlphabetTerm A)) (x : ∀ i,A i) : ℝ :=
  if alphabetDNF F x then 1 else 0

def indicatorTerm (C : AlphabetTerm A) (x : ∀ i,A i) : ℝ := if C.holds x then 1 else 0

theorem indicatorTerm_depends (C : AlphabetTerm A) : DependsOn C.support (indicatorTerm C) := by
  intro x y h
  have he : C.holds x ↔ C.holds y := by
    unfold AlphabetTerm.holds
    constructor
    · intro hx i hi; rw [← h i hi]; exact hx i hi
    · intro hy i hi; rw [h i hi]; exact hy i hi
  simp [indicatorTerm,he]

theorem indicators_union (F : List (AlphabetTerm A)) :
    Minorant.IsUnion (Finset.univ : Finset (Fin F.length))
      (fun j => indicatorTerm (F.get j)) (indicatorDNF F) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x; unfold indicatorDNF; split_ifs <;> simp
  · intro j _ x
    change indicatorTerm (F.get j) x = 0 ∨ indicatorTerm (F.get j) x = 1
    simp only [indicatorTerm]
    split <;> simp
  · intro x
    have h (C : AlphabetTerm A) : indicatorTerm C x = 1 ↔ C.holds x := by
      by_cases hh : C.holds x <;> simp [indicatorTerm,hh]
    have hg : indicatorDNF F x = 1 ↔ ∃ C ∈ F, C.holds x := by
      unfold indicatorDNF alphabetDNF
      by_cases hh : ∃ C ∈ F, C.holds x <;> simp [hh]
    rw [hg]
    constructor
    · rintro ⟨C,hC,hCx⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hC
      exact ⟨j,Finset.mem_univ _,(h _).2 (hj.symm ▸ hCx)⟩
    · rintro ⟨j,_,hj⟩
      exact ⟨F.get j,List.get_mem F j,(h _).1 hj⟩

/-- Direct real-weight minorant: the only error condition is the explicit
numeric inequality selecting t. There is NO switching, LMN, basis or
approximation hypothesis. The caller may choose t logarithmically in s/ε. -/
theorem uniform_weighted_minorant_direct (F : List (AlphabetTerm A))
    (m : Fin n → ℝ) (W ε : ℝ) (t : ℕ) (hW : 0 < W)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ W)
    (hw : ∀ C ∈ F, (∑ i ∈ C.support,m i) ≤ W)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (ht : (1/2:ℝ)^t ≤ ε^2/(100*((F.length:ℝ)+2))) :
    ∃ L : (∀ i,A i) → ℝ, L ∈ supportSpace m (2*(400*W*((t:ℝ)+1))+W) ∧
      (∀ x, L x ≤ 1-indicatorDNF F x) ∧
      (∑ x, productMass x*((1-indicatorDNF F x)-L x)) ≤ ε := by
  classical
  let b : ∀ i, UniformBasis (A i) := canonicalBasis
  let f : (∀ i,A i) → ℝ := fun x => boolToSign (alphabetDNF F x)
  let D := 400*W*((t:ℝ)+1)
  let g := indicatorDNF F
  let P₀ := weightedTruncate b f m D
  let P : (∀ i,A i) → ℝ := fun x => (1-P₀ x)/2
  let C : Fin F.length → (∀ i,A i) → ℝ := fun j => indicatorTerm (F.get j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hf (x : ∀ i,A i) : f x=1-2*g x := by
    dsimp [f,g,indicatorDNF]
    cases alphabetDNF F x <;> norm_num [boolToSign]
  have hP₀ : (∑ x,productMass x*(f x-P₀ x)^2) ≤ 4*(1/2:ℝ)^t := by
    dsimp [P₀]
    rw [weightedTruncate_error]
    exact uniform_weighted_direct F m W t hW hm hw
  have hP : (∑ x,productMass x*(P x-g x)^2) ≤ (1/2:ℝ)^t := by
    have h (x : ∀ i,A i) : P x-g x=(f x-P₀ x)/2 := by
      dsimp [P]; rw [hf]; ring
    have hh : (∑ x,productMass x*(P x-g x)^2) =
        (1/4:ℝ)*(∑ x,productMass x*(f x-P₀ x)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; rw [h]; ring
    rw [hh]; linarith
  have hc₀ : P₀ ∈ supportSpace m D := weightedTruncate_mem b f m D
  have hc : P ∈ supportSpace m D := by
    have hsub : ((1 : (∀ i,A i) → ℝ) - P₀) ∈ supportSpace m D :=
      (supportSpace (A := A) m D).sub_mem (one_mem_supportSpace (A := A) m D hD) hc₀
    have h := (supportSpace (A := A) m D).smul_mem (1/2:ℝ) hsub
    convert h using 1
    funext x; dsimp [P]; simp [Pi.smul_apply,smul_eq_mul] <;> ring
  have hct : ∀ j ∈ (Finset.univ : Finset (Fin F.length)), C j ∈ supportSpace m W := by
    intro j _
    exact local_mem_supportSpace m W (F.get j).support _ (hw _ (List.get_mem F j)) (indicatorTerm_depends _)
  have herror : (∑ x,productMass x*(P x-g x)^2) ≤ ε^2/(100*((Fintype.card (Fin F.length):ℝ)+2)) := by
    simpa using hP.trans ht
  have hresult := weighted_lower_sandwich (Finset.univ : Finset (Fin F.length)) C g P productMass
    m D W ε (fun i => (hm i).1) hD hW.le hc hct (indicators_union F)
    productMass_nonneg productMass_total he he1 (by simpa using herror)
  exact hresult

/-- Explicit logarithmic depth selection: no externally supplied error depth. -/
def errorDepth (s : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (100*((s:ℝ)+2)/ε^2) / Real.log 2⌉₊

theorem errorDepth_spec (s : ℕ) (ε : ℝ) (he : 0 < ε) :
    (1/2:ℝ)^errorDepth s ε ≤ ε^2/(100*((s:ℝ)+2)) := by
  let a : ℝ := 100*((s:ℝ)+2)/ε^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Real.log a / Real.log 2 ≤ (errorDepth s ε:ℝ) := by
    simpa only [errorDepth, a] using (Nat.le_ceil (Real.log a / Real.log 2))
  have ht' := (div_le_iff₀ hl).mp ht
  have hlog : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  calc
    _ = Real.exp (-(Real.log 2)*(errorDepth s ε:ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (1/2:ℝ)), hlog]
    _ ≤ Real.exp (-Real.log a) := by apply Real.exp_le_exp.mpr; nlinarith only [ht']
    _ = a⁻¹ := by rw [Real.exp_neg, Real.exp_log ha]
    _ = _ := by dsimp [a]; rw [inv_div]

/-- Public endpoint with t chosen explicitly from the requested error. -/
theorem uniform_weighted_minorant_logarithmic (F : List (AlphabetTerm A))
    (m : Fin n → ℝ) (W ε : ℝ) (hW : 0 < W)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ W)
    (hw : ∀ C ∈ F, (∑ i ∈ C.support,m i) ≤ W)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ L : (∀ i,A i) → ℝ,
      L ∈ supportSpace m (2*(400*W*((errorDepth F.length ε:ℝ)+1))+W) ∧
      (∀ x, L x ≤ 1-indicatorDNF F x) ∧
      (∑ x, productMass x*((1-indicatorDNF F x)-L x)) ≤ ε :=
  uniform_weighted_minorant_direct F m W ε (errorDepth F.length ε) hW hm hw he he1
    (errorDepth_spec F.length ε he)

end
end WeightedCRT.DirectAlphabet
