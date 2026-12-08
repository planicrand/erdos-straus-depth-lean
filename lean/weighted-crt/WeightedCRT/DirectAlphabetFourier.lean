import WeightedCRT.DirectBooleanFourier
import WeightedCRT.PairSampling
import WeightedCRT.UniformBasis

/-! Finite alphabet concentration from DIRECT heterogeneous switching.
No V10ParityLMN, LMNBridge, or ordinary concentration theorem is imported.
The alphabet syntax is deliberately independent of the optional parity adapter. -/
namespace WeightedCRT.DirectAlphabet
open scoped BigOperators
open BooleanAnalysis
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {n : ℕ} {A J : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (J i)]

def assignmentTerm (S : Finset (Fin n)) (x : Fin n → Bool) : _root_.Term n :=
  S.toList.map fun i => ⟨i, !(x i)⟩

theorem assignmentTerm_eval (S : Finset (Fin n)) (x y : Fin n → Bool) :
    _root_.Term.eval (assignmentTerm S x) y = true ↔ ∀ i ∈ S, y i=x i := by
  classical
  have hl (i : Fin n) : Literal.eval ⟨i, !(x i)⟩ y = true ↔ y i=x i := by
    cases hx : x i <;> cases hy : y i <;> simp [Literal.eval,hx,hy]
  simp [assignmentTerm,_root_.Term.eval,List.all_eq_true,hl]

theorem assignmentTerm_unique (S : Finset (Fin n)) (x : Fin n → Bool)
    (a b : Literal n) (ha : a ∈ assignmentTerm S x) (hb : b ∈ assignmentTerm S x)
    (h : a.var=b.var) : a=b := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  change i=j at h
  subst j; rfl

structure AlphabetTerm (A : Fin n → Type*) where
  support : Finset (Fin n)
  test : ∀ i, A i → Bool

def AlphabetTerm.holds (C : AlphabetTerm A) (x : ∀ i, A i) : Prop :=
  ∀ i ∈ C.support, C.test i (x i) = true

def alphabetDNF (F : List (AlphabetTerm A)) (x : ∀ i, A i) : Bool :=
  decide (∃ C ∈ F, C.holds x)

def sampledTerms (C : AlphabetTerm A) (x : ∀ i, A i × A i) : List (_root_.Term n) :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun b => C.holds (sample x b))).toList.map
    (assignmentTerm C.support)

def sampledDNF (F : List (AlphabetTerm A)) (x : ∀ i, A i × A i) : _root_.DNF n :=
  ⟨F.flatMap (fun C => sampledTerms C x)⟩

theorem sampledDNF_eval (F : List (AlphabetTerm A)) (x : ∀ i, A i × A i) (b : Fin n → Bool) :
    (sampledDNF F x).eval b = alphabetDNF F (sample x b) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [_root_.DNF.eval,List.any_eq_true,sampledDNF,List.mem_flatMap,sampledTerms,
    List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,alphabetDNF,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨C,hC,b',hb',rfl⟩,hu⟩
    refine ⟨C,hC,?_⟩
    intro i hi
    have he := (assignmentTerm_eval _ _ _).mp hu i hi
    simpa [sample,he] using hb' i hi
  · rintro ⟨C,hC,hb⟩
    exact ⟨assignmentTerm C.support b,⟨C,hC,b,hb,rfl⟩,(assignmentTerm_eval _ _ _).mpr (fun _ _ => rfl)⟩

theorem termVars_assignment (S : Finset (Fin n)) (b : Fin n → Bool) :
    DirectSwitching.termVars (assignmentTerm S b)=S := by
  classical
  ext i
  simp [DirectSwitching.termVars,assignmentTerm,List.map_map,Function.comp_def]

theorem sampledDNF_weight (F : List (AlphabetTerm A)) (x : ∀ i, A i × A i)
    (m : Fin n → ℝ) (w : ℝ) (hw : ∀ C ∈ F, (∑ i ∈ C.support,m i) ≤ w) :
    ∀ u ∈ (sampledDNF F x).terms, (∑ i ∈ DirectSwitching.termVars u,m i) ≤ w := by
  intro u hu
  simp only [sampledDNF,List.mem_flatMap,sampledTerms,List.mem_map] at hu
  obtain ⟨C,hC,b,_,rfl⟩ := hu
  simpa [termVars_assignment] using hw C hC

/-- Our finite-product Walsh coefficient agrees with the existing library. -/
theorem sampledCoeff_walsh (f : (∀ i, A i) → ℝ) (T : Finset (Fin n))
    (x : ∀ i, A i × A i) : sampledCoeff f T x = fourierCoeff (fun b => f (sample x b)) T := by
  classical
  have he (b : Fin n → Bool) : (∏ i, boolFactor T i (b i)) = uniformWeight n * chiS T b := by
    have h (i : Fin n) : boolFactor T i (b i) =
        (1/2:ℝ)*(if i ∈ T then boolToSign (b i) else 1) := by
      by_cases hi : i∈T <;> cases hb : b i <;> norm_num [boolFactor,signedHalf,boolToSign,hi,hb]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    simp [uniformWeight,chiS,one_div]
  unfold sampledCoeff fourierCoeff innerProduct BooleanAnalysis.expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [he]; ring

/-- Sampled terms have no contradictory literals (nor duplicate variables). -/
theorem sampledDNF_consistent (F : List (AlphabetTerm A)) (x : ∀ i, A i × A i) :
    ∀ C ∈ (sampledDNF F x).terms, ∀ a ∈ C, ∀ b ∈ C, a.var = b.var → a = b := by
  intro C hC a ha b hb h
  simp only [sampledDNF, List.mem_flatMap, sampledTerms, List.mem_map] at hC
  obtain ⟨u, _, y, _, rfl⟩ := hC
  exact assignmentTerm_unique _ _ a b ha hb h

/-- Heterogeneous Fourier concentration for arbitrary finite product bases.
The real costs are nonnegative and bounded by W; every term costs ≤ W.
The Boolean restriction cutoff is 200 W(t+1), and sampling doubles it. -/
theorem weighted_alphabet_direct (F : List (AlphabetTerm A))
    (μ : ∀ i, A i → ℝ) (ψ : ∀ i, J i → A i → ℝ) (z : ∀ i, J i)
    (m : Fin n → ℝ) (w : ℝ) (t : ℕ) (hw0 : 0 < w)
    (hmcap : ∀ i, 0 ≤ m i ∧ m i ≤ w)
    (hw : ∀ C ∈ F, (∑ i ∈ C.support,m i) ≤ w)
    (hn : ∀ i, mean (μ i) (fun _ => 1)=1) (hμ : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i j, mean (μ i) (ψ i j) = if j=z i then 1 else 0)
    (ho : ∀ i j k, mean (μ i) (fun x => ψ i j x*ψ i k x) = if j=k then 1 else 0)
    (c : (∀ i, J i) → ℝ)
    (hf : ∀ x, boolToSign (alphabetDNF F x) = ∑ k, c k*basisProd ψ k x) :
    (∑ k, if 400*w*((t:ℝ)+1) < ∑ i ∈ basisSupport z k,m i then (c k)^2 else 0) ≤ 4*(1/2:ℝ)^t := by
  classical
  let f : (∀ i, A i) → ℝ := fun x => boolToSign (alphabetDNF F x)
  have hb (x : ∀ i, A i × A i) :
      (∑ S : Finset (Fin n), if 200*w*((t:ℝ)+1) < ∑ i ∈ S,m i
        then (sampledCoeff f S x)^2 else 0) ≤ 2*(1/2:ℝ)^t := by
    have h := DirectFourier.weighted_boolean_direct (sampledDNF F x) m w t hw0 hmcap
      (sampledDNF_weight F x m w hw) (sampledDNF_consistent F x)
    simp_rw [sampledCoeff_walsh, f, ← sampledDNF_eval F x]
    exact h
  have h := alphabet_tail_of_sampled μ ψ z m (200*w*((t:ℝ)+1)) (2*(1/2:ℝ)^t)
    hn hμ hm ho c f hf hb
  have he : (2:ℝ)*(200*w*((t:ℝ)+1))=400*w*((t:ℝ)+1) := by ring
  rw [he] at h
  calc
    _ ≤ 2*(2*(1/2:ℝ)^t) := h
    _ = _ := by ring

section Uniform
variable [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]

def canonicalBasis (i : Fin n) : UniformBasis (A i) := UniformBasis.build (A i)

/-- Closed uniform-alphabet interface: no spectral input from the caller. -/
theorem uniform_weighted_direct (F : List (AlphabetTerm A)) (m : Fin n → ℝ) (w : ℝ) (t : ℕ)
    (hw0 : 0 < w) (hmcap : ∀ i, 0 ≤ m i ∧ m i ≤ w)
    (hw : ∀ C ∈ F, (∑ i ∈ C.support,m i) ≤ w) :
    let b : ∀ i, UniformBasis (A i) := canonicalBasis
    let f : (∀ i,A i) → ℝ := fun x => boolToSign (alphabetDNF F x)
    (∑ k, if 400*w*((t:ℝ)+1) < ∑ i ∈ basisSupport (fun i => (b i).zero) k,m i
      then (realCoeff b f k)^2 else 0) ≤ 4*(1/2:ℝ)^t := by
  classical
  dsimp only
  let b : ∀ i, UniformBasis (A i) := canonicalBasis
  let f : (∀ i,A i) → ℝ := fun x => boolToSign (alphabetDNF F x)
  exact weighted_alphabet_direct F (fun i => uniformMass (A i)) (fun i => (b i).funval)
    (fun i => (b i).zero) m w t hw0 hmcap hw
    (fun i => uniformMass_total (A i)) (fun i => uniformMass_nonneg (A i))
    (fun i => (b i).mean) (fun i => (b i).orthogonal)
    (realCoeff b f) (realCoeff_inversion b f)

end Uniform
end
end WeightedCRT.DirectAlphabet
