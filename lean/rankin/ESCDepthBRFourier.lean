import ESCDepthBRBridge

/-! Finite Walsh expansion and fair cube laws, used to transport the explicit
sandwich to the ESC prime-measure interface. New code, not yet compiled. -/
namespace ESCDepthBRBridge
open BazziRazborov
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- The reference mass on an arbitrary finite Boolean cube. -/
def cubeMass {ι : Type*} [Fintype ι] (_ : ι → Bool) : ℝ := ((2:ℝ)^(Fintype.card ι))⁻¹

theorem cubeMass_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ) :
    expect (cubeMass (ι:=ι)) (fun x => ∏ i, f i (x i)) =
      ∏ i, ((f i false+f i true)/2) := by
  classical
  unfold expect cubeMass
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum f]
  have hbool (g : Bool → ℝ) : (∑ b, g b) = g false+g true := by
    simp [Fintype.sum_bool,add_comm]
  simp_rw [hbool]
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,inv_pow]
  ring

def fairCube (n : ℕ) : Distribution (Cube n) where
  mass := cubeMass
  nonneg := by intro x; unfold cubeMass; positivity
  total := by
    simpa [expect] using (cubeMass_prod (ι:=Fin n) (fun _ _ => (1:ℝ)))

/-- Use product form of the uniform expectation to establish fair cylinders. -/
theorem fairCube_fair (n k : ℕ) : KWiseFair k (fairCube n) := by
  classical
  intro S b _
  let f : Fin n → Bool → ℝ := fun i v => if i ∈ S then ind (v=b i) else 1
  have hpoint (x : Cube n) : ind (∀ i ∈ S,x i=b i) = ∏ i, f i (x i) := by
    by_cases h : ∀ i ∈ S,x i=b i
    · rw [show ind (∀ i ∈ S,x i=b i) = 1 by unfold ind; exact if_pos h]
      symm
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ S <;> simp [f,hi,ind,h]
    · push Not at h
      obtain ⟨i,hi,hx⟩ := h
      have hz : f i (x i) = 0 := by simp [f,hi,ind,hx]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
      exact ite_eq_right (fun hh => hx (hh i hi))
  change expect cubeMass (fun x => ind (∀ i ∈ S,x i=b i)) = _
  simp_rw [hpoint]
  rw [cubeMass_prod]
  have havg (i : Fin n) : (f i false+f i true)/2 = if i ∈ S then (1/2:ℝ) else 1 := by
    by_cases hi : i ∈ S <;> cases hb : b i <;> simp [f,hi,hb,ind] <;> norm_num
  simp_rw [havg]
  rw [← Finset.prod_filter]
  have heq : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by ext i; simp
  rw [heq,Finset.prod_const]

/-- Walsh character, in the same sign convention as ESCDepthStretched. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

def walsh {ι : Type*} (S : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ S, sign (x i)

theorem walsh_abs {ι : Type*} (S : Finset ι) (x : ι → Bool) : |walsh S x| = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [walsh]
  | @insert i S hi ih =>
    rw [walsh,Finset.prod_insert hi,abs_mul]
    change |sign (x i)| * |walsh S x| = 1
    rw [ih]
    cases x i <;> norm_num [sign]

private theorem walsh_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    walsh S x = ∏ i, if i ∈ S then sign (x i) else 1 := by
  classical
  unfold walsh
  rw [← Finset.prod_filter]
  congr 1
  ext i; simp

theorem walsh_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    expect cubeMass (fun x => walsh S x*walsh T x) = if S=T then 1 else 0 := by
  classical
  let f : ι → Bool → ℝ := fun i v =>
    (if i ∈ S then sign v else 1)*(if i ∈ T then sign v else 1)
  have heq (x : ι → Bool) : walsh S x*walsh T x = ∏ i, f i (x i) := by
    rw [walsh_univ,walsh_univ,← Finset.prod_mul_distrib]
  simp_rw [heq]
  rw [cubeMass_prod]
  by_cases h : S=T
  · subst T
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ S <;> norm_num [f,hi,sign]
  · rw [if_neg h]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hn
      push Not at hn
      exact h (Finset.ext hn)
    obtain ⟨i,hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [f,sign]

/-- Full coefficient vector indexed by finite subsets, with zero high-degree
coefficients. -/
def WalshRep (n k : ℕ) (f : Cube n → ℝ) : Prop :=
  ∃ c : Finset (Fin n) → ℝ, (∀ S, k < S.card → c S=0) ∧
    ∀ x, f x = ∑ S : Finset (Fin n), c S*walsh S x

private theorem monomial_walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    monomial S x = ∑ T ∈ S.powerset,
      ((-1/2:ℝ)^T.card * (1/2:ℝ)^(S\T).card)*walsh T x := by
  classical
  have hbit (i : Fin n) : ind (x i=true) = (-1/2:ℝ)*sign (x i)+1/2 := by
    cases h : x i <;> norm_num [ind,sign,h]
  unfold monomial
  simp_rw [hbit]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const]
  unfold walsh
  ring

theorem degree_walsh {n k : ℕ} {f : Cube n → ℝ} (h : DegreeLE n k f) : WalshRep n k f := by
  classical
  induction h with
  | const a =>
    refine ⟨fun S => if S=∅ then a else 0,?_,?_⟩
    · intro S hS
      have hn : S ≠ ∅ := by intro he; simp [he] at hS
      simp [hn]
    · intro x
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp [walsh]
      · intro S _ hS; simp [hS]
      · simp
  | mono S hS =>
    let c : Finset (Fin n) → ℝ := fun T =>
      if T ⊆ S then (-1/2:ℝ)^T.card*(1/2:ℝ)^(S\T).card else 0
    refine ⟨c,?_,?_⟩
    · intro T ht
      have hn : ¬ T ⊆ S := fun h => (not_le_of_gt ht) ((Finset.card_le_card h).trans hS)
      simp [c,hn]
    · intro x
      rw [monomial_walsh]
      have hsum : (∑ T ∈ S.powerset, c T*walsh T x) = ∑ T : Finset (Fin n),c T*walsh T x := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro T _ ht
        have hn : ¬ T ⊆ S := by simpa [Finset.mem_powerset] using ht
        simp [c,hn]
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro T ht
      simp [c,Finset.mem_powerset.mp ht]
  | add _ _ hf hg =>
    obtain ⟨a,ha,hfa⟩ := hf
    obtain ⟨b,hb,hgb⟩ := hg
    refine ⟨fun S => a S+b S,fun S hS => by simp [ha S hS,hb S hS],?_⟩
    intro x
    dsimp only
    rw [hfa x,hgb x,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _; ring
  | smul a _ hf =>
    obtain ⟨b,hb,hfb⟩ := hf
    refine ⟨fun S => a*b S,fun S hS => by simp [hb S hS],?_⟩
    intro x
    dsimp only
    rw [hfb x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _; ring

/-- Orthogonality recovers each coefficient, even when the polynomial is signed. -/
theorem walsh_coeff {n : ℕ} (f : Cube n → ℝ) (c : Finset (Fin n) → ℝ)
    (h : ∀ x, f x = ∑ S : Finset (Fin n),c S*walsh S x) (T : Finset (Fin n)) :
    expect cubeMass (fun x => f x*walsh T x) = c T := by
  classical
  calc
    _ = expect cubeMass (fun x => ∑ S : Finset (Fin n), c S*(walsh S x*walsh T x)) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      rw [h x,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro S _; ring
    _ = ∑ S : Finset (Fin n), expect cubeMass (fun x => c S*(walsh S x*walsh T x)) :=
      expect_sum cubeMass Finset.univ _
    _ = ∑ S : Finset (Fin n), c S*(if S=T then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      calc
        _ = c S * expect cubeMass (fun x => walsh S x * walsh T x) := by
          unfold expect
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _; ring
        _ = _ := by
          have ho := walsh_orthogonal (ι := Fin n) S T
          by_cases hST : S = T
          · simp only [hST, ite_true] at ho ⊢
            rw [ho]
          · simp only [hST, ite_false] at ho ⊢
            rw [ho]
    _ = c T := by simp

/-- The L1 bound on a lower sandwich gives a coefficient bound without needing
any upper bound on its negative pointwise values. -/
theorem lower_coeff_bound {n : ℕ} (f P : Cube n → ℝ) (c : Finset (Fin n) → ℝ)
    (hrep : ∀ x, P x = ∑ S : Finset (Fin n),c S*walsh S x)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hle : ∀ x, P x ≤ f x)
    (he : expect cubeMass (fun x => f x-P x) ≤ 1) (T : Finset (Fin n)) : |c T| ≤ 2 := by
  rw [← walsh_coeff P c hrep T]
  unfold expect
  calc
    _ ≤ ∑ x : Cube n, |cubeMass x*(P x*walsh T x)| := Finset.abs_sum_le_sum_abs _ _
    _ = expect cubeMass (fun x => |P x|) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul,abs_mul,walsh_abs,mul_one,abs_of_nonneg (by unfold cubeMass; positivity)]
    _ ≤ expect cubeMass (fun x => f x+(f x-P x)) := by
      apply expect_mono (fairCube n)
      intro x
      exact abs_le.mpr ⟨by linarith [(hf x).1],by linarith [hle x]⟩
    _ = expect cubeMass f+expect cubeMass (fun x => f x-P x) := by
      simp only [expect,mul_add,Finset.sum_add_distrib]
    _ ≤ 2 := by
      have h1 : expect cubeMass f ≤ expect cubeMass (fun _ : Cube n => 1) :=
        expect_mono (fairCube n) (fun x => (hf x).2)
      have htot : expect cubeMass (fun _ : Cube n => 1) = 1 := by
        simpa [expect,fairCube] using (fairCube n).total
      linarith

#print axioms cubeMass_prod
#print axioms fairCube_fair
#print axioms walsh_orthogonal
#print axioms degree_walsh
#print axioms walsh_coeff
#print axioms lower_coeff_bound
end
end ESCDepthBRBridge
