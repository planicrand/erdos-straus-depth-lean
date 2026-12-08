import WeightedCRT.UniformBasis

/-! Weighted cylinder degree is independent of a basis choice. It is stable
under addition and under multiplication with additive cost. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}

def DependsOn (S : Finset ι) (f : (∀ i,A i) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S,x i=y i) → f x=f y

inductive CostLE (m : ι → ℕ) (d : ℕ) : ((∀ i,A i) → ℝ) → Prop
  | const (r : ℝ) : CostLE m d (fun _ => r)
  | cylinder (S : Finset ι) (f : (∀ i,A i) → ℝ) : (∑ i ∈ S,m i) ≤ d → DependsOn S f → CostLE m d f
  | add {f g} : CostLE m d f → CostLE m d g → CostLE m d (fun x => f x+g x)
  | smul (r : ℝ) {f} : CostLE m d f → CostLE m d (fun x => r*f x)

theorem CostLE.weaken {m : ι → ℕ} {d e : ℕ} {f : (∀ i,A i) → ℝ} (h : CostLE m d f) (hde : d≤e) : CostLE m e f := by
  induction h with
  | const r => exact .const r
  | cylinder S f hs hf => exact .cylinder S f (hs.trans hde) hf
  | add _ _ ih ih' => exact .add ih ih'
  | smul r _ ih => exact .smul r ih

theorem CostLE.sub {m : ι → ℕ} {d : ℕ} {f g : (∀ i,A i) → ℝ} (hf : CostLE m d f) (hg : CostLE m d g) : CostLE m d (fun x => f x-g x) := by
  convert hf.add (hg.smul (-1)) using 1
  funext x; ring

theorem CostLE.mul {m : ι → ℕ} {d e : ℕ} {f g : (∀ i,A i) → ℝ} (hf : CostLE m d f) (hg : CostLE m e g) : CostLE m (d+e) (fun x => f x*g x) := by
  induction hf with
  | const r => exact .smul r (hg.weaken (by omega))
  | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'
  | smul r _ ih => simpa only [mul_assoc] using ih.smul r
  | cylinder S f hs hf =>
    induction hg with
    | const r => simpa only [mul_comm] using (CostLE.cylinder S f (hs.trans (by omega : d≤d+e)) hf).smul r
    | add _ _ ih ih' => simpa only [mul_add] using ih.add ih'
    | smul r _ ih => simpa only [mul_left_comm] using ih.smul r
    | cylinder T g ht hg =>
      apply CostLE.cylinder (S∪T) _
      · have hu : S ∪ T = S ∪ (T \ S) := by ext i; simp
        rw [hu,Finset.sum_union (Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi))]
        exact Nat.add_le_add hs ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans ht)
      · intro x y h
        change f x * g x = f y * g y
        rw [hf x y (fun i hi => h i (Finset.mem_union_left _ hi)),hg x y (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem CostLE.sum {J : Type*} {m : ι → ℕ} {d : ℕ} (s : Finset J) (f : J → (∀ i,A i) → ℝ)
    (h : ∀ j ∈ s, CostLE m d (f j)) : CostLE m d (fun x => ∑ j ∈ s,f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CostLE.const (m:=m) (d:=d) (A:=A) 0)
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,DecidableEq (A i)]

theorem basis_depends (b : ∀ i, UniformBasis (A i)) (k : ∀ i,A i) :
    DependsOn (basisSupport (fun i => (b i).zero) k) (basisProd (fun i => (b i).funval) k) := by
  classical
  intro x y h
  unfold basisProd
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : k i=(b i).zero
  · simp [hi,UniformBasis.funval_zero]
  · rw [h i (by simp [basisSupport,hi])]

theorem realTruncate_cost (b : ∀ i, UniformBasis (A i)) (f : (∀ i,A i) → ℝ) (m : ι → ℕ) (d : ℕ) :
    CostLE m d (realTruncate b f m d) := by
  classical
  unfold realTruncate
  apply CostLE.sum Finset.univ
  intro k _
  split_ifs with h
  · exact .smul _ (.cylinder _ _ h (basis_depends b k))
  · exact .const 0

/-- A function depending on a cylinder has no coefficient using an independent
nonconstant coordinate outside that cylinder. -/
theorem coeff_zero_of_cylinder (b : ∀ i, UniformBasis (A i)) (S : Finset ι)
    (f : (∀ i,A i) → ℝ) (hf : DependsOn S f) (k : ∀ i,A i) (i : ι)
    (hi : i∉S) (hk : k i≠(b i).zero) : realCoeff b f k=0 := by
  classical
  let e := Equiv.piSplitAt i A
  let Rest := ∀ j : { j // j≠i }, A j.val
  let g (y : Rest) := f (e.symm ((b i).zero,y)) *
    ∏ j ∈ (Finset.univ : Finset ι).erase i,
      uniformMass (A j) ((e.symm ((b i).zero,y)) j) * (b j).funval (k j) ((e.symm ((b i).zero,y)) j)
  have hx (a : A i) (y : Rest) :
      productMass (e.symm (a,y)) * f (e.symm (a,y)) * basisProd (fun j => (b j).funval) k (e.symm (a,y)) =
      g y * (uniformMass (A i) a * (b i).funval (k i) a) := by
    have hxi : (e.symm (a,y)) i=a := congrArg Prod.fst (e.apply_symm_apply (a,y))
    have hrest (j : ι) (hj : j≠i) : (e.symm (a,y)) j=(e.symm ((b i).zero,y)) j := by
      have h1 := congrArg Prod.snd (e.apply_symm_apply (a,y))
      have h2 := congrArg Prod.snd (e.apply_symm_apply ((b i).zero,y))
      exact (congrFun h1 ⟨j,hj⟩).trans (congrFun h2 ⟨j,hj⟩).symm
    have hff := hf (e.symm (a,y)) (e.symm ((b i).zero,y)) (fun j hj => hrest j (fun h => hi (h ▸ hj)))
    unfold productMass basisProd
    rw [hff, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hxi]
    dsimp [g]
    rw [Finset.prod_mul_distrib]
    have hμ : (∏ j ∈ (Finset.univ : Finset ι).erase i, uniformMass (A j) (e.symm (a,y) j)) =
        ∏ j ∈ (Finset.univ : Finset ι).erase i, uniformMass (A j) (e.symm ((b i).zero,y) j) := by
      apply Finset.prod_congr rfl; intro j hj; rw [hrest j (Finset.mem_erase.mp hj).1]
    have hψ : (∏ j ∈ (Finset.univ : Finset ι).erase i, (b j).funval (k j) (e.symm (a,y) j)) =
        ∏ j ∈ (Finset.univ : Finset ι).erase i, (b j).funval (k j) (e.symm ((b i).zero,y) j) := by
      apply Finset.prod_congr rfl; intro j hj; rw [hrest j (Finset.mem_erase.mp hj).1]
    rw [hμ,hψ]; ring
  unfold realCoeff
  calc
    _ = ∑ u : A i × Rest, g u.2 * (uniformMass (A i) u.1 * (b i).funval (k i) u.1) := by
      apply Fintype.sum_equiv e
      intro x
      have h := hx (e x).1 (e x).2
      simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using h
    _ = ∑ y : Rest, g y * (∑ a : A i,uniformMass (A i) a * (b i).funval (k i) a) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      have hz : (∑ a : A i,uniformMass (A i) a * (b i).funval (k i) a)=0 := by
        simpa [mean,hk] using (b i).mean (k i)
      simp [hz]

/-- CostLE is a genuine spectral degree bound, not merely a syntactic one. -/
theorem CostLE.coeff_zero (b : ∀ i, UniformBasis (A i)) {m : ι → ℕ} {d : ℕ}
    {f : (∀ i,A i) → ℝ} (hf : CostLE m d f) (k : ∀ i,A i)
    (hk : d < ∑ i ∈ basisSupport (fun i => (b i).zero) k,m i) : realCoeff b f k=0 := by
  classical
  have cylinder_zero (S : Finset ι) (g : (∀ i,A i) → ℝ) (hs : (∑ i ∈ S,m i)≤d) (hg : DependsOn S g) : realCoeff b g k=0 := by
    have hns : ¬ basisSupport (fun i => (b i).zero) k ⊆ S := by
      intro h
      have hle := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Nat.zero_le (m i))
      exact (not_le_of_gt hk) (hle.trans hs)
    obtain ⟨i,hi,hni⟩ : ∃ i ∈ basisSupport (fun i => (b i).zero) k,i∉S := by
      by_contra! h; exact hns h
    exact coeff_zero_of_cylinder b S g hg k i hni (Finset.mem_filter.mp hi).2
  induction hf with
  | const r => exact cylinder_zero ∅ (fun _ => r) (by simp) (by intro x y _; rfl)
  | cylinder S f hs h => exact cylinder_zero S f hs h
  | add _ _ ih ih' =>
    unfold realCoeff at *
    simp only [mul_add,add_mul,Finset.sum_add_distrib,ih,ih',add_zero]
  | @smul r g h ih =>
    unfold realCoeff at *
    calc
      _ = r*(∑ x,productMass x*g x*basisProd (fun i => (b i).funval) k x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _; ring
      _ = _ := by rw [ih,mul_zero]

end
end WeightedCRT
