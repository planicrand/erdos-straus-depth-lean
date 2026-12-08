import WeightedCRT.WeightedMinorant
import WeightedCRT.WeightedCylinder

/-! Weighted degree as the span of functions depending on affordable sets
of coordinates. This definition does not require any particular basis. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

def generators (w : ι → ℝ) (D : ℝ) : Set ((∀ i, A i) → ℝ) :=
  {f | ∃ S : Finset ι, (∑ i ∈ S, w i) ≤ D ∧ DependsOn S f}

def supportSpace (w : ι → ℝ) (D : ℝ) : Submodule ℝ ((∀ i, A i) → ℝ) :=
  Submodule.span ℝ (generators w D)

theorem local_mem_supportSpace (w : ι → ℝ) (D : ℝ) (S : Finset ι)
    (f : (∀ i, A i) → ℝ) (hS : (∑ i ∈ S, w i) ≤ D) (hf : DependsOn S f) :
    f ∈ supportSpace w D := Submodule.subset_span ⟨S,hS,hf⟩

/-- Finite sums of local functions of individually bounded cost are in the
weighted space. In particular, this applies to truncated product Fourier sums. -/
theorem sum_local_mem_supportSpace {J : Type*} (I : Finset J)
    (w : ι → ℝ) (D : ℝ) (S : J → Finset ι) (f : J → (∀ i, A i) → ℝ)
    (hc : ∀ j ∈ I, (∑ i ∈ S j, w i) ≤ D)
    (hf : ∀ j ∈ I, DependsOn (S j) (f j)) :
    (∑ j ∈ I, f j) ∈ supportSpace w D := by
  apply (supportSpace w D).sum_mem
  intro j hj
  exact local_mem_supportSpace w D (S j) (f j) (hc j hj) (hf j hj)

theorem supportSpace_mono (w : ι → ℝ) {D E : ℝ} (h : D ≤ E) :
    (supportSpace (A:=A) w D) ≤ supportSpace w E := by
  apply Submodule.span_mono
  rintro f ⟨S,hS,hf⟩
  exact ⟨S,hS.trans h,hf⟩

theorem one_mem_supportSpace (w : ι → ℝ) (D : ℝ) (hD : 0 ≤ D) :
    (1 : (∀ i, A i) → ℝ) ∈ supportSpace w D := by
  apply local_mem_supportSpace w D ∅
  · simpa using hD
  · intro x y h; rfl

private theorem union_cost (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (S T : Finset ι) :
    (∑ i ∈ S ∪ T, w i) ≤ (∑ i ∈ S, w i)+(∑ i ∈ T, w i) := by
  classical
  have he : S ∪ T = S ∪ (T \ S) := by ext i; simp <;> tauto
  have hd : Disjoint S (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  rw [he,Finset.sum_union hd]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun i _ _ => hw i)) _

/-- The weighted-degree multiplication rule. The support union costs at
most the sum of its two budgets; addition does not increase the budget. -/
theorem supportSpace_mul (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (D E : ℝ)
    (f g : (∀ i, A i) → ℝ) (hf : f ∈ supportSpace w D) (hg : g ∈ supportSpace w E) :
    f*g ∈ supportSpace w (D+E) := by
  classical
  change f ∈ Submodule.span ℝ (generators w D) at hf
  change g ∈ Submodule.span ℝ (generators w E) at hg
  refine Submodule.span_induction₂ (p := fun a b _ _ => a*b ∈ supportSpace w (D+E)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro a b ⟨S,hS,ha⟩ ⟨T,hT,hb⟩
    apply local_mem_supportSpace w (D+E) (S ∪ T)
    · exact (union_cost w hw S T).trans (add_le_add hS hT)
    · intro x y hxy
      change a x*b x=a y*b y
      rw [ha x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
          hb x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
  · intro b hb; simp
  · intro a ha; simp
  · intro a b c ha hb hc hac hbc
    simpa only [add_mul] using (supportSpace w (D+E)).add_mem hac hbc
  · intro a b c ha hb hc hab hac
    simpa only [mul_add] using (supportSpace w (D+E)).add_mem hab hac
  · intro r a b ha hb h
    have he : (r • a)*b = r • (a*b) := by ext x; simp [Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [he]
    exact (supportSpace w (D+E)).smul_mem r h
  · intro r a b ha hb h
    have he : a*(r • b) = r • (a*b) := by ext x; simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [he]
    exact (supportSpace w (D+E)).smul_mem r h

/-- The explicit minorant has weighted support budget 2D+W. -/
theorem lower_mem_supportSpace {J : Type*} (s : Finset J) (C : J → (∀ i, A i) → ℝ)
    (P : (∀ i, A i) → ℝ) (w : ι → ℝ) (D W z : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hD : 0 ≤ D) (hW : 0 ≤ W) (hP : P ∈ supportSpace w D)
    (hC : ∀ j ∈ s, C j ∈ supportSpace w W) :
    Minorant.lower s C P z ∈ supportSpace w (2*D+W) := by
  classical
  have h1 : (1-P) ∈ supportSpace w D := (supportSpace w D).sub_mem (one_mem_supportSpace w D hD) hP
  have hPP := supportSpace_mul w hw D D P P hP hP
  have hQQ := supportSpace_mul w hw D D (1-P) (1-P) h1 h1
  have hsum : (∑ j ∈ s, C j) ∈ supportSpace w W := (supportSpace w W).sum_mem hC
  have hterm := supportSpace_mul w hw W (D+D) (∑ j ∈ s, C j) ((1-P)*(1-P)) hsum hQQ
  have hb : W+(D+D)=2*D+W := by ring
  rw [hb] at hterm
  have hPP' := supportSpace_mono (A:=A) w (show D+D ≤ 2*D+W by linarith) hPP
  have hA := (supportSpace w (2*D+W)).smul_mem (1+z) hPP'
  have hB := (supportSpace w (2*D+W)).smul_mem (1+z⁻¹) hterm
  have h := (supportSpace w (2*D+W)).sub_mem (one_mem_supportSpace w _ (by linarith))
    ((supportSpace w (2*D+W)).add_mem hA hB)
  have he : Minorant.lower s C P z =
      1 - ((1+z) • (P*P)+(1+z⁻¹) • ((∑ j ∈ s, C j)*((1-P)*(1-P)))) := by
    ext x
    simp [Minorant.lower,Minorant.upper,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pow_two] <;> ring
  rw [he]
  exact h

/-- Combined weighted one-sided approximation theorem. The only analytic
input is the L2 approximation P; the loss of budget is explicit. -/
theorem weighted_lower_sandwich [Fintype (∀ i, A i)] {J : Type*} (s : Finset J)
    (C : J → (∀ i, A i) → ℝ) (g P μ : (∀ i, A i) → ℝ)
    (w : ι → ℝ) (D W ε : ℝ) (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hP : P ∈ supportSpace w D) (hC : ∀ j ∈ s, C j ∈ supportSpace w W)
    (h : Minorant.IsUnion s C g) (hμ : ∀ x, 0 ≤ μ x) (hn : (∑ x, μ x)=1)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (herr : (∑ x, μ x*(P x-g x)^2) ≤ ε^2/(100*((s.card:ℝ)+2))) :
    ∃ L : (∀ i, A i) → ℝ, L ∈ supportSpace w (2*D+W) ∧
      (∀ x, L x ≤ 1-g x) ∧ (∑ x, μ x*((1-g x)-L x)) ≤ ε := by
  obtain ⟨hbelow,herr'⟩ := Minorant.lower_sandwich s C g P μ h hμ hn ε he he1 herr
  exact ⟨Minorant.lower s C P (ε/4),lower_mem_supportSpace s C P w D W (ε/4) hw hD hW hP hC,hbelow,herr'⟩

end
end WeightedCRT
