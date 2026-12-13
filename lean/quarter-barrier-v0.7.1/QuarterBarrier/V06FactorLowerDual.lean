import QuarterBarrier.FactorTwoV06
import QuarterBarrier.Manuscript.WeightedClosure

/-! Lower half of Theorem factor, v0.6: passage from a finite dual certificate
on cylinders to the actual weighted support infima. No asymptotic hypothesis,
cost positivity, or support-attainment assertion is needed. -/
open scoped BigOperators
namespace QuarterBarrier.PaperV06.Stage
open QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

variable (S : Stage) {T B η : ℝ}

/-- One only needs to check the certificate on cylinders. The strict
inequality is on the cylinder cost, not the cost of a representation. -/
def KillsBelow (T : ℝ) (σ : (∀ i, S.Ω i) → ℝ) : Prop :=
  ∀ (J : Finset S.I) (f : (∀ i, S.Ω i) → ℝ), (∑ i ∈ J, S.cost i) < T →
    (∀ x y, (∀ i ∈ J, x i = y i) → f x = f y) → integral σ f = 0

theorem integral_zero_of_support {σ : (∀ i, S.Ω i) → ℝ} (hkill : S.KillsBelow T σ)
    {f : S.Assignment → ℝ} (hB : B < T) (hf : S.SupportBudget B f) :
    integral σ f = 0 := by
  obtain ⟨A,ha,hz,hd⟩ := hf
  unfold integral
  simp only [ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro J _
  by_cases hJ : B < ∑ i ∈ J, S.cost i
  · simp [hz J hJ]
  · exact hkill J (A J) (lt_of_le_of_lt (le_of_not_gt hJ) hB) (hd J)

variable (D : Dual (fun x : ∀ i, S.Ω i => ∏ i, S.localWeight i (x i)) S.allGood)

/-- Both finite obstructions for one test. -/
theorem dual_support_obstruction (hkill : S.KillsBelow T D.sigma)
    {f : S.Assignment → ℝ} (hB : B < T) (hf : S.SupportBudget B f) :
    ((∀ x, f x ≤ S.allGood x) → S.expected f ≤ 0) ∧
      S.mean ≤ S.expected (fun x => |f x - S.allGood x|) := by
  have hz := S.integral_zero_of_support hkill hB hf
  constructor
  · exact fun h => (D.minorant_le_dual h).trans_eq hz
  · exact sub_nonpos.mp ((Dual.approximation_le_dual (X := (∀ i, S.Ω i)) (P := f) D).trans_eq hz)

/-- The bound is attained: at any admissible budget below the threshold
zero is an optimal L¹ approximant and a best minorant. -/
theorem dual_optima (hkill : S.KillsBelow T D.sigma) (hB₀ : 0 ≤ B) (hB : B < T) :
    IsGreatest {r : ℝ | ∃ f : S.Assignment → ℝ, S.SupportBudget B f ∧
      (∀ x, f x ≤ S.allGood x) ∧ S.expected f = r} 0 ∧
    IsLeast {r : ℝ | ∃ f : S.Assignment → ℝ, S.SupportBudget B f ∧
      S.expected (fun x => |f x - S.allGood x|) = r} S.mean := by
  have hz : S.SupportBudget B (fun _ => 0) := alphabetSupport_const 0 hB₀
  have hg : ∀ x, 0 ≤ S.allGood x := by
    intro x
    unfold allGood
    split <;> simp
  constructor
  · refine ⟨⟨_,hz,hg,by simp [expected]⟩,?_⟩
    rintro _ ⟨f,hf,hp,rfl⟩
    exact (S.dual_support_obstruction D hkill hB hf).1 hp
  · refine ⟨⟨_,hz,?_⟩,?_⟩
    · simp only [zero_sub, abs_neg, abs_of_nonneg (hg _)]
      rfl
    · rintro _ ⟨f,hf,rfl⟩
      exact (S.dual_support_obstruction D hkill hB hf).2

/-- A full-cost witness ensures that neither infimum is taken over the empty set. -/
theorem full_support_budget (f : S.Assignment → ℝ) :
    S.SupportBudget (max 0 (∑ i, S.cost i)) f := by
  apply alphabetSupport_of_depends (S := Finset.univ) (le_max_right _ _)
  intro x y hxy
  exact congrArg f (funext fun i => hxy i (Finset.mem_univ i))

theorem dual_budget_lower (hkill : S.KillsBelow T D.sigma)
    (hm : 0 < S.mean) (hη : 0 ≤ η) (hη' : η < 1) :
    T ≤ S.minorantBudget ∧ T ≤ S.errorBudget 1 η := by
  have hg := S.full_support_budget S.allGood
  constructor
  · unfold minorantBudget
    refine le_csInf ⟨_,le_max_left _ _,_,hg,fun _ => le_rfl,hm⟩ ?_
    rintro B ⟨_,f,hf,hp,hpos⟩
    exact le_of_not_gt fun hB =>
      (not_le_of_gt hpos) ((S.dual_support_obstruction D hkill hB hf).1 hp)
  · unfold errorBudget
    refine le_csInf ⟨_,le_max_left _ _,_,hg,?_⟩ ?_
    · simpa [expected] using (mul_nonneg hη hm.le)
    · rintro B ⟨_,f,hf,he⟩
      simp only [pow_one] at he
      exact le_of_not_gt fun hB => (not_le_of_gt (mul_lt_of_lt_one_left hm hη'))
        ((S.dual_support_obstruction D hkill hB hf).2.trans he)

#print axioms integral_zero_of_support
#print axioms dual_support_obstruction
#print axioms dual_optima
#print axioms dual_budget_lower

end
end QuarterBarrier.PaperV06.Stage
