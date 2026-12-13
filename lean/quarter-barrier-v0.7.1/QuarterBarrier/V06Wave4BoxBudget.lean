import QuarterBarrier.V06Wave4UniformBudget
import QuarterBarrier.V06WeightedMass
import QuarterBarrier.V06BoxProbabilities

open Filter
open scoped BigOperators Topology
namespace QuarterBarrier.PaperV06.FiberBudget
open QuarterBarrier.Manuscript
noncomputable section

def boxNearFullMean (K : Finset Box) (m : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
    let S := explicitStage K B z
    ∃ D : ℝ, ∃ P : FiberPoint (boxSelected K B) → ℝ,
      0 ≤ D ∧ D ≤ (2*m+ε)*(logB B)^4 ∧
      fiberFourierBudget (boxSelected K B) D P ∧
      (∀ x, P x ≤ S.allGood x) ∧ 0 < S.expected P ∧
      (1-ε)*S.mean ≤ S.expected P

def BoxConductorProfile (K : Finset Box) (m : ℝ) : Prop :=
  WeightedMass.UniformFiberLimit K
    (fun B z => fiberMinorantCost (boxSelected K B) B (explicitBad K B z)/(logB B)^4)
    (2*m) ∧
  (∀ η : ℝ, 0 < η → η < 1 →
    WeightedMass.UniformFiberLimit K
      (fun B z => fiberErrorCost (boxSelected K B) B (explicitBad K B z) 1 η/(logB B)^4)
      (2*m) ∧
    WeightedMass.UniformFiberLimit K
      (fun B z => fiberErrorCost (boxSelected K B) B (explicitBad K B z) 2 η/(logB B)^4)
      m) ∧ boxNearFullMean K m

private theorem box_prime {K : Finset Box} {B q : ℕ} (h : q ∈ boxSelected K B) :
    q.Prime := (Finset.mem_filter.mp h).2.1

theorem box_minorant_eq (K : Finset Box) (B z : ℕ) :
    fiberMinorantCost (boxSelected K B) B (explicitBad K B z) = (explicitStage K B z).minorantBudget :=
  minorant_eq (fun _ => box_prime) _ _

theorem box_error_eq (K : Finset Box) (B z k : ℕ) (η : ℝ) :
    fiberErrorCost (boxSelected K B) B (explicitBad K B z) k η = (explicitStage K B z).errorBudget k η :=
  error_eq (fun _ => box_prime) _ _ _ _

theorem box_scale_eq (K : Finset Box) (B z : ℕ) : (explicitStage K B z).scale = logB B := rfl

/-- Specialize the four sharp factor-two conclusions to the actual box
characters. The sole numerical input is uniform normalized weighted cost. -/
theorem box_conductor_of_cost (hf : SharpFactorTwo) {K : Finset Box} (hv : validUnion K)
    {m : ℝ} (hm : 0 < m)
    (hc : WeightedMass.UniformFiberLimit K
      (fun B z => (explicitStage K B z).costIntensity/(logB B)^4) m) :
    BoxConductorProfile K m := by
  let ok := fun B z => 2 ≤ B ∧ Nat.Coprime z (boxOutside K B)
  have hlog : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc' : ∀ ε > (0:ℝ), ∀ᶠ B in atTop, ∀ z, ok B z →
      |(explicitStage K B z).costIntensity/(logB B)^4-m| ≤ ε :=
    fun ε hε => (hc ε hε).mono fun _ hb _ hz => hb _ hz.2
  have all_valid {B z : ℕ} (h : ok B z) : (explicitStage K B z).Valid (1/2) :=
    stageValid hv (Real.log_pos (by exact_mod_cast (by omega : 1 < B))) z
  let data (b z : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hz : ∀ n, ok (b n) (z n)) :=
    seq_sharp_budgets hf (fun n => explicitStage K (b n) (z n))
      (by norm_num : (0:ℝ)<1/2) (fun n => all_valid (hz n)) hm
      (hlog.comp hb) (seq_limit_of_uniform_fiber ok _ m hc' hb hz)
      (fun ε hε => (hb.eventually (Rate.box_local_small hv (show 0 < ε/2 by linarith))).mono fun n h i => by
        have hi := stageProb K (b n) (z n) i
        rw [hi]
        exact (h i.val i.property _).trans_lt (by linarith))
  have to_uniform (v : ℕ → ℕ → ℝ) (r : ℝ)
      (h : ∀ b z : ℕ → ℕ, Tendsto b atTop atTop → (∀ n, ok (b n) (z n)) →
        Tendsto (fun n => v (b n) (z n)) atTop (𝓝 r)) :
      WeightedMass.UniformFiberLimit K v r := by
    intro ε he
    filter_upwards [uniform_fiber_of_seq_limit ok v r h ε he, eventually_ge_atTop (2:ℕ)] with B hB h₂
    exact fun z hz => hB z ⟨h₂,hz⟩
  refine ⟨to_uniform _ _ (fun b z hb hz => ?_),fun η hη hη' =>
    ⟨to_uniform _ _ (fun b z hb hz => ?_),to_uniform _ _ (fun b z hb hz => ?_)⟩,?_⟩
  · simpa only [box_minorant_eq, box_scale_eq] using (data b z hb hz).1
  · simpa only [box_error_eq, box_scale_eq] using ((data b z hb hz).2.1 η hη hη').1
  · simpa only [box_error_eq, box_scale_eq] using ((data b z hb hz).2.1 η hη hη').2
  · intro ε hε
    let P (B z : ℕ) : Prop :=
      let S := explicitStage K B z
      ∃ D : ℝ, ∃ f : FiberPoint (boxSelected K B) → ℝ,
        0 ≤ D ∧ D ≤ (2*m+ε)*(logB B)^4 ∧
        fiberFourierBudget (boxSelected K B) D f ∧
        (∀ x, f x ≤ S.allGood x) ∧ 0 < S.expected f ∧
        (1-ε)*S.mean ≤ S.expected f
    have hP : ∀ᶠ B in atTop, ∀ z, ok B z → P B z := by
      apply eventually_fiber_of_sequences
      intro b z hb hz
      filter_upwards [(data b z hb hz).2.2 ε hε] with n hn
      obtain ⟨D,f,hD,hDb,hfs,hfa,hfp,hfb⟩ := hn
      exact ⟨D,f,hD,hDb,
        (box_fourier_support _ (fun _ => box_prime) _ _ _ hD f).mpr hfs,hfa,hfp,hfb⟩
    filter_upwards [hP,eventually_ge_atTop (2:ℕ)] with B hB h₂
    exact fun z hz => hB z ⟨h₂,hz⟩

#print axioms box_conductor_of_cost

end
end QuarterBarrier.PaperV06.FiberBudget
