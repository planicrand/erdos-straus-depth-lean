import QuarterBarrier.Manuscript.RelativeProof
import QuarterBarrier.Manuscript.BudgetClosure
import QuarterBarrier.V06Wave4UniformBudget

open Filter
open scoped BigOperators Topology
namespace QuarterBarrier.PaperV06
open QuarterBarrier.Manuscript
noncomputable section

def fullL1Budget (B : ℕ) (prog : Bool) (η : ℝ) : ℝ :=
  sInf {D : ℝ | ∃ P : G B → ℝ, supportsCost B P D ∧
    avg (fun x => |P x-F B prog x|) ≤ η*avg (F B prog)}

/-- Independent conductor and moment thresholds of a single actual CRT
certificate. Different exponents are essential in the full-family theorem. -/
def FullDualBudget (B : ℕ) (T A : ℝ) : Prop :=
  ∃ D : Dual weight (F B false),
    (∀ χ : GChar B, logConductor B χ < T → moment D.sigma (fun x => χ x.val) = 0) ∧
    (∀ χ : GChar B, ‖moment D.sigma (fun x => χ x.val)‖ ≤ Real.exp (-A))

theorem full_budget_of_dual {B : ℕ} (hB : 840 ≤ B) {T A : ℝ}
    (h : FullDualBudget B T A) (p : Bool) :
    T ≤ conductorBudget B p ∧ A ≤ Real.log (normBudget B p) ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 → T ≤ fullL1Budget B p η := by
  obtain ⟨D,hzero,hbias⟩ := h
  have hs (x : G B) (hx : F B p x ≠ 0) : F B false x ≠ 0 := by
    unfold F at *
    split_ifs at hx ⊢ <;> simp_all
  let D' := D.restrictSupport hs
  have h0 (χ : GChar B) (hc : logConductor B χ < T) :
      moment D'.sigma (fun x => χ x.val) = 0 := hzero χ hc
  have h1 (χ : GChar B) : ‖moment D'.sigma (fun x => χ x.val)‖ ≤ Real.exp (-A) := hbias χ
  let U := Real.log (witnessLevel B)
  have hU (P : G B → ℝ) : supportsCost B P U := by
    intro χ _
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos (witnessLevel B)) χ.conductor_dvd_level)
  have hpositive := avoidance_avg_pos hB p
  have hF : minorant B p (F B p) := ⟨fun _ => le_rfl,hpositive⟩
  have hq (P : G B → ℝ) (hP : minorant B p P) :
      (∃ χ, coefficient B P χ ≠ 0 ∧ T ≤ logConductor B χ) ∧
      Real.exp A * avg P ≤ fourierNorm B P := by
    have h' := minorant_obstruction D' (unit_fourier_inversion P) hP.1 hP.2
      (logConductor B) T (Real.exp (-A)) h0 h1
    exact ⟨h'.1,exponential_norm h'.2⟩
  constructor
  · unfold conductorBudget
    refine le_csInf ⟨_,_,hF,hU _⟩ ?_
    rintro t ⟨P,hP,hS⟩
    obtain ⟨χ,hχ,hχ'⟩ := (hq _ hP).1
    exact hχ'.trans (hS χ hχ)
  · constructor
    · let E : Set ℝ := {s : ℝ | ∃ Q, minorant B p Q ∧ fourierNorm B Q / avg Q = s}
      have hpos : Real.exp A ≤ sInf E := by
        refine le_csInf ⟨_,_,hF,rfl⟩ ?_
        rintro _ ⟨P,hP,rfl⟩
        exact (le_div_iff₀ hP.2).mpr (hq _ hP).2
      change A ≤ Real.log (sInf E)
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hpos
    · intro η hη hη'
      unfold fullL1Budget
      have hηp : 0 ≤ η*avg (F B p) := mul_nonneg hη hpositive.le
      refine le_csInf ⟨U,F B p,hU _,?_⟩ ?_
      · simpa [avg,integral] using hηp
      · rintro t ⟨Q,hS,he⟩
        by_contra! ht
        have hb := low_cost_error_optimal D' (unit_fourier_inversion Q)
          (fun χ hχ => h0 χ ((hS χ hχ).trans_lt ht))
        exact (not_le_of_gt (mul_lt_of_lt_one_left hpositive hη')) (hb.trans he)

#print axioms full_budget_of_dual
end
end QuarterBarrier.PaperV06
