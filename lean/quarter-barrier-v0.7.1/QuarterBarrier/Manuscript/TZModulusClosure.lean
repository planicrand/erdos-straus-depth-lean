import QuarterBarrier.Manuscript.ExceptionalAPClosure
import QuarterBarrier.Manuscript.EulerFactorClosure

open Filter
namespace QuarterBarrier.Manuscript
noncomputable section

/-- The possible exceptional zero at the working modulus, as in the
analytic theorem before the inducing conductor is introduced. -/
structure ModulusExceptionalZero (m : ℕ) where
  pos : NeZero m
  char : DirichletCharacter ℂ m
  beta : ℝ
  not_principal : char ≠ 1
  quadratic : char^2 = 1
  half_le : 1/2 ≤ beta
  lt_one : beta < 1
  zero : letI := pos; char.LFunction (beta:ℂ) = 0

def ModulusExceptionalZero.toAP {m : ℕ} (d : ModulusExceptionalZero m) (r : ℕ) :
    APExceptionalData m r := by
  letI : NeZero m := d.pos
  have hβ : 0 < d.beta := by linarith [d.half_le]
  have h := primitive_character_positive_real_zero d.char d.not_principal d.quadratic hβ d.zero
  exact ⟨d.char.conductor,d.beta,(d.char (r:ZMod m)).re,
    d.char.conductor_dvd_level,⟨⟨d.char.conductor_ne_zero⟩,_,h⟩,
    d.half_le,d.lt_one,(Complex.abs_re_le_norm _).trans (d.char.norm_le_one _)⟩

def globalModulusMultiplier (X m r : ℕ) (d : Option (ModulusExceptionalZero m)) : ℝ :=
  match d with
  | none => 1
  | some e => 1 - (e.char (r:ZMod m)).re * (X:ℝ)^(e.beta-1) / e.beta

theorem globalModulusMultiplier_eq (X m r : ℕ) (d : Option (ModulusExceptionalZero m)) :
    globalModulusMultiplier X m r d =
      globalAPMultiplier X m r (d.map (fun e => e.toAP r)) := by
  cases d <;> rfl

/-- Corollary 1.4 with possible exceptional-zero data at the working
modulus. The characters in the classical formula are real. Their values
are represented here by their real parts. -/
def ThornerZamanModulusInput : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ E : ℕ → ℝ,
    (∀ X, 0 ≤ E X) ∧ Tendsto E atTop (nhds 0) ∧
    ∃ d : ∀ m : ℕ, Option (ModulusExceptionalZero m),
      ∀ X m r : ℕ, 2 ≤ m → m^12 ≤ X → r.Coprime m →
      |globalAPTheta X m r - globalModulusMultiplier X m r (d m)*((X:ℝ)/(m.totient:ℝ))| ≤
        |globalModulusMultiplier X m r (d m)| *((X:ℝ)/(m.totient:ℝ))*
          (C*Real.exp (-c*(Real.log X/Real.log m)) + E X)

theorem global_TZ_from_modulus_TZ (h : ThornerZamanModulusInput) :
    ThornerZamanGlobalInput := by
  obtain ⟨C,c,hC,hc,E,hE₀,hE,d,hd⟩ := h
  refine ⟨C,c,hC,hc,E,hE₀,hE,fun m r => (d m).map (fun e => e.toAP r),?_⟩
  intro X m r hm hXm hr
  simpa only [← globalModulusMultiplier_eq] using hd X m r hm hXm hr

#print axioms global_TZ_from_modulus_TZ
end
end QuarterBarrier.Manuscript
