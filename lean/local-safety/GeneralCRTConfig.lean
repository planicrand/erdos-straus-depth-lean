import PrimeCongruenceAvoidanceV8Spec

/-! General forbidden-event vocabulary for the v7 CRT port. -/
open scoped BigOperators
noncomputable section
namespace GeneralCRTProof
open PrimeCongruenceAvoidanceV8
open ESCDepthMain
local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Config where
  W : Family
  c : ℝ
  hc : 2 < c
  hj : JacobiBarrier W

def Bad (cfg : Config) (p R : ℕ) : Prop :=
  2 ≤ R ∧ R % 2 = 1 ∧ (p : ZMod R) ∈ cfg.W R

def Good (cfg : Config) (B p : ℕ) : Prop :=
  ∀ R : ℕ, R ≤ B → ¬ Bad cfg p R

def witnessModuli (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter (fun R => 2 ≤ R ∧ R % 2 = 1)

theorem density_modulus_mem (B R : ℕ) (h : R ∈ witnessModuli B) :
    0 < R ∧ R ≤ B ∧ R % 2 = 1 := by
  have hh := Finset.mem_filter.mp h
  have hlt := Finset.mem_range.mp hh.1
  have hR2 := hh.2.1
  exact ⟨by omega, by omega, hh.2.2⟩

theorem witness_mod (cfg : Config) (p R : ℕ) :
    Bad cfg (p%R) R ↔ Bad cfg p R := by
  by_cases hr : 2 ≤ R
  · letI : NeZero R := ⟨by omega⟩
    have he : ((p%R : ℕ) : ZMod R) = (p : ZMod R) := by
      rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
    simp only [Bad, he]
  · simp [Bad, hr]

theorem witness_jacobi (cfg : Config) (p R : ℕ) (h : Bad cfg p R) :
    jacobiSym (p:ℤ) R = -1 := by
  have hR := h.1
  have hpos : 0 < R := by omega
  have ho : Odd R := Nat.odd_iff.mpr h.2.1
  have hb := (witness_mod cfg p R).mpr h
  have hs := (cfg.hj.2 R (p%R) hR ho (Nat.mod_lt _ hpos) hb.2.2).2
  have he : jacobiSym ((p%R:ℕ):ℤ) R = jacobiSym (p:ℤ) R := by
    apply jacobiSym.mod_left'
    exact_mod_cast (Nat.mod_mod p R)
  exact he.symm.trans hs

theorem good_iff_avoids (cfg : Config) (B p : ℕ) :
    Good cfg B p ↔ Avoids cfg.W B p := by
  constructor
  · intro h R hR hRB hbad
    by_cases ho : R % 2 = 1
    · exact h R hRB ⟨hR, ho, hbad⟩
    · have hev : Even R := Nat.even_iff.mpr (by omega)
      rw [cfg.hj.1 R hR hev] at hbad
      exact Finset.notMem_empty _ hbad
  · intro h R hRB hb
    exact h R hb.1 hRB hb.2.2

def weightedDensity (cfg : Config) (B : ℕ) : ℝ :=
  ∑ R ∈ witnessModuli B, cfg.c^R.primeFactors.card *
    (840*((cfg.W R).card:ℝ)/(R.totient:ℝ))

theorem weightedDensity_le (cfg : Config) (B : ℕ) :
    weightedDensity cfg B ≤ 840*density cfg.W cfg.c B := by
  classical
  unfold weightedDensity density
  rw [Finset.mul_sum]
  have hsub : witnessModuli B ⊆ Finset.Icc 2 B := by
    intro R hR
    have h := Finset.mem_filter.mp hR
    exact Finset.mem_Icc.mpr ⟨h.2.1, (density_modulus_mem B R hR).2.1⟩
  calc
    _ = ∑ R ∈ witnessModuli B, 840 * (cfg.c^R.primeFactors.card *
          ((cfg.W R).card:ℝ)/(R.totient:ℝ)) := by
      apply Finset.sum_congr rfl
      intro R hR; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro R hR hnot
      have hc : 0 ≤ cfg.c := by linarith [cfg.hc]
      positivity)

def dropFactor (cfg : Config) : ℝ := 1-2/cfg.c

theorem dropFactor_pos (cfg : Config) : 0 < dropFactor cfg := by
  have hc : 0 < cfg.c := by linarith [cfg.hc]
  have h := (div_lt_iff₀ hc).mpr (show (2:ℝ) < 1*cfg.c by simpa using cfg.hc)
  unfold dropFactor
  linarith

theorem dropFactor_mul (cfg : Config) : dropFactor cfg * cfg.c = cfg.c - 2 := by
  have hc : cfg.c ≠ 0 := by linarith [cfg.hc]
  unfold dropFactor
  field_simp [hc] <;> ring

end GeneralCRTProof
