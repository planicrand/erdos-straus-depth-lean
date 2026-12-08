import PrimeAvoidanceV9Spec

/-! Exact law of coarse CRT patterns for the compressed encoder. -/
namespace PrimeAvoidanceV9
namespace Encoder
open ESCDepthStretched ESCDepthCRTCounting
open scoped BigOperators
noncomputable section
variable {B : ℕ} (s : CRTState B)
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def coarse (R : ℕ) (i : Fin s.n) : ℕ := s.q i ^ R.factorization (s.q i)

def coarseProduct (R : ℕ) : ℕ := ∏ i, coarse s R i

def coarseMod (R : ℕ) : ℕ := s.M * coarseProduct s R

theorem block_pos (i : Fin s.n) : 0 < s.block i := pow_pos (s.hprime i).pos _

theorem block_le (i : Fin s.n) : s.block i ≤ B :=
  Nat.pow_log_le_self _ (by have := s.hqB i; have := (s.hprime i).pos; omega)

theorem modulus_dvd_lcm {R : ℕ} (hR : R ∈ Finset.Icc 2 B) : R ∣ Nat.lcmUpto B := by
  unfold Nat.lcmUpto
  have hm := Finset.mem_Icc.mp hR
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,hm.2⟩)

theorem coarse_pos (R : ℕ) (i : Fin s.n) : 0 < coarse s R i := pow_pos (s.hprime i).pos _

theorem coarseMod_pos (R : ℕ) : 0 < coarseMod s R :=
  Nat.mul_pos s.hM (Finset.prod_pos fun i _ => coarse_pos s R i)

theorem coarse_order_le {R : ℕ} (hR : R ∈ Finset.Icc 2 B) (i : Fin s.n) :
    R.factorization (s.q i) ≤ Nat.log (s.q i) B := by
  have hR0 : R ≠ 0 := by have := (Finset.mem_Icc.mp hR).1; omega
  have h := (Nat.factorization_le_iff_dvd hR0 (Nat.lcmUpto_ne_zero B)).mpr
    (modulus_dvd_lcm hR) (s.q i)
  rwa [Nat.factorization_lcmUpto B (s.hprime i)] at h

theorem coarse_dvd_block {R : ℕ} (hR : R ∈ Finset.Icc 2 B) (i : Fin s.n) :
    coarse s R i ∣ s.block i :=
  Nat.pow_dvd_pow _ (coarse_order_le s hR i)

theorem coarseMod_dvd {R : ℕ} (hR : R ∈ Finset.Icc 2 B) : coarseMod s R ∣ Nat.lcmUpto B := by
  rw [← s.hprod]
  exact Nat.mul_dvd_mul_left s.M
    (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => coarse_dvd_block s hR i)

theorem coarse_base_coprime {R : ℕ} (hR : R ∈ Finset.Icc 2 B) (i : Fin s.n) :
    s.M.Coprime (coarse s R i) :=
  (s.hcopBlock i).coprime_dvd_right (coarse_dvd_block s hR i)

theorem coarse_pair {R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    Pairwise fun i j => (coarse s R i).Coprime (coarse s R j) := by
  intro i j hij
  exact ((s.hpair hij).coprime_dvd_left (coarse_dvd_block s hR i)).coprime_dvd_right
    (coarse_dvd_block s hR j)

theorem coarseProduct_dvd {R : ℕ} (hR : R ∈ Finset.Icc 2 B) : coarseProduct s R ∣ R := by
  have h := Finset.prod_dvd_of_coprime (R := ℤ) (z := (R:ℤ))
    (s := fun i : Fin s.n => (coarse s R i : ℤ)) (t := Finset.univ)
    (fun i _ j _ hij => (coarse_pair s hR hij).isCoprime)
    (fun i _ => Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd R (s.q i)))
  exact_mod_cast h

theorem order_pos_of_support {R : ℕ} (hR : R ∈ Finset.Icc 2 B) {i : Fin s.n}
    (hi : i ∈ s.support R) : 0 < R.factorization (s.q i) := by
  have hq := (Finset.mem_filter.mp hi).2
  have hR0 : R ≠ 0 := by have := (Finset.mem_Icc.mp hR).1; omega
  have hh : s.q i ^ 1 ∣ R := by simpa using hq
  exact ((s.hprime i).pow_dvd_iff_le_factorization hR0).mp hh

theorem coarse_eq_one_of_not_support {R : ℕ} {i : Fin s.n} (hi : i ∉ s.support R) :
    coarse s R i = 1 := by
  have hn : ¬ s.q i ∣ R := by
    intro h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp [coarse, Nat.factorization_eq_zero_of_not_dvd hn]

theorem dvd_coarseMod {R : ℕ} (hR : R ∈ Finset.Icc 2 B) : R ∣ coarseMod s R := by
  have hR0 : R ≠ 0 := by have := (Finset.mem_Icc.mp hR).1; omega
  have hRL := (Nat.factorization_le_iff_dvd hR0 (Nat.lcmUpto_ne_zero B)).mpr
    (modulus_dvd_lcm hR)
  apply (Nat.factorization_le_iff_dvd hR0 (coarseMod_pos s R).ne').mp
  intro q
  by_cases hq : q.Prime
  · by_cases hfree : ∃ i, s.q i = q
    · obtain ⟨i, rfl⟩ := hfree
      apply (hq.pow_dvd_iff_le_factorization (coarseMod_pos s R).ne').mp
      change coarse s R i ∣ s.M * coarseProduct s R
      exact (Finset.dvd_prod_of_mem (coarse s R) (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    · have hfree0 : (∏ i, s.block i).factorization q = 0 := by
        rw [Nat.factorization_prod_apply (fun i _ => (block_pos s i).ne')]
        apply Finset.sum_eq_zero
        intro i _
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hh
        exact hfree ⟨i, (Nat.prime_dvd_prime_iff_eq hq (s.hprime i)).mp
          (hq.dvd_of_dvd_pow hh) |>.symm⟩
      have hh := hRL q
      rw [← s.hprod] at hh
      change R.factorization q ≤ (s.M * ∏ i, s.block i).factorization q at hh
      rw [Nat.factorization_mul s.hM.ne' (Finset.prod_ne_zero_iff.mpr
        (fun i _ => (block_pos s i).ne')), Finsupp.add_apply, hfree0, add_zero] at hh
      exact hh.trans ((Nat.factorization_le_iff_dvd s.hM.ne'
        (coarseMod_pos s R).ne').mpr (dvd_mul_right _ _) q)
  · rw [Nat.factorization_eq_zero_of_not_prime R hq]
    exact Nat.zero_le _

def patterns (W : Family) (R : ℕ) : Finset ℕ :=
  (reducedRange (coarseMod s R)).filter (fun r => r % s.M = s.a ∧ (r : ZMod R) ∈ W R)

theorem mem_patterns {W : Family} {R r : ℕ} :
    r ∈ patterns s W R ↔
      r < coarseMod s R ∧ r.Coprime (coarseMod s R) ∧
      r % s.M = s.a ∧ (r : ZMod R) ∈ W R := by
  simp [patterns, reducedRange, and_assoc]

theorem patterns_card_le {W : Family} {R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    (patterns s W R).card ≤ R := by
  have hR0 : 0 < R := by have := (Finset.mem_Icc.mp hR).1; omega
  have hh : (patterns s W R).card ≤ (Finset.range R).card := by
    apply Finset.card_le_card_of_injOn (fun r : ℕ => r % R)
    · intro r _
      exact Finset.mem_range.mpr (Nat.mod_lt r hR0)
    · intro x hx y hy hxy
      have hx' := (mem_patterns s).mp hx
      have hy' := (mem_patterns s).mp hy
      have hm : x ≡ y [MOD s.M] := hx'.2.2.1.trans hy'.2.2.1.symm
      have hd : x ≡ y [MOD coarseProduct s R] := (show x ≡ y [MOD R] from hxy).of_dvd
        (coarseProduct_dvd s hR)
      have hc : s.M.Coprime (coarseProduct s R) :=
        Nat.coprime_fintype_prod_right_iff.mpr (coarse_base_coprime s hR)
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm,hd⟩).eq_of_lt_of_lt hx'.1 hy'.1
  simpa only [Finset.card_range] using hh

theorem totient_coarseMod {R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    (coarseMod s R).totient = s.M.totient * ∏ i, (coarse s R i).totient := by
  letI : NeZero s.M := ⟨s.hM.ne'⟩
  letI : NeZero (ESCMoment.modulus s.M (coarse s R)) := ⟨(coarseMod_pos s R).ne'⟩
  letI (i : Fin s.n) : NeZero (coarse s R i) := ⟨(coarse_pos s R i).ne'⟩
  exact ESCMoment.totient_modulus s.M (coarse s R)
    (coarse_base_coprime s hR) (coarse_pair s hR)

theorem prob_eq_patterns {W : Family} {R : ℕ} (hR : R ∈ Finset.Icc 2 B) :
    s.prob W R = ((patterns s W R).card:ℝ) / (∏ i, ((coarse s R i).totient:ℝ)) := by
  classical
  let L := Nat.lcmUpto B
  let C := coarseMod s R
  let P (r : ℕ) : Prop := r % s.M = s.a ∧ (r : ZMod R) ∈ W R
  have hM : s.M ∣ C := dvd_mul_right _ _
  have he (r : ℕ) : P (r%C) ↔ P r := by
    have hcast : ((r%C : ℕ) : ZMod R) = (r : ZMod R) := by
      rw [← ZMod.natCast_mod (r%C) R, Nat.mod_mod_of_dvd _ (dvd_coarseMod s hR),
        ZMod.natCast_mod]
    simp only [P, Nat.mod_mod_of_dvd r hM, hcast]
  have hE : (reducedRange L).filter (fun r => P (r%C)) =
      (residueSpace B s.M s.a).filter (fun (r : ℕ) => (r:ZMod R) ∈ W R) := by
    ext r
    simp [he, reducedRange, residueSpace, P, L, and_assoc]
  have hU : (reducedRange L).filter (fun r => r%s.M=s.a) = residueSpace B s.M s.a := by
    ext r
    simp [reducedRange,residueSpace,L,and_assoc]
  have ha : s.a ∈ reducedRange s.M :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.ha,s.hcop⟩
  have hn := reduced_uniform_projection L C (Nat.lcmUpto_pos B) (coarseMod_pos s R)
    (coarseMod_dvd s hR) P
  have hd := reduced_fiber_ratio L s.M s.a (Nat.lcmUpto_pos B) s.hM
    (hM.trans (coarseMod_dvd s hR)) ha
  have hn' : (((residueSpace B s.M s.a).filter
      (fun (r : ℕ) => (r : ZMod R) ∈ W R)).card:ℝ)/(L.totient:ℝ) =
      ((patterns s W R).card:ℝ)/(C.totient:ℝ) := by
    convert hn using 2 <;> congr 2 <;> apply Finset.ext <;> intro x <;>
      simp [he, residueSpace, reducedRange, P, L, patterns, C, and_assoc]
  have hd' : ((residueSpace B s.M s.a).card:ℝ)/(L.totient:ℝ) = (s.M.totient:ℝ)⁻¹ := by
    convert hd using 2 <;> congr 2 <;> apply Finset.ext <;> intro x <;>
      simp [residueSpace, reducedRange, L, and_assoc]
  let A : ℝ := ((residueSpace B s.M s.a).filter (fun (r : ℕ) => (r:ZMod R) ∈ W R)).card
  let U : ℝ := (residueSpace B s.M s.a).card
  let T : ℝ := (patterns s W R).card
  let N : ℝ := ∏ i, ((coarse s R i).totient:ℝ)
  have hL0 : 0 < (L.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hM0 : 0 < (s.M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr s.hM
  have hN0 : 0 < N := Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (coarse_pos s R i)
  have hc : (C.totient:ℝ) = (s.M.totient:ℝ)*N := by
    dsimp [C,N]
    rw [totient_coarseMod s hR]
    push_cast
    rfl
  change A / (L.totient:ℝ) = T / (C.totient:ℝ) at hn'
  change U / (L.totient:ℝ) = (s.M.totient:ℝ)⁻¹ at hd'
  change A / U = T / N
  have hUe : U = (L.totient:ℝ) / (s.M.totient:ℝ) := by
    rw [inv_eq_one_div] at hd'
    have h := (div_eq_div_iff hL0.ne' hM0.ne').mp hd'
    apply (eq_div_iff hM0.ne').mpr
    simpa using h
  have hAe : A = T * (L.totient:ℝ) / ((s.M.totient:ℝ)*N) := by
    rw [hc] at hn'
    have h := (div_eq_div_iff hL0.ne' (mul_ne_zero hM0.ne' hN0.ne')).mp hn'
    exact (eq_div_iff (mul_ne_zero hM0.ne' hN0.ne')).mpr h
  rw [hUe, hAe]
  field_simp

/-- Equality of the large fixed component and every small free component
determines the residue modulo the coarse product modulus. -/
theorem modEq_coarseMod {R x y : ℕ} (hR : R ∈ Finset.Icc 2 B)
    (hm : x ≡ y [MOD s.M])
    (hi : ∀ i, x ≡ y [MOD coarse s R i]) :
    x ≡ y [MOD coarseMod s R] := by
  let e := ESCMoment.crt s.M (coarse s R) (coarse_base_coprime s hR) (coarse_pair s hR)
  letI : NeZero (ESCMoment.modulus s.M (coarse s R)) := ⟨(coarseMod_pos s R).ne'⟩
  have hx (r : ℕ) : e (r : ZMod (ESCMoment.modulus s.M (coarse s R))) =
      ((r : ZMod s.M),fun i => (r : ZMod (coarse s R i))) := by
    rw [map_natCast]
    rfl
  have hcast {m : ℕ} (h : x ≡ y [MOD m]) : (x:ZMod m) = (y:ZMod m) := by
    rw [← ZMod.natCast_mod x m, ← ZMod.natCast_mod y m, show x%m = y%m from h]
  have hh : e (x : ZMod (ESCMoment.modulus s.M (coarse s R))) =
      e (y : ZMod (ESCMoment.modulus s.M (coarse s R))) := by
    rw [hx,hx]
    exact Prod.ext (hcast hm) (funext fun i => hcast (hi i))
  have hv := congrArg ZMod.val (e.injective hh)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv

end
end Encoder
end PrimeAvoidanceV9
