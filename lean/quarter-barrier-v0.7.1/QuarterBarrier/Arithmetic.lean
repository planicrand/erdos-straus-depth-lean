import QuarterBarrier.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic

namespace QuarterBarrier

/-- The no-collision argument in the independent-mass lemma.
The two cross-products are smaller than the selected prime coordinate. -/
theorem primitive_pair_no_collision {q a t a' t' : ℕ}
    (h : a.Coprime t) (h' : a'.Coprime t')
    (ha : 0 < a) (ha' : 0 < a')
    (hQ : a*t' < q) (hQ' : a'*t < q)
    (hmod : a*t' ≡ a'*t [MOD q]) :
    a = a' ∧ t = t' := by
  have he : a*t' = a'*t := hmod.eq_of_lt_of_lt hQ hQ'
  have hda : a ∣ a' := h.dvd_of_dvd_mul_right (he ▸ Nat.dvd_mul_right a t')
  have hda' : a' ∣ a := h'.dvd_of_dvd_mul_right (he.symm ▸ Nat.dvd_mul_right a' t)
  have hae := Nat.dvd_antisymm hda hda'
  subst a'
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left ha he).symm⟩

/-- The multiplier s is unique in its short interval once the pair and q
are fixed, expressed using a reduced congruence class c after cancellation. -/
theorem short_residue_unique {m s s' c : ℕ} (hs : s < m) (hs' : s' < m)
    (he : s ≡ c [MOD m]) (he' : s' ≡ c [MOD m]) : s = s' :=
  (he.trans he'.symm).eq_of_lt_of_lt hs hs'

/-- No Type II condition can distinguish two integers in the same class
of the full CRT modulus. -/
theorem typeII_residue_invariant {B : ℕ} {p p' : ℤ}
    (h : (witnessLevel B : ℤ) ∣ p - p') :
    TypeIIWitness B p ↔ TypeIIWitness B p' := by
  have half (a t R : ℕ) (hR : 2 ≤ R) (hRB : R ≤ B)
      (hd : (R : ℤ) ∣ p * t + a) : (R : ℤ) ∣ p' * t + a := by
    have hRL : (R : ℤ) ∣ (witnessLevel B : ℤ) := by
      exact_mod_cast witness_dvd_level (by omega : 1 ≤ R) hRB
    have hh := dvd_mul_of_dvd_left (hRL.trans h) (t : ℤ)
    have hk := dvd_sub hd hh
    convert hk using 1; ring
  constructor
  · rintro ⟨a,b,t,R,ha,hb,ht,hR,hRB,hbnd,hp⟩
    exact ⟨a,b,t,R,ha,hb,ht,hR,hRB,hbnd,half a t R hR hRB hp⟩
  · rintro ⟨a,b,t,R,ha,hb,ht,hR,hRB,hbnd,hp⟩
    have hRL : (R : ℤ) ∣ (witnessLevel B : ℤ) := by
      exact_mod_cast witness_dvd_level (by omega : 1 ≤ R) hRB
    have hh := dvd_mul_of_dvd_left (hRL.trans h) (t : ℤ)
    have hk := dvd_add hp hh
    refine ⟨a,b,t,R,ha,hb,ht,hR,hRB,hbnd,?_⟩
    convert hk using 1; ring

#print axioms primitive_pair_no_collision
#print axioms typeII_residue_invariant

open scoped BigOperators in
/-- Each supported prime divides the conductor. Their distinctness turns the
number of active selected coordinates into a lower bound for log conductor. -/
theorem log_conductor_from_primes {c : ℕ} (hc : 0 < c) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ∣ c) {A : ℝ}
    (hQ : ∀ q ∈ S, A ≤ Real.log (q : ℝ)) :
    (S.card : ℝ)*A ≤ Real.log (c : ℝ) := by
  have hsub : S ⊆ c.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨(hS q hq).1, (hS q hq).2, hc.ne'⟩
  have hd : (∏ q ∈ S, q) ∣ c :=
    (Finset.prod_dvd_prod_of_subset S c.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd c)
  have hp : 0 < ∏ q ∈ S, q :=
    Finset.prod_pos fun q hq => (hS q hq).1.pos
  calc
    _ = ∑ _q ∈ S, A := by simp [nsmul_eq_mul]
    _ ≤ ∑ q ∈ S, Real.log (q : ℝ) := Finset.sum_le_sum hQ
    _ = Real.log ((∏ q ∈ S, q : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      exact_mod_cast (hS q hq).1.ne_zero
    _ ≤ _ := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.le_of_dvd hc hd)

#print axioms log_conductor_from_primes

/-- A prime on which the character sees the kernel of the other CRT
coordinates must divide the primitive conductor. -/
theorem conductor_prime_of_kernel {q m : ℕ} [NeZero (q*m)]
    (hq : q.Prime) (χ : DirichletCharacter ℂ (q*m))
    {x : (ZMod (q*m))ˣ}
    (hx : ZMod.unitsMap (Nat.dvd_mul_left m q) x = 1)
    (hχ : χ (x : ZMod (q*m)) ≠ 1) :
    q ∣ χ.conductor := by
  by_contra hn
  have hc : q.Coprime χ.conductor := (hq.coprime_iff_not_dvd).mpr hn
  have hm : χ.conductor ∣ m := hc.symm.dvd_of_dvd_mul_left χ.conductor_dvd_level
  have hx' : ZMod.unitsMap χ.conductor_dvd_level x = 1 := by
    have he := congrArg (fun f : (ZMod (q*m))ˣ →* (ZMod χ.conductor)ˣ => f x)
      (ZMod.unitsMap_comp hm (Nat.dvd_mul_left m q))
    simpa [MonoidHom.comp_apply, hx] using he.symm
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val χ.conductor_dvd_level x]
  rw [hx', Units.val_one, map_one]

#print axioms conductor_prime_of_kernel
end QuarterBarrier
