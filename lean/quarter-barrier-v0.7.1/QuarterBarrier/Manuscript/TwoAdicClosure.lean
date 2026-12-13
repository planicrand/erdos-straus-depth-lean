import QuarterBarrier.Manuscript.ConductorProof
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.NumberTheory.LSeries.Nonvanishing

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section

/-- Hensel lifting at 2, written as an explicit odd square root in the
integers: add half the old modulus to toggle the next bit of the square. -/
theorem odd_square_lift (n : ℕ) (b : ℤ) (hb : b ≡ 1 [ZMOD 8]) :
    ∃ a : ℤ, Odd a ∧ a*a ≡ b [ZMOD (2:ℤ)^(n+3)] := by
  induction n with
  | zero => exact ⟨1,by decide,by simpa using hb.symm⟩
  | succ n ih =>
    obtain ⟨a,ha,hmod⟩ := ih
    let u : ℤ := (2:ℤ)^(n+1)
    have hconst : (2:ℤ)^(n+3) = 4*u := by
      dsimp [u]
      rw [show n+3 = n+1+2 by omega,pow_add]
      ring
    have hnext : (2:ℤ)^(n+1+3) = 8*u := by
      dsimp [u]
      rw [show n+1+3 = n+1+3 by rfl,pow_add]
      ring
    have hu : Even u := ⟨(2:ℤ)^n,by dsimp [u]; rw [pow_succ]; ring⟩
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hmod
    rw [hconst] at hk
    rcases Int.even_or_odd k with he | ho
    · obtain ⟨j,hj⟩ := he
      refine ⟨a,ha,Int.modEq_iff_dvd.mpr ⟨j,?_⟩⟩
      rw [hk,hj]
      change _ = (2:ℤ)^(n+1+3)*j
      rw [hnext]
      ring
    · have ha' : Odd (a+2*u) := by
        obtain ⟨i,hi⟩ := ha
        refine ⟨i+u,?_⟩
        rw [hi]
        ring
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := ho
      obtain ⟨w,hw⟩ := hu
      refine ⟨a+2*u,ha', Int.modEq_iff_dvd.mpr ⟨j-i-w,?_⟩⟩
      change b - (a+2*u)*(a+2*u) = (2:ℤ)^(n+1+3)*(j-i-w)
      rw [hnext]
      calc
        _ = (b-a*a) - 4*u*(a+u) := by ring
        _ = (4*u)*k - 4*u*(a+u) := by rw [hk]
        _ = _ := by rw [hi,hj,hw]; ring

theorem two_power_square_of_mod_eight (n : ℕ)
    (x : (ZMod (2^(n+3)))ˣ) (hx : x.val.val % 8 = 1) :
    ∃ y : (ZMod (2^(n+3)))ˣ, y*y = x := by
  letI : NeZero ((2:ℕ)^(n+3)) := ⟨by positivity⟩
  have h : x.val.val ≡ 1 [MOD 8] := by
    change x.val.val % 8 = 1 % 8
    simpa using hx
  obtain ⟨a,_,ha⟩ := odd_square_lift n x.val.val (by exact_mod_cast h)
  let ar : ZMod (2^(n+3)) := (a : ZMod (2^(n+3)))
  have he : ar*ar = x.val := by
    have hd := Int.modEq_iff_dvd.mp ha
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ((2:ℕ)^(n+3))).mpr (by exact_mod_cast hd)
    push_cast at hz
    rw [ZMod.natCast_zmod_val,sub_eq_zero] at hz
    exact hz.symm
  have hu : IsUnit ar := isUnit_of_mul_isUnit_left (he ▸ x.isUnit)
  obtain ⟨v,hv⟩ := hu
  exact ⟨v, Units.ext (by change v.val*v.val = x.val; rw [hv,he])⟩

/-- Quadratic characters of 2-power level factor modulo 8. The input
χ²=1 is only used on units, not at zero. -/
theorem quadratic_two_power_factors_eight (n : ℕ)
    (χ : DirichletCharacter ℂ (2^(n+3)))
    (hχ : ∀ u : (ZMod (2^(n+3)))ˣ, χ u.val ^ 2 = 1) :
    χ.FactorsThrough 8 := by
  letI : NeZero ((2:ℕ)^(n+3)) := ⟨by positivity⟩
  have hd : 8 ∣ (2:ℕ)^(n+3) := by
    rw [pow_add]
    exact dvd_mul_left 8 _
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
  intro x hx
  have hx' : ZMod.unitsMap hd x = 1 := hx
  have he := congrArg Units.val hx'
  change ZMod.castHom hd (ZMod 8) x.val = 1 at he
  have hm : ZMod.castHom hd (ZMod 8) x.val = (x.val.val : ZMod 8) := by
    nth_rw 1 [← ZMod.natCast_zmod_val x.val]
    exact map_natCast _ _
  rw [hm] at he
  have hmod' : x.val.val % 8 = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff' x.val.val 1 8).mp (by simpa only [Nat.cast_one] using he)
    exact hh
  obtain ⟨y,hy⟩ := two_power_square_of_mod_eight n x hmod'
  change χ.toUnitHom x = 1
  apply Units.ext
  rw [MulChar.coe_toUnitHom,← hy,Units.val_mul,map_mul,← pow_two,hχ,Units.val_one]

theorem quadratic_two_power_conductor_dvd_eight (e : ℕ)
    (χ : DirichletCharacter ℂ (2^e))
    (hχ : ∀ u : (ZMod (2^e))ˣ, χ u.val ^ 2 = 1) : χ.conductor ∣ 8 := by
  letI : NeZero ((2:ℕ)^e) := ⟨by positivity⟩
  by_cases he : e < 3
  · exact χ.conductor_dvd_level.trans (pow_dvd_pow 2 (by omega : e ≤ 3))
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = n+3 := ⟨e-3,by omega⟩
    exact DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
      (quadratic_two_power_factors_eight n χ hχ)


open Filter

/-- All nonprincipal characters of the finitely many levels 1 through 8
are simultaneously zero-free on an explicit open-neighborhood type at 1. -/
theorem small_level_zero_free :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n),
      n ≤ 8 → χ ≠ 1 → ∀ s : ℂ, dist s 1 < ε → χ.LFunction s ≠ 0 := by
  classical
  let level (i : Fin 8) : ℕ := i.val+1
  letI (i : Fin 8) : NeZero (level i) := ⟨by dsimp [level]; omega⟩
  let D := Σ i : Fin 8, DirichletCharacter ℂ (level i)
  have hloc (d : D) : ∀ᶠ s : ℂ in nhds 1, d.2 ≠ 1 → d.2.LFunction s ≠ 0 := by
    by_cases hn : d.2 = 1
    · exact Eventually.of_forall (fun s h => (h hn).elim)
    · exact ((d.2.differentiableAt_LFunction 1 (Or.inr hn)).continuousAt.eventually_ne
        (DirichletCharacter.LFunction_apply_one_ne_zero hn)).mono (fun _ hz _ => hz)
  have hall : ∀ᶠ s : ℂ in nhds 1, ∀ d : D, d.2 ≠ 1 → d.2.LFunction s ≠ 0 := by
    simpa only [Finset.mem_univ, true_implies] using
      ((eventually_all_finset (Finset.univ : Finset D)).2 (fun d _ => hloc d))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ε,hε,?_⟩
  intro n inst χ hn hχ s hs
  have hn₀ := NeZero.pos n
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  let i : Fin 8 := ⟨k,by omega⟩
  exact h hs ⟨i,χ⟩ hχ

/-- Near 1, any primitive nonprincipal quadratic zero must have an odd
prime in its conductor. This removes the 2-primary case without a
zero-location or distribution premise. -/
theorem quadratic_exceptional_has_odd_prime :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n),
      χ.IsPrimitive → χ ≠ 1 → χ^2 = 1 →
      ∀ s : ℂ, dist s 1 < ε → χ.LFunction s = 0 →
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ χ.conductor := by
  obtain ⟨ε,hε,hsmall⟩ := small_level_zero_free
  refine ⟨ε,hε,?_⟩
  intro n inst χ hp hne hquad s hs hz
  have hcond : χ.conductor = n := hp
  by_contra! hnon
  have hN : n = 2^n.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd
    (NeZero.ne n) (by
      intro p hprime hpd
      by_contra hn
      have hodd : Odd p := hprime.odd_of_ne_two hn
      exact hnon p hprime hodd (by rw [hcond]; exact hpd))
  have hbound : n ∣ 8 := by
    obtain ⟨e,rfl⟩ : ∃ e : ℕ, n = 2^e := ⟨n.primeFactorsList.length,hN⟩
    have hquad' (u : (ZMod (2^e))ˣ) : χ u.val ^ 2 = 1 := by
      have h := congrArg (fun f : DirichletCharacter ℂ (2^e) => f u.val) hquad
      simpa only [pow_two,MulChar.mul_apply,MulChar.one_apply u.isUnit] using h
    exact hcond ▸ quadratic_two_power_conductor_dvd_eight e χ hquad'
  exact hsmall n χ (Nat.le_of_dvd (by decide) hbound) hne s hs hz

#print axioms small_level_zero_free
#print axioms quadratic_exceptional_has_odd_prime
#print axioms odd_square_lift
#print axioms quadratic_two_power_conductor_dvd_eight
end
end QuarterBarrier.Manuscript
