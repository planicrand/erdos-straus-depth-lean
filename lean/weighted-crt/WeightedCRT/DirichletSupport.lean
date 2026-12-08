import WeightedCRT.CongruenceSubspace
import WeightedCRT.WeightedSupportSpace

namespace WeightedCRT
open scoped BigOperators
noncomputable section

/-- The character on the unit group, valued in the complex numbers. -/
def unitCharacter {N : ℕ} (χ : DirichletCharacter ℂ N) : (ZMod N)ˣ →* ℂ :=
  (Units.coeHom ℂ).comp χ.toUnitHom

/-- Congruence-local functions have character spectrum on conductors dividing
that congruence modulus. This uses mathlib's actual conductor API. -/
theorem dirichlet_conductor_dvd {N m : ℕ} [NeZero N] (hm : m ∣ N)
    (f : (ZMod N)ˣ → ℂ) (hf : f ∈ fiberSpace (ZMod.unitsMap hm))
    (χ : DirichletCharacter ℂ N) (hc : charSum f (unitCharacter χ) ≠ 0) :
    χ.conductor ∣ m := by
  classical
  have hker := charSum_nonzero_trivial_kernel (ZMod.unitsMap hm) f hf (unitCharacter χ) hc
  have hfac : χ.FactorsThrough m := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm).2 (by
    intro k hk
    have h := hker k (MonoidHom.mem_ker.1 hk)
    apply MonoidHom.mem_ker.2
    apply Units.ext
    simpa [unitCharacter] using h)
  exact χ.conductor_dvd_of_mem_conductorSet ((χ.mem_conductorSet_iff).2 hfac)

/-- The full weighted-space to congruence-space bridge. A low-cost support
must be determined by a quotient of cost at most the support cost. The
concrete digit decoder supplies this geometric hypothesis. -/
theorem weighted_dirichlet_support {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {N : ℕ} [NeZero N] (decode : (ZMod N)ˣ → ∀ i, A i)
    (w : ι → ℝ) (D : ℝ) (f : (∀ i, A i) → ℝ) (hf : f ∈ supportSpace w D)
    (m : Finset ι → ℕ) (hm : ∀ S, m S ∣ N)
    (hcost : ∀ S, Real.log (m S:ℝ) ≤ ∑ i ∈ S, w i)
    (hdecode : ∀ S (x y : (ZMod N)ˣ), ZMod.unitsMap (hm S) x = ZMod.unitsMap (hm S) y →
      ∀ i ∈ S, decode x i = decode y i)
    (χ : DirichletCharacter ℂ N) (hlarge : D < Real.log (χ.conductor:ℝ)) :
    charSum (fun x => (f (decode x):ℂ)) (unitCharacter χ) = 0 := by
  classical
  let c : ((∀ i, A i) → ℝ) → ℂ := fun g => charSum (fun x => (g (decode x):ℂ)) (unitCharacter χ)
  change c f = 0
  change f ∈ Submodule.span ℝ (generators w D) at hf
  refine Submodule.span_induction (p := fun g _ => c g = 0) ?_ ?_ ?_ ?_ hf
  · rintro g ⟨S,hS,hg⟩
    have hlocal : (fun x => (g (decode x):ℂ)) ∈ fiberSpace (ZMod.unitsMap (hm S)) := by
      intro x y hxy
      exact congrArg (fun r : ℝ => (r:ℂ)) (hg (decode x) (decode y) (hdecode S x y hxy))
    by_contra hn
    have hd := dirichlet_conductor_dvd (hm S) _ hlocal χ hn
    have hm0 : 0 < m S := by
      by_contra! hz
      have he : m S = 0 := by omega
      have hn0 : N = 0 := by simpa [he] using hm S
      exact (NeZero.ne N) hn0
    have hc0 : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hle : χ.conductor ≤ m S := Nat.le_of_dvd hm0 hd
    have hlog := Real.log_le_log (show 0 < (χ.conductor:ℝ) by exact_mod_cast hc0)
      (show (χ.conductor:ℝ) ≤ m S by exact_mod_cast hle)
    linarith [hcost S]
  · simp [c,charSum]
  · intro a b ha hb hca hcb
    have he : c (a+b) = c a+c b := by
      simp [c,charSum,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
    rw [he,hca,hcb,add_zero]
  · intro r a ha hca
    have he : c (r • a) = (r:ℂ)*c a := by
      simp only [c,charSum,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]
    rw [he,hca,mul_zero]

end
end WeightedCRT
