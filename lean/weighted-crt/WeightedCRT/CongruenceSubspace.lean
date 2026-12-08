import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

/-! Character support is controlled by congruence fibers, not by preservation
of individual digit-block supports under a change of basis. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

/-- The pullback subspace along an arbitrary quotient map. -/
def fiberSpace {G H : Type*} (π : G → H) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ x y, π x = π y → f x = f y}
  zero_mem' := by intro x y h; rfl
  add_mem' := by
    intro f g hf hg x y h
    change f x + g x = f y + g y
    rw [hf x y h, hg x y h]
  smul_mem' := by
    intro a f hf x y h
    change a * f x = a * f y
    rw [hf x y h]

/-- Invariance on fibers is equivalent to factoring through the quotient. -/
theorem mem_fiberSpace_iff {G H : Type*} (π : G → H) (f : G → ℂ) :
    f ∈ fiberSpace π ↔ ∃ h : H → ℂ, f = h ∘ π := by
  classical
  constructor
  · intro hf
    let h : H → ℂ := fun y => if hy : ∃ x, π x = y then f (Classical.choose hy) else 0
    refine ⟨h, funext fun x => ?_⟩
    change f x = h (π x)
    have he : ∃ y, π y = π x := ⟨x,rfl⟩
    simp only [h, dif_pos he]
    exact hf x (Classical.choose he) (Classical.choose_spec he).symm
  · rintro ⟨h,rfl⟩ x y he
    exact congrArg h he

/-- Unnormalized character coefficient. Dividing by |G| does not affect zero. -/
def charSum {G : Type*} [Fintype G] [Monoid G] (f : G → ℂ) (χ : G →* ℂ) : ℂ :=
  ∑ x, f x * star (χ x)

/-- Translation by a kernel element forces a character coefficient to vanish
unless the character is trivial on the kernel. No digit-group splitting. -/
theorem charSum_zero_of_kernel {G H : Type*} [Fintype G] [Group G] [Group H]
    (π : G →* H) (f : G → ℂ) (hf : f ∈ fiberSpace π)
    (χ : G →* ℂ) (k : G) (hk : π k = 1) (hχ : χ k ≠ 1) :
    charSum f χ = 0 := by
  classical
  have hbij : Function.Bijective (fun x : G => x*k) := (Equiv.mulRight k).bijective
  have hsum := hbij.sum_comp (fun x : G => f x * star (χ x))
  have htrans : ∀ x : G, f (x*k) = f x := fun x => hf (x*k) x (by simp [hk])
  have hscale : (∑ x : G, f (x*k)*star (χ (x*k))) = charSum f χ * star (χ k) := by
    unfold charSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [htrans, map_mul, star_mul]
    ring
  change (∑ x : G, f (x*k)*star (χ (x*k))) = charSum f χ at hsum
  rw [hscale] at hsum
  have hz : charSum f χ * (star (χ k)-1) = 0 := by
    calc
      _ = charSum f χ * star (χ k) - charSum f χ := by ring
      _ = 0 := by rw [hsum,sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact h
  · have he : star (χ k) = 1 := sub_eq_zero.mp h
    have he' := congrArg star he
    exact (hχ (by simpa using he')).elim

/-- The precise conductor restriction: a nonzero coefficient must be trivial
on the kernel of the quotient map. -/
theorem charSum_nonzero_trivial_kernel {G H : Type*} [Fintype G] [Group G] [Group H]
    (π : G →* H) (f : G → ℂ) (hf : f ∈ fiberSpace π)
    (χ : G →* ℂ) (hc : charSum f χ ≠ 0) :
    ∀ k : G, π k = 1 → χ k = 1 := by
  intro k hk
  by_contra h
  exact hc (charSum_zero_of_kernel π f hf χ k hk h)

/-- A character trivial on the kernel factors through a surjective quotient. -/
def descendCharacter {G H : Type*} [Group G] [Group H]
    (π : G →* H) (hπ : Function.Surjective π) (χ : G →* ℂ)
    (hk : ∀ k : G, π k = 1 → χ k = 1) : H →* ℂ := by
  classical
  let pick : H → G := fun y => Classical.choose (hπ y)
  have hp (y : H) : π (pick y) = y := Classical.choose_spec (hπ y)
  have hf (x y : G) (h : π x = π y) : χ x = χ y := by
    have hh : π (y⁻¹*x) = 1 := by simp [h]
    have hv := hk (y⁻¹*x) hh
    have he : χ (y * (y⁻¹*x)) = χ y := by rw [map_mul,hv,mul_one]
    simpa [mul_assoc] using he
  exact { toFun := fun y => χ (pick y)
          map_one' := (hf (pick 1) 1 (by simp [hp])).trans (map_one χ)
          map_mul' := fun a b => (hf (pick (a*b)) (pick a*pick b) (by simp [hp])).trans (map_mul χ _ _) }

theorem descendCharacter_comp {G H : Type*} [Group G] [Group H]
    (π : G →* H) (hπ : Function.Surjective π) (χ : G →* ℂ)
    (hk : ∀ k : G, π k = 1 → χ k = 1) (x : G) :
    descendCharacter π hπ χ hk (π x) = χ x := by
  classical
  let y := Classical.choose (hπ (π x))
  have hy : π y = π x := Classical.choose_spec (hπ (π x))
  have hker : π (x⁻¹*y) = 1 := by simp [hy]
  have hv := hk (x⁻¹*y) hker
  have he : χ (x*(x⁻¹*y)) = χ x := by rw [map_mul,hv,mul_one]
  change χ y = χ x
  simpa [mul_assoc] using he

/-- Every character contributing to a finite sum of quotient-local functions
must descend through at least one of its quotients. -/
theorem charSum_sum_zero {G : Type*} [Fintype G] [Group G]
    {ι : Type*} (s : Finset ι) {H : ι → Type*} [∀ i, Group (H i)]
    (π : ∀ i, G →* H i) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, f i ∈ fiberSpace (π i)) (χ : G →* ℂ)
    (hbad : ∀ i ∈ s, ∃ k : G, π i k = 1 ∧ χ k ≠ 1) :
    charSum (fun x => ∑ i ∈ s, f i x) χ = 0 := by
  classical
  unfold charSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨k,hk,hχ⟩ := hbad i hi
  exact charSum_zero_of_kernel (π i) (f i) (hf i hi) χ k hk hχ

end
end WeightedCRT
