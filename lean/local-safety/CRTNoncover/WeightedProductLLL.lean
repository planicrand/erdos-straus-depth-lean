import CRTNoncover.ProductIndependence
import CRTNoncover.InflatedEventWeightedLLL

/-! A version of the weighted local lemma in which joint independence is
deduced from coordinate supports rather than assumed. -/

namespace CRTNoncover
open scoped BigOperators
open InflatedEventWeightedLLL
noncomputable section

theorem inflated_event_weighted_lll_on_product
    {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : κ → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    [∀ k, DecidableEq (A k)]
    (I : Finset ι) (bad : ι → ((k : κ) → A k) → Prop)
    (support : ι → Finset κ) (x : ι → ℝ)
    {β c ℓ H : ℝ} (hβ : 0 < β) (hβc : β < c)
    (hℓ : ℓ ≤ 1/4) (hℓc : 2*ℓ ≤ Real.log (c/β))
    (hx : ∀ i ∈ I, 0 ≤ x i)
    (hzero : ∀ i ∈ I, support i = ∅ → x i = 0)
    (hload : ∀ k, (∑ j ∈ I.filter (fun j => k ∈ support j), x j) ≤ ℓ)
    (hH : (∑ i ∈ I, x i) ≤ H)
    (hinflate : ∀ i ∈ I, eventMass (bad i) ≤ (β/c)^(support i).card*x i)
    (hsupport : ∀ i ∈ I, dependsOn (support i : Set κ) (bad i)) :
    Real.exp (-2*H) ≤ eventMass (fun z => ∀ i ∈ I, ¬ bad i z) := by
  classical
  let U : Finset ((k : κ) → A k) := Finset.univ
  have hU : U.Nonempty := ⟨fun k => Classical.choice (inferInstanceAs (Nonempty (A k))),
    Finset.mem_univ _⟩
  have hav (T : Finset ι) : InflatedEventWeightedLLL.A U bad T =
      eventMass (fun z => ∀ j ∈ T, ¬ bad j z) := by
    have he : avoid U bad T = eventFinset (fun z => ∀ j ∈ T, ¬ bad j z) := by
      ext z
      simp [U]
    simp only [InflatedEventWeightedLLL.A, mass, U, Finset.card_univ, eventMass, uniformMass] at *
    rw [he]
  have hh (i : ι) (T : Finset ι) : mass U (hit U bad i T) =
      eventMass (fun z => bad i z ∧ ∀ j ∈ T, ¬ bad j z) := by
    have he : hit U bad i T = eventFinset (fun z => bad i z ∧ ∀ j ∈ T, ¬ bad j z) := by
      ext z
      simp [U, and_comm]
    simp only [mass, U, Finset.card_univ, eventMass, uniformMass] at *
    rw [he]
  have hu (i : ι) : u U bad i = eventMass (bad i) := by
    simpa only [u, Finset.notMem_empty, false_implies, implies_true, and_true] using hh i ∅
  have hsurv := inflated_event_weighted_lll U hU I bad support x hβ hβc hℓ hℓc hx hzero
    hload hH (fun i hi => by simpa only [hu] using hinflate i hi) ?_
  · rwa [hav] at hsurv
  · intro i hi T hTI _ hd
    rw [hh, hu, hav]
    apply eventMass_inter_of_compl (support i : Set κ)
    · exact hsupport i hi
    · apply dependsOn_avoid
      intro j hj z w hzw
      apply hsupport j (hTI hj)
      intro k hk
      exact hzw k (fun hki => Finset.disjoint_left.mp (hd j hj) hki hk)

end
end CRTNoncover
