import V11LoadMoments
import V10Main
import CRTNoncover.WeightedProductLLL

/-! The finite bridge. All CRT realization and moment inputs are visible
    in FixingData and MomentProducer. Uses the V9 product LLL with beta=1,
    not the V10 Jacobi descent (which requires c>2). -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 V10ExactModel V10CharacterMoment
open CRTNoncover
noncomputable section

structure FixingData (W : Family) (B : ℕ) (c : ℝ) where
  nz : ℕ
  nq : ℕ
  ni : ℕ
  alphabet : Fin nq → ℕ
  model : Fin (nz+1) → Model B
  decode : ∀ z, (ZMod (model z).N)ˣ ≃ ((q : Fin nq) → Fin (alphabet q+1))
  support : Fin ni → Finset (Fin nq)
  bad : Fin (nz+1) → Fin ni → ((q : Fin nq) → Fin (alphabet q+1)) → Prop
  weight : Fin (nz+1) → Fin ni → ℝ
  weight_nonneg : ∀ z i, 0 ≤ weight z i
  weight_zero : ∀ z i, support i = ∅ → weight z i = 0
  inflate : ∀ z i, eventMass (bad z i) ≤ (1/c)^(support i).card * weight z i
  locality : ∀ z i, dependsOn (support i : Set (Fin nq)) (bad z i)
  exact_avoid : ∀ z u, Avoids W B ((model z).representative u) ↔
    ∀ i, ¬ bad z i (decode z u)

namespace FixingData
variable {W : Family} {B : ℕ} {c : ℝ}

def total (d : FixingData W B c) (z : Fin (d.nz+1)) : ℝ :=
  ∑ i, d.weight z i

def load (d : FixingData W B c) (z : Fin (d.nz+1)) (q : Fin d.nq) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => q ∈ d.support i), d.weight z i

theorem total_nonneg (d : FixingData W B c) (z : Fin (d.nz+1)) :
    0 ≤ d.total z := by
  exact Finset.sum_nonneg (fun i _ => d.weight_nonneg z i)

theorem load_nonneg (d : FixingData W B c) (z : Fin (d.nz+1)) (q : Fin d.nq) :
    0 ≤ d.load z q := by
  exact Finset.sum_nonneg (fun i _ => d.weight_nonneg z i)

/-- Transport the avoidance mass from the uniform product to the precise
    V10 group model, using the actual equivalence, not an assumed density. -/
theorem acceptance_mass (d : FixingData W B c) (z : Fin (d.nz+1)) :
    mean (PrimeAvoidanceV10.accept (d.model z) W) =
      eventMass (fun v => ∀ i : Fin d.ni, ¬ d.bad z i v) := by
  classical
  let g := d.model z
  let e := d.decode z
  let P (u : (ZMod g.N)ˣ) : Prop := Avoids W B (g.representative u)
  let Q (v : (q : Fin d.nq) → Fin (d.alphabet q+1)) : Prop :=
    ∀ i : Fin d.ni, ¬ d.bad z i v
  have he (u : (ZMod g.N)ˣ) : P u ↔ Q (e u) := d.exact_avoid z u
  have hm : (eventFinset P).map e.toEmbedding = eventFinset Q := by
    ext v
    simp only [Finset.mem_map, mem_eventFinset, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (he u).mp hu
    · intro hv
      refine ⟨e.symm v, (he (e.symm v)).mpr ?_, e.apply_symm_apply v⟩
      simpa using hv
  have hcard : (eventFinset P).card = (eventFinset Q).card := by
    rw [← hm, Finset.card_map]
  have hsum : (∑ u : (ZMod g.N)ˣ, if P u then (1:ℝ) else 0) =
      (eventFinset P).card := by
    rw [← Finset.sum_filter]
    simp [eventFinset]
  have hcu := Fintype.card_congr e
  have hct : g.N.totient = Fintype.card ((q : Fin d.nq) → Fin (d.alphabet q+1)) := by
    simpa only [ZMod.card_units_eq_totient] using hcu
  change mean (PrimeAvoidanceV10.accept g W) = eventMass Q
  unfold mean PrimeAvoidanceV10.accept eventMass uniformMass
  change (∑ u : (ZMod g.N)ˣ, if P u then (1:ℝ) else 0) / _ = _
  rw [hsum,hcard] <;> simp only [hcu,hct]

/-- All quantitative conclusions follow from the two moment estimates and
    the concrete finite CRT representation. -/
theorem exists_surviving_fixing (d : FixingData W B c) (H lam : ℝ) (k : ℕ)
    (hc : 1 < c) (hH : 1 ≤ H) (hlam : 0 < lam)
    (hlam4 : lam ≤ 1/4) (hlamc : 2*lam ≤ Real.log c)
    (ht : avg d.total ≤ H/4)
    (hm : (∑ q, avg (fun z => (d.load z q / lam)^k)) ≤ 1/4) :
    ∃ z, Real.exp (-4*H) ≤ mean (PrimeAvoidanceV10.accept (d.model z) W) := by
  classical
  obtain ⟨z,hT,hL⟩ := choose_fixing d.total d.load H lam k
    (by linarith) hlam d.total_nonneg d.load_nonneg ht hm
  have hs := CRTNoncover.inflated_event_weighted_lll_on_product
    (Finset.univ : Finset (Fin d.ni)) (d.bad z) d.support (d.weight z)
    (β := (1:ℝ)) (c := c) (ℓ := lam) (H := H)
    (by norm_num) hc hlam4 (by simpa using hlamc)
    (fun i _ => d.weight_nonneg z i)
    (fun i _ => d.weight_zero z i)
    hL hT (fun i _ => d.inflate z i) (fun i _ => d.locality z i)
  have hs' : Real.exp (-2*H) ≤
      eventMass (fun v => ∀ i : Fin d.ni, ¬ d.bad z i v) := by
    simpa only [Finset.mem_univ, true_implies] using hs
  refine ⟨z,?_⟩
  rw [d.acceptance_mass z]
  exact (Real.exp_le_exp.mpr (by linarith)).trans hs'

end FixingData

/-- A finite input, strictly before approximation, GRH, or prime counting.
    The model and its cost must be provided for every B >= 840. -/
def MomentProducer (W : Family) (K : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℕ, 840 ≤ B →
    ∃ (c H lam : ℝ) (k : ℕ) (d : FixingData W B c),
      1 < c ∧ 1 ≤ H ∧ 0 < lam ∧ lam ≤ 1/4 ∧ 2*lam ≤ Real.log c ∧
      H ≤ A * (PrimeAvoidanceV10.logScale B)^K ∧
      (∀ z, Real.log ((d.model z).M : ℝ) ≤ A * (PrimeAvoidanceV10.logScale B)^(K+1)) ∧
      avg d.total ≤ H/4 ∧
      (∑ q, avg (fun z => (d.load z q / lam)^k)) ≤ 1/4

theorem exact_producer_of_moments {W : Family} {K : ℝ}
    (h : MomentProducer W K) : PrimeAvoidanceV10.ExactProducer W K := by
  obtain ⟨A,hA,hprod⟩ := h
  refine ⟨A,hA,?_⟩
  intro B hB
  obtain ⟨c,H,lam,k,d,hc,hH,hlam,hlam4,hlamc,hHK,hM,ht,hm⟩ := hprod B hB
  obtain ⟨z,hz⟩ := d.exists_surviving_fixing H lam k hc hH hlam hlam4 hlamc ht hm
  exact ⟨H,d.model z,hH,hHK,hM z,hz⟩

end
end PrimeAvoidanceV11
