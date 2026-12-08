import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-! # Weighted local safety descent

Fixing a coordinate is modeled by selecting one of the finitely many values in its
safe set. The unconditional event profile is the average of the conditional profiles
over the full coordinate. Irrelevant events retain their old mass, and relevant events
lose one factor of `c` in their weight. No CRT or distributional input is needed here.
-/

open scoped BigOperators

namespace CRTNoncover

noncomputable section

/-- Averaging over a subset of relative size at least `η` increases the average of a
nonnegative profile by at most the factor `1 / η`. Stated without dividing by the
size of the subset, so that it is also useful inside a finite double sum. -/
theorem safe_conditioning_sum_le {α : Type*} [DecidableEq α]
    (U S : Finset α) (hSU : S ⊆ U) (η u : ℝ)
    (hη : 0 < η) (hu : 0 ≤ u) (hdensity : η * (U.card : ℝ) ≤ S.card)
    (f : α → ℝ) (hnonneg : ∀ a ∈ U, 0 ≤ f a)
    (hprofile : ∑ a ∈ U, f a = (U.card : ℝ) * u) :
    ∑ a ∈ S, f a ≤ (S.card : ℝ) * (u / η) := by
  have hcard : (U.card : ℝ) ≤ (S.card : ℝ) / η := by
    apply (le_div_iff₀ hη).2
    simpa only [mul_comm] using hdensity
  calc
    ∑ a ∈ S, f a ≤ ∑ a ∈ U, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg hSU fun a ha _ => hnonneg a ha
    _ = (U.card : ℝ) * u := hprofile
    _ ≤ ((S.card : ℝ) / η) * u := mul_le_mul_of_nonneg_right hcard hu
    _ = (S.card : ℝ) * (u / η) := by ring

/-- For one coordinate, a safe value yields the weighted decrease
`(1 - 1/(c*η))` times its load. Here `f i a` is the conditional mass of event
`i` once the coordinate takes value `a`. The condition `1 < c*η`, needed for
strict descent, is only needed when the bound is used, not for the averaging itself. -/
theorem weighted_local_safety_descent {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U S : Finset α) (hSU : S ⊆ U) (hS : S.Nonempty)
    (I : Finset ι) (incident : ι → Prop) [DecidablePred incident]
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η)
    (hdensity : η * (U.card : ℝ) ≤ S.card)
    (w u : ι → ℝ) (f : ι → α → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hf : ∀ i ∈ I, ∀ a ∈ U, 0 ≤ f i a)
    (hmean : ∀ i ∈ I, ∑ a ∈ U, f i a = (U.card : ℝ) * u i)
    (hconstant : ∀ i ∈ I, ¬incident i → ∀ a ∈ S, f i a = u i) :
    ∃ a ∈ S,
      (∑ i ∈ I, (if incident i then w i / c else w i) * f i a) ≤
        (∑ i ∈ I, w i * u i) -
          (1 - 1 / (c * η)) * ∑ i ∈ I.filter incident, w i * u i := by
  let δ : ℝ := 1 - 1 / (c * η)
  have hevent (i : ι) (hi : i ∈ I) :
      (∑ a ∈ S, (if incident i then w i / c else w i) * f i a) ≤
        (S.card : ℝ) * (w i * u i - δ * (if incident i then w i * u i else 0)) := by
    rw [← Finset.mul_sum]
    by_cases h : incident i
    · simp only [ite_eq_left h]
      calc
        _ ≤ (w i / c) * ((S.card : ℝ) * (u i / η)) :=
          mul_le_mul_of_nonneg_left
            (safe_conditioning_sum_le U S hSU η (u i) hη (hu i hi) hdensity
              (f i) (hf i hi) (hmean i hi))
            (div_nonneg (hw i hi) hc.le)
        _ = _ := by dsimp [δ]; field_simp [hc.ne', hη.ne']; ring
    · simp only [ite_eq_right h, mul_zero, sub_zero]
      rw [Finset.sum_congr rfl (fun a ha => hconstant i hi h a ha)]
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
  have hsum :
      (∑ a ∈ S, ∑ i ∈ I, (if incident i then w i / c else w i) * f i a) ≤
      ∑ _a ∈ S, ((∑ i ∈ I, w i * u i) - δ * ∑ i ∈ I.filter incident, w i * u i) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i ∈ I,
          (S.card : ℝ) * (w i * u i - δ * (if incident i then w i * u i else 0)) :=
        Finset.sum_le_sum fun i hi => hevent i hi
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
        ring
  exact Finset.exists_le_of_sum_le hS hsum

/-- Probability of an event under the uniform distribution on a finite sample. -/
def uniformFiniteMass {α : Type*} (U : Finset α) (bad : α → Prop)
    [DecidablePred bad] : ℝ :=
  ((U.filter bad).card : ℝ) / (U.card : ℝ)

theorem uniformFiniteMass_nonneg {α : Type*} (U : Finset α) (bad : α → Prop)
    [DecidablePred bad] : 0 ≤ uniformFiniteMass U bad :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Exact total probability for a finite product: the coordinate conditional
profiles appearing in the descent theorem really are uniform finite fibers. -/
theorem sum_uniformFiniteMass_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (hU : U.Nonempty) (hV : V.Nonempty)
    (bad : α × β → Prop) [DecidablePred bad] :
    ∑ a ∈ U, uniformFiniteMass V (fun b => bad (a,b)) =
      (U.card : ℝ) * uniformFiniteMass (U ×ˢ V) bad := by
  have hUn : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_ne_zero
  have hVn : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_ne_zero
  have hcount : ∑ a ∈ U, ((V.filter (fun b => bad (a,b))).card : ℝ) =
      (((U ×ˢ V).filter bad).card : ℝ) := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Finset.sum_product]
  unfold uniformFiniteMass
  rw [← Finset.sum_div, hcount, Finset.card_product, Nat.cast_mul]
  field_simp

/-- The descent step specialized to actual event probabilities on a product.
The only independence needed is that events not incident to the coordinate have
the same fiber mass throughout that coordinate. -/
theorem weighted_local_safety_descent_product
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (U S : Finset α) (hSU : S ⊆ U) (hS : S.Nonempty)
    (V : Finset β) (hV : V.Nonempty)
    (I : Finset ι) (incident : ι → Prop) [DecidablePred incident]
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (hdensity : η * (U.card : ℝ) ≤ S.card)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (bad : ι → α × β → Prop) [∀ i, DecidablePred (bad i)]
    (hconstant : ∀ i ∈ I, ¬incident i → ∀ a ∈ S, ∀ b ∈ U,
      uniformFiniteMass V (fun v => bad i (a,v)) =
        uniformFiniteMass V (fun v => bad i (b,v))) :
    ∃ a ∈ S,
      (∑ i ∈ I, (if incident i then w i / c else w i) *
        uniformFiniteMass V (fun v => bad i (a,v))) ≤
        (∑ i ∈ I, w i * uniformFiniteMass (U ×ˢ V) (bad i)) -
          (1 - 1 / (c * η)) * ∑ i ∈ I.filter incident,
            w i * uniformFiniteMass (U ×ˢ V) (bad i) := by
  have hU : U.Nonempty := hS.mono hSU
  apply weighted_local_safety_descent U S hSU hS I incident c η hc hη hdensity
    w _ _ hw
  · intro i _
    exact uniformFiniteMass_nonneg _ _
  · intro i _ a _
    exact uniformFiniteMass_nonneg _ _
  · intro i _
    exact sum_uniformFiniteMass_fibers U V hU hV (bad i)
  · intro i hi hnot a ha
    have hmass := sum_uniformFiniteMass_fibers U V hU hV (bad i)
    rw [Finset.sum_congr rfl (fun b hb => (hconstant i hi hnot a ha b hb).symm)] at hmass
    simp only [Finset.sum_const, nsmul_eq_mul] at hmass
    have hpos : 0 < (U.card : ℝ) := by exact_mod_cast hU.card_pos
    exact (mul_left_cancel₀ hpos.ne' hmass)

/-- A chain of exactly `n` moves. -/
inductive DescentChain {σ : Type*} (move : σ → σ → Prop) : ℕ → σ → σ → Prop
  | nil (s : σ) : DescentChain move 0 s s
  | cons {n s t u} : move s t → DescentChain move n t u → DescentChain move (n+1) s u

/-- If every unfinished state admits a move dropping its nonnegative potential by
`drop > 0`, an end state is reachable in at most `Φ(start)/drop` moves. The bound
does not rely on the finiteness of the entire state type. -/
theorem greedy_descent_reaches_stop {σ : Type*} (move : σ → σ → Prop) (stop : σ → Prop)
    (Φ : σ → ℝ) (drop : ℝ) (hdrop : 0 < drop) (hΦ : ∀ s, 0 ≤ Φ s)
    (hstep : ∀ s, ¬ stop s → ∃ t, move s t ∧ drop ≤ Φ s - Φ t) (start : σ) :
    ∃ n s, DescentChain move n start s ∧ stop s ∧ (n : ℝ) * drop ≤ Φ start := by
  classical
  have hruns (N : ℕ) (s : σ) :
      (∃ j t, DescentChain move j s t ∧ stop t ∧ (j : ℝ) * drop ≤ Φ s - Φ t) ∨
      (∃ t, DescentChain move N s t ∧ (N : ℝ) * drop ≤ Φ s - Φ t) := by
    induction N generalizing s with
    | zero => exact Or.inr ⟨s, .nil s, by simp⟩
    | succ N ih =>
      by_cases hs : stop s
      · exact Or.inl ⟨0, s, .nil s, hs, by simp⟩
      · obtain ⟨t,hst,hdecrease⟩ := hstep s hs
        rcases ih t with ⟨j,u,htu,hu,hbound⟩ | ⟨u,htu,hbound⟩
        · left
          refine ⟨j+1,u,.cons hst htu,hu,?_⟩
          push_cast
          linarith
        · right
          refine ⟨u,.cons hst htu,?_⟩
          push_cast
          linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (Φ start / drop)
  rcases hruns N start with ⟨j,t,hst,ht,hbound⟩ | ⟨t,hst,hbound⟩
  · exact ⟨j,t,hst,ht,by linarith [hΦ t]⟩
  · have hfuel := (div_lt_iff₀ hdrop).1 hN
    linarith [hΦ t]

/-- The numerical application to coordinate fixing. The stop predicate can be
instantiated by “every remaining coordinate has load at most `λ`”. -/
theorem fixed_coordinate_bound {σ : Type*} (move : σ → σ → Prop) (stop : σ → Prop)
    (Φ : σ → ℝ) (start : σ) (c η threshold H : ℝ) (hcη : 1 < c * η) (hthreshold : 0 < threshold)
    (hΦ : ∀ s, 0 ≤ Φ s) (hH : Φ start ≤ H)
    (hstep : ∀ s, ¬ stop s → ∃ t, move s t ∧
      (1 - 1 / (c * η)) * threshold ≤ Φ s - Φ t) :
    ∃ n s, DescentChain move n start s ∧ stop s ∧
      (n : ℝ) ≤ H / ((1 - 1 / (c * η)) * threshold) := by
  have hcη0 : 0 < c * η := by linarith
  have hδ : 0 < 1 - 1 / (c * η) := by
    exact sub_pos.mpr ((div_lt_iff₀ hcη0).2 (by simpa using hcη))
  have hd := mul_pos hδ hthreshold
  obtain ⟨n,s,hchain,hs,hcount⟩ :=
    greedy_descent_reaches_stop move stop Φ _ hd hΦ hstep start
  exact ⟨n,s,hchain,hs,(le_div_iff₀ hd).2 (hcount.trans hH)⟩

/-- If an overloaded available coordinate can always be fixed with the descent
from the one-step lemma, all remaining loads can be made at most the threshold. -/
theorem fixed_coordinate_load_bound {σ κ : Type*} (move : σ → σ → Prop)
    (remaining : σ → Finset κ) (load : σ → κ → ℝ) (Φ : σ → ℝ)
    (start : σ) (c η threshold H : ℝ) (hcη : 1 < c * η) (hthreshold : 0 < threshold)
    (hΦ : ∀ s, 0 ≤ Φ s) (hH : Φ start ≤ H)
    (hstep : ∀ s q, q ∈ remaining s → threshold < load s q → ∃ t, move s t ∧
      (1 - 1 / (c * η)) * load s q ≤ Φ s - Φ t) :
    ∃ n s, DescentChain move n start s ∧ (∀ q ∈ remaining s, load s q ≤ threshold) ∧
      (n : ℝ) ≤ H / ((1 - 1 / (c * η)) * threshold) := by
  refine fixed_coordinate_bound move (fun s => ∀ q ∈ remaining s, load s q ≤ threshold)
    Φ start c η threshold H hcη hthreshold hΦ hH ?_
  intro s hs
  push Not at hs
  obtain ⟨q,hq,hload⟩ := hs
  obtain ⟨t,hst,hd⟩ := hstep s q hq hload
  have hδ : 0 ≤ 1 - 1 / (c * η) := by
    have hcη0 : 0 < c * η := by linarith
    exact sub_nonneg.mpr ((div_le_iff₀ hcη0).2 (by simpa using hcη.le))
  exact ⟨t,hst,(mul_le_mul_of_nonneg_left hload.le hδ).trans hd⟩

end
end CRTNoncover
