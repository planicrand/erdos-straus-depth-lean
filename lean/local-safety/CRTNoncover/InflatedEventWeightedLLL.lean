import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite asymmetric Lovász local lemma and a weighted inflation criterion.
    Avoidance uses normalized cardinality in a nonempty finite universe. -/
namespace CRTNoncover.InflatedEventWeightedLLL
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {ι Ω : Type*} [DecidableEq ι]

/-- Avoidance set inside a finite universe. -/
def avoid (U : Finset Ω) (bad : ι → Ω → Prop) (S : Finset ι) : Finset Ω := by
  classical
  exact U.filter (fun x => ∀ i ∈ S, ¬ bad i x)

/-- Unconditional mass of the part of the avoidance set hit by one event. -/
def hit (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) : Finset Ω := by
  classical
  exact (avoid U bad S).filter (bad i)

def mass (U : Finset Ω) (V : Finset Ω) : ℝ := (V.card : ℝ) / (U.card : ℝ)

def A (U : Finset Ω) (bad : ι → Ω → Prop) (S : Finset ι) : ℝ :=
  mass U (avoid U bad S)

def u (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) : ℝ := mass U (hit U bad i ∅)

omit [DecidableEq ι] in
@[simp] theorem mem_avoid {U : Finset Ω} {bad : ι → Ω → Prop} {S : Finset ι} {x : Ω} :
    x ∈ avoid U bad S ↔ x ∈ U ∧ ∀ i ∈ S, ¬ bad i x := by
  classical
  simp [avoid]

omit [DecidableEq ι] in
@[simp] theorem mem_hit {U : Finset Ω} {bad : ι → Ω → Prop} {i : ι} {S : Finset ι} {x : Ω} :
    x ∈ hit U bad i S ↔ x ∈ avoid U bad S ∧ bad i x := by
  classical
  simp only [hit, Finset.mem_filter]

omit [DecidableEq ι] in
theorem avoid_anti (U : Finset Ω) (bad : ι → Ω → Prop) {S T : Finset ι} (h : S ⊆ T) :
    avoid U bad T ⊆ avoid U bad S := by
  intro x hx
  obtain ⟨hxU,hxT⟩ := mem_avoid.mp hx
  exact mem_avoid.mpr ⟨hxU,fun i hi => hxT i (h hi)⟩

theorem mass_mono (U : Finset Ω) {V W : Finset Ω} (h : V ⊆ W) :
    mass U V ≤ mass U W := by
  unfold mass
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

theorem mass_nonneg (U V : Finset Ω) : 0 ≤ mass U V := by
  unfold mass
  positivity

theorem avoid_split (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) :
    (avoid U bad S).card = (avoid U bad (insert i S)).card + (hit U bad i S).card := by
  classical
  have hd : Disjoint (avoid U bad (insert i S)) (hit U bad i S) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_avoid.mp hx).2 i (Finset.mem_insert_self i S) (mem_hit.mp hy).2
  have he : avoid U bad (insert i S) ∪ hit U bad i S = avoid U bad S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact avoid_anti U bad (Finset.subset_insert i S) h
      · exact (mem_hit.mp h).1
    · intro hx
      by_cases h : bad i x
      · exact Finset.mem_union.mpr (Or.inr (mem_hit.mpr ⟨hx,h⟩))
      · apply Finset.mem_union.mpr
        left
        refine mem_avoid.mpr ⟨(mem_avoid.mp hx).1,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact (mem_avoid.mp hx).2 j hj
  rw [← he,Finset.card_union_of_disjoint hd]

theorem loss_eq (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) (S : Finset ι) :
    A U bad S - A U bad (insert i S) = mass U (hit U bad i S) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (avoid_split U bad i S)
  push_cast at h
  unfold A mass
  rw [h,add_div]
  ring

theorem loss_mono (U : Finset Ω) (bad : ι → Ω → Prop) (i : ι) {S T : Finset ι} (h : T ⊆ S) :
    A U bad S - A U bad (insert i S) ≤ A U bad T - A U bad (insert i T) := by
  rw [loss_eq,loss_eq]
  apply mass_mono
  intro x hx
  exact mem_hit.mpr ⟨avoid_anti U bad h (mem_hit.mp hx).1,(mem_hit.mp hx).2⟩

/-- Repeatedly add the indices in `N`, starting from `F`. -/
private theorem prod_extend {a : Finset ι → ℝ} {w : ι → ℝ}
    (N F : Finset ι) (hdis : Disjoint N F)
    (hw : ∀ j ∈ N, 0 ≤ w j)
    (hstep : ∀ j ∈ N, ∀ T ⊆ N, j ∉ T →
      w j * a (T ∪ F) ≤ a (insert j (T ∪ F))) :
    (∏ j ∈ N, w j) * a F ≤ a (N ∪ F) := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have hsub : T ⊆ insert j T := Finset.subset_insert _ _
    have hdis' : Disjoint T F := hdis.mono_left hsub
    have hrec := ih hdis' (fun k hk => hw k (hsub hk))
      (fun k hk V hV hkV => hstep k (hsub hk) V (hV.trans hsub) hkV)
    rw [Finset.prod_insert hj, mul_assoc, Finset.insert_union]
    exact (mul_le_mul_of_nonneg_left hrec (hw j (by simp))).trans
      (hstep j (by simp) T hsub hj)

/-- Functional asymmetric local lemma, expressed without dividing by a
conditioning event of possibly zero mass. The independence condition
applies to joint avoidance of any set of non-neighbours. -/
theorem asymmetric_local_lemma
    (I : Finset ι) (a : Finset ι → ℝ) (p x : ι → ℝ) (adj : ι → ι → Prop)
    (ha : ∀ S, 0 ≤ a S) (ha0 : a ∅ = 1)
    (hloss : ∀ i S T, T ⊆ S → a S - a (insert i S) ≤ a T - a (insert i T))
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i < 1)
    (hlocal : ∀ i ∈ I,
      p i ≤ x i * ∏ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), (1 - x j))
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬ adj i j) →
      a T - a (insert i T) = p i * a T) :
    (∏ i ∈ I, (1 - x i)) ≤ a I := by
  classical
  have hstep (n : ℕ) : ∀ S : Finset ι, S.card = n → S ⊆ I →
      ∀ i ∈ I, i ∉ S → (1 - x i) * a S ≤ a (insert i S) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hn hSI i hi hiS
      let N := S.filter (adj i)
      let F := S.filter (fun j => ¬ adj i j)
      have hN : N ⊆ S := Finset.filter_subset _ _
      have hF : F ⊆ S := Finset.filter_subset _ _
      have hdis : Disjoint N F := by
        rw [Finset.disjoint_left]
        intro j hjN hjF
        exact (Finset.mem_filter.mp hjF).2 (Finset.mem_filter.mp hjN).2
      have hjoin : N ∪ F = S := by
        ext j
        simp only [N, F, Finset.mem_union, Finset.mem_filter]
        tauto
      have hnear :
          (∏ j ∈ N, (1 - x j)) * a F ≤ a S := by
        rw [← hjoin]
        apply prod_extend N F hdis
        · intro j hj
          have := (hx j (hSI (hN hj))).2
          linarith
        · intro j hj T hTN hjT
          have hTS : T ∪ F ⊆ S := Finset.union_subset (hTN.trans hN) hF
          have hjnot : j ∉ T ∪ F := by
            intro h
            rcases Finset.mem_union.mp h with hm | hm
            · exact hjT hm
            · exact Finset.disjoint_left.mp hdis hj hm
          have hlt : (T ∪ F).card < n := by
            have hc := Finset.card_le_card (show insert j (T ∪ F) ⊆ S from
              Finset.insert_subset_iff.mpr ⟨hN hj, hTS⟩)
            rw [Finset.card_insert_of_notMem hjnot] at hc
            omega
          exact ih _ hlt _ rfl (hTS.trans hSI) j (hSI (hN hj)) hjnot
      have hNs : N ⊆ I.filter (fun j => j ≠ i ∧ adj i j) := by
        intro j hj
        have h := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hSI h.1, fun he => hiS (he ▸ h.1), h.2⟩
      have hprod : (∏ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), (1 - x j)) ≤
          ∏ j ∈ N, (1 - x j) := by
        apply Finset.prod_le_prod_of_subset_of_le_one₀ hNs
        · intro j hj
          exact sub_nonneg.mpr (hx j (Finset.mem_filter.mp hj).1).2.le
        · intro j hj _
          linarith [(hx j (Finset.mem_filter.mp hj).1).1]
      have hFi : i ∉ F := fun h => hiS (hF h)
      have hFn : ∀ j ∈ F, ¬ adj i j := fun j hj => (Finset.mem_filter.mp hj).2
      have hb : a S - a (insert i S) ≤ x i * a S := by
        calc
          _ ≤ a F - a (insert i F) := hloss i S F hF
          _ = p i * a F := hind i hi F (hF.trans hSI) hFi hFn
          _ ≤ (x i * (∏ j ∈ N, (1 - x j))) * a F :=
            mul_le_mul_of_nonneg_right ((hlocal i hi).trans
              (mul_le_mul_of_nonneg_left hprod (hx i hi).1)) (ha F)
          _ = x i * ((∏ j ∈ N, (1 - x j)) * a F) := mul_assoc _ _ _
          _ ≤ x i * a S := mul_le_mul_of_nonneg_left hnear (hx i hi).1
      linarith
  have htotal := prod_extend (a := a) (w := fun i => 1 - x i) I ∅ (by simp)
    (fun j hj => sub_nonneg.mpr (hx j hj).2.le)
    (fun j hj T hT hjT => by
      simp only [Finset.union_empty]
      exact hstep _ T rfl hT j hj hjT)
  simpa [ha0] using htotal

/-- Asymmetric local lemma for events in a finite uniform probability space. -/
theorem finite_asymmetric_local_lemma
    (U : Finset Ω) (hU : U.Nonempty) (I : Finset ι)
    (bad : ι → Ω → Prop) (adj : ι → ι → Prop) (x : ι → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i < 1)
    (hlocal : ∀ i ∈ I,
      u U bad i ≤ x i * ∏ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), (1 - x j))
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬ adj i j) →
      mass U (hit U bad i T) = u U bad i * A U bad T) :
    (∏ i ∈ I, (1 - x i)) ≤ A U bad I := by
  classical
  apply asymmetric_local_lemma I (A U bad) (u U bad) x adj
  · intro S
    exact mass_nonneg _ _
  · have hpos : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
    have he : avoid U bad ∅ = U := by ext z; simp
    simp [A, mass, he, hpos]
  · intro i S T h
    exact loss_mono U bad i h
  · exact hx
  · exact hlocal
  · intro i hi T hT hiT hnon
    rw [loss_eq]
    exact hind i hi T hT hiT hnon

/-- Each factor in the local-lemma product dominates the corresponding
exponential as long as its assigned weight does not exceed one half. -/
theorem exp_neg_double_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  rw [show -2*x = -(2*x) by ring, Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x))
    (show 0 ≤ 1-x by linarith)
  have hp : 0 ≤ x*(1-2*x) := mul_nonneg hx (by linarith)
  nlinarith only [h, hp]

omit [DecidableEq ι] in
theorem exp_neg_double_sum_le_prod (I : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1/2) :
    Real.exp (-2 * ∑ i ∈ I, x i) ≤ ∏ i ∈ I, (1 - x i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _)
    (fun i hi => exp_neg_double_le_one_sub (hx i hi).1 (hx i hi).2)

/-- Weighted LLL criterion stated in terms of neighbourhood sums.
An upper bound `(β/c)^dᵢ xᵢ` on the mass of each inflated event suffices. -/
theorem inflated_event_weighted_lll_of_neighbor_bound
    (U : Finset Ω) (hU : U.Nonempty) (I : Finset ι)
    (bad : ι → Ω → Prop) (adj : ι → ι → Prop) (x : ι → ℝ) (d : ι → ℕ)
    {β c ℓ H : ℝ} (hβ : 0 < β) (hβc : β < c)
    (hℓc : 2*ℓ ≤ Real.log (c/β))
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1/2)
    (hH : (∑ i ∈ I, x i) ≤ H)
    (hnear : ∀ i ∈ I,
      (∑ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), x j) ≤ (d i : ℝ)*ℓ)
    (hinflate : ∀ i ∈ I, u U bad i ≤ (β/c)^(d i)*x i)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬ adj i j) →
      mass U (hit U bad i T) = u U bad i * A U bad T) :
    Real.exp (-2*H) ≤ A U bad I := by
  classical
  have hc : 0 < c := lt_trans hβ hβc
  have hlocal (i : ι) (hi : i ∈ I) :
      u U bad i ≤ x i * ∏ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), (1 - x j) := by
    let N := I.filter (fun j => j ≠ i ∧ adj i j)
    have hprod := exp_neg_double_sum_le_prod N x
      (fun j hj => hx j (Finset.mem_filter.mp hj).1)
    have hexp : (β/c)^(d i) ≤ Real.exp (-2 * ∑ j ∈ N, x j) := by
      rw [← Real.exp_log (div_pos hβ hc), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log (β/c) ≤ -2*ℓ := by
        rw [Real.log_div hβ.ne' hc.ne'] 
        rw [Real.log_div hc.ne' hβ.ne'] at hℓc
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (d i:ℝ) by positivity)
      have h3 := hnear i hi
      change (∑ j ∈ N, x j) ≤ (d i:ℝ)*ℓ at h3
      linarith only [h2, h3]
    calc
      u U bad i ≤ (β/c)^(d i)*x i := hinflate i hi
      _ = x i * (β/c)^(d i) := mul_comm _ _
      _ ≤ x i * (∏ j ∈ N, (1 - x j)) :=
        mul_le_mul_of_nonneg_left (hexp.trans hprod) (hx i hi).1
  have hweights (i : ι) (hi : i ∈ I) : 0 ≤ x i ∧ x i < 1 :=
    ⟨(hx i hi).1, lt_of_le_of_lt (hx i hi).2 (by norm_num)⟩
  calc
    Real.exp (-2*H) ≤ Real.exp (-2*∑ i ∈ I, x i) :=
      Real.exp_le_exp.mpr (by linarith)
    _ ≤ ∏ i ∈ I, (1 - x i) := exp_neg_double_sum_le_prod I x hx
    _ ≤ A U bad I := finite_asymmetric_local_lemma U hU I bad adj x hweights hlocal hind


/-- Each adjacent event is charged at least once, to a common coordinate. -/
theorem neighborhood_sum_le_of_coordinate_loads {κ : Type*} [DecidableEq κ]
    (I : Finset ι) (support : ι → Finset κ) (x : ι → ℝ) (ℓ : ℝ)
    (hx : ∀ j ∈ I, 0 ≤ x j)
    (hload : ∀ q, (∑ j ∈ I.filter (fun j => q ∈ support j), x j) ≤ ℓ)
    (i : ι) :
    (∑ j ∈ I.filter (fun j => j ≠ i ∧ ¬ Disjoint (support i) (support j)), x j) ≤
      ((support i).card : ℝ)*ℓ := by
  classical
  let N := I.filter (fun j => j ≠ i ∧ ¬ Disjoint (support i) (support j))
  have hNI : N ⊆ I := Finset.filter_subset _ _
  calc
    (∑ j ∈ N, x j) ≤ ∑ j ∈ N, ∑ q ∈ support i, if q ∈ support j then x j else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have hnd : ¬ Disjoint (support i) (support j) := (Finset.mem_filter.mp hj).2.2
      have hex : ∃ q ∈ support i, q ∈ support j := by
        by_contra h
        apply hnd
        rw [Finset.disjoint_left]
        exact fun q hi hj => h ⟨q, hi, hj⟩
      obtain ⟨q, hqi, hqj⟩ := hex
      calc
        x j = (if q ∈ support j then x j else 0) := by simp [hqj]
        _ ≤ _ := Finset.single_le_sum
          (f := fun r : κ => if r ∈ support j then x j else 0)
          (fun _ _ => by split_ifs <;> first | exact hx j (hNI hj) | exact le_rfl) hqi
    _ = ∑ q ∈ support i, ∑ j ∈ N.filter (fun j => q ∈ support j), x j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ q ∈ support i, ℓ := by
      apply Finset.sum_le_sum
      intro q _
      apply le_trans _ (hload q)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have hm := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hNI hm.1, hm.2⟩
      · intro j hj _
        exact hx j (Finset.mem_filter.mp hj).1
    _ = ((support i).card : ℝ)*ℓ := by simp [nsmul_eq_mul]

/-- The v9 weighted-inflation lemma for events with finite coordinate supports.

`xᵢ` is the pre-inflation weight (in the application `c^dᵢ uᵢ`), and
`bad` denotes the **inflated** events. An event with empty support has zero
weight. The independence hypothesis is joint: for each collection of
events disjoint in coordinates from `i`, their joint avoidance is
independent of event `i`. -/
theorem inflated_event_weighted_lll {κ : Type*} [DecidableEq κ]
    (U : Finset Ω) (hU : U.Nonempty) (I : Finset ι)
    (bad : ι → Ω → Prop) (support : ι → Finset κ) (x : ι → ℝ)
    {β c ℓ H : ℝ} (hβ : 0 < β) (hβc : β < c)
    (hℓ : ℓ ≤ 1/4) (hℓc : 2*ℓ ≤ Real.log (c/β))
    (hx : ∀ i ∈ I, 0 ≤ x i)
    (hzero : ∀ i ∈ I, support i = ∅ → x i = 0)
    (hload : ∀ q, (∑ j ∈ I.filter (fun j => q ∈ support j), x j) ≤ ℓ)
    (hH : (∑ i ∈ I, x i) ≤ H)
    (hinflate : ∀ i ∈ I, u U bad i ≤ (β/c)^(support i).card*x i)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T →
      (∀ j ∈ T, Disjoint (support i) (support j)) →
      mass U (hit U bad i T) = u U bad i * A U bad T) :
    Real.exp (-2*H) ≤ A U bad I := by
  classical
  let adj := fun i j => ¬ Disjoint (support i) (support j)
  have hx' (i : ι) (hi : i ∈ I) : 0 ≤ x i ∧ x i ≤ 1/2 := by
    refine ⟨hx i hi, ?_⟩
    by_cases he : support i = ∅
    · rw [hzero i hi he]
      norm_num
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hmem : i ∈ I.filter (fun j => q ∈ support j) :=
        Finset.mem_filter.mpr ⟨hi, hq⟩
      have hs := Finset.single_le_sum (fun j hj => hx j (Finset.mem_filter.mp hj).1) hmem
      linarith only [hs, hload q, hℓ]
  apply inflated_event_weighted_lll_of_neighbor_bound U hU I bad adj x
    (fun i => (support i).card) hβ hβc hℓc hx' hH
  · intro i _
    simpa only [adj] using neighborhood_sum_le_of_coordinate_loads I support x ℓ hx hload i
  · exact hinflate
  · intro i hi T hTI hiT hn
    exact hind i hi T hTI hiT (fun j hj => not_not.mp (hn j hj))

#print axioms CRTNoncover.InflatedEventWeightedLLL.asymmetric_local_lemma
#print axioms CRTNoncover.InflatedEventWeightedLLL.finite_asymmetric_local_lemma
#print axioms CRTNoncover.InflatedEventWeightedLLL.inflated_event_weighted_lll

end
end CRTNoncover.InflatedEventWeightedLLL
