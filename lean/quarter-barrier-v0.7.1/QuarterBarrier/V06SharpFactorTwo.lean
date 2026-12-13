import QuarterBarrier.V06FactorUpper
import QuarterBarrier.V06FactorLowerDual
import QuarterBarrier.V06PoissonClosed
import QuarterBarrier.V06GreedyBlocks
import QuarterBarrier.V06BlockTensor
import QuarterBarrier.V06Wave4TensorMoment

/-! # Sharp factor two for rare-event products
The finite tensor and spectral lemmas reduce the original four-clause
statement to explicit asymptotic estimates.
-/

open scoped BigOperators Topology
open Filter Finset

namespace QuarterBarrier.PaperV06.SharpFactorTwoProof
open QuarterBarrier.Manuscript
noncomputable section

abbrev StageDual (S : Stage) :=
  Dual (fun x : ∀ i, S.Ω i => ∏ i, S.localWeight i (x i)) S.allGood

def odds (S : Stage) (i : S.I) : ℝ := S.p i / (1 - S.p i)

abbrev Packs (S : Stage) (Λ h : ℝ) (B : Finset (Finset S.I)) :=
  GreedyBlocks.Packing (odds S) S.cost Λ h S.scale 0 Finset.univ B

def cutoff (S : Stage) (d : ℕ) (B : Finset (Finset S.I)) : ℝ :=
  (d : ℝ) * ∑ b ∈ B, GreedyBlocks.low S.cost b

/-- Restrict an assignment to a block; each block is a genuine product of the
original coordinate alphabets. -/
private abbrev TBlock (S : Stage) (b : Finset S.I) := ∀ i : ↥b, S.Ω i.val

private def TRestrict {S : Stage} (b : Finset S.I) (x : ∀ i, S.Ω i) : TBlock S b :=
  fun i => x i.val

private def TResidual (S : Stage) (B : Finset (Finset S.I)) (x : ∀ i, S.Ω i) : ℝ :=
  ∏ i ∈ univ \ B.biUnion id, S.localWeight i (x i)

private def TProduct (S : Stage) (B : Finset (Finset S.I))
    (σ : ∀ b, TBlock S b → ℝ) (x : ∀ i, S.Ω i) : ℝ :=
  (∏ b ∈ B, σ b (TRestrict b x)) * TResidual S B x

private def TKills (S : Stage) (d : ℕ) (b : Finset S.I) (σ : TBlock S b → ℝ) :=
  ∀ (K : Finset ↥b) (g : TBlock S b → ℝ), K.card < d →
    (∀ y y', (∀ i ∈ K, y i = y' i) → g y = g y') → integral σ g = 0

/- Sum first over the short block, with all outside coordinates fixed.
The other blocks and the residual factors do not depend on its entries. -/
set_option maxHeartbeats 800000 in
private theorem tproduct_zero (S : Stage) {B : Finset (Finset S.I)}
    (hdis : (↑B : Set (Finset S.I)).PairwiseDisjoint id)
    (σ : ∀ b, TBlock S b → ℝ) {d : ℕ} {b : Finset S.I} (hb : b ∈ B)
    (hσ : TKills S d b (σ b)) (J : Finset S.I) (f : (∀ i, S.Ω i) → ℝ)
    (hJ : (J ∩ b).card < d)
    (hf : ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y) :
    integral (TProduct S B σ) f = 0 := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ b) S.Ω
  let other (x : ∀ i, S.Ω i) :=
    (∏ c ∈ B.erase b, σ c (TRestrict c x)) * TResidual S B x
  have homo (x x' : ∀ i, S.Ω i) (heq : ∀ i ∉ b, x i = x' i) :
      other x = other x' := by
    unfold other TResidual
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      obtain ⟨hne,hc'⟩ := mem_erase.mp hc
      apply congrArg (σ c)
      funext i
      exact heq i.val (Finset.disjoint_left.mp (hdis hc' hb hne) i.property)
    · refine Finset.prod_congr rfl fun i hi => ?_
      apply congrArg (S.localWeight i)
      exact heq i (fun hib => (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨b,hb,hib⟩))
  unfold integral
  rw [← e.symm.sum_comp (fun x => TProduct S B σ x * f x), Fintype.sum_prod_type,
      Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  let g (y : TBlock S b) := other (e.symm (y,z)) * f (e.symm (y,z))
  have hin (y : TBlock S b) : TRestrict b (e.symm (y,z)) = y :=
    congrArg Prod.fst (e.apply_symm_apply (y,z))
  have hout (y : TBlock S b) (i : S.I) (hi : i ∉ b) :
      e.symm (y,z) i = z ⟨i,hi⟩ :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (y,z))) ⟨i,hi⟩
  calc
    _ = integral (σ b) g := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold TProduct
      rw [← Finset.mul_prod_erase B (fun c => σ c (TRestrict c (e.symm (y,z)))) hb,
          hin y]
      simp only [g, other, mul_assoc]
    _ = 0 := by
      apply hσ (Finset.subtype (fun i => i ∈ b) J) g
      · rwa [card_subtype, filter_mem_eq_inter]
      intro y y' heq
      have houtside : ∀ i ∉ b, e.symm (y,z) i = e.symm (y',z) i :=
        fun i hi => (hout y i hi).trans (hout y' i hi).symm
      unfold g
      rw [homo _ _ houtside, hf (e.symm (y,z)) (e.symm (y',z)) ?_]
      intro i hi
      by_cases hib : i ∈ b
      · change TRestrict b (e.symm (y,z)) ⟨i,hib⟩ = TRestrict b (e.symm (y',z)) ⟨i,hib⟩
        rw [hin y, hin y']
        exact heq ⟨i,hib⟩ (mem_subtype.mpr hi)
      exact houtside i hib

set_option maxHeartbeats 1000000 in
theorem tensor_certificate {Λ : ℝ} {d : ℕ} (hd : 0 < d)
    (hLift : BlockLift.LiftConclusion.{0,0} Λ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Stage) (a h : ℝ), S.Valid a → 0 < a →
      0 ≤ h → 2*h < δ → (∀ i, S.p i < 1) → (∀ i, odds S i ≤ h) →
      ∀ B, Packs S Λ h B → B.Nonempty →
        ∃ D : StageDual S, S.KillsBelow (cutoff S d B) D.sigma := by
  classical
  obtain ⟨δ, C, hδ, _, hlift⟩ := hLift
  refine ⟨δ, hδ, ?_⟩
  intro S a h hv ha hh hsmall hp hw B H hB
  have hn (i : S.I) : Nonempty (S.Ω i) := by
    by_contra hem
    let : IsEmpty (S.Ω i) := not_nonempty_iff.mp hem
    have hm := hv.2.2.1 i
    simp at hm
  have hlocal (b : Finset S.I) : ∃ σ : TBlock S b → ℝ, b ∈ B →
      TKills S d b σ ∧
      (∀ x : ∀ i, S.Ω i, |σ (TRestrict b x)| ≤ ∏ i ∈ b, S.localWeight i (x i)) ∧
      (∀ x : ∀ i, S.Ω i, (∀ i, S.forbidden i (x i) = false) →
        σ (TRestrict b x) = ∏ i ∈ b, S.localWeight i (x i)) := by
    by_cases hb : b ∈ B
    · let : ∀ i : ↥b, Nonempty (S.Ω i.val) := fun i => hn i.val
      have hc := H.complete b hb
      have hclose : |(∑ i : ↥b, odds S i.val) - Λ| + h < δ := by
        rw [show (∑ i : ↥b, odds S i.val) = ∑ i ∈ b, odds S i from
          Finset.sum_attach b (odds S), abs_of_nonneg (sub_nonneg.mpr hc.1)]
        linarith only [hc.2.1, hsmall]
      obtain ⟨D, hkill, _⟩ := hlift (I := ↥b) (X := fun i => S.Ω i.val)
        (fun i => S.localWeight i.val) (fun i => S.forbidden i.val)
        (fun i => odds S i.val) h (fun i x => (hv.2.2.2 i.val x).le)
        (fun i => hv.2.2.1 i.val)
        (fun i => div_mul_cancel₀ (S.p i.val) (sub_pos.mpr (hp i.val)).ne')
        hh (fun i => div_nonneg (S.p_range hv i.val).1 (sub_pos.mpr (hp i.val)).le)
        (fun i => hw i.val) hclose
      refine ⟨D.sigma, fun _ => ⟨hkill, ?_, ?_⟩⟩
      · intro x
        exact (D.abs_le (TRestrict b x)).trans_eq
          (Finset.prod_attach b (fun i => S.localWeight i (x i)))
      · intro x hx
        refine (D.agrees_on_support (TRestrict b x) ?_).trans
          (Finset.prod_attach b (fun i => S.localWeight i (x i)))
        have he : Construction.badPattern (X := fun i : ↥b => S.Ω i.val)
            (fun i => S.forbidden i.val) (TRestrict b x) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
          simp [Construction.badPattern, TRestrict, hx] at hi
        simp [Construction.allGood, he]
    · exact ⟨fun _ => 0, fun h => (hb h).elim⟩
  choose σ hσ using hlocal
  have hweight (x : ∀ i, S.Ω i) :
      (∏ b ∈ B, ∏ i ∈ b, S.localWeight i (x i)) * TResidual S B x =
        ∏ i, S.localWeight i (x i) := by
    erw [mul_comm, ← Finset.prod_biUnion (f := fun i => S.localWeight i (x i)) H.disjoint]
    exact Finset.prod_sdiff (Finset.subset_univ _)
  refine ⟨⟨TProduct S B σ, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    have hres : 0 ≤ TResidual S B x :=
      Finset.prod_nonneg fun i _ => (hv.2.2.2 i (x i)).le
    unfold TProduct
    rw [abs_mul, abs_of_nonneg hres, Finset.abs_prod, ← hweight x]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun b hb => (hσ b hb).2.1 x)) hres
  · obtain ⟨b,hb⟩ := hB
    simpa [integral] using tproduct_zero S H.disjoint σ hb (hσ b hb).1 ∅
      (fun _ => 1) (by simpa using hd) (by intros; rfl)
  · intro x hx
    have hg : ∀ i, S.forbidden i (x i) = false := by
      by_contra h
      exact hx (by simp [Stage.allGood, h])
    exact (congrArg (fun t => t * TResidual S B x)
      (Finset.prod_congr rfl (fun b hb => (hσ b hb).2.2 x hg))).trans (hweight x)
  · intro J f hJ hf
    obtain ⟨b, hb, hshort⟩ := H.short_block
      (fun i => (mul_pos ha hv.1).le.trans (hv.2.1 i).1) (J := J) (d := d) hJ
    exact tproduct_zero S H.disjoint σ hb (hσ b hb).1 J f hshort hf

set_option maxHeartbeats 1000000 in
theorem tensor_certificate_with_block_bias {Λ : ℝ} {d : ℕ} (hd : 0 < d)
    (hLift : BlockLift.LiftConclusion.{0,0} Λ d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (S : Stage) (a h : ℝ), S.Valid a → 0 < a →
      0 ≤ h → 2*h < δ → (∀ i, S.p i < 1) → (∀ i, odds S i ≤ h) →
      ∀ B, Packs S Λ h B → B.Nonempty → ∀ w : Finset S.I → ℝ,
        (∀ b ∈ B, 0 ≤ w b ∧ w b ≤ h ∧ ∀ i ∈ b, odds S i ≤ w b) →
        ∃ D : StageDual S, S.KillsBelow (cutoff S d B) D.sigma ∧
          ∀ (χ : ∀ i, S.Ω i → ℂ) (J : Finset S.I),
            (∀ i x, ‖χ i x‖ ≤ 1) → (∀ i, i ∉ J → ∀ x, χ i x = 1) →
            (∀ i ∈ J, moment (S.localWeight i) (χ i) = 0) →
            ‖moment D.sigma (fun x => ∏ i, χ i (x i))‖ ≤ ∏ b ∈ B, C*w b^d := by
  classical
  obtain ⟨δ, C, hδ, hC, hlift⟩ := hLift
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro S a h hv ha hh hsmall hp hw B H hB w hwb
  have hn (i : S.I) : Nonempty (S.Ω i) := by
    by_contra hem
    let : IsEmpty (S.Ω i) := not_nonempty_iff.mp hem
    have hm := hv.2.2.1 i
    simp at hm
  have hlocal (b : Finset S.I) : ∃ σ : TBlock S b → ℝ, b ∈ B →
      TKills S d b σ ∧
      (∀ x : ∀ i, S.Ω i, |σ (TRestrict b x)| ≤ ∏ i ∈ b, S.localWeight i (x i)) ∧
      (∀ x : ∀ i, S.Ω i, (∀ i, S.forbidden i (x i) = false) →
        σ (TRestrict b x) = ∏ i ∈ b, S.localWeight i (x i)) ∧
      (∀ (χ : ∀ i, S.Ω i → ℂ) (J : Finset S.I),
        (∀ i x, ‖χ i x‖ ≤ 1) → (∀ i, i ∉ J → ∀ x, χ i x = 1) →
        (∀ i ∈ J, moment (S.localWeight i) (χ i) = 0) →
        ‖moment σ (TensorMoment.blockTest S χ b)‖ ≤ C*w b^d) := by
    by_cases hb : b ∈ B
    · let : ∀ i : ↥b, Nonempty (S.Ω i.val) := fun i => hn i.val
      have hc := H.complete b hb
      have hclose : |(∑ i : ↥b, odds S i.val) - Λ| + w b < δ := by
        rw [show (∑ i : ↥b, odds S i.val) = ∑ i ∈ b, odds S i from
          Finset.sum_attach b (odds S), abs_of_nonneg (sub_nonneg.mpr hc.1)]
        linarith only [hc.2.1, hsmall, (hwb b hb).2.1]
      obtain ⟨D, hkill, hbias⟩ := hlift (I := ↥b) (X := fun i => S.Ω i.val)
        (fun i => S.localWeight i.val) (fun i => S.forbidden i.val)
        (fun i => odds S i.val) (w b) (fun i x => (hv.2.2.2 i.val x).le)
        (fun i => hv.2.2.1 i.val)
        (fun i => div_mul_cancel₀ (S.p i.val) (sub_pos.mpr (hp i.val)).ne')
        (hwb b hb).1 (fun i => div_nonneg (S.p_range hv i.val).1 (sub_pos.mpr (hp i.val)).le)
        (fun i => (hwb b hb).2.2 i.val i.property) hclose
      refine ⟨D.sigma, fun _ => ⟨hkill, ?_, ?_, ?_⟩⟩
      · intro x
        exact (D.abs_le (TRestrict b x)).trans_eq
          (Finset.prod_attach b (fun i => S.localWeight i (x i)))
      · intro x hx
        refine (D.agrees_on_support (TRestrict b x) ?_).trans
          (Finset.prod_attach b (fun i => S.localWeight i (x i)))
        have he : Construction.badPattern (X := fun i : ↥b => S.Ω i.val)
            (fun i => S.forbidden i.val) (TRestrict b x) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
          simp [Construction.badPattern, TRestrict, hx] at hi
        simp [Construction.allGood, he]
      · intro χ J hχ hJ hz
        apply hbias (fun i => χ i.val) (J.subtype (fun i => i ∈ b))
        · exact fun i => hχ i.val
        · intro i hi
          exact hJ i.val (by simpa using hi)
        · intro i hi
          exact hz i.val (by simpa using hi)
    · exact ⟨fun _ => 0, fun h => (hb h).elim⟩
  choose σ hσ using hlocal
  have hweight (x : ∀ i, S.Ω i) :
      (∏ b ∈ B, ∏ i ∈ b, S.localWeight i (x i)) * TResidual S B x =
        ∏ i, S.localWeight i (x i) := by
    erw [mul_comm, ← Finset.prod_biUnion (f := fun i => S.localWeight i (x i)) H.disjoint]
    exact Finset.prod_sdiff (Finset.subset_univ _)
  refine ⟨⟨TProduct S B σ, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    have hres : 0 ≤ TResidual S B x :=
      Finset.prod_nonneg fun i _ => (hv.2.2.2 i (x i)).le
    unfold TProduct
    rw [abs_mul, abs_of_nonneg hres, Finset.abs_prod, ← hweight x]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun b hb => (hσ b hb).2.1 x)) hres
  · obtain ⟨b,hb⟩ := hB
    simpa [integral] using tproduct_zero S H.disjoint σ hb (hσ b hb).1 ∅
      (fun _ => 1) (by simpa using hd) (by intros; rfl)
  · intro x hx
    have hg : ∀ i, S.forbidden i (x i) = false := by
      by_contra h
      exact hx (by simp [Stage.allGood, h])
    exact (congrArg (fun t => t * TResidual S B x)
      (Finset.prod_congr rfl (fun b hb => (hσ b hb).2.2.1 x hg))).trans (hweight x)
  · intro J f hJ hf
    obtain ⟨b, hb, hshort⟩ := H.short_block
      (fun i => (mul_pos ha hv.1).le.trans (hv.2.1 i).1) (J := J) (d := d) hJ
    exact tproduct_zero S H.disjoint σ hb (hσ b hb).1 J f hshort hf

  · intro χ J hχ hJ hz
    change ‖moment (TensorMoment.TProduct S B σ) (fun x => ∏ i, χ i (x i))‖ ≤ _
    rw [TensorMoment.tproduct_moment S H.disjoint σ χ,norm_mul,norm_prod,norm_prod]
    have hres (i : S.I) : ‖moment (S.localWeight i) (χ i)‖ ≤ 1 := by
      unfold moment
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ x, S.localWeight i x := by
          refine sum_le_sum fun x _ => ?_
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hv.2.2.2 i x).le]
          exact mul_le_of_le_one_right (hv.2.2.2 i x).le (hχ i x)
        _ = 1 := hv.2.2.1 i
    exact (mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hres i))).trans
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => (hσ b hb).2.2.2 χ J hχ hJ hz)

#print axioms tensor_certificate_with_block_bias

/-- Fix the block parameters before choosing an array index.  This avoids
requiring any rate comparison between the maximal odds and the intensity. -/
theorem eventually_large_packing (F : ℕ → Stage) {a Λ δ r : ℝ} {d : ℕ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε)
    (hΛ : 0 < Λ) (hδ : 0 < δ) (hr : 0 < r) (hrd : r * Λ < (d : ℝ)) :
    ∀ᶠ n in atTop, ∃ h : ℝ, ∃ B : Finset (Finset (F n).I),
      0 ≤ h ∧ 2*h < δ ∧ (∀ i, (F n).p i < 1) ∧ (∀ i, odds (F n) i ≤ h) ∧
      Packs (F n) Λ h B ∧ B.Nonempty ∧ r * (F n).costIntensity < cutoff (F n) d B := by
  have hmargin : 0 < (d : ℝ) / r - Λ :=
    sub_pos.mpr ((lt_div_iff₀ hr).mpr (by rwa [mul_comm]))
  obtain ⟨h, hh, hsmall⟩ := exists_between (lt_min (half_pos hδ) hmargin)
  have hhδ : 2*h < δ := by linarith [(lt_min_iff.mp hsmall).1]
  have hgap : 0 < (d : ℝ) - r * (Λ + h) := by
    have hsum : Λ + h < (d : ℝ) / r := by linarith [(lt_min_iff.mp hsmall).2]
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ hr).mp hsum
  have hnorm := Stage.normCost_diverges F ha hv hi
  filter_upwards [hp (min (1/2) (h/2)) (lt_min (by norm_num) (half_pos hh)),
    hnorm.eventually (eventually_gt_atTop 0),
    hnorm.eventually (eventually_gt_atTop
      ((d : ℝ) * (2*Λ+h) / ((d : ℝ) - r*(Λ+h))))] with n hpn hn hratio
  have v := hv n
  have hp₁ (i : (F n).I) : (F n).p i < 1 := by
    linarith [(lt_min_iff.mp (hpn i)).1]
  have hw (i : (F n).I) : odds (F n) i ≤ h := by
    rw [odds, div_le_iff₀ (sub_pos.mpr (hp₁ i))]
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hpn i)
    linarith [mul_lt_mul_of_pos_left h₁ hh]
  obtain ⟨B, hB, hpw, hweight⟩ := GreedyBlocks.greedy_odds (F n).p (F n).cost
    Finset.univ hΛ hh.le v.1.le (fun i => ((F n).p_range v i).1) hp₁ hw
    (fun i => (mul_pos ha v.1).le.trans (v.2.1 i).1) (fun i => (v.2.1 i).2)
  have hm : (F n).costIntensity ≤
      (Λ + h) * (∑ b ∈ B, GreedyBlocks.low (F n).cost b) + (2 * Λ + h) * (F n).scale := by
    unfold Stage.costIntensity
    rw [Finset.sum_congr rfl (fun i _ => mul_comm ((F n).cost i) ((F n).p i))]
    exact hpw.trans hweight
  have hscale := (lt_div_iff₀ v.1).mp hratio
  rw [div_mul_eq_mul_div] at hscale
  have hstrict := (div_lt_iff₀ hgap).mp hscale
  have hcut : r * (F n).costIntensity < cutoff (F n) d B := by
    unfold cutoff
    apply lt_of_mul_lt_mul_left _ (add_pos hΛ hh).le
    linarith only [hstrict, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) d)]
  refine ⟨h,B,hh.le,hhδ,hp₁,hw,hB,?_,hcut⟩
  have hcost : 0 < (F n).costIntensity := (div_pos_iff_of_pos_right v.1).mp hn
  by_contra hempty
  have hb := (mul_pos hr hcost).trans hcut
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hb
  simp [cutoff] at hb

/-- Every discarded mode has a centered coordinate that a cheaper
cylinder cannot see. Integrate along that coordinate first. -/
private theorem high_mode_zero (S : Stage) {a D : ℝ} (hv : S.Valid a)
    (ha : 0 < a) {f : S.Assignment → ℝ} (hf : S.SupportBudget D f)
    (J : Finset S.I) (hJ : D < S.price J) :
    S.expected (fun x => S.mode J x * f x) = 0 := by
  let σ := fun (i : S.I) (u : S.Ω i) => S.localWeight i u * S.factor J i u
  have hkill : S.KillsBelow (S.price J) (BlockTensor.tensor σ) := by
    intro K g hK hg
    obtain ⟨i, hi, hik⟩ : ∃ i ∈ J, i ∉ K := by
      by_contra! h
      exact hK.not_ge (Finset.sum_le_sum_of_subset_of_nonneg
        (show J ⊆ K from fun j hj => h j hj)
        (fun j _ _ => (mul_pos ha hv.1).le.trans (hv.2.1 j).1))
    have hc : ∑ u, σ i u = 0 := by
      simp only [σ, Stage.factor, ite_eq_left hi, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hv.2.2.1 i, one_mul]
      simp [Stage.p, Stage.badBit, mul_ite]
    apply BlockTensor.one_block_zero σ g i
    intro z
    obtain ⟨u, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ u, S.localWeight i u) ≠ 0 by rw [hv.2.2.1 i]; norm_num)
    have he (y : S.Ω i) : g ((Equiv.piSplitAt i S.Ω).symm (y,z)) =
        g ((Equiv.piSplitAt i S.Ω).symm (u,z)) := by
      apply hg
      intro j hj
      have hji : j ≠ i := fun h => hik (h ▸ hj)
      simp [Equiv.piSplitAt, hji]
    unfold integral
    simp_rw [he]
    rw [← Finset.sum_mul, hc, zero_mul]
  simpa only [integral, BlockTensor.tensor, σ, Finset.prod_mul_distrib,
    Stage.expected, Stage.mode, mul_assoc] using S.integral_zero_of_support hkill hJ hf

private theorem allGood_modes (S : Stage) (x : S.Assignment) :
    S.allGood x = ∑ J, S.mode J x := by
  let b := fun i => S.p i - S.badBit i (x i)
  have hm (J : Finset S.I) :
      S.mode J x = (∏ i ∈ J, b i) * ∏ i ∈ Jᶜ, (1 - S.p i) := by
    unfold Stage.mode Stage.factor
    rw [Finset.prod_ite]
    have e : Finset.univ.filter (fun i => i ∉ J) = Jᶜ := by ext; simp
    simp [e, b]
  simp_rw [hm]
  rw [← Fintype.prod_add b (fun i => 1 - S.p i)]
  have hb (i : S.I) : b i + (1 - S.p i) =
      if S.forbidden i (x i) = false then 1 else 0 := by
    unfold b Stage.badBit
    cases S.forbidden i (x i) <;> simp
  simp_rw [hb]
  simp [Stage.allGood, Finset.prod_boole]

/-- Orthogonality to the discarded modes gives the Pythagorean bound
for every sum of admissible cylinders, including negative budgets. -/
theorem projection_optimal (S : Stage) {a D : ℝ} (hv : S.Valid a)
    (ha : 0 < a) {f : S.Assignment → ℝ} (hf : S.SupportBudget D f) :
    S.mean * S.highMass D ≤ S.expected (fun x => |f x - S.allGood x| ^ 2) := by
  have hr (x : S.Assignment) : S.allGood x - S.project D x =
      ∑ J ∈ univ \ S.lowSets D, S.mode J x := by
    rw [allGood_modes, sub_eq_iff_eq_add]
    exact (Finset.sum_sdiff (Finset.subset_univ (S.lowSets D))).symm
  have hz : S.expected (fun x =>
      (S.allGood x - S.project D x) * (f x - S.project D x)) = 0 := by
    simp_rw [hr]
    unfold Stage.expected
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro J hJ
    have h : D < S.price J := by
      simpa [Stage.lowSets] using (Finset.mem_sdiff.mp hJ).2
    have hp := S.mode_proj hv D J
    rw [ite_eq_right h.not_ge] at hp
    have hf' := high_mode_zero S hv ha hf J h
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hf'.trans hp.symm)
  rw [← S.projection_error hv D]
  calc
    _ ≤ S.expected (fun x => |f x - S.allGood x| ^ 2) + 2 * S.expected (fun x =>
        (S.allGood x - S.project D x) * (f x - S.project D x)) := by
      unfold Stage.expected
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_left_comm (2 : ℝ), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => (hv.2.2.2 i (x i)).le)
      change |S.project D x - S.allGood x| ^ 2 ≤ |f x - S.allGood x| ^ 2 +
        2 * ((S.allGood x - S.project D x) * (f x - S.project D x))
      rw [sq_abs, sq_abs]
      nlinarith [sq_nonneg (f x - S.project D x)]
    _ = _ := by rw [hz, mul_zero, add_zero]

/-- A negative tilt estimate for the finite weighted Bernoulli law.
The same second-order bound used for the upper tail applies at -x. -/
private theorem price_mgf_negative (S : Stage) {a t : ℝ}
    (ha : 0 < a) (h : S.Valid a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ J, S.atoms J * Real.exp (-(t / S.scale) * S.price J)) ≤
      Real.exp ((-t + t^2) / S.scale * S.costIntensity) := by
  rw [S.price_mgf, Stage.costIntensity, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact add_nonneg (mul_nonneg (S.p_range h i).1 (Real.exp_pos _).le)
      (sub_nonneg.mpr (S.p_range h i).2)
  intro i _
  let x := t / S.scale * S.cost i
  have hn : 0 ≤ S.cost i := (mul_pos ha h.1).le.trans (h.2.1 i).1
  have hx : 0 ≤ x := mul_nonneg (div_nonneg ht h.1.le) hn
  have hxt : x ≤ t := by
    calc
      _ ≤ t / S.scale * S.scale :=
        mul_le_mul_of_nonneg_left (h.2.1 i).2 (div_nonneg ht h.1.le)
      _ = t := div_mul_cancel₀ t h.1.ne'
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-x| ≤ 1 by rw [abs_neg, abs_of_nonneg hx]; exact hxt.trans ht'))).2
  have hb : Real.exp (-x) ≤ 1 - x + t*x := by nlinarith [mul_le_mul_of_nonneg_right hxt hx]
  apply le_trans _ (Real.add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_left hb (S.p_range h i).1
  unfold x at hh
  rw [neg_mul]
  simp only [div_eq_mul_inv] at *
  linarith

/-- Exponential decay of the lower tail, including the endpoint of the cut. -/
private theorem lowMass_chernoff (S : Stage) {a t : ℝ} (r : ℝ)
    (ha : 0 < a) (h : S.Valid a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.lowMass (r * S.costIntensity) ≤ Real.exp (-((1-r-t)*t*S.normCost)) := by
  let D := r * S.costIntensity
  have H : S.lowMass D * Real.exp (-(t / S.scale) * D) ≤
      ∑ J, S.atoms J * Real.exp (-(t / S.scale) * S.price J) := by
    rw [Stage.lowMass, Stage.lowSets, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro J _
    split
    · rename_i hD
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr (div_nonneg ht h.1.le))))
        (S.atoms_nonneg h J)
    · rw [zero_mul]
      exact mul_nonneg (S.atoms_nonneg h J) (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(t / S.scale) * D))
  rw [← Real.exp_add, show -((1-r-t)*t*S.normCost) + -(t / S.scale) * D =
      (-t + t^2) / S.scale * S.costIntensity by unfold D Stage.normCost; ring]
  exact H.trans (price_mgf_negative S ha h ht ht')

/-- For each fixed r < 1, the lower tail vanishes since m/L tends to infinity. -/
theorem lower_cost_tail (F : ℕ → Stage) {a r : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop) (hr : r < 1) :
    Tendsto (fun n => (F n).highMass (r * (F n).costIntensity)) atTop (nhds 1) := by
  let t := min 1 ((1-r)/2)
  have ht : 0 < t := lt_min one_pos (by linarith)
  have ht' : t ≤ 1 := min_le_left _ _
  have hc : 0 < (1-r-t)*t :=
    mul_pos (by linarith [show t ≤ (1-r)/2 from min_le_right _ _]) ht
  have hu := Stage.normCost_diverges F ha hv hi
  have he : Tendsto (fun n => Real.exp (-((1-r-t)*t*(F n).normCost))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hu.const_mul_atTop hc)
  have hl : Tendsto (fun n => (F n).lowMass (r * (F n).costIntensity)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (.of_forall fun n => ((F n).lowMass_range (hv n) _).1)
      (.of_forall fun n => lowMass_chernoff (F n) r ha (hv n) ht.le ht')
  have hsub := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  rw [sub_zero] at hsub
  apply hsub.congr'
  filter_upwards with n
  have hh := (F n).mass_partition (r * (F n).costIntensity)
  linarith

private theorem eventually_cost_pos (F : ℕ → Stage) {a : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop) :
    ∀ᶠ n in atTop, 0 < (F n).costIntensity := by
  filter_upwards [(Stage.normCost_diverges F ha hv hi).eventually
    (eventually_ge_atTop 1)] with n h
  exact (div_pos_iff_of_pos_right (hv n).1).mp (zero_lt_one.trans_le h)

private theorem choose_poisson {r : ℝ} (hr : r < 2) :
    ∃ Λ : ℝ, ∃ d : ℕ, 0 < Λ ∧ 0 < d ∧ r * Λ < (d : ℝ) ∧
      BlockLift.LiftConclusion.{0,0} Λ d := by
  let ε := min (1/2 : ℝ) ((2-r)/2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hgap : 0 < 2-ε-r := by
    have he : ε ≤ (2-r)/2 := min_le_right _ _
    linarith
  have hh := (poisson_block_eventually.{0,0} hε hε').and
    (eventually_gt_atTop (max 1 (1/(2-ε-r))))
  obtain ⟨Λ, hL, hΛ⟩ := hh.exists
  have h1 : 1 < Λ := (le_max_left _ _).trans_lt hΛ
  have hlarge := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hΛ)
  let d := ⌊(2-ε)*Λ⌋₊
  have hF : (2-ε)*Λ < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd : 0 < d := Nat.floor_pos.mpr (le_trans h1.le (by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2-ε by linarith)
      (zero_lt_one.trans h1).le))
  refine ⟨Λ,d,zero_lt_one.trans h1,hd,?_,hL⟩
  linarith only [hF, hlarge]

/-- Keep the finite certificate, rather than only its two budget
inequalities. This form can be pulled back to the full CRT group. -/
theorem eventually_sharp_dual (F : ℕ → Stage) {a r : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε)
    (hr : r < 2) :
    ∀ᶠ n in atTop, ∃ D : StageDual (F n), (F n).KillsBelow (r*(F n).costIntensity) D.sigma := by
  let q := (max r 0 + 2) / 2
  have hq₀ : 0 < q := by dsimp [q]; linarith [le_max_right r 0]
  have hmax : max r 0 < 2 := max_lt hr (by norm_num)
  have hq₂ : q < 2 := by dsimp [q]; linarith
  have hrq : r ≤ q := by dsimp [q]; linarith [le_max_left r 0]
  obtain ⟨Λ,d,hΛ,hd,hrd,hLift⟩ := choose_poisson hq₂
  obtain ⟨δ,hδ,ht⟩ := tensor_certificate hd hLift
  filter_upwards [eventually_large_packing F ha hv hi hp hΛ hδ hq₀ hrd,
    eventually_cost_pos F ha hv hi] with n hn hc
  obtain ⟨h,B,hh,hδh,hp',hw,hB,hne,hcut⟩ := hn
  obtain ⟨D,hD⟩ := ht (F n) a h (hv n) ha hh hδh hp' hw B hB hne
  refine ⟨D,fun J f hj hf => hD J f ?_ hf⟩
  exact (hj.trans_le (mul_le_mul_of_nonneg_right hrq hc.le)).trans hcut

#print axioms eventually_sharp_dual

set_option maxHeartbeats 1000000 in
/-- Retain both sharp scales, absorbing each fixed block prefactor in the
vanishing relative exponent margin, not in a separate count of blocks. -/
theorem eventually_sharp_dual_with_bias (F : ℕ → Stage) {a r k M : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hs : Tendsto (fun n => (F n).scale) atTop atTop)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε)
    (ho : ∀ᶠ n in atTop, ∀ i, odds (F n) i ≤ M / Real.exp ((F n).cost i / 2))
    (hM : 0 ≤ M) (hr₀ : 0 < r) (hr : r < 2) (hk₀ : 0 ≤ k) (hk : k < 1/2) :
    ∀ᶠ n in atTop, ∃ D : StageDual (F n),
      (F n).KillsBelow (r*(F n).costIntensity) D.sigma ∧
      ∀ (χ : ∀ i, (F n).Ω i → ℂ) (J : Finset (F n).I),
        (∀ i x, ‖χ i x‖ ≤ 1) → (∀ i, i ∉ J → ∀ x, χ i x = 1) →
        (∀ i ∈ J, moment ((F n).localWeight i) (χ i) = 0) →
        ‖moment D.sigma (fun x => ∏ i, χ i (x i))‖ ≤
          Real.exp (-(k*r*(F n).costIntensity)) := by
  obtain ⟨Λ,d,hΛ,hd,hrd,hLift⟩ := choose_poisson hr
  obtain ⟨δ,C,hδ,hC,ht⟩ := tensor_certificate_with_block_bias hd hLift
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let e := (1/2-k)*(d:ℝ)
  have he : 0 < e := mul_pos (sub_pos.mpr hk) hd'
  have hscale : Tendsto (fun n => Real.exp ((e*a)*(F n).scale)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hs.const_mul_atTop (mul_pos he ha))
  filter_upwards [eventually_large_packing F ha hv hi hp hΛ hδ hr₀ hrd,ho,
    hscale.eventually_ge_atTop (C*M^d)] with n hn hno hpref
  obtain ⟨h,B,hh,hδh,hp',hw,hB,hne,hcut⟩ := hn
  let S := F n
  let w b := min h (M/Real.exp (GreedyBlocks.low S.cost b/2))
  have hwB (b : Finset S.I) (hb : b ∈ B) :
      0 ≤ w b ∧ w b ≤ h ∧ ∀ i ∈ b, odds S i ≤ w b := by
    refine ⟨le_min hh (by positivity),min_le_left _ _,fun i hi => le_min (hw i) ?_⟩
    exact (hno i).trans (div_le_div_of_nonneg_left hM (Real.exp_pos _)
      (Real.exp_le_exp.mpr (by linarith [GreedyBlocks.low_le (c := S.cost) hi])))
  obtain ⟨D,hkill,hbias⟩ := ht S a h (hv n) ha hh hδh hp' hw B hB hne w hwB
  refine ⟨D,fun J f hJ => hkill J f (hJ.trans hcut),?_⟩
  intro χ J hχ hJ hz
  refine (hbias χ J hχ hJ hz).trans ?_
  have hterm (b : Finset S.I) (hb : b ∈ B) :
      C*w b^d ≤ Real.exp (-(k*(d:ℝ)*GreedyBlocks.low S.cost b)) := by
    let l := GreedyBlocks.low S.cost b
    obtain ⟨i,_,hi⟩ := GreedyBlocks.low_mem S.cost (hB.complete b hb).nonempty
    have hl : a*S.scale ≤ l := by
      change a*S.scale ≤ GreedyBlocks.low S.cost b
      rw [← hi]
      exact ((hv n).2.1 i).1
    have hcl : C*M^d ≤ Real.exp (e*l) := hpref.trans <|
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hl he.le])
    have hpow : (Real.exp (l/2))^d = Real.exp ((d:ℝ)*(l/2)) := (Real.exp_nat_mul _ d).symm
    calc
      _ ≤ C*(M/Real.exp (l/2))^d := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hwB b hb).1 (min_le_right _ _) _) hC
      _ = (C*M^d)/Real.exp ((d:ℝ)*(l/2)) := by rw [div_pow,hpow,mul_div_assoc]
      _ ≤ Real.exp (e*l)/Real.exp ((d:ℝ)*(l/2)) :=
        div_le_div_of_nonneg_right hcl (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_sub]; congr 1; unfold e; ring
  refine (Finset.prod_le_prod₀ (fun b hb => mul_nonneg hC (pow_nonneg (hwB b hb).1 _)) hterm).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hh : (∑ b ∈ B, -(k*(d:ℝ)*GreedyBlocks.low S.cost b)) =
      -(k*cutoff S d B) := by unfold cutoff; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hh]
  have h := mul_le_mul_of_nonneg_left hcut.le hk₀
  nlinarith

#print axioms eventually_sharp_dual_with_bias

theorem eventual_lower_one_and_minorant (F : ℕ → Stage) {a r η : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε)
    (hr : r < 2) (hη : 0 ≤ η) (hη' : η < 1) :
    ∀ᶠ n in atTop, r < (F n).minorantBudget / (F n).costIntensity ∧
      r < (F n).errorBudget 1 η / (F n).costIntensity := by
  let q := (max r 0 + 2) / 2
  have hq₀ : 0 < q := by dsimp [q]; linarith [le_max_right r 0]
  have hmax : max r 0 < 2 := max_lt hr (by norm_num)
  have hq₂ : q < 2 := by dsimp [q]; linarith
  have hrq : r ≤ q := by dsimp [q]; linarith [le_max_left r 0]
  obtain ⟨Λ,d,hΛ,hd,hrd,hLift⟩ := choose_poisson hq₂
  obtain ⟨δ,hδ,ht⟩ := tensor_certificate hd hLift
  filter_upwards [eventually_large_packing F ha hv hi hp hΛ hδ hq₀ hrd,
    Stage.mean_eventually_pos F hv hp, eventually_cost_pos F ha hv hi] with n hn hm hc
  obtain ⟨h,B,hh,hδh,hp',hw,hB,hne,hcut⟩ := hn
  obtain ⟨D,hD⟩ := ht (F n) a h (hv n) ha hh hδh hp' hw B hB hne
  obtain ⟨hl,he⟩ := (F n).dual_budget_lower D hD hm hη hη'
  exact ⟨hrq.trans_lt ((lt_div_iff₀ hc).mpr (hcut.trans_le hl)),
    hrq.trans_lt ((lt_div_iff₀ hc).mpr (hcut.trans_le he))⟩

private theorem minorant_le_witness (S : Stage) {D : ℝ} {f : S.Assignment → ℝ}
    (hD : 0 ≤ D) (hf : S.SupportBudget D f) (hpoint : ∀ x, f x ≤ S.allGood x)
    (hm : 0 < S.expected f) : S.minorantBudget ≤ D := by
  unfold Stage.minorantBudget
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨hD,f,hf,hpoint,hm⟩

private theorem error_le_witness (S : Stage) {D η : ℝ} {k : ℕ} {f : S.Assignment → ℝ}
    (hD : 0 ≤ D) (hf : S.SupportBudget D f)
    (he : S.expected (fun x => |f x - S.allGood x|^k) ≤ η * S.mean) :
    S.errorBudget k η ≤ D := by
  unfold Stage.errorBudget
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨hD,f,hf,he⟩

private theorem truncation_ratio (F : ℕ → Stage) {a : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop) :
    Tendsto (fun n => (F n).truncation / (F n).costIntensity) atTop (nhds 1) := by
  have hu := Stage.normCost_diverges F ha hv hi
  have ht : Tendsto (fun n => (F n).tilt) atTop (nhds 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hu)).inv_tendsto_atTop
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).add (ht.const_mul 2)).add
    hu.inv_tendsto_atTop
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_cost_pos F ha hv hi] with n hn
  unfold Stage.truncation Stage.normCost
  rw [add_div, mul_div_cancel_right₀ _ hn.ne']
  change _ + ((F n).costIntensity / (F n).scale)⁻¹ = _
  rw [inv_div]

theorem squared_budget_limit (F : ℕ → Stage) {a η : ℝ}
    (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε)
    (hη : 0 < η) (hη' : η < 1) :
    Tendsto (fun n => (F n).errorBudget 2 η / (F n).costIntensity) atTop (nhds 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    let q := (r + 1)/2
    have hq : q < 1 := by dsimp [q]; linarith
    have hrq : r < q := by dsimp [q]; linarith
    filter_upwards [((lower_cost_tail F ha hv hi hq).eventually (lt_mem_nhds hη')),
      Stage.mean_eventually_pos F hv hp, eventually_cost_pos F ha hv hi] with n ht hm hc
    apply hrq.trans_le
    apply (le_div_iff₀ hc).mpr
    unfold Stage.errorBudget
    refine le_csInf ⟨_,le_max_left _ _,_,(F n).full_support_budget (F n).allGood,?_⟩ ?_
    · simpa [Stage.expected] using mul_nonneg hη.le hm.le
    rintro D ⟨_,f,hf,he⟩
    by_contra! hD
    have hh : η < (F n).highMass D :=
      ht.trans_le ((F n).highMass_antitone (hv n) hD.le)
    exact ((mul_lt_mul_of_pos_left hh hm).not_ge
      (((projection_optimal (F n) (hv n) ha hf).trans he).trans_eq (mul_comm _ _)))
  · intro r hr
    have hu := Stage.normCost_diverges F ha hv hi
    have he : Tendsto (fun n => Real.exp (-Real.sqrt (F n).normCost)) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp hu)
    filter_upwards [(truncation_ratio F ha hv hi).eventually (gt_mem_nhds hr),
      hu.eventually (eventually_ge_atTop 1), he.eventually (gt_mem_nhds hη),
      eventually_cost_pos F ha hv hi] with n hratio hn htail hc
    have hd := (F n).truncation_nonneg (hv n) hn
    have hbound : (F n).highMass (F n).truncation ≤ η :=
      (((F n).highMass_antitone (hv n) (sub_le_self _ (hv n).1.le)).trans
        ((F n).truncation_tail ha (hv n) hn)).trans htail.le
    have h := error_le_witness (F n) hd ((F n).project_support hd)
      (by rw [(F n).projection_error (hv n), mul_comm η];
          exact mul_le_mul_of_nonneg_left hbound ((F n).mean_nonneg (hv n)))
    exact (div_le_div_of_nonneg_right h hc.le).trans_lt hratio

/-- The exact original four-clause theorem. -/
theorem sharpFactorTwo_proved : SharpFactorTwo := by
  intro F a ha hv hi hp
  have hpos := eventually_cost_pos F ha hv hi
  obtain ⟨D,f,hw,hd,hm⟩ := Stage.sharpFactorTwo_upper F ha hv hi hp
  refine ⟨?_,⟨D,f,hw,hd,hm⟩,?_,fun _ he he' => squared_budget_limit F ha hv hi hp he he'⟩
  · apply tendsto_order.mpr
    constructor
    · intro r hr
      exact (eventual_lower_one_and_minorant F ha hv hi hp hr
        (η := 0) le_rfl zero_lt_one).mono fun n hn => hn.1
    · intro r hr
      filter_upwards [hw,hd.eventually (gt_mem_nhds hr),hpos] with n hn hb hc
      exact (div_le_div_of_nonneg_right (minorant_le_witness (F n) hn.1 hn.2.1
        hn.2.2.1 hn.2.2.2) hc.le).trans_lt hb
  · intro η hη hη'
    apply tendsto_order.mpr
    constructor
    · intro r hr
      exact (eventual_lower_one_and_minorant F ha hv hi hp hr hη.le hη').mono fun n hn => hn.2
    · intro r hr
      have hu := Stage.normCost_diverges F ha hv hi
      have hmean := Stage.upperMean_converges F ha hv hi hp
      filter_upwards [(Stage.upperCost_converges F ha hv hi).eventually (gt_mem_nhds hr),
        hu.eventually (eventually_ge_atTop 1), hmean.eventually (lt_mem_nhds (by linarith :
          1-η < 1)), Stage.mean_eventually_pos F hv hp,hpos] with n hratio hn hm' hmpos hc
      have hd' := (F n).truncation_nonneg (hv n) hn
      have hupper : 0 ≤ (F n).upperCost := add_nonneg (mul_nonneg (by norm_num) hd') (hv n).1.le
      have he : (F n).expected (fun x =>
          |(F n).squareLower (F n).truncation x - (F n).allGood x|^1) ≤ η*(F n).mean := by
        rw [(F n).squareLower_L1 (hv n)]
        have hb := (lt_div_iff₀ hmpos).mp hm'
        linarith only [hb]
      have hh := error_le_witness (F n) hupper ((F n).squareLower_support ha (hv n) hd') he
      exact (div_le_div_of_nonneg_right hh hc.le).trans_lt hratio

#print axioms tensor_certificate
#print axioms eventually_large_packing
#print axioms projection_optimal
#print axioms lower_cost_tail
#print axioms sharpFactorTwo_proved

end
end QuarterBarrier.PaperV06.SharpFactorTwoProof

namespace QuarterBarrier.PaperV06
theorem sharpFactorTwo_proved : SharpFactorTwo := SharpFactorTwoProof.sharpFactorTwo_proved
end QuarterBarrier.PaperV06
