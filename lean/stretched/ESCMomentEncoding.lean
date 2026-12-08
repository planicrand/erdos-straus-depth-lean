import ESCMomentFinite
import ESCMomentAP

open scoped BigOperators
noncomputable section
namespace ESCMoment
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

structure BlockEncoding (ι τ : Type*) where
  d : ι → ℕ
  g : ι → (τ → Bool) → ℕ
  hpos : ∀ i, 0 < d i
  hunit : ∀ i b, g i b < d i ∧ (g i b).Coprime (d i)
  hsurj : ∀ i a, a < d i → a.Coprime (d i) → ∃ b, g i b = a

variable (E : BlockEncoding ι τ)
local instance (i : ι) : NeZero (E.d i) := ⟨(E.hpos i).ne'⟩

def encoded (i : ι) (b : τ → Bool) : (ZMod (E.d i))ˣ :=
  ((ZMod.isUnit_iff_coprime _ _).mpr (E.hunit i b).2).unit

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
theorem encoded_val (i : ι) (b : τ → Bool) :
    (encoded E i b : ZMod (E.d i)).val = E.g i b := by
  unfold encoded
  rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (E.hunit i b).1]

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
theorem encoded_surj (i : ι) : Function.Surjective (encoded E i) := by
  intro r
  have hr : ((r : ZMod (E.d i)).val).Coprime (E.d i) := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact r.isUnit
  obtain ⟨b,hb⟩ := E.hsurj i _ (ZMod.val_lt _) hr
  refine ⟨b, Units.ext ?_⟩
  have he : (encoded E i b : ZMod (E.d i)).val = (r : ZMod (E.d i)).val :=
    (encoded_val E i b).trans hb
  simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n:ZMod (E.d i))) he

omit [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
theorem encoded_eq_iff (i : ι) (b : τ → Bool) (r : (ZMod (E.d i))ˣ) :
    encoded E i b = r ↔ E.g i b = (r:ZMod (E.d i)).val := by
  constructor
  · intro h
    rw [← encoded_val E i b,h]
  · intro h
    have hh := (encoded_val E i b).trans h
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using
      (congrArg (fun n : ℕ => (n:ZMod (E.d i))) hh)

omit [Fintype ι] [DecidableEq ι] in
theorem encoded_fiber (i : ι) (r : (ZMod (E.d i))ˣ) :
    fiber (encoded E i) r =
      (Finset.univ : Finset (τ → Bool)).filter (fun b => E.g i b = (r:ZMod (E.d i)).val) := by
  ext b
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, encoded_eq_iff]

def bitsFiber (i : ι) (r : ℕ) : Finset (τ → Bool) :=
  Finset.univ.filter (fun b => E.g i b = r)

def model (b : ι × τ → Bool) : ℝ :=
  ∏ i, ((E.d i).totient:ℝ)⁻¹ *
    ((bitsFiber E i (E.g i (fun j => b (i,j)))).card:ℝ)⁻¹

def liftWeight (p : ℕ) (b : ι × τ → Bool) : ℝ :=
  ∏ i, if E.g i (fun j => b (i,j)) = p % E.d i then
    ((bitsFiber E i (p % E.d i)).card:ℝ)⁻¹ else 0

def char (S : Finset (ι × τ)) (b : ι × τ → Bool) : ℝ :=
  ∏ u ∈ S, bitSign (b u)

def moment (v : (ι × τ → Bool) → ℝ) (S : Finset (ι × τ)) : ℝ :=
  ∑ b, v b * char S b

def liftedPrimeMeasure (X M a Y : ℕ) (tent : ℝ → ℝ → ℝ) (b : ι × τ → Bool) : ℝ :=
  (16*(M.totient:ℝ)/(Y:ℝ)) *
    ∑ p ∈ primeClass X M a,
      (Real.log (p:ℝ)*tent (Y:ℝ) (p:ℝ)/(Y:ℝ))*liftWeight E p b

theorem lift_moment (S : Finset (ι × τ)) (p : ℕ) (hp : ∀ i, p.Coprime (E.d i)) :
    moment (liftWeight E p) S =
      ∏ i : {i // i ∈ blocks S},
        fiberAvg (encoded E i) (blockSign S i) (unitAt (E.d i) p) := by
  unfold moment char liftWeight
  rw [expect_tensor S (fun i b => if E.g i b = p % E.d i then
    ((bitsFiber E i (p % E.d i)).card:ℝ)⁻¹ else 0)]
  have h (i : ι) (b : τ → Bool) :
      (if E.g i b = p%E.d i then ((bitsFiber E i (p%E.d i)).card:ℝ)⁻¹ else 0) =
        fiberProb (encoded E i) (unitAt (E.d i) p) b := by
    have hh : (unitAt (E.d i) p : ZMod (E.d i)).val = p % E.d i := by
      rw [unitAt_val _ _ (hp i), ZMod.val_natCast]
    simp only [fiberProb, encoded_eq_iff, encoded_fiber, hh, bitsFiber]
  simp_rw [h]
  change (∏ i, fiberAvg (encoded E i) (blockSign S i) (unitAt (E.d i) p)) = _
  exact product_only_blocks _ _ (fun i hi => by
    rw [show blockSign S i = fun _ => 1 from funext (blockSign_unused S hi)]
    exact fiberAvg_const_one _ (encoded_surj E i) _)

theorem model_moment (S : Finset (ι × τ)) :
    moment (model E) S =
      (∏ i : {i // i ∈ blocks S}, ((E.d i).totient:ℝ)⁻¹) *
      ∑ r : (∀ i : {i // i ∈ blocks S}, (ZMod (E.d i))ˣ),
        ∏ i : {i // i ∈ blocks S}, fiberAvg (encoded E i) (blockSign S i) (r i) := by
  unfold moment char model
  rw [expect_tensor S (fun i b => ((E.d i).totient:ℝ)⁻¹ *
    ((bitsFiber E i (E.g i b)).card:ℝ)⁻¹)]
  have h (i : ι) (b : τ → Bool) :
      ((E.d i).totient:ℝ)⁻¹ * ((bitsFiber E i (E.g i b)).card:ℝ)⁻¹ =
      (Fintype.card (ZMod (E.d i))ˣ:ℝ)⁻¹ *
        ((fiber (encoded E i) (encoded E i b)).card:ℝ)⁻¹ := by
    simp only [ZMod.card_units_eq_totient, encoded_fiber, encoded_val, bitsFiber]
  simp_rw [h, model_block_sum]
  rw [product_only_blocks S]
  · simp only [ZMod.card_units_eq_totient, Finset.prod_mul_distrib, Fintype.prod_sum]
  · intro i hi
    have hh : (Fintype.card (ZMod (E.d i))ˣ:ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [show blockSign S i = fun _ => 1 from funext (blockSign_unused S hi)]
    simp only [fiberAvg_const_one _ (encoded_surj E i), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hh]

theorem prime_moment_expand (X M a Y : ℕ) (tent : ℝ → ℝ → ℝ) (S : Finset (ι × τ)) :
    moment (liftedPrimeMeasure E X M a Y tent) S =
      (16*(M.totient:ℝ)/(Y:ℝ)) * ∑ p ∈ primeClass X M a,
        (Real.log (p:ℝ)*tent (Y:ℝ) (p:ℝ)/(Y:ℝ))*moment (liftWeight E p) S := by
  unfold moment liftedPrimeMeasure
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem prime_moment_of_AP (X B M a k : ℕ) (S : Finset (ι × τ))
    (hX : 576 ≤ X) (hB : B < X/2) (hB1 : 1 ≤ B) (hS : S.card ≤ k)
    (hM : 0 < M) (ha : a < M) (hac : a.Coprime M)
    (hd : ∀ i, E.d i ≤ B) (hc : ∀ i, M.Coprime (E.d i))
    (hpairs : Pairwise (fun i j => (E.d i).Coprime (E.d j)))
    (tent : ℝ → ℝ → ℝ)
    (h0 : ∀ p : ℕ, 0 ≤ tent (4*(X/4):ℕ) p)
    (h1 : ∀ p : ℕ, tent (4*(X/4):ℕ) p ≤ (4*(X/4):ℕ))
    (hsupp : ∀ p : ℕ, 4*(X/4) < p → tent (4*(X/4):ℕ) p = 0)
    (hAP : ∀ Q a' : ℕ, 0 < Q → a'<Q → a'.Coprime Q →
      |tentSum tent (4*(X/4)) (4*(X/4)) Q a' -
        ((4*(X/4):ℕ):ℝ)/(16*(Q.totient:ℝ))| ≤
      800*Real.sqrt ((4*(X/4):ℕ):ℝ)* (Real.log (((4*(X/4):ℕ):ℝ)*(Q:ℝ)))^2) :
    |moment (liftedPrimeMeasure E X M a (4*(X/4)) tent) S - moment (model E) S| ≤
      100000*(M:ℝ)*(B:ℝ)^k/Real.sqrt (X:ℝ)*
        (1+Real.log (2*(X:ℝ)*(M:ℝ)*(B:ℝ)^k))^2 := by
  classical
  let J := {i // i ∈ blocks S}
  let d (i : J) := E.d i
  let f (r : UnitsTuple d) : ℝ :=
    ∏ i : J, fiberAvg (encoded E i) (blockSign S i) (r i)
  have hf (r : UnitsTuple d) : |f r| ≤ 1 := by
    unfold f
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ =>
      abs_fiberAvg_le_one _ _ (fun b => (abs_blockSign S i b).le) _)
  have hin : Fintype.card J ≤ k := by
    dsimp [J]
    rw [Fintype.card_coe]
    exact (blocks_card_le S).trans hS
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero (modulus M d) := ⟨(modulus_pos M d hM (fun i => E.hpos i)).ne'⟩
  let (i : J) : NeZero (d i) := ⟨(E.hpos i).ne'⟩
  have hpart := ap_moment X B M a k d ha hac hX hB hB1 hin
    (fun i => hd i) (fun i => hc i)
    (fun i j hij => hpairs (fun he => hij (Subtype.ext he))) tent f hf h0 h1 hsupp
    (fun a' hlt hcop => hAP _ _ (NeZero.pos _) hlt hcop)
  rw [prime_moment_expand, model_moment]
  have hw : (∑ p ∈ primeClass X M a, (Real.log (p:ℝ)*tent (4*(X/4):ℕ) p/((4*(X/4):ℕ):ℝ)) *
      moment (liftWeight E p) S) =
    ∑ p ∈ primeClass X M a, (Real.log (p:ℝ)*tent (4*(X/4):ℕ) p/((4*(X/4):ℕ):ℝ)) *
      f (fun i => unitAt (d i) p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    rw [lift_moment E S p (fun i => small_coprime hB (hd i)
      (Finset.mem_Ioc.mp hp'.1).1 hp'.2.1 (E.hpos i))]
  rw [hw]
  exact hpart

#print axioms lift_moment
#print axioms model_moment
#print axioms prime_moment_of_AP
end ESCMoment
