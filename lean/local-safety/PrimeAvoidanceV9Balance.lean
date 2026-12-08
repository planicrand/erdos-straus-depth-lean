import PrimeAvoidanceV9DyadicBridge
import PrimeAvoidanceV9Spec
import CRTNoncover.FiberInflation
import Mathlib.Analysis.Complex.Exponential

/-! Exact ordered bit addresses, balanced decoder fibers, and pointwise
comparison with uniform bits for the v9 product model. -/
namespace PrimeAvoidanceV9
open scoped BigOperators
open ESCDepthStretched CRTNoncover.NestedCRTIntervalEncoding
noncomputable section
set_option maxHeartbeats 3000000

def addressBits {t : ℕ} (j : Fin (2^t)) (i : Fin t) : Bool :=
  (BitVec.ofFin j).getMsb i

private theorem addressBits_injective (t : ℕ) : Function.Injective (@addressBits t) := by
  intro j k h
  have he : BitVec.ofFin j = BitVec.ofFin k := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    have hh := congrFun h ⟨i,hi⟩
    simpa only [addressBits, BitVec.getMsb, BitVec.getMsbD,
      BitVec.getLsb, BitVec.getLsbD, hi, decide_true, Bool.true_and] using hh
  exact congrArg BitVec.toFin he

def addressEquiv (t : ℕ) : Fin (2^t) ≃ (Fin t → Bool) := by
  apply Equiv.ofBijective addressBits
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨addressBits_injective t, by simp⟩

def bitAddress {t : ℕ} (b : Fin t → Bool) : Fin (2^t) :=
  (addressEquiv t).symm b

@[simp] theorem addressBits_bitAddress {t : ℕ} (b : Fin t → Bool) :
    addressBits (bitAddress b) = b := (addressEquiv t).apply_symm_apply b

@[simp] theorem bitAddress_addressBits {t : ℕ} (j : Fin (2^t)) :
    bitAddress (addressBits j) = j := (addressEquiv t).symm_apply_apply j

private theorem grid_card_ceil {D : ℕ} {a b : ℝ} (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let F := (Finset.univ : Finset (Fin D)).filter (fun j => (j.val:ℝ)/(D:ℝ) ∈ Set.Ico a b)
    (D:ℝ)*(b-a)-1 ≤ (F.card:ℝ) ∧ (F.card:ℝ) ≤ (D:ℝ)*(b-a)+1 := by
  classical
  let A := ⌈a*(D:ℝ)⌉₊
  let C := ⌈b*(D:ℝ)⌉₊
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hC : C ≤ D := Nat.ceil_le.mpr (by nlinarith only [hb,hDr])
  have hAC : A ≤ C := Nat.ceil_mono (mul_le_mul_of_nonneg_right hab hDr.le)
  let F := (Finset.univ : Finset (Fin D)).filter (fun j => (j.val:ℝ)/(D:ℝ) ∈ Set.Ico a b)
  have hmap : F.map ⟨Fin.val,Fin.val_injective⟩ = Finset.Ico A C := by
    ext j
    simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.ceil_le.mpr ((le_div_iff₀ hDr).mp hk.1),
        Nat.lt_ceil.mpr ((div_lt_iff₀ hDr).mp hk.2)⟩
    · intro hj
      refine ⟨⟨j,hj.2.trans_le hC⟩, ?_, rfl⟩
      exact ⟨(le_div_iff₀ hDr).mpr (Nat.ceil_le.mp hj.1),
        (div_lt_iff₀ hDr).mpr (Nat.lt_ceil.mp hj.2)⟩
  have hcard : (F.card:ℝ) = (C:ℝ)-(A:ℝ) := by
    rw [← Finset.card_map (f:=⟨Fin.val,Fin.val_injective⟩), hmap, Nat.card_Ico, Nat.cast_sub hAC]
  change (D:ℝ)*(b-a)-1 ≤ (F.card:ℝ) ∧ (F.card:ℝ) ≤ (D:ℝ)*(b-a)+1
  rw [hcard]
  have hA0 : a*(D:ℝ) ≤ A := Nat.le_ceil _
  have hC0 : b*(D:ℝ) ≤ C := Nat.le_ceil _
  have hA1 : (A:ℝ) < a*(D:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg ha hDr.le)
  have hC1 : (C:ℝ) < b*(D:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg (ha.trans hab) hDr.le)
  constructor <;> nlinarith only [hA0,hA1,hC0,hC1]

/-- Exact finite balance for each interval in the lower-digit-first decoder. -/
theorem dyadic_fiber_balanced {q n t : ℕ} (hq : q.Prime) (r : UnitRep q n) :
    let F := (Finset.univ : Finset (Fin t → Bool)).filter (fun b =>
      (dyadicDecode (n:=n) hq (bitAddress b)).val.val = r.val.val)
    (2:ℝ)^t/(Nat.totient (q^(n+1)):ℝ)-1 ≤ (F.card:ℝ) ∧
      (F.card:ℝ) ≤ (2:ℝ)^t/(Nat.totient (q^(n+1)):ℝ)+1 := by
  classical
  let D := (2:ℕ)^t
  let F := (Finset.univ : Finset (Fin t → Bool)).filter (fun b =>
    (dyadicDecode (n:=n) hq (bitAddress b)).val.val = r.val.val)
  let G := (Finset.univ : Finset (Fin D)).filter (fun j =>
    (j.val:ℝ)/(D:ℝ) ∈ Set.Ico (leftEndpoint r) (rightEndpoint r))
  have hDcast : (D:ℝ) = (2:ℝ)^t := by norm_num [D]
  have hiff (j : Fin D) :
      (dyadicDecode (n:=n) hq j).val.val = r.val.val ↔
        (j.val:ℝ)/(D:ℝ) ∈ Set.Ico (leftEndpoint r) (rightEndpoint r) := by
    let z := (j.val:ℝ)/(D:ℝ)
    have hz : z ∈ Set.Ico (leftEndpoint (dyadicDecode (n:=n) hq j))
        (rightEndpoint (dyadicDecode (n:=n) hq j)) := by
      dsimp [z]
      rw [hDcast]
      exact dyadicDecode_mem_interval hq j
    have hu := exists_unique_unit_interval (n:=n) hq (interval_inside_unit hq _ hz)
    obtain ⟨u,_,hu⟩ := hu
    constructor
    · intro hh
      have he : dyadicDecode (n:=n) hq j = r := Subtype.ext (Fin.ext hh)
      rwa [he] at hz
    · intro hr
      exact congrArg (fun a : UnitRep q n => a.val.val) ((hu _ hz).trans (hu _ hr).symm)
  have hmap : F.map (addressEquiv t).symm.toEmbedding = G := by
    ext j
    simp only [F,G,Finset.mem_map,Finset.mem_univ,Finset.mem_filter,true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b,hb,he⟩
      exact (hiff j).mp (he ▸ hb)
    · intro hj
      exact ⟨addressBits j,by simpa using (hiff j).mpr hj,(addressEquiv t).symm_apply_apply j⟩
  have hc : F.card = G.card := by rw [← hmap,Finset.card_map]
  have hl : 0 ≤ leftEndpoint r := by unfold leftEndpoint; positivity
  have hr : rightEndpoint r ≤ 1 := by
    unfold rightEndpoint
    have hpos : 0 < (Nat.totient (q^(n+1)):ℝ) :=
      by exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos _)
    apply (div_le_one hpos).mpr
    exact_mod_cast Nat.succ_le_of_lt (rank_unit_lt hq r)
  have hab : leftEndpoint r ≤ rightEndpoint r := by
    linarith [interval_width r, show 0 ≤ 1/(Nat.totient (q^(n+1)):ℝ) by positivity]
  have hg := grid_card_ceil (D:=D) (pow_pos (by decide : (0:ℕ)<2) _) hl hab hr
  change (D:ℝ)*(rightEndpoint r-leftEndpoint r)-1 ≤ (G.card:ℝ) ∧
    (G.card:ℝ) ≤ (D:ℝ)*(rightEndpoint r-leftEndpoint r)+1 at hg
  rw [interval_width r, mul_one_div, hDcast] at hg
  change _ ≤ (F.card:ℝ) ∧ (F.card:ℝ) ≤ _
  rwa [hc]

def blockOrder {B : ℕ} (s : CRTState B) (i : Fin s.n) : ℕ :=
  Nat.log (s.q i) B - 1

theorem crt_order_succ {B : ℕ} (s : CRTState B) (i : Fin s.n) :
    blockOrder s i + 1 = Nat.log (s.q i) B := by
  have h := Nat.le_log_of_pow_le (s.hprime i).one_lt
    (show (s.q i)^1 ≤ B from by simpa using s.hqB i)
  unfold blockOrder
  omega

theorem state_block_le {B : ℕ} (s : CRTState B) (i : Fin s.n) : s.block i ≤ B := by
  have hB : B ≠ 0 := by have := (s.hprime i).pos; have := s.hqB i; omega
  exact Nat.pow_log_le_self _ hB

theorem state_block_pos {B : ℕ} (s : CRTState B) (i : Fin s.n) : 0 < s.block i :=
  pow_pos (s.hprime i).pos _

private theorem totient_block_le {B : ℕ} (s : CRTState B) (i : Fin s.n) :
    (s.block i).totient ≤ B := (Nat.totient_le _).trans (state_block_le s i)

private theorem sixteen_sq_ge {B D : ℕ} (hD : 16*B^2 ≤ D) : B ≤ D := by
  cases B with
  | zero => omega
  | succ B =>
      have hh : B+1 ≤ (B+1)^2 := by nlinarith
      omega

private theorem balanced_count_positive {N D f B : ℕ} (hN : 0 < N) (hNB : N ≤ B)
    (hD : 16*B^2 ≤ D) (hf : (D:ℝ)/(N:ℝ)-1 ≤ (f:ℝ)) : 0 < f := by
  have hBr : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNBr : (N:ℝ) ≤ B := by exact_mod_cast hNB
  have hDr : (16:ℝ)*(B:ℝ)^2 ≤ D := by exact_mod_cast hD
  have h1 : (1:ℝ) < (D:ℝ)/(N:ℝ) := (lt_div_iff₀ hNr).mpr (by nlinarith)
  exact_mod_cast (show 0 < (f:ℝ) by linarith)

/-- The ordered bit decoder for the residual prime-power factors. -/
def balancedBlockEncoding {B : ℕ} (s : CRTState B) (t : ℕ)
    (hD : 16*B^2 ≤ 2^t) : ESCMoment.BlockEncoding (Fin s.n) (Fin t) where
  d := s.block
  g i b := (dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress b)).val.val
  hpos := state_block_pos s
  hunit i b := by
    let r := dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress b)
    have he : (s.q i)^(blockOrder s i + 1) = s.block i := by rw [crt_order_succ]; rfl
    exact ⟨he ▸ r.val.isLt, he ▸ r.prop.symm⟩
  hsurj i a ha hc := by
    have he : (s.q i)^(blockOrder s i + 1) = s.block i := by rw [crt_order_succ]; rfl
    let r : UnitRep (s.q i) (blockOrder s i) := ⟨⟨a, by simpa only [he] using ha⟩,
      by simpa only [he] using hc.symm⟩
    let F := (Finset.univ : Finset (Fin t → Bool)).filter (fun b =>
      (dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress b)).val.val = a)
    have hf : ((2:ℝ)^t)/((s.block i).totient:ℝ)-1 ≤ (F.card:ℝ) := by
      have hh := (dyadic_fiber_balanced (t:=t) (s.hprime i) r).1
      simpa only [he] using hh
    have hh := balanced_count_positive (Nat.totient_pos.mpr (state_block_pos s i))
      (totient_block_le s i) hD (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hf)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hh
    exact ⟨b,(Finset.mem_filter.mp hb).2⟩

@[simp] theorem balancedBlock_modulus {B : ℕ} (s : CRTState B) (t : ℕ)
    (hD : 16*B^2 ≤ 2^t) (i : Fin s.n) :
    (balancedBlockEncoding s t hD).d i = s.block i := rfl

theorem balancedBlock_g {B : ℕ} (s : CRTState B) (t : ℕ)
    (hD : 16*B^2 ≤ 2^t) (i : Fin s.n) (b : Fin t → Bool) :
    (balancedBlockEncoding s t hD).g i b =
      (dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress b)).val.val := rfl

theorem state_n_le {B : ℕ} (s : CRTState B) : s.n ≤ B := by
  have h := Finset.card_le_card_of_injOn s.q
    (fun i (_ : i ∈ Finset.univ) => Finset.mem_Icc.mpr
      ⟨(s.hprime i).pos,s.hqB i⟩) s.hinj.injOn
  simpa using h


private theorem product_close_to_one {n : ℕ} (z : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (htiny : (n:ℝ)*δ ≤ 1/16)
    (hz : ∀ i, 1-δ ≤ z i ∧ z i ≤ 1+δ) :
    (1:ℝ)/2 ≤ (∏ i, z i) ∧ (∏ i, z i) ≤ 2 := by
  have hX : 0 ≤ (n:ℝ)*δ := mul_nonneg (by positivity) hδ
  have hX1 : (n:ℝ)*δ < 1 := by linarith
  have hlower : (1-δ)^n ≤ ∏ i, z i := by
    have h := Finset.prod_le_prod₀ (s:=Finset.univ)
      (f:=fun _ : Fin n => 1-δ) (g:=z) (fun _ _ => by linarith)
      (fun i _ => (hz i).1)
    simpa using h
  have hBern := one_add_mul_le_pow (a:=-δ) (by linarith : (-2:ℝ) ≤ -δ) n
  have hBase : (1:ℝ)/2 ≤ (1-δ)^n := by
    have hb : 1+(n:ℝ)*(-δ) ≥ (1:ℝ)/2 := by linarith
    simpa only [sub_eq_add_neg] using hb.trans hBern
  refine ⟨hBase.trans hlower,?_⟩
  have hupper : (∏ i, z i) ≤ (Real.exp δ)^n := by
    have h := Finset.prod_le_prod₀ (s:=Finset.univ)
      (f:=z) (g:=fun _ : Fin n => Real.exp δ)
      (fun i _ => le_trans (by linarith) (hz i).1)
      (fun i _ => (hz i).2.trans (by simpa only [add_comm] using Real.add_one_le_exp δ))
    simpa using h
  refine hupper.trans ?_
  rw [← Real.exp_nat_mul]
  exact (Real.exp_bound_div_one_sub_of_interval hX hX1).trans
    ((div_le_iff₀ (by linarith : 0 < 1-(n:ℝ)*δ)).mpr (by linarith))

/-- The exact arithmetic model on ordered bits is pointwise within a factor
two of uniform. The condition is (2^t \ge 16 B^2). -/
theorem balancedBlock_model_ratio {B : ℕ} (s : CRTState B) (t : ℕ)
    (hD : 16*B^2 ≤ 2^t) (b : Bits (Fin s.n × Fin t)) :
    uniform b / 2 ≤ ESCMoment.model (balancedBlockEncoding s t hD) b ∧
    ESCMoment.model (balancedBlockEncoding s t hD) b ≤ 2*uniform b := by
  classical
  let E := balancedBlockEncoding s t hD
  let D := (2:ℕ)^t
  let N (i : Fin s.n) := (s.block i).totient
  let f (i : Fin s.n) := (ESCMoment.bitsFiber E i (E.g i (fun j => b (i,j)))).card
  let δ := (B:ℝ)/(D:ℝ)
  let z (i : Fin s.n) : ℝ := (N i:ℝ)*(f i:ℝ)/(D:ℝ)
  have hDpos : 0 < (D:ℝ) := by unfold D; positivity
  have hBDr : (B:ℝ) ≤ (D:ℝ) := by exact_mod_cast sixteen_sq_ge hD
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 := (div_le_iff₀ hDpos).mpr (by simpa using hBDr)
  have hnn : (s.n:ℝ) ≤ B := by exact_mod_cast state_n_le s
  have hD16 : (16:ℝ)*(B:ℝ)^2 ≤ (D:ℝ) := by exact_mod_cast hD
  have htiny : (s.n:ℝ)*δ ≤ 1/16 := by
    unfold δ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDpos).mpr
    have hmul := mul_le_mul_of_nonneg_right hnn (show (0:ℝ) ≤ B by positivity)
    nlinarith only [hmul,hD16]
  have hfiber (i : Fin s.n) :
      (D:ℝ)/(N i:ℝ)-1 ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ (D:ℝ)/(N i:ℝ)+1 := by
    let r := dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress (fun j => b (i,j)))
    have he : (s.q i)^(blockOrder s i + 1) = s.block i := by rw [crt_order_succ]; rfl
    have hh := dyadic_fiber_balanced (t:=t) (s.hprime i) r
    change _ ≤ ((Finset.univ.filter (fun a : Fin t → Bool =>
      (dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress a)).val.val = r.val.val)).card:ℝ) ∧
        ((Finset.univ.filter (fun a : Fin t → Bool =>
          (dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress a)).val.val = r.val.val)).card:ℝ) ≤ _
    simpa only [he, N, D, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hz (i : Fin s.n) : 1-δ ≤ z i ∧ z i ≤ 1+δ := by
    have hNi : 0 < (N i:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (state_block_pos s i)
    have hNB : (N i:ℝ) ≤ B := by exact_mod_cast totient_block_le s i
    have hfl := mul_le_mul_of_nonneg_left (hfiber i).1 hNi.le
    have hfu := mul_le_mul_of_nonneg_left (hfiber i).2 hNi.le
    have he : (N i:ℝ)*((D:ℝ)/(N i:ℝ)) = D := by field_simp
    unfold z δ
    constructor
    · apply (le_div_iff₀ hDpos).mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hDpos.ne']
      rw [mul_sub,he] at hfl
      linarith
    · apply (div_le_iff₀ hDpos).mpr
      rw [add_mul, one_mul, div_mul_cancel₀ _ hDpos.ne']
      rw [mul_add,he] at hfu
      linarith
  obtain ⟨hpL,hpU⟩ := product_close_to_one z δ hδ0 hδ1 htiny hz
  have hp : 0 < ∏ i, z i := by linarith
  have hmod : ESCMoment.model E b = uniform b * (∏ i, z i)⁻¹ := by
    have huni : uniform b = ∏ _i : Fin s.n, (D:ℝ)⁻¹ := by
      simp [uniform, D, Fintype.card_prod, pow_mul, mul_comm]
    calc
      _ = ∏ i, (D:ℝ)⁻¹ * (z i)⁻¹ := by
        unfold ESCMoment.model
        apply Finset.prod_congr rfl
        intro i _
        change (N i:ℝ)⁻¹ * (f i:ℝ)⁻¹ = (D:ℝ)⁻¹ * (z i)⁻¹
        unfold z
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        rw [← mul_assoc, inv_mul_cancel₀ hDpos.ne', one_mul, mul_comm]
      _ = _ := by simp only [Finset.prod_mul_distrib, huni, Finset.prod_inv_distrib]
  rw [show balancedBlockEncoding s t hD = E from rfl,hmod]
  have hU0 : 0 ≤ uniform b := by unfold uniform; positivity
  have hinvL : (1:ℝ)/2 ≤ (∏ i, z i)⁻¹ := by
    simpa only [one_div] using inv_anti₀ hp hpU
  have hinvU : (∏ i, z i)⁻¹ ≤ (2:ℝ) := by
    have hh := inv_anti₀ (by norm_num : 0 < (1:ℝ)/2) hpL
    norm_num at hh
    exact hh
  constructor
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinvL hU0
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hinvU hU0

#print axioms balancedBlock_model_ratio
end
end PrimeAvoidanceV9
