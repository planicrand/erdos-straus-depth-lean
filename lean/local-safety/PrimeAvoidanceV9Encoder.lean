import PrimeAvoidanceV9EncoderBoxes

/-! Completion of the compressed CRT-to-CNF interface. -/
namespace PrimeAvoidanceV9
open ESCDepthStretched
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
local instance (p : Prop) : Decidable p := Classical.propDecidable p

namespace Encoder
open CRTNoncover.NestedCRTIntervalEncoding PrefixCNF

variable {B : ℕ} (s : CRTState B)

def eventBad {β : ℝ} (hβ : 1 < β) (W : Family) (R : ℕ)
    (b : Bits (Fin s.n × Fin (bits β B))) : Prop :=
  if hR : R ∈ Finset.Icc 2 B then ∃ r : {r // r ∈ patterns s W R}, (box s hβ hR r).bad b else False

theorem eventBad_iff {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (b : Bits (Fin s.n × Fin (bits β B))) :
    eventBad s hβ W R b ↔ ∃ r : {r // r ∈ patterns s W R}, (box s hβ hR r).bad b := by
  simp only [eventBad,dite_eq_left hR]

theorem eventBad_depends {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (b b' : Bits (Fin s.n × Fin (bits β B)))
    (h : ∀ i ∈ s.support R, ∀ j, b (i,j) = b' (i,j)) :
    eventBad s hβ W R b ↔ eventBad s hβ W R b' := by
  rw [eventBad_iff s hβ hR, eventBad_iff s hβ hR]
  exact exists_congr fun r => box_depends s hβ hR r b b' h

theorem eventBad_mass_le {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) :
    eventMass (eventBad s hβ W R) ≤ β^(s.support R).card * s.prob W R := by
  classical
  let T := patterns s W R
  let p (r : {r // r ∈ T}) := (box s hβ hR r).bad
  let K := β^(s.support R).card / (∏ i, ((coarse s R i).totient:ℝ))
  have he : eventBad s hβ W R = (fun b => ∃ r ∈ T.attach, p r b) := by
    funext b
    apply propext
    rw [eventBad_iff s hβ hR]
    simp [p,T]
  rw [he]
  calc
    _ ≤ ∑ r ∈ T.attach, eventMass (p r) := PrefixBox.eventMass_union_le T.attach p
    _ ≤ ∑ _r ∈ T.attach, K := Finset.sum_le_sum fun r _ => box_mass_le s hβ hR r
    _ = β^(s.support R).card * s.prob W R := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, prob_eq_patterns s hR]
      dsimp only [K,T]
      ring

def rowBoxes {β : ℝ} (hβ : 1 < β) (W : Family)
    (R : {R : ℕ // R ∈ Finset.Icc 2 B}) : List (PrefixBox s.n (bits β B)) :=
  (patterns s W R.val).attach.toList.map (box s hβ R.prop)

def catalog {β : ℝ} (hβ : 1 < β) (W : Family) : List (PrefixBox s.n (bits β B)) :=
  (Finset.Icc 2 B).attach.toList.flatMap (rowBoxes s hβ W)

theorem catalog_length_le {β : ℝ} (hβ : 1 < β) (W : Family) :
    (catalog s hβ W).length ≤ B^2 := by
  apply PrefixBox.catalog_length_le
  intro R
  simpa [rowBoxes] using patterns_card_le s (W:=W) R.prop

theorem mem_catalog_iff {β : ℝ} (hβ : 1 < β) {W : Family}
    (P : PrefixBox s.n (bits β B)) :
    P ∈ catalog s hβ W ↔ ∃ (R : {R : ℕ // R ∈ Finset.Icc 2 B})
      (r : {r // r ∈ patterns s W R.val}), box s hβ R.prop r = P := by
  classical
  simp only [catalog,rowBoxes,List.mem_flatMap,Finset.mem_toList,Finset.mem_attach,
    true_and,List.mem_map]

theorem compile_catalog_value {β : ℝ} (hβ : 1 < β) {W : Family}
    (b : Bits (Fin s.n × Fin (bits β B))) :
    cnfValue (PrefixBox.compile (catalog s hβ W)) b =
      avoidValue (Finset.Icc 2 B) (eventBad s hβ W) b := by
  classical
  rw [PrefixBox.cnfValue_compile,avoidValue]
  congr 1
  apply propext
  constructor
  · intro h R hR hn
    obtain ⟨r,hr⟩ := (eventBad_iff s hβ hR b).mp hn
    exact h (box s hβ hR r) ((mem_catalog_iff s hβ _).mpr ⟨⟨R,hR⟩,r,rfl⟩) hr
  · intro h P hP hn
    obtain ⟨R,r,rfl⟩ := (mem_catalog_iff s hβ P).mp hP
    exact h R.val R.prop ((eventBad_iff s hβ R.prop b).mpr ⟨r,hn⟩)

theorem neg_avoid_of_bad_arithmetic {β : ℝ} (hβ : 1 < β) {W : Family} {R p : ℕ}
    (hR : R ∈ Finset.Icc 2 B)
    (b : Bits (Fin s.n × Fin (bits β B)))
    (hM : p % s.M = s.a)
    (hp : ∀ i, (balancedBlockEncoding s (bits β B) (bits_pow β B)).g i
        (fun j => b (i,j)) = p % s.block i)
    (hW : (p:ZMod R) ∈ W R) : eventBad s hβ W R b := by
  let C := coarseMod s R
  have hmC : s.M ∣ C := dvd_mul_right _ _
  have hbC (i : Fin s.n) : coarse s R i ∣ C :=
    (Finset.dvd_prod_of_mem (coarse s R) (Finset.mem_univ i)).trans (dvd_mul_left _ _)
  have hMco : p.Coprime s.M := (mod_coprime _ _).mp (by rw [hM]; exact s.hcop)
  have hBco (i : Fin s.n) : p.Coprime (s.block i) := by
    apply (mod_coprime _ _).mp
    rw [← hp i]
    exact ((balancedBlockEncoding s (bits β B) (bits_pow β B)).hunit i (fun j => b (i,j))).2
  have hsC : p.Coprime C := hMco.mul_right (Nat.coprime_fintype_prod_right_iff.mpr
    fun i => (hBco i).coprime_dvd_right (coarse_dvd_block s hR i))
  have hcast : ((p%C : ℕ):ZMod R) = (p:ZMod R) := by
    rw [← ZMod.natCast_mod (p%C) R, Nat.mod_mod_of_dvd _ (dvd_coarseMod s hR),ZMod.natCast_mod]
  have hpat : p%C ∈ patterns s W R := by
    apply (mem_patterns s).mpr
    refine ⟨Nat.mod_lt _ (coarseMod_pos s R), (mod_coprime _ _).mpr hsC,?_,?_⟩
    · rw [Nat.mod_mod_of_dvd p hmC,hM]
    · rwa [hcast]
  let r : {r // r ∈ patterns s W R} := ⟨p%C,hpat⟩
  apply (eventBad_iff s hβ hR b).mpr
  refine ⟨r,box_of_decode s hβ hR r b ?_⟩
  intro i _
  rw [← balancedBlock_g s (bits β B) (bits_pow β B) i (fun j => b (i,j)), hp,
    Nat.mod_mod_of_dvd _ (coarse_dvd_block s hR i)]
  dsimp only [r]
  rw [Nat.mod_mod_of_dvd _ (hbC i)]

theorem compile_catalog_sound {β : ℝ} (hβ : 1 < β) {W : Family} (p : ℕ)
    (b : Bits (Fin s.n × Fin (bits β B)))
    (hM : p % s.M = s.a)
    (hp : ∀ i, (balancedBlockEncoding s (bits β B) (bits_pow β B)).g i
        (fun j => b (i,j)) = p % s.block i) :
    cnfValue (PrefixBox.compile (catalog s hβ W)) b ≤ (if Avoids W B p then 1 else 0) := by
  classical
  rw [compile_catalog_value s hβ, avoidValue]
  by_cases ha : Avoids W B p
  · rw [ite_eq_left ha]
    split_ifs <;> norm_num
  · have hex : ∃ R, 2 ≤ R ∧ R ≤ B ∧ (p:ZMod R) ∈ W R := by
      unfold Avoids PrimeCongruenceAvoidanceV8.Avoids at ha
      push Not at ha
      exact ha
    obtain ⟨R,hL,hU,hW⟩ := hex
    have hR : R ∈ Finset.Icc 2 B := Finset.mem_Icc.mpr ⟨hL,hU⟩
    have hbad := neg_avoid_of_bad_arithmetic s hβ hR b hM hp hW
    have hn : ¬ ∀ R' ∈ Finset.Icc 2 B, ¬ eventBad s hβ W R' b :=
      fun hh => hh R hR hbad
    simp only [ite_eq_right hn, ite_eq_right ha, le_refl]

end Encoder

open Encoder PrefixCNF CRTNoncover.NestedCRTIntervalEncoding

/-- Dyadic prefix boxes give the exact compressed-encoding interface, with
their inflation measured against the original CRT law. -/
theorem nested_crt_interval_encoding_complete : NestedCRTIntervalEncoding := by
  classical
  intro β hβ
  let k := coverDepth 1 β
  let C : ℝ := 3*(k:ℝ)+20
  have hk : (0:ℝ) ≤ k := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro W B s hB _
  have hB1 : 1 ≤ B := by omega
  let t := bits β B
  let E := balancedBlockEncoding s t (bits_pow β B)
  let L := catalog s hβ W
  let F := PrefixBox.compile L
  let w := ⌊(2*(k:ℝ)+4)*logScale B⌋₊
  have hlog : 0 ≤ logScale B := by
    unfold logScale
    have := Real.log_nonneg (by exact_mod_cast hB1 : (1:ℝ) ≤ B)
    linarith
  have hw : (w:ℝ) ≤ (2*(k:ℝ)+4)*logScale B :=
    Nat.floor_le (mul_nonneg (by positivity) hlog)
  have hwidth' : ∀ P ∈ L, (∑ i, P.depth i) ≤ w := by
    intro P hP
    obtain ⟨R,r,rfl⟩ := (mem_catalog_iff s hβ P).mp hP
    apply Nat.le_floor
    change ((∑ i, depth s β R.val i : ℕ):ℝ) ≤ _
    exact depth_sum_le s hβ R.prop
  have hLen : F.length ≤ (B+1)^2 * 2^w := by
    exact (PrefixBox.compile_length_le L w hwidth').trans
      (Nat.mul_le_mul_right _ ((catalog_length_le s hβ W).trans
        (Nat.pow_le_pow_left (by omega) _)))
  have hcW : (2*(k:ℝ)+4) ≤ C := by dsimp [C]; linarith
  have hcS : (2*(k:ℝ)+8) ≤ C := by dsimp [C]; linarith
  have hcT : ((k:ℝ)+10) ≤ C := by dsimp [C]; linarith
  refine ⟨{
    t := t
    E := E
    F := F
    w := w
    bad := eventBad s hβ W
    hblocks := fun i => balancedBlock_modulus s t (bits_pow β B) i
    hd := fun i => block_le s i
    hwidth := PrefixBox.compile_width_le L w hwidth'
    hw := hw.trans (mul_le_mul_of_nonneg_right hcW hlog)
    hsize := (length_log_le hB1 hLen hw).trans (mul_le_mul_of_nonneg_right hcS hlog)
    hbits := (bits_log_linear s β hB1 (state_n_le s)).trans
      (mul_le_mul_of_nonneg_right hcT hlog)
    hratioLo := fun b => (balancedBlock_model_ratio s t (bits_pow β B) b).1
    hratioHi := fun b => (balancedBlock_model_ratio s t (bits_pow β B) b).2
    hdepends := fun _ hR b b' hb => eventBad_depends s hβ hR b b' hb
    hinflate := fun _ hR => eventBad_mass_le s hβ hR
    hcnf := fun b => compile_catalog_value s hβ b
    hsound := fun p b hp hb => compile_catalog_sound s hβ p b hp hb
  }⟩

#print axioms nested_crt_interval_encoding_complete

end
end PrimeAvoidanceV9
