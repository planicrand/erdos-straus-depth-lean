import PrimeAvoidanceV9EncoderBounds
import PrimeAvoidanceV9CNF
import PrimeAvoidanceV9Balance

namespace PrimeAvoidanceV9
namespace Encoder
open ESCDepthStretched CRTNoncover.NestedCRTIntervalEncoding PrefixCNF
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {B : ℕ} (s : CRTState B)

theorem mod_coprime (r m : ℕ) : (r%m).Coprime m ↔ r.Coprime m := by
  have h : r ≡ r%m [MOD m] := by simp [Nat.ModEq]
  change Nat.gcd (r%m) m = 1 ↔ Nat.gcd r m = 1
  rw [h.gcd_eq]

def reducedOrder (R : ℕ) (i : Fin s.n) : ℕ := R.factorization (s.q i)-1

theorem reduced_order_succ {R : ℕ} (hR : R ∈ Finset.Icc 2 B) (i : Fin s.n)
    (hi : i ∈ s.support R) :
    s.q i ^ (reducedOrder s R i + 1) = coarse s R i := by
  have := order_pos_of_support s hR hi
  unfold reducedOrder coarse
  congr 1
  omega

def patternRep {W : Family} {R : ℕ} (hR : R ∈ Finset.Icc 2 B)
    (r : {r // r ∈ patterns s W R}) (i : Fin s.n) (hi : i ∈ s.support R) :
    UnitRep (s.q i) (reducedOrder s R i) := by
  have hf : coarse s R i ∣ coarseMod s R :=
    (Finset.dvd_prod_of_mem (coarse s R) (Finset.mem_univ i)).trans (dvd_mul_left _ _)
  have hu := (mem_patterns s).mp r.prop
  have hc : (r.val % coarse s R i).Coprime (coarse s R i) :=
    (mod_coprime _ _).mpr (hu.2.1.coprime_dvd_right hf)
  have he := reduced_order_succ s hR i hi
  exact ⟨⟨r.val % coarse s R i,by simpa only [he] using Nat.mod_lt r.val (coarse_pos s R i)⟩,
    by simpa only [he] using hc.symm⟩

theorem patternRep_val {W : Family} {R : ℕ} (hR : R ∈ Finset.Icc 2 B)
    (r : {r // r ∈ patterns s W R}) (i : Fin s.n) (hi : i ∈ s.support R) :
    (patternRep s hR r i hi).val.val = r.val % coarse s R i := rfl

def coverFin (d : ℕ) (a b : ℝ) : Finset (Fin (2^d)) :=
  Finset.univ.filter (fun j => (j.val : ℤ) ∈ Set.Ico (firstCell d a) (beyondCell d b))

theorem coverFin_card_le_Ico (d : ℕ) (a b : ℝ) :
    (coverFin d a b).card ≤ (Finset.Ico (firstCell d a) (beyondCell d b)).card := by
  apply Finset.card_le_card_of_injOn (fun j : Fin (2^d) => (j.val:ℤ))
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr h
  · intro i _ j _ h
    change (i.val:ℤ) = (j.val:ℤ) at h
    exact Fin.ext (Int.ofNat.inj h)

def box {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (r : {r // r ∈ patterns s W R}) :
    PrefixBox s.n (bits β B) where
  depth := depth s β R
  hdepth := depth_le_bits s hβ hR
  allowed i := if hi : i ∈ s.support R then
    coverFin (depth s β R i) (leftEndpoint (patternRep s hR r i hi))
      (rightEndpoint (patternRep s hR r i hi))
    else Finset.univ

theorem box_mass_le {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (r : {r // r ∈ patterns s W R}) :
    eventMass (box s hβ hR r).bad ≤
      β^(s.support R).card / (∏ i, ((coarse s R i).totient:ℝ)) := by
  classical
  let P := box s hβ hR r
  have hstep :
      ∏ i, ((P.allowed i).card:ℝ)/(2:ℝ)^(P.depth i) ≤
        ∏ i, (if i ∈ s.support R then β else (1:ℝ))/((coarse s R i).totient:ℝ) := by
    apply Finset.prod_le_prod₀ (fun i _ => by positivity)
    intro i _
    by_cases hi : i ∈ s.support R
    · let u := patternRep s hR r i hi
      have he := reduced_order_succ s hR i hi
      have hs := interval_width u
      rw [he] at hs
      let d := depth s β R i
      have hdepth : d = coverDepth (coarse s R i).totient β := by
        simp only [d,depth,ite_eq_left hi]
      have hc :
          ((Finset.Ico (firstCell d (leftEndpoint u))
            (beyondCell d (rightEndpoint u))).card:ℝ)/(2:ℝ)^d ≤ β/(coarse s R i).totient := by
        rw [hdepth]
        exact outerCover_prefix_fraction_le (Nat.totient_pos.mpr (coarse_pos s R i)) hβ hs
      have hf := coverFin_card_le_Ico d (leftEndpoint u) (rightEndpoint u)
      exact calc
        ((P.allowed i).card:ℝ)/(2:ℝ)^(P.depth i)
            = ((coverFin d (leftEndpoint u) (rightEndpoint u)).card:ℝ)/(2:ℝ)^d := by
            simp only [P,box,dite_eq_left hi,d,u]
        _ ≤ ((Finset.Ico (firstCell d (leftEndpoint u))
                (beyondCell d (rightEndpoint u))).card:ℝ)/(2:ℝ)^d :=
          div_le_div_of_nonneg_right (by exact_mod_cast hf) (by positivity)
        _ ≤ _ := by simpa only [ite_eq_left hi] using hc
    · simp only [P,box,dite_eq_right hi,Finset.card_univ,Fintype.card_fin]
      simp [hi,depth,coarse_eq_one_of_not_support s hi]
  have hp : (∏ i, (if i ∈ s.support R then β else (1:ℝ))) = β^(s.support R).card := by
    rw [← Finset.prod_filter]
    simp
  rw [← hp, ← Finset.prod_div_distrib]
  rw [PrefixBox.eventMass_bad]
  exact hstep

theorem box_depends {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (r : {r // r ∈ patterns s W R})
    (b b' : Bits (Fin s.n × Fin (bits β B)))
    (h : ∀ i ∈ s.support R, ∀ j, b (i,j) = b' (i,j)) :
    (box s hβ hR r).bad b ↔ (box s hβ hR r).bad b' := by
  unfold PrefixBox.bad
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s.support R
  · have he : (box s hβ hR r).prefixIndex b i = (box s hβ hR r).prefixIndex b' i := by
      unfold PrefixBox.prefixIndex
      congr 1
      funext j
      exact h i hi _
    rw [he]
  · simp only [box,dite_eq_right hi]
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩

theorem bitAddress_eq_address {t : ℕ} (b : Fin t → Bool) :
    bitAddress b = address t b := by
  apply (address t).symm.injective
  rw [(address t).symm_apply_apply]
  change addressBits (bitAddress b) = b
  simp

theorem box_of_decode {β : ℝ} (hβ : 1 < β) {W : Family} {R : ℕ}
    (hR : R ∈ Finset.Icc 2 B) (r : {r // r ∈ patterns s W R})
    (b : Bits (Fin s.n × Fin (bits β B)))
    (hd : ∀ i ∈ s.support R,
      (dyadicDecode (n:=blockOrder s i) (s.hprime i) (bitAddress (fun j => b (i,j)))).val.val %
        coarse s R i = r.val % coarse s R i) :
    (box s hβ hR r).bad b := by
  classical
  let t := bits β B
  let P := box s hβ hR r
  intro i
  by_cases hi : i ∈ s.support R
  · let v := reducedOrder s R i
    let n := blockOrder s i
    let q := s.q i
    let j : Fin (2^t) := bitAddress (fun j => b (i,j))
    let d := depth s β R i
    let u := patternRep s hR r i hi
    let x := dyadicDecode (n:=n) (s.hprime i) j
    have hnv : v ≤ n := Nat.sub_le_sub_right (coarse_order_le s hR i) 1
    let k := n-v
    have he : v+k = n := Nat.add_sub_of_le hnv
    let y : UnitRep q (v+k) := he.symm ▸ x
    have hx : y.val.val = x.val.val := by
      have transport {n a : ℕ} (h : n = a) (u : UnitRep q n) :
          (h ▸ u : UnitRep q a).val.val = u.val.val := by subst a; rfl
      exact transport he.symm x
    have hinterval :
        (j.val:ℝ)/(2:ℝ)^t ∈ Set.Ico (leftEndpoint y) (rightEndpoint y) := by
      simpa only [leftEndpoint,rightEndpoint,he,hx] using
        (dyadicDecode_mem_interval (n:=n) (s.hprime i) j)
    have hdec : y.val.val % q^(v+1) = u.val.val := by
      rw [hx]
      change x.val.val % (s.q i)^(reducedOrder s R i + 1) = (patternRep s hR r i hi).val.val
      rw [patternRep_val, reduced_order_succ s hR i hi]
      exact hd i hi
    have hmem := (residue_iff_point_mem_interval (k:=k) (s.hprime i) u y hinterval).mp hdec
    have hc := mem_outerCover_of_mem_interval d hmem
    have hD : d ≤ t := P.hdepth i
    have hcell :
        cellIndex d ((j.val:ℝ)/(2:ℝ)^t) = ((j.val/(2:ℕ)^(t-d):ℕ):ℤ) := by
      have hp := cellIndex_bit_prefix d (t-d) j.val
      rwa [Nat.add_sub_of_le hD] at hp
    rw [hcell] at hc
    have hpre : (P.prefixIndex b i).val = j.val / (2:ℕ)^(t-d) := by
      rw [P.prefix_val, ← bitAddress_eq_address]
      rfl
    change P.prefixIndex b i ∈ P.allowed i
    simp only [P,box,dite_eq_left hi]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change ((P.prefixIndex b i).val:ℤ) ∈ Set.Ico
      (firstCell d (leftEndpoint u)) (beyondCell d (rightEndpoint u))
    rwa [hpre]
  · simp only [box,dite_eq_right hi]
    exact Finset.mem_univ _

end
end Encoder
end PrimeAvoidanceV9
