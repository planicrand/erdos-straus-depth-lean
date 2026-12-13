import QuarterBarrier.Manuscript.ProductProof
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

def halfSample {Y : Type*} (v : Y → ℝ) (b : Bool) (xy : Y × Y) : ℝ :=
  (v xy.1 + (if b then -1 else 1)*v xy.2)/2

theorem halfSample_pairing {Y : Type*} [Fintype Y] [Nonempty Y]
    (v w : Y → ℝ) (b : Bool) :
    avg (fun xy : Y × Y => halfSample v b xy * halfSample w b xy) =
      (avg (fun x => v x*w x) + (if b then -1 else 1)*avg v*avg w)/2 := by
  let a : ℝ := if b then -1 else 1
  have ha : a*a = 1 := by cases b <;> norm_num [a]
  have hweight (y z : Y) : weight (y,z) = weight y*weight z := by
    simp [weight,Fintype.card_prod,Nat.cast_mul]
  have he (y z : Y) : weight (y,z) * (halfSample v b (y,z)*halfSample w b (y,z)) =
      ((weight y*(v y*w y))*weight z + weight y*(weight z*(v z*w z)) +
       a*((weight y*v y)*(weight z*w z)+(weight y*w y)*(weight z*v z)))/4 := by
    rw [hweight]
    change _*((v y+a*v z)/2*((w y+a*w z)/2)) = _
    linear_combination (norm := ring) ha * (weight y*weight z*v z*w z/4)
  unfold avg integral
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  have hPair (f g : Y → ℝ) : (∑ y, ∑ z, f y*g z) = (∑ y, f y)*(∑ z, g z) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [weight_total,mul_one,one_mul]
  change (_ + _ + a*(_+_))*_ = (_+a*_*_)*_
  ring

theorem halfSample_const_zero {Y : Type*} [Fintype Y] [Nonempty Y]
    (v : Y → ℝ) (hv : avg v = 0) (b : Bool) :
    avg (fun xy : Y × Y => halfSample (fun _ => (1:ℝ)) b xy * halfSample v b xy) = 0 := by
  rw [halfSample_pairing]
  simp [hv]

theorem halfSample_orthogonal {Y : Type*} [Fintype Y] [Nonempty Y]
    (v w : Y → ℝ) (hv : avg v = 0) (hvw : avg (fun x => v x*w x) = 0) (b : Bool) :
    avg (fun xy : Y × Y => halfSample v b xy * halfSample w b xy) = 0 := by
  rw [halfSample_pairing]
  simp [hv,hvw]

theorem halfSample_energy {Y : Type*} [Fintype Y] [Nonempty Y]
    (v : Y → ℝ) (hv : avg v = 0) (hn : avg (fun x => v x*v x) = 1) (b : Bool) :
    avg (fun xy : Y × Y => (halfSample v b xy)^2) = 1/2 := by
  simp only [pow_two,halfSample_pairing,hn,hv,mul_zero,zero_mul,add_zero]

/-- At least half the subsets of a coordinate set of cost strictly above
two times D have cost strictly above D. This is a pairing, not an iid
or concentration assumption on the coordinate weights. -/
theorem expensive_half_subsets {I : Type*} [DecidableEq I] (S : Finset I) (m : I → ℝ)
    (D : ℝ) (h : 2*D < ∑ i ∈ S, m i) :
    S.powerset.card ≤ 2*(S.powerset.filter fun T => D < ∑ i ∈ T, m i).card := by
  classical
  let L := S.powerset.filter fun T => ¬ D < ∑ i ∈ T, m i
  let H := S.powerset.filter fun T => D < ∑ i ∈ T, m i
  let f : L → H := fun T => ⟨S \ T.val, Finset.mem_filter.mpr ⟨
    Finset.mem_powerset.mpr Finset.sdiff_subset, by
      have hT : T.val ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp T.property).1
      have hh := Finset.sum_sdiff hT (f:=m)
      have hl := le_of_not_gt (Finset.mem_filter.mp T.property).2
      linarith⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    have hE := congrArg (fun c : H => S \ c.val) he
    change S \ (S \ a.val) = S \ (S \ b.val) at hE
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp a.property).1),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp b.property).1)] using hE
  have hLH := Finset.card_le_card_of_injective hf
  have hsum := Finset.card_filter_add_card_filter_not
    (s := S.powerset) (p := fun T => D < ∑ i ∈ T, m i)
  change L.card ≤ H.card at hLH
  change H.card+L.card = _ at hsum
  change _ ≤ 2*H.card
  omega

#print axioms halfSample_pairing
#print axioms halfSample_energy
#print axioms expensive_half_subsets
end
end QuarterBarrier.Manuscript

namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

section BooleanRestriction
variable {I : Type*} [Fintype I] [DecidableEq I]

def boolWalsh (S : Finset I) (x : I → Bool) : ℝ :=
  ∏ i, if i ∈ S ∧ x i = true then -1 else 1

theorem boolWalsh_orthogonal (S T : Finset I) :
    avg (fun x => boolWalsh S x * boolWalsh T x) = if S = T then 1 else 0 := by
  classical
  let g := fun (i : I) (b : Bool) =>
    (if i ∈ S ∧ b = true then (-1:ℝ) else 1) *
      (if i ∈ T ∧ b = true then (-1:ℝ) else 1)
  have hloc (i : I) : (∑ b : Bool, (1/2:ℝ)*g i b) = if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    rw [Fintype.sum_bool]
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> norm_num [g,hs,ht]
  have hw (x : I → Bool) : weight x = ∏ (_i : I), (1/2:ℝ) := by
    unfold weight
    rw [Fintype.card_fun]
    simp [Finset.prod_const, Nat.cast_pow, one_div, inv_pow]
  have he (x : I → Bool) :
      weight x*(boolWalsh S x*boolWalsh T x) = ∏ i, (1/2:ℝ)*g i (x i) := by
    rw [hw,boolWalsh,boolWalsh,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  unfold avg integral
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i b => (1/2:ℝ)*g i b)]
  simp_rw [hloc]
  by_cases h : S = T
  · subst T; simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! hh
      exact h (Finset.ext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def restrictedWalsh (a : Finset I → ℝ) (J U : Finset I) (x : I → Bool) : ℝ :=
  ∑ S : Finset I, if S ∩ J = U then a S * boolWalsh (S \ J) x else 0

/-- Parseval on the fixed bits: weighted Walsh coefficients that collapse
to the same free support retain mutually orthogonal fixed supports. -/
theorem restrictedWalsh_diagonal (a : Finset I → ℝ) (J U : Finset I) :
    avg (fun x => restrictedWalsh a J U x ^ 2) =
      ∑ S : Finset I, if S ∩ J = U then (a S)^2 else 0 := by
  classical
  let b := fun (S : Finset I) => if S ∩ J = U then a S else 0
  have hb x : restrictedWalsh a J U x = ∑ S : Finset I, b S * boolWalsh (S \ J) x := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S ∩ J = U <;> simp [b,hS]
  have hprod x : restrictedWalsh a J U x ^ 2 =
      ∑ S : Finset I, ∑ T : Finset I,
        (b S*b T)*(boolWalsh (S \ J) x*boolWalsh (T \ J) x) := by
    rw [hb,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    ring
  have hd (S T : Finset I) (hs : S ∩ J = U) (ht : T ∩ J = U)
      (hST : S \ J = T \ J) : S = T := by
    ext i
    by_cases hi : i ∈ J
    · have he := congrArg (fun K : Finset I => i ∈ K) (hs.trans ht.symm)
      simpa [hi] using iff_of_eq he
    · have he := congrArg (fun K : Finset I => i ∈ K) hST
      simpa [hi] using iff_of_eq he
  have hcell (S T : Finset I) :
      avg (fun x => (b S*b T)*(boolWalsh (S \ J) x*boolWalsh (T \ J) x)) =
        if S = T then (b S)^2 else 0 := by
    have hc : avg (fun x => (b S*b T)*(boolWalsh (S \ J) x*boolWalsh (T \ J) x)) =
        (b S*b T)*avg (fun x => boolWalsh (S \ J) x*boolWalsh (T \ J) x) := by
      unfold avg integral
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hc,boolWalsh_orthogonal]
    by_cases hS : S ∩ J = U
    · by_cases hT : T ∩ J = U
      · by_cases he : S = T
        · subst T
          simp [pow_two]
        · have hne : S \ J ≠ T \ J := fun ht => he (hd S T hS hT ht)
          simp [he,hne]
      · have hne : S ≠ T := fun ht => hT (ht ▸ hS)
        simp [b,hT,hne]
    · simp [b,hS]
  have he : avg (fun x => restrictedWalsh a J U x ^ 2) =
      ∑ S : Finset I, ∑ T : Finset I,
        avg (fun x => (b S*b T)*(boolWalsh (S \ J) x*boolWalsh (T \ J) x)) := by
    unfold avg integral
    simp_rw [hprod,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
  rw [he]
  simp_rw [hcell]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S ∩ J = U <;> simp [b,hs]

#print axioms boolWalsh_orthogonal
#print axioms restrictedWalsh_diagonal
end BooleanRestriction
end
end QuarterBarrier.Manuscript
