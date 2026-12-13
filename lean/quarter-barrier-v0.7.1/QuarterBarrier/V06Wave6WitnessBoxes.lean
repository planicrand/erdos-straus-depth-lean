import QuarterBarrier.V06Wave5FiberLoads
import Mathlib.Data.Nat.Log

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript.LowerCRT.WitnessBoxes
open FiberLoads
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Triple := ℕ × ℕ × ℕ
def modulus (x : Triple) : ℕ := 4*x.1*x.2.1*x.2.2-1
def grid (B : ℕ) : Finset Triple := Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)
def realizes (R w : ℕ) (x : Triple) : Prop :=
  0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
    R+1=4*x.1*x.2.1*x.2.2 ∧ (R:ℤ) ∣ (w:ℤ)*x.2.2+x.1

def represented (R : ℕ) (x : Triple) : ℕ :=
  ((-(4*(x.1:ℤ)*x.2.1*x.1)) % R).toNat

theorem determines_residue {R w : ℕ} {x : Triple} (hw : w < R)
    (hx : realizes R w x) : represented R x = w := by
  obtain ⟨a,b,t⟩ := x
  obtain ⟨_,_,_,heq,hd⟩ := hx
  have heq' : (R:ℤ)+1=4*(a:ℤ)*b*t := by exact_mod_cast heq
  have hm : -(4*(a:ℤ)*b*a) ≡ w [ZMOD R] := by
    apply Int.modEq_iff_dvd.mpr
    convert dvd_sub (dvd_mul_of_dvd_left hd (4*(a:ℤ)*b))
      (dvd_mul_right (R:ℤ) (w:ℤ)) using 1
    linear_combination -(w:ℤ) * heq'.symm
  change ((-(4*(a:ℤ)*b*a)) % R).toNat = w
  rw [show -(4*(a:ℤ)*b*a) % R = (w:ℤ) % R from hm,Int.emod_eq_of_lt
    (by omega) (by omega),Int.toNat_natCast]

theorem realized_modulus {R w : ℕ} {x : Triple} (h : realizes R w x) :
    modulus x = R := by
  unfold modulus
  rw [← h.2.2.2.1]; omega

theorem realized_grid {B R w : ℕ} {x : Triple} (hR : R ≤ B)
    (h : realizes R w x) : x ∈ grid B := by
  obtain ⟨a,b,t⟩ := x
  obtain ⟨ha,hb,ht,heq,_⟩ := h
  simp only [Prod.fst,Prod.snd] at ha hb ht heq
  have ha' : 4*a ≤ 4*a*b*t :=
    (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ ht)
  have hb' : 4*b ≤ 4*a*b*t := by
    calc
      _ ≤ 4*b*a := Nat.le_mul_of_pos_right _ ha
      _ ≤ 4*b*a*t := Nat.le_mul_of_pos_right _ ht
      _ = _ := by ring
  have ht' : 4*t ≤ 4*a*b*t := by
    calc
      _ ≤ 4*t*a := Nat.le_mul_of_pos_right _ ha
      _ ≤ 4*t*a*b := Nat.le_mul_of_pos_right _ hb
      _ = _ := by ring
  rw [← heq] at ha' hb' ht'
  have haB : a ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hbB : b ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have htB : t ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  exact Finset.mem_product.mpr ⟨haB,Finset.mem_product.mpr ⟨hbB,htB⟩⟩

/-- Replace every represented residue by a witness triple. Nonnegativity
permits overcounting, without choosing compatible witnesses across boxes. -/
theorem weighted_overcount {B : ℕ} (I : Finset ℕ) (hI : ∀ R ∈ I, R ≤ B)
    (V : ℕ → Finset ℕ) (P : Triple → Prop) (W : ℕ → ℝ)
    (hW : ∀ R ∈ I, 0 ≤ W R)
    (h : ∀ R ∈ I, ∀ w ∈ V R, w < R ∧ ∃ x : Triple, realizes R w x ∧ P x) :
    (∑ R ∈ I, W R*(V R).card) ≤
      ∑ x ∈ (grid B).filter (fun x => modulus x ∈ I ∧ P x), W (modulus x) := by
  classical
  let U := (grid B).filter (fun x => modulus x ∈ I ∧ P x)
  have hU : ∀ x ∈ U, modulus x ∈ I := fun x hx => (Finset.mem_filter.mp hx).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hU (fun x => W (modulus x))]
  apply Finset.sum_le_sum
  intro R hR
  let A := U.filter (fun x => modulus x = R)
  have hVA : V R ⊆ A.image (represented R) := by
    intro w hw
    obtain ⟨hwR,x,hx,hP⟩ := h R hR w hw
    have hxR := realized_modulus hx
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨realized_grid (hI R hR) hx,hxR ▸ hR,hP⟩,hxR⟩,
      determines_residue hwR hx⟩
  have hcard : (V R).card ≤ A.card := (Finset.card_le_card hVA).trans Finset.card_image_le
  have hs :
      (∑ x ∈ A, W (modulus x)) = W R*A.card := by
    calc
      _ = ∑ _x ∈ A, W R := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  change W R * (V R).card ≤ ∑ x ∈ A, W (modulus x)
  rw [hs]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (hW R hR)

theorem of_witnessAt {R w : ℕ} (h : witnessAt R w) :
    ∃ x : Triple, realizes R w x := by
  obtain ⟨a,b,t,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨(a,b,t),h₁,h₂,h₃,h₄,h₅⟩

theorem compatible_mod {R w s z : ℕ} {x : Triple}
    (h : realizes R w x) (hs : s ∣ R) (hz : w ≡ z [MOD s]) :
    (x.1 : ZMod s)+(z:ZMod s)*x.2.2 = 0 ∧
      (4:ZMod s)*x.1*x.2.1*x.2.2=1 := by
  have hsR : (R : ZMod s) = 0 := by
    obtain ⟨k,rfl⟩ := hs
    simp
  have hwz : (w:ZMod s) = z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
  obtain ⟨_,_,_,hprod,hd⟩ := h
  obtain ⟨k,hk⟩ := hd
  have hp := congrArg (fun n : ℕ => (n:ZMod s)) hprod
  push_cast at hp
  rw [hsR,zero_add] at hp
  have hh := congrArg (fun n : ℤ => (n:ZMod s)) hk
  push_cast at hh
  rw [hsR,zero_mul,hwz,add_comm] at hh
  exact ⟨hh,hp.symm⟩

def dyadicIndex (a : ℕ) := Nat.log 2 a
def dyadicLo (i : ℕ) := 2^i
def dyadicBlock (i : ℕ) := Finset.Ico (dyadicLo i) (2*dyadicLo i)

theorem mem_dyadic {a : ℕ} (ha : 0 < a) : a ∈ dyadicBlock (dyadicIndex a) := by
  refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 ha.ne',?_⟩
  rw [show 2*dyadicLo (dyadicIndex a) = 2^(Nat.log 2 a).succ by simp [dyadicIndex,dyadicLo,pow_succ,mul_comm]]
  exact Nat.lt_pow_succ_log_self (by decide) a

theorem dyadic_index_bound {a B : ℕ} (ha : 0 < a) (h : a ≤ B) :
    dyadicIndex a ∈ Finset.range (Nat.log 2 B+1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_log_le_self 2 ha.ne').trans h)))

theorem dyadic_index_eq {a i : ℕ} (h : a ∈ dyadicBlock i) : dyadicIndex a = i := by
  have hh := Finset.mem_Ico.mp h
  unfold dyadicIndex
  apply Nat.log_eq_of_pow_le_of_lt_pow hh.1
  simpa [dyadicLo,pow_succ,mul_comm] using hh.2


def flipFirst : Triple ≃ Triple where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv x := by rcases x with ⟨a,b,t⟩; rfl
  right_inv x := by rcases x with ⟨a,b,t⟩; rfl

def rotateFirst : Triple ≃ Triple where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv x := by rcases x with ⟨a,b,t⟩; rfl
  right_inv x := by rcases x with ⟨a,b,t⟩; rfl

def rotateSecond : Triple ≃ Triple where
  toFun x := (x.2.2,x.1,x.2.1)
  invFun x := (x.2.1,x.2.2,x.1)
  left_inv x := by rcases x with ⟨a,b,t⟩; rfl
  right_inv x := by rcases x with ⟨a,b,t⟩; rfl

def orient : Fin 3 → (Triple ≃ Triple) :=
  ![rotateFirst,rotateSecond,Equiv.refl Triple]

def orientSmall (j : Fin 3 × Bool) : Triple ≃ Triple :=
  (orient j.1).trans (if j.2 then flipFirst else Equiv.refl Triple)

theorem orient_grid (j : Fin 3) (B : ℕ) (x : Triple) :
    x ∈ grid B ↔ orient j x ∈ grid B := by
  rcases x with ⟨a,b,t⟩
  fin_cases j <;> simp [orient,grid,rotateFirst,rotateSecond] <;> tauto

theorem orient_modulus (j : Fin 3) (x : Triple) : modulus (orient j x) = modulus x := by
  rcases x with ⟨a,b,t⟩
  fin_cases j <;> simp [orient,modulus,rotateFirst,rotateSecond] <;> ring

theorem orient_largest (x : Triple) :
    ∃ j : Fin 3, (orient j x).1 ≤ (orient j x).2.2 ∧
      (orient j x).2.1 ≤ (orient j x).2.2 := by
  rcases x with ⟨a,b,t⟩
  by_cases ha : b ≤ a ∧ t ≤ a
  · exact ⟨0,ha.2,ha.1⟩
  by_cases hb : a ≤ b ∧ t ≤ b
  · exact ⟨1,hb.2,hb.1⟩
  refine ⟨2,?_⟩
  change a ≤ t ∧ b ≤ t
  omega

def permute (j : Fin 3) (x n v : ℕ) : Triple :=
  (orient j).symm (x,n,v)

theorem permute_modulus (j : Fin 3) (x n v : ℕ) :
    modulus (permute j x n v) = 4*(x*n)*v-1 := by
  unfold permute
  rw [← orient_modulus j ((orient j).symm (x,n,v)),Equiv.apply_symm_apply]
  unfold modulus
  ring

def coherent (s z : ℕ) (x : Triple) : Prop :=
  (x.1:ZMod s)+(z:ZMod s)*x.2.2=0 ∧ (4:ZMod s)*x.1*x.2.1*x.2.2=1

theorem orientSmall_grid (j : Fin 3 × Bool) (B : ℕ) (x : Triple) :
    x ∈ grid B ↔ orientSmall j x ∈ grid B := by
  rcases j with ⟨i,_ | _⟩
  · exact orient_grid i B x
  · rw [orient_grid i B x]
    simp [orientSmall,flipFirst,grid]
    tauto

theorem orientSmall_modulus (j : Fin 3 × Bool) (x : Triple) :
    modulus (orientSmall j x) = modulus x := by
  rcases j with ⟨i,_ | _⟩
  · exact orient_modulus i x
  · rw [← orient_modulus i x]
    simp [orientSmall,flipFirst,modulus]
    ring

theorem orientSmall_largest {x : Triple} {T : ℕ}
    (h : x.1 ≤ T ∨ x.2.1 ≤ T ∨ x.2.2 ≤ T) :
    ∃ j : Fin 3 × Bool, let u := orientSmall j x
      u.1 ≤ T ∧ u.1 ≤ u.2.2 ∧ u.2.1 ≤ u.2.2 := by
  obtain ⟨i,hx,hy⟩ := orient_largest x
  have ho : (orient i x).1 ≤ T ∨ (orient i x).2.1 ≤ T ∨ (orient i x).2.2 ≤ T := by
    rcases x with ⟨a,b,t⟩
    fin_cases i <;> simp [orient,rotateFirst,rotateSecond] at * <;> tauto
  by_cases h₁ : (orient i x).1 ≤ T
  · exact ⟨(i,false),h₁,hx,hy⟩
  have h₂ : (orient i x).2.1 ≤ T := by omega
  exact ⟨(i,true),h₂,hy,hx⟩

/-- A finite family of coordinate reindexings covers a triple condition.
Each reindexing preserves the weight because it preserves the modulus. -/
theorem reindex_cover {J : Type} [Fintype J] {B : ℕ} (e : J → Triple ≃ Triple)
    (hgrid : ∀ j x, x ∈ grid B ↔ e j x ∈ grid B)
    (hmod : ∀ j x, modulus (e j x) = modulus x)
    (P : Triple → Prop) (Q : J → Triple → Prop) (W : ℕ → ℝ)
    (hW : ∀ R, 0 ≤ W R)
    (hcover : ∀ x ∈ grid B, P x → ∃ j, Q j (e j x)) :
    (∑ x ∈ (grid B).filter P, W (modulus x)) ≤
      ∑ j, ∑ x ∈ (grid B).filter (Q j), W (modulus x) := by
  classical
  simp_rw [Finset.sum_filter]
  calc
    _ ≤ ∑ x ∈ grid B, ∑ j, if Q j (e j x) then W (modulus x) else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hp : P x
      · obtain ⟨j,hj⟩ := hcover x hx hp
        rw [if_pos hp]
        have he : (if Q j (e j x) then W (modulus x) else 0) = W (modulus x) := if_pos hj
        exact he.symm.trans_le
          (Finset.single_le_sum (f := fun j => if Q j (e j x) then W (modulus x) else 0)
            (fun _ _ => by split <;> simp [hW]) (Finset.mem_univ j))
      · rw [if_neg hp]
        exact Finset.sum_nonneg fun _ _ => by split <;> simp [hW]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_equiv (e j) (hgrid j)
      intro x _
      rw [hmod]

/-- The dyadic decomposition is an exact finite partition before dropping
upper bounds on individual variables. -/
theorem partition_grid {B : ℕ} (P : Triple → Prop) (W : Triple → ℝ) :
    (∑ x ∈ (grid B).filter P, W x) =
      ∑ i ∈ grid (Nat.log 2 B+1),
        ∑ x ∈ (grid B).filter (fun x =>
          (dyadicIndex x.1+1,dyadicIndex x.2.1+1,dyadicIndex x.2.2+1)=i ∧ P x), W x := by
  classical
  let f (x : Triple) : Triple :=
    (dyadicIndex x.1+1,dyadicIndex x.2.1+1,dyadicIndex x.2.2+1)
  have hf : ∀ x ∈ (grid B).filter P, f x ∈ grid (Nat.log 2 B+1) := by
    intro x hx
    obtain ⟨ha,hb,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      |>.imp_right Finset.mem_product.mp
    have hi (a : ℕ) (ha : a ∈ Finset.Icc 1 B) :
        dyadicIndex a+1 ∈ Finset.Icc 1 (Nat.log 2 B+1) := by
      refine Finset.mem_Icc.mpr ⟨by omega,?_⟩
      exact Nat.succ_le_succ (Nat.log_mono_right (Finset.mem_Icc.mp ha).2)
    exact Finset.mem_product.mpr ⟨hi _ ha,Finset.mem_product.mpr ⟨hi _ hb,hi _ ht⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf W]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext x
  simp only [Finset.mem_filter,f]
  tauto

/-- Exceptional small-variable witnesses are bounded by six orientations and
one dyadic split of the largest variable. -/
theorem exceptional_overcount {B T : ℕ} (I : Finset ℕ) (hI : ∀ R ∈ I, R ≤ B)
    (V : ℕ → Finset ℕ) (W : ℕ → ℝ) (hW : ∀ R, 0 ≤ W R)
    (h : ∀ R ∈ I, ∀ w ∈ V R, w < R ∧ ∃ x : Triple, realizes R w x ∧
      (x.1 ≤ T ∨ x.2.1 ≤ T ∨ x.2.2 ≤ T)) :
    (∑ R ∈ I, W R*(V R).card) ≤
       6 * ∑ k ∈ Finset.range (Nat.log 2 B + 1), ∑ x ∈ Finset.Icc 1 T,
         ∑ z ∈ Finset.Icc 1 B, ∑ v ∈ (dyadicBlock k).filter
           (fun v => x ≤ v ∧ z ≤ v ∧ modulus (x,z,v) ∈ I), W (modulus (x,z,v)) := by
  classical
  let P (x : Triple) := modulus x ∈ I ∧ (x.1 ≤ T ∨ x.2.1 ≤ T ∨ x.2.2 ≤ T)
  let Q (x : Triple) := x.1 ≤ T ∧ x.1 ≤ x.2.2 ∧ x.2.1 ≤ x.2.2 ∧ modulus x ∈ I
  letI : DecidablePred Q := fun a => Classical.propDecidable (Q a)
  have hpre := weighted_overcount I hI V (fun x => x.1 ≤ T ∨ x.2.1 ≤ T ∨ x.2.2 ≤ T)
    W (fun R _ => hW R) h
  have hpre' : (∑ R ∈ I, W R*(V R).card) ≤
      ∑ x ∈ @Finset.filter _ P (fun a => Classical.propDecidable (P a)) (grid B), W (modulus x) := by
    convert hpre using 2
    ext x
    simp [P]
  refine hpre'.trans ?_
  have hor := reindex_cover orientSmall (fun j => orientSmall_grid j B)
    orientSmall_modulus P (fun _ => Q) W hW (by
      intro x _ hx
      obtain ⟨j,ht,hx',hz'⟩ := orientSmall_largest hx.2
      refine ⟨j,ht,hx',hz',?_⟩
      change modulus (orientSmall j x) ∈ I
      rw [orientSmall_modulus]
      exact hx.1)
  refine hor.trans ?_
  have hs (j : Fin 3 × Bool) :
      (∑ x ∈ (grid B).filter Q, W (modulus x)) ≤
        ∑ k ∈ Finset.range (Nat.log 2 B + 1), ∑ x ∈ Finset.Icc 1 T,
          ∑ z ∈ Finset.Icc 1 B, ∑ v ∈ (dyadicBlock k).filter
            (fun v => x ≤ v ∧ z ≤ v ∧ modulus (x,z,v) ∈ I), W (modulus (x,z,v)) := by
    have hmap : ∀ x ∈ (grid B).filter Q, dyadicIndex x.2.2 ∈ Finset.range (Nat.log 2 B + 1) := by
      intro x hx
      have h := Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2
      exact dyadic_index_bound (by omega) h.2
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun x => W (modulus x))]
    apply Finset.sum_le_sum
    intro k hk
    let V := (Finset.Icc 1 T ×ˢ (Finset.Icc 1 B ×ˢ dyadicBlock k)).filter
      (fun u : Triple => u.1 ≤ u.2.2 ∧ u.2.1 ≤ u.2.2 ∧ modulus u ∈ I)
    have hsub : ((grid B).filter Q).filter (fun x => dyadicIndex x.2.2 = k) ⊆ V := by
      intro x h
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp h
      obtain ⟨hG,hQ⟩ := Finset.mem_filter.mp hh
      obtain ⟨h1,h2,h3⟩ := (Finset.mem_product.mp hG).imp_right Finset.mem_product.mp
      have h3p := (Finset.mem_Icc.mp h3).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1,hQ.1⟩,
          Finset.mem_product.mpr ⟨h2,he ▸ mem_dyadic (by omega)⟩⟩, hQ.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hW _)).trans_eq ?_
    unfold V
    simp only [Finset.sum_filter,Finset.sum_product]
  exact (Finset.sum_le_sum (fun j _ => hs j)).trans_eq (by simp [nsmul_eq_mul,Fintype.card_prod])


theorem partition_major {B : ℕ} (P : Triple → Prop) (W : Triple → ℝ)
    (hW : ∀ x, 0 ≤ W x) :
    (∑ x ∈ (grid B).filter P, W x) ≤
      ∑ i ∈ Finset.range (Nat.log 2 B+1), ∑ j ∈ Finset.range (Nat.log 2 B+1),
        ∑ k ∈ Finset.range (Nat.log 2 B+1), ∑ x ∈ dyadicBlock i, ∑ n ∈ dyadicBlock j,
          ∑ v ∈ (dyadicBlock k).filter (fun v => P (x,n,v)), W (x,n,v) := by
  classical
  let D := Finset.range (Nat.log 2 B+1)
  let f (x : Triple) : Triple := (dyadicIndex x.1,dyadicIndex x.2.1,dyadicIndex x.2.2)
  let U := (grid B).filter P
  have hU : ∀ x ∈ U, f x ∈ D ×ˢ (D ×ˢ D) := by
    intro x hx
    have hxG : x ∈ grid B := (Finset.mem_filter.mp hx).1
    obtain ⟨ha,hb,ht⟩ := (Finset.mem_product.mp hxG).imp_right Finset.mem_product.mp
    have hi (q : ℕ) (hq : q ∈ Finset.Icc 1 B) : dyadicIndex q ∈ D :=
      dyadic_index_bound ((Finset.mem_Icc.mp hq).1) (Finset.mem_Icc.mp hq).2
    exact Finset.mem_product.mpr ⟨hi _ ha, Finset.mem_product.mpr ⟨hi _ hb,hi _ ht⟩⟩
  have hs (z : Triple) :
      (∑ x ∈ U.filter (fun x => f x = z), W x) ≤
        ∑ x ∈ dyadicBlock z.1, ∑ n ∈ dyadicBlock z.2.1,
          ∑ v ∈ (dyadicBlock z.2.2).filter (fun v => P (x,n,v)), W (x,n,v) := by
    let A := (dyadicBlock z.1 ×ˢ (dyadicBlock z.2.1 ×ˢ dyadicBlock z.2.2)).filter P
    have hsub : U.filter (fun x => f x = z) ⊆ A := by
      intro x hx
      obtain ⟨hP,he⟩ := Finset.mem_filter.mp hx
      obtain ⟨hG,hP⟩ := Finset.mem_filter.mp hP
      obtain ⟨ha,hb,ht⟩ := (Finset.mem_product.mp hG).imp_right Finset.mem_product.mp
      refine Finset.mem_filter.mpr ⟨?_,hP⟩
      refine Finset.mem_product.mpr ⟨?_,Finset.mem_product.mpr ⟨?_,?_⟩⟩
      · rw [← congrArg Prod.fst he]; exact mem_dyadic (Finset.mem_Icc.mp ha).1
      · rw [← congrArg (fun v : Triple => v.2.1) he]; exact mem_dyadic (Finset.mem_Icc.mp hb).1
      · rw [← congrArg (fun v : Triple => v.2.2) he]; exact mem_dyadic (Finset.mem_Icc.mp ht).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hW x)).trans_eq ?_
    unfold A
    simp only [Finset.sum_filter,Finset.sum_product]
  change ∑ x ∈ U, W x ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hU W]
  have ht := Finset.sum_le_sum (s := D ×ˢ (D ×ˢ D)) (fun z _ => hs z)
  simpa [Finset.sum_product,D] using ht

/-- Three actual orientations suffice for the regular congruences. The
orientation is retained because it decides which congruence fixes the
second small variable once the first is specified. -/
theorem regular_overcount {B T s z : ℕ} (I : Finset ℕ) (hI : ∀ R ∈ I, R ≤ B)
    (V : ℕ → Finset ℕ) (W : ℕ → ℝ) (hW : ∀ R, 0 ≤ W R)
    (h : ∀ R ∈ I, ∀ w ∈ V R, w < R ∧ ∃ t : Triple, realizes R w t ∧
      T<t.1 ∧ T<t.2.1 ∧ T<t.2.2 ∧ coherent s z t) :
    (∑ R ∈ I, W R*(V R).card) ≤
       ∑ j : Fin 3, ∑ i ∈ Finset.range (Nat.log 2 B+1), ∑ k ∈ Finset.range (Nat.log 2 B+1),
        ∑ l ∈ Finset.range (Nat.log 2 B+1), ∑ x ∈ dyadicBlock i, ∑ n ∈ dyadicBlock k,
          ∑ v ∈ (dyadicBlock l).filter (fun v => x ≤ v ∧ n ≤ v ∧ T < n ∧ v ≤ B ∧
            4*(x*n)*v-1 ∈ I ∧ coherent s z (permute j x n v)), W (4*(x*n)*v-1) := by
  classical
  let P (u : Triple) := T<u.1 ∧ T<u.2.1 ∧ T<u.2.2 ∧ coherent s z u
  let Q (j : Fin 3) (u : Triple) :=
    u.1 ≤ u.2.2 ∧ u.2.1 ≤ u.2.2 ∧ T < u.2.1 ∧ u.2.2 ≤ B ∧
      4*(u.1*u.2.1)*u.2.2-1 ∈ I ∧ coherent s z (permute j u.1 u.2.1 u.2.2)
  have hp : ∀ R ∈ I, ∀ w ∈ V R, w<R ∧ ∃ u, realizes R w u ∧ P u := h
  have hpre := weighted_overcount I hI V P W (fun R _ => hW R) hp
  let P' (u : Triple) := modulus u ∈ I ∧ P u
  have hor := reindex_cover orient (fun j => orient_grid j B) orient_modulus
    P' Q W hW (by
      intro u hG hP
      obtain ⟨j,hx,hn⟩ := orient_largest u
      have hN : T < (orient j u).2.1 := by
        rcases u with ⟨a,b,t⟩
        fin_cases j <;> simp [orient,rotateFirst,rotateSecond] <;> first | exact hP.2.1 | exact hP.2.2.1 | exact hP.2.2.2.1
      have hv := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_product.mp ((orient_grid j B u).mp hG)).2).2).2
      refine ⟨j,hx,hn,hN,hv,?_,?_⟩
      · have hh : 4*((orient j u).1*(orient j u).2.1)*(orient j u).2.2-1 =
            modulus (orient j u) := by unfold modulus; ring
        rw [hh,orient_modulus]
        exact hP.1
      · change coherent s z ((orient j).symm (orient j u))
        rw [Equiv.symm_apply_apply]
        exact hP.2.2.2.2)
  have hpre' : (∑ R ∈ I, W R*(V R).card) ≤
      ∑ x ∈ @Finset.filter _ P' (fun x => Classical.propDecidable (P' x)) (grid B), W (modulus x) := by
    convert hpre using 2
    ext x; simp [P']
  refine hpre'.trans (hor.trans ?_)
  apply Finset.sum_le_sum
  intro j _
  have hh := partition_major (B := B) (Q j) (fun u => W (modulus u)) (fun _ => hW _)
  refine hh.trans_eq ?_
  simp only [Finset.sum_filter,Q,modulus,Prod.fst,Prod.snd,mul_assoc]

#print axioms partition_major
#print axioms regular_overcount
#print axioms reindex_cover
#print axioms partition_grid
#print axioms exceptional_overcount
#print axioms weighted_overcount
#print axioms compatible_mod
#print axioms mem_dyadic
#print axioms dyadic_index_bound
#print axioms dyadic_index_eq
end
end QuarterBarrier.Manuscript.LowerCRT.WitnessBoxes
