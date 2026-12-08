import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace ESCMoment

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (M : ℕ) (d : J → ℕ)
def modulus : ℕ := M * ∏ j, d j

omit [DecidableEq J] in
theorem modulus_pos (hM : 0 < M) (hd : ∀ i, 0 < d i) : 0 < modulus M d :=
  Nat.mul_pos hM (Finset.prod_pos fun i _ => hd i)

variable (hbase : ∀ i, M.Coprime (d i))
variable (hpair : Pairwise (fun i j => (d i).Coprime (d j)))

def crt : ZMod (modulus M d) ≃+* ZMod M × (∀ i, ZMod (d i)) :=
  (ZMod.chineseRemainder (Nat.coprime_fintype_prod_right_iff.mpr hbase)).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.prodEquivPi d hpair))

abbrev UnitsTuple := ∀ i, (ZMod (d i))ˣ

def residue (a : ℕ) (r : UnitsTuple d) : ℕ :=
  ((crt M d hbase hpair).symm ((a:ZMod M), fun i => (r i : ZMod (d i)))).val

omit [DecidableEq J] in
theorem residue_lt [NeZero (modulus M d)] (a : ℕ) (r : UnitsTuple d) :
    residue M d hbase hpair a r < modulus M d := ZMod.val_lt _

omit [DecidableEq J] in
theorem residue_coprime [NeZero (modulus M d)] (a : ℕ) (ha : a.Coprime M)
    (r : UnitsTuple d) : (residue M d hbase hpair a r).Coprime (modulus M d) := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  unfold residue
  rw [ZMod.natCast_zmod_val]
  apply IsUnit.map
  exact (Prod.isUnit_iff.mpr ⟨(ZMod.isUnit_iff_coprime _ _).mpr ha,
    (MulEquiv.piUnits.symm r).isUnit⟩)

omit [DecidableEq J] in
theorem residue_inj [NeZero (modulus M d)] (a : ℕ) :
    Function.Injective (residue M d hbase hpair a) := by
  intro r s h
  unfold residue at h
  have h' := congrArg (fun n : ℕ => (n : ZMod (modulus M d))) h
  simp only [ZMod.natCast_zmod_val] at h'
  have hh := congrArg (crt M d hbase hpair) h'
  simp only [RingEquiv.apply_symm_apply, Prod.mk.injEq, true_and] at hh
  funext i
  exact Units.ext (congrFun hh i)

omit [DecidableEq J] in
theorem residue_projection [NeZero (modulus M d)] (a : ℕ) (r : UnitsTuple d) :
    crt M d hbase hpair (residue M d hbase hpair a r : ℕ) =
      ((a : ZMod M),fun i => (r i : ZMod (d i))) := by
  unfold residue
  rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]

omit [DecidableEq J] in
theorem residue_spec [NeZero (modulus M d)] (a : ℕ) (r : UnitsTuple d) (p : ℕ) :
    p % modulus M d = residue M d hbase hpair a r ↔
    ((p:ZMod M) = (a:ZMod M) ∧ ∀ i, (p:ZMod (d i)) = (r i : ZMod (d i))) := by
  have hp : crt M d hbase hpair (p : ZMod (modulus M d)) =
      ((p : ZMod M), fun i => (p : ZMod (d i))) := by
    rw [map_natCast]
    rfl
  constructor
  · intro h
    have hh : (p : ZMod (modulus M d)) =
        (residue M d hbase hpair a r : ZMod (modulus M d)) := by
      rw [← ZMod.natCast_zmod_val (p : ZMod (modulus M d)), ZMod.val_natCast, h]
    have hc := congrArg (crt M d hbase hpair) hh
    rw [hp, residue_projection] at hc
    exact ⟨congrArg Prod.fst hc, fun i => congrFun (congrArg Prod.snd hc) i⟩
  · rintro ⟨ha,hr⟩
    have hc : crt M d hbase hpair (p : ZMod (modulus M d)) =
        crt M d hbase hpair (residue M d hbase hpair a r : ZMod (modulus M d)) := by
      rw [hp, residue_projection, ha]
      exact congrArg (Prod.mk (a:ZMod M)) (funext hr)
    have hh := congrArg ZMod.val ((crt M d hbase hpair).injective hc)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (residue_lt M d hbase hpair a r)] using hh

def unitsEquiv : (ZMod (modulus M d))ˣ ≃* (ZMod M)ˣ × UnitsTuple d :=
  (Units.mapEquiv (crt M d hbase hpair).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.piUnits))

include hbase hpair in
theorem totient_modulus [NeZero M] [NeZero (modulus M d)] [∀ i, NeZero (d i)] :
    (modulus M d).totient = M.totient * ∏ i, (d i).totient := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_pi, ZMod.card_units_eq_totient] using
    Fintype.card_congr (unitsEquiv M d hbase hpair).toEquiv

omit [DecidableEq J] in
theorem modulus_le (B k : ℕ) (hB : 1 ≤ B) (hd : ∀ i, d i ≤ B)
    (hk : Fintype.card J ≤ k) : modulus M d ≤ M*B^k := by
  unfold modulus
  apply Nat.mul_le_mul_left
  exact ((Finset.prod_le_prod fun i _ => hd i).trans_eq (by simp)).trans
    (Nat.pow_le_pow_right (by omega) hk)

#print axioms residue_spec
#print axioms totient_modulus
end ESCMoment
