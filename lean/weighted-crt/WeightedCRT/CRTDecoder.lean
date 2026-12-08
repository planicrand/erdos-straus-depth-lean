import WeightedCRT.DyadicLayout
import WeightedCRT.DirichletSupport

/-! A concrete decoder from units modulo N. The endpoint product is a cost,
not necessarily a divisor of N. Its gcd with N is a legitimate quotient. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First blocks are restricted to units; later blocks are unrestricted. -/
def DigitLayout.Alphabet (D : DigitLayout ι) (i : ι) :=
  {d : Fin (D.q i ^ (D.hi i - D.lo i)) // D.lo i = 0 → d.val % D.q i ≠ 0}

instance (D : DigitLayout ι) (i : ι) : Fintype (D.Alphabet i) := by
  unfold DigitLayout.Alphabet
  infer_instance

instance (D : DigitLayout ι) (i : ι) : DecidableEq (D.Alphabet i) := by
  unfold DigitLayout.Alphabet
  infer_instance

instance (D : DigitLayout ι) (i : ι) : Nonempty (D.Alphabet i) := by
  have hq := (D.prime i).one_lt
  have hpow : D.q i ≤ D.q i ^ (D.hi i - D.lo i) := by
    simpa using Nat.pow_le_pow_right (D.prime i).pos (show 1 ≤ D.hi i - D.lo i by have := D.lt i; omega)
  refine ⟨⟨⟨1, hq.trans_le hpow⟩, ?_⟩⟩
  intro _
  change 1 % D.q i ≠ 0
  rw [Nat.mod_eq_of_lt hq]
  decide

theorem DigitLayout.alphabet_card_le (D : DigitLayout ι) (i : ι) :
    Fintype.card (D.Alphabet i) ≤ D.q i ^ (D.hi i - D.lo i) := by
  classical
  simpa using Fintype.card_le_of_injective (fun x : D.Alphabet i => x.val) Subtype.val_injective

/-- All the endpoints used by the layout divide the ambient modulus. -/
def DigitLayout.Fits (D : DigitLayout ι) (N : ℕ) : Prop :=
  ∀ i, D.q i ^ D.hi i ∣ N

def DigitLayout.quotient (D : DigitLayout ι) (N : ℕ) (S : Finset ι) : ℕ :=
  Nat.gcd N (D.budget S)

theorem DigitLayout.quotient_dvd (D : DigitLayout ι) (N : ℕ) (S : Finset ι) :
    D.quotient N S ∣ N := Nat.gcd_dvd_left _ _

theorem DigitLayout.endpoint_dvd_quotient (D : DigitLayout ι) {N : ℕ}
    (hfit : D.Fits N) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    D.q i ^ D.hi i ∣ D.quotient N S :=
  Nat.dvd_gcd (hfit i) (Finset.dvd_prod_of_mem _ hi)

theorem DigitLayout.quotient_log_le (D : DigitLayout ι) (N : ℕ) (S : Finset ι) :
    Real.log (D.quotient N S : ℝ) ≤ ∑ i ∈ S, D.weight i := by
  have hb := D.budget_pos S
  have hq : 0 < D.quotient N S := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd : D.quotient N S ∣ D.budget S := Nat.gcd_dvd_right _ _
    rw [hz] at hd
    exact hb.ne' (Nat.eq_zero_of_zero_dvd hd)
  rw [← D.budget_log S]
  apply Real.log_le_log (by exact_mod_cast hq)
  exact_mod_cast Nat.le_of_dvd hb (Nat.gcd_dvd_right N (D.budget S))

/-- Actual digits of a unit, not an abstract decoding hypothesis. -/
def DigitLayout.decode (D : DigitLayout ι) {N : ℕ} (hfit : D.Fits N)
    (x : (ZMod N)ˣ) (i : ι) : D.Alphabet i := by
  let v := (x : ZMod N).val
  refine ⟨⟨digitBlock (D.q i) (D.lo i) (D.hi i) v,
    digitBlock_lt _ _ _ _ (D.prime i).pos⟩, ?_⟩
  intro hlo
  change digitBlock (D.q i) (D.lo i) (D.hi i) v % D.q i ≠ 0
  have hhi : 1 ≤ D.hi i := by have := D.lt i; omega
  have hd : D.q i ∣ D.q i ^ D.hi i := by simpa using pow_dvd_pow (D.q i) hhi
  have hcop : v.Coprime N := ZMod.val_coe_unit_coprime x
  have hqn : D.q i ∣ N := hd.trans (hfit i)
  have hv : ¬ D.q i ∣ v := by
    intro h
    have hh : D.q i ∣ Nat.gcd v N := Nat.dvd_gcd h hqn
    rw [hcop.gcd_eq_one] at hh
    exact (D.prime i).not_dvd_one hh
  simp only [digitBlock, hlo, pow_zero, Nat.div_one, Nat.sub_zero]
  rw [Nat.mod_mod_of_dvd _ hd]
  exact fun hz => hv (Nat.dvd_of_mod_eq_zero hz)

theorem unitsMap_val_mod {N m : ℕ} [NeZero N] (hm : m ∣ N) (x : (ZMod N)ˣ) :
    ((ZMod.unitsMap hm x : (ZMod m)ˣ) : ZMod m).val = (x : ZMod N).val % m := by
  rw [ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.val_natCast]

theorem digitBlock_eq_of_mod_eq (q lo hi x y : ℕ) (hle : lo ≤ hi)
    (h : x % q^hi = y % q^hi) : digitBlock q lo hi x = digitBlock q lo hi y := by
  have he : q^hi = q^lo * q^(hi-lo) := by rw [← pow_add, show lo+(hi-lo)=hi by omega]
  have aux (n : ℕ) : (n % q^hi) / q^lo = digitBlock q lo hi n := by
    simp only [he, Nat.mod_mul_right_div_self, digitBlock]
  rw [← aux x, ← aux y, h]

/-- Reduction to the support quotient determines every active digit. -/
theorem DigitLayout.decode_local (D : DigitLayout ι) {N : ℕ} [NeZero N]
    (hfit : D.Fits N) (S : Finset ι) (x y : (ZMod N)ˣ)
    (hxy : ZMod.unitsMap (D.quotient_dvd N S) x = ZMod.unitsMap (D.quotient_dvd N S) y)
    (i : ι) (hi : i ∈ S) : D.decode hfit x i = D.decode hfit y i := by
  have h := congrArg (fun z : (ZMod (D.quotient N S))ˣ => (z : ZMod (D.quotient N S)).val) hxy
  rw [unitsMap_val_mod, unitsMap_val_mod] at h
  have hd := D.endpoint_dvd_quotient hfit hi
  have hm : (x : ZMod N).val % D.q i ^ D.hi i = (y : ZMod N).val % D.q i ^ D.hi i := by
    rw [← Nat.mod_mod_of_dvd (x : ZMod N).val hd, ← Nat.mod_mod_of_dvd (y : ZMod N).val hd, h]
  apply Subtype.ext
  apply Fin.ext
  exact digitBlock_eq_of_mod_eq _ _ _ _ _ (D.lt i).le hm

/-- No external congruence-locality or quotient-size hypotheses remain. -/
theorem DigitLayout.decoded_dirichlet_support (D : DigitLayout ι) {N : ℕ} [NeZero N]
    (hfit : D.Fits N) (d : ℝ) (f : (∀ i, D.Alphabet i) → ℝ)
    (hf : f ∈ supportSpace D.weight d) (χ : DirichletCharacter ℂ N)
    (hlarge : d < Real.log (χ.conductor : ℝ)) :
    charSum (fun x => (f (D.decode hfit x) : ℂ)) (unitCharacter χ) = 0 :=
  weighted_dirichlet_support (D.decode hfit) D.weight d f hf (D.quotient N)
    (D.quotient_dvd N) (D.quotient_log_le N) (D.decode_local hfit) χ hlarge

end
end WeightedCRT
