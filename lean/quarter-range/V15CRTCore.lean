import V10ExactModel
import ESCDepthCRTCounting
import CRTNoncover.ProductIndependence

/-! Finite CRT identities for the realization, independent of the
    analytic estimates. -/
namespace PrimeAvoidanceV11.CRTCore
open scoped BigOperators
open V10ExactModel WeightedCRT ESCDepthCRTCounting PrimeCongruenceAvoidanceV8
open CRTNoncover
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A finite set of compatible residues, before reducing to the free part. -/
def compatibleAt (W : Family) (R s z : ℕ) : Finset (ZMod R) :=
  (W R).filter (fun a => a.val % s = z % s)

/-- The projection can be counted even for a family containing nonunits. -/
def projected (W : Family) (R s r z : ℕ) : Finset ℕ :=
  (compatibleAt W R s z).image (fun a => a.val % r)

/-- Exact event equivalence, including the case r=1. -/
theorem event_iff {B : ℕ} (g : Model B) (W : Family) (R s r : ℕ)
    (hR : 0 < R) (hsr : s*r = R) (hco : s.Coprime r)
    (hs : s ∣ g.M) (hr : r ∣ g.N) (x : (ZMod g.N)ˣ) :
    ((g.representative x : ℕ) : ZMod R) ∈ W R ↔
      (x : ZMod g.N).val % r ∈ projected W R s r g.r := by
  classical
  letI : NeZero R := ⟨hR.ne'⟩
  have hfixed : g.representative x % s = g.r % s := by
    rw [← Nat.mod_mod_of_dvd (g.representative x) hs, g.representative_fixed]
  have hfree : g.representative x % r = (x : ZMod g.N).val % r := by
    rw [← Nat.mod_mod_of_dvd (g.representative x) hr, g.representative_free]
  constructor
  · intro hx
    let a : ZMod R := g.representative x
    have ha : a.val = g.representative x % R := ZMod.val_natCast _ _
    have hsR : s ∣ R := ⟨r,hsr.symm⟩
    have hrR : r ∣ R := ⟨s,by rw [mul_comm,hsr]⟩
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨hx,?_⟩,?_⟩
    · rw [ha,Nat.mod_mod_of_dvd _ hsR,hfixed]
    · rw [ha,Nat.mod_mod_of_dvd _ hrR,hfree]
  · intro hx
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
    have ha' := Finset.mem_filter.mp ha
    have h1 : g.representative x ≡ a.val [MOD s] := hfixed.trans ha'.2.symm
    have h2 : g.representative x ≡ a.val [MOD r] := hfree.trans he.symm
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1,h2⟩
    rw [hsr] at hm
    have heq := (ZMod.natCast_eq_natCast_iff _ _ _).2 hm
    rw [ZMod.natCast_zmod_val] at heq
    simpa only [heq] using ha'.1

/-- Event mass on free units is at most the number of compatible residues
    divided by phi(r). We deliberately use ≤: no need to prove every
    compatible class is a unit. This suffices for the V11 inflation field. -/
theorem event_mass_le {B : ℕ} (g : Model B) (W : Family) (R s r : ℕ)
    (hR : 0 < R) (hr0 : 0 < r) (hsr : s*r = R) (hco : s.Coprime r)
    (hs : s ∣ g.M) (hr : r ∣ g.N) :
    eventMass (fun x : (ZMod g.N)ˣ => (g.representative x : ZMod R) ∈ W R) ≤
      ((compatibleAt W R s g.r).card:ℝ)/(r.totient:ℝ) := by
  classical
  let P : ℕ → Prop := fun a => a ∈ projected W R s r g.r
  have hN : 0 < g.N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hproj := reduced_uniform_projection g.N r hN hr0 hr P
  have hcard : ((reducedRange r).filter P).card ≤ (compatibleAt W R s g.r).card := by
    calc
      _ ≤ (projected W R s r g.r).card := by
        apply Finset.card_le_card
        intro a ha
        exact (Finset.mem_filter.mp ha).2
      _ ≤ _ := Finset.card_image_le
  have he : eventFinset (fun x : (ZMod g.N)ˣ => (g.representative x : ZMod R) ∈ W R) =
      (Finset.univ : Finset (ZMod g.N)ˣ).filter (fun x : (ZMod g.N)ˣ => P ((x : ZMod g.N).val % r)) := by
    ext x
    simp only [mem_eventFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact event_iff g W R s r hR hsr hco hs hr x
  unfold eventMass CRTNoncover.uniformMass
  rw [he,ZMod.card_units_eq_totient]
  have hu := units_card_val g.N (fun x => P (x % r))
  have hu' : (((Finset.univ : Finset (ZMod g.N)ˣ).filter
      (fun x : (ZMod g.N)ˣ => P ((x : ZMod g.N).val % r))).card) =
      ((reducedRange g.N).filter (fun x => P (x % r))).card := by
    convert hu using 1 <;> congr 1 <;> ext z <;> simp only [Finset.mem_filter]
  rw [hu']
  calc
    _ = (((reducedRange r).filter P).card : ℝ) / (r.totient : ℝ) := by
      convert hproj using 3 <;> congr 1 <;> ext z <;> simp only [Finset.mem_filter]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Any finite bijection preserves event mass. -/
theorem mass_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (E : X ≃ Y) (P : X → Prop) :
    eventMass (fun y => P (E.symm y)) = eventMass P := by
  classical
  have he : (eventFinset P).map E.toEmbedding = eventFinset (fun y => P (E.symm y)) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      simpa only [mem_eventFinset,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hx
    · intro hy
      apply Finset.mem_map.mpr
      refine ⟨E.symm y,?_,E.apply_symm_apply y⟩
      simpa only [mem_eventFinset] using hy
  unfold eventMass CRTNoncover.uniformMass
  rw [← he,Finset.card_map,Fintype.card_congr E]

/-- Total number of local units equals the number of global units. -/
theorem totient_prod_pairwise {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d i).Coprime (d j)) :
    (∏ i ∈ S,d i).totient = ∏ i ∈ S,(d i).totient := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have hc : (d i).Coprime (∏ j ∈ S,d j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun he => hi (he ▸ hj))
    rw [Nat.totient_mul hc,ih (fun j hj k hk hn =>
      h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hn)]

variable {B : ℕ}

def block (g : Model B) (i : Fin g.n) : ℕ := g.q i ^ g.e i

instance block_neZero (g : Model B) (i : Fin g.n) : NeZero (block g i) :=
  ⟨pow_ne_zero _ (g.hq i).ne_zero⟩

theorem block_dvd (g : Model B) (i : Fin g.n) : block g i ∣ g.N := by
  unfold block V10ExactModel.Model.N dyadicModulus
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem block_coprime (g : Model B) (i j : Fin g.n) (hij : i ≠ j) :
    (block g i).Coprime (block g j) :=
  Nat.coprime_pow_primes _ _ (g.hq i) (g.hq j) (fun h => hij (g.hi h))

def blockReduce (g : Model B) (x : (ZMod g.N)ˣ) (i : Fin g.n) : (ZMod (block g i))ˣ :=
  ZMod.unitsMap (block_dvd g i) x

theorem blockReduce_val (g : Model B) (x : (ZMod g.N)ˣ) (i : Fin g.n) :
    ((blockReduce g x i : (ZMod (block g i))ˣ) : ZMod (block g i)).val =
      (x : ZMod g.N).val % block g i := by
  unfold blockReduce
  rw [ZMod.unitsMap_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val (x : ZMod g.N)]
  rw [ZMod.cast_natCast (block_dvd g i), ZMod.val_natCast]

theorem blockReduce_injective (g : Model B) : Function.Injective (blockReduce g) := by
  intro x y h
  apply Units.ext
  apply ZMod.val_injective g.N
  have hc : (x : ZMod g.N).val ≡ (y : ZMod g.N).val [MOD g.N] := by
    apply WeightedCRT.crt_unique (Finset.univ : Finset (Fin g.n)) (block g)
    · intro i _ j _ hij
      exact block_coprime g i j hij
    · intro i _
      have hi := congrArg (fun u : (ZMod (block g i))ˣ => (u : ZMod (block g i)).val)
        (congrFun h i)
      rw [blockReduce_val,blockReduce_val] at hi
      exact hi
  exact hc.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _)

/-- The concrete CRT map (not an arbitrary cardinality bijection) is
    surjective because its source and target have equal finite cardinality. -/
def blockEquiv (g : Model B) : (ZMod g.N)ˣ ≃ (∀ i : Fin g.n, (ZMod (block g i))ˣ) := by
  classical
  have hcard : Fintype.card (ZMod g.N)ˣ = Fintype.card (∀ i : Fin g.n, (ZMod (block g i))ˣ) := by
    rw [ZMod.card_units_eq_totient,Fintype.card_pi]
    simp_rw [ZMod.card_units_eq_totient]
    exact totient_prod_pairwise Finset.univ (block g) (fun i _ j _ hij => block_coprime g i j hij)
  let E := Fintype.equivOfCardEq hcard
  have hi : Function.Injective (fun x => E.symm (blockReduce g x)) :=
    E.symm.injective.comp (blockReduce_injective g)
  have hs := Finite.surjective_of_injective hi
  apply Equiv.ofBijective (blockReduce g)
  refine ⟨blockReduce_injective g,?_⟩
  intro y
  obtain ⟨x,hx⟩ := hs (E.symm y)
  exact ⟨x,E.symm.injective hx⟩

/-- Standardize all local alphabets to Fin (alphabet+1), as FixingData expects. -/
def alphabet (g : Model B) (i : Fin g.n) : ℕ := (block g i).totient-1

def localFinEquiv (g : Model B) (i : Fin g.n) : (ZMod (block g i))ˣ ≃ Fin (alphabet g i+1) := by
  apply Fintype.equivFinOfCardEq
  rw [ZMod.card_units_eq_totient]
  have hp : 0 < (block g i).totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  unfold alphabet; omega

def finDecode (g : Model B) : (ZMod g.N)ˣ ≃ (∀ i : Fin g.n, Fin (alphabet g i+1)) :=
  (blockEquiv g).trans (Equiv.piCongrRight (localFinEquiv g))

/-- Locality at a free modulus r, allowing partial powers of each prime. -/
theorem free_modEq_of_block_agree (g : Model B) (r : ℕ) (hr : r ≠ 0)
    (hpow : ∀ p ∈ r.primeFactors, ∃ i : Fin g.n,
      g.q i = p ∧ p^r.factorization p ∣ block g i)
    (x y : (ZMod g.N)ˣ)
    (hxy : ∀ i : Fin g.n, g.q i ∈ r.primeFactors → finDecode g x i = finDecode g y i) :
    (x : ZMod g.N).val ≡ (y : ZMod g.N).val [MOD r] := by
  have h := WeightedCRT.crt_unique r.primeFactors (fun p => p^r.factorization p)
    (x : ZMod g.N).val (y : ZMod g.N).val
    (fun p hp q hq hn => Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hn)
    (fun p hp => by
      obtain ⟨i,hi,hd⟩ := hpow p hp
      have hfin := hxy i (hi.symm ▸ hp)
      have hloc : blockReduce g x i = blockReduce g y i := (localFinEquiv g i).injective hfin
      have hval := congrArg (fun u : (ZMod (block g i))ˣ => (u : ZMod (block g i)).val) hloc
      rw [blockReduce_val,blockReduce_val] at hval
      exact (show (x : ZMod g.N).val ≡ (y : ZMod g.N).val [MOD block g i] from hval).of_dvd hd)
  rwa [← Nat.prod_factorization_eq_prod_primeFactors,Nat.prod_factorization_pow_eq_self hr] at h

end
end PrimeAvoidanceV11.CRTCore
