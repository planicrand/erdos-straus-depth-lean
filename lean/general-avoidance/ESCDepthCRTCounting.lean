import ESCDepthFiniteLLL
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-! Restricted CRT counting, separated from the sieve. -/
namespace ESCDepthCRTCounting
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Cartesian product of two sets of allowed residues, represented modulo m*n. -/
def pair (m n : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Finset.range (m*n)).filter (fun a => a % m ∈ S ∧ a % n ∈ T)

@[simp] theorem mem_pair (m n : ℕ) (S T : Finset ℕ) (a : ℕ) :
    a ∈ pair m n S T ↔ a < m*n ∧ a % m ∈ S ∧ a % n ∈ T := by
  simp [pair]

-- The finite bijection used in the verified endpoint source (crtPair_card),
-- generalized here under a public name so it can be used in the new sieve.
theorem pair_card (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.Coprime m n) (S T : Finset ℕ)
    (hS : ∀ a ∈ S, a < m) (hT : ∀ b ∈ T, b < n) :
    (pair m n S T).card = S.card * T.card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a % m, a % n))
  · intro a ha
    have h := (mem_pair m n S T a).mp ha
    exact Finset.mem_product.mpr ⟨h.2.1,h.2.2⟩
  · intro a ha b hb heq
    have h1 : a ≡ b [MOD m] := congrArg Prod.fst heq
    have h2 : a ≡ b [MOD n] := congrArg Prod.snd heq
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1,h2⟩
    exact h.eq_of_lt_of_lt ((mem_pair m n S T a).mp ha).1
      ((mem_pair m n S T b).mp hb).1
  · rintro ⟨a,b⟩ hab
    have hab' := Finset.mem_product.mp hab
    let c := Nat.chineseRemainder hco a b
    have h1 : (c:ℕ)%m=a := (show (c:ℕ)%m=a%m from c.property.1).trans
      (Nat.mod_eq_of_lt (hS a hab'.1))
    have h2 : (c:ℕ)%n=b := (show (c:ℕ)%n=b%n from c.property.2).trans
      (Nat.mod_eq_of_lt (hT b hab'.2))
    have hc : (c:ℕ)<m*n := Nat.chineseRemainder_lt_mul hco a b hm.ne' hn.ne'
    refine ⟨c,(mem_pair m n S T c).mpr ⟨hc,?_,?_⟩,Prod.ext h1 h2⟩
    · simpa only [h1] using hab'.1
    · simpa only [h2] using hab'.2

/-- Joint independence of any two restrictions on disjoint CRT blocks.
    S' and T' can themselves be arbitrary intersections of events. -/
theorem pair_mass_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.Coprime m n) (S T S' T' : Finset ℕ)
    (hS : ∀ a ∈ S, a < m) (hT : ∀ b ∈ T, b < n)
    (hSS : S' ⊆ S) (hTT : T' ⊆ T)
    (hSn : S.Nonempty) (hTn : T.Nonempty) :
    ESCDepthFiniteLLL.mass (pair m n S T) (pair m n S' T') =
      ESCDepthFiniteLLL.mass (pair m n S T) (pair m n S' T) *
        ESCDepthFiniteLLL.mass (pair m n S T) (pair m n S T') := by
  classical
  have hS' := fun a ha => hS a (hSS ha)
  have hT' := fun a ha => hT a (hTT ha)
  unfold ESCDepthFiniteLLL.mass
  rw [pair_card m n hm hn hco S' T' hS' hT',
      pair_card m n hm hn hco S T hS hT,
      pair_card m n hm hn hco S' T hS' hT,
      pair_card m n hm hn hco S T' hS hT']
  push_cast
  have hs : (S.card:ℝ) ≠ 0 := by exact_mod_cast hSn.card_pos.ne'
  have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast hTn.card_pos.ne'
  field_simp [hs,ht] <;> ring

/-- On a CRT rectangle every fiber of the first coordinate has equal size. -/
theorem pair_singleton_card (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.Coprime m n) (r : ℕ) (hr : r < m)
    (T : Finset ℕ) (hT : ∀ b ∈ T, b < n) :
    (pair m n {r} T).card = T.card := by
  rw [pair_card m n hm hn hco {r} T (by simpa) hT]
  simp

/-! Equal fibers for reduction of units. This also covers reduction to a
    non-coprime divisor, which is needed for the initial density bound. -/

def homFiber {G K : Type*} [Group G] [Group K] [Fintype G]
    (f : G →* K) (a : K) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => f x = a)

@[simp] theorem mem_homFiber {G K : Type*} [Group G] [Group K] [Fintype G]
    (f : G →* K) (a : K) (x : G) : x ∈ homFiber f a ↔ f x = a := by
  classical
  simp [homFiber]

/-- Every fiber of a surjective finite group homomorphism has the same
    cardinality; the bijection is left multiplication by a lift. -/
theorem homFiber_card_eq {G K : Type*} [Group G] [Group K] [Fintype G]
    (f : G →* K) (hf : Function.Surjective f) (a b : K) :
    (homFiber f a).card = (homFiber f b).card := by
  classical
  obtain ⟨c,hc⟩ := hf (b*a⁻¹)
  apply Finset.card_bij (fun x _ => c*x)
  · intro x hx
    have h := (mem_homFiber f a x).mp hx
    apply (mem_homFiber f b _).mpr
    rw [map_mul,hc,h]
    group
  · intro x _ y _ hxy
    exact mul_left_cancel hxy
  · intro y hy
    have h := (mem_homFiber f b y).mp hy
    refine ⟨c⁻¹*y, (mem_homFiber f a _).mpr ?_, ?_⟩
    · rw [map_mul,map_inv,hc,h]
      group
    · group

/-- Uniform pushforward under a surjective homomorphism, as a counting
    identity for arbitrary sets of target residues. -/
theorem hom_uniform_preimage {G K : Type*} [Group G] [Group K]
    [Fintype G] [Fintype K] (f : G →* K) (hf : Function.Surjective f)
    (T : Finset K) :
    (((Finset.univ : Finset G).filter (fun x => f x ∈ T)).card:ℝ) /
        (Fintype.card G:ℝ) = (T.card:ℝ)/(Fintype.card K:ℝ) := by
  classical
  let c := (homFiber f 1).card
  have hc : 0 < c := by
    apply Finset.card_pos.mpr
    exact ⟨1,(mem_homFiber f 1 1).mpr (map_one f)⟩
  have hcard (V : Finset K) :
      ((Finset.univ : Finset G).filter (fun x => f x ∈ V)).card = V.card*c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G) V f]
    calc
      _ = ∑ _y ∈ V,c := by
        apply Finset.sum_congr rfl
        intro y _
        exact homFiber_card_eq f hf y 1
      _ = _ := by simp [nsmul_eq_mul]
  have hG : Fintype.card G = Fintype.card K*c := by
    simpa using hcard (Finset.univ : Finset K)
  rw [hcard T,hG]
  push_cast
  have hc0 : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hK0 : (Fintype.card K:ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K).ne'
  field_simp [hc0,hK0] <;> ring

/-- In particular the uniform distribution of reduced classes modulo L
    projects uniformly to the reduced classes modulo any divisor. -/
theorem units_uniform_preimage {L R : ℕ} [NeZero L] [NeZero R]
    (h : R ∣ L) (T : Finset (ZMod R)ˣ) :
    (((Finset.univ : Finset (ZMod L)ˣ).filter
      (fun x => ZMod.unitsMap h x ∈ T)).card:ℝ)/(Fintype.card (ZMod L)ˣ:ℝ) =
      (T.card:ℝ)/(Fintype.card (ZMod R)ˣ:ℝ) := by
  classical
  convert hom_uniform_preimage (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) T using 1
  congr 2
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]

#print axioms homFiber_card_eq
#print axioms hom_uniform_preimage
#print axioms units_uniform_preimage
/-! Splitting the lcm into saturated prime-power blocks. -/
def block (L : ℕ) (F : Finset ℕ) : ℕ := ∏ q ∈ F,q^(L.factorization q)

theorem block_pos (L : ℕ) (F : Finset ℕ) (hF : F ⊆ L.primeFactors) : 0 < block L F := by
  unfold block
  apply Finset.prod_pos
  intro q hq
  exact pow_pos (Nat.prime_of_mem_primeFactors (hF hq)).pos _

theorem block_factor (L : ℕ) (F : Finset ℕ) (hF : F ⊆ L.primeFactors) (p : ℕ) :
    (block L F).factorization p = if p ∈ F then L.factorization p else 0 := by
  classical
  unfold block
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hF hq)).ne_zero)]
  have hterm (q : ℕ) (hq : q ∈ F) :
      (q^(L.factorization q)).factorization p = if q=p then L.factorization q else 0 := by
    rw [(Nat.prime_of_mem_primeFactors (hF hq)).factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hp : p ∈ F
  · rw [if_pos hp, Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [hq]
    · exact fun h => (h hp).elim
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q hq
    have h : q ≠ p := fun he => hp (he ▸ hq)
    simp [h]

theorem block_primeFactors (L : ℕ) (F : Finset ℕ) (hF : F ⊆ L.primeFactors) :
    (block L F).primeFactors = F := by
  classical
  ext p
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,block_factor L F hF]
  by_cases hp : p ∈ F
  · rw [if_pos hp]
    exact iff_of_true (by simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hF hp) hp
  · simp [hp]

theorem block_split (L : ℕ) (hL : L ≠ 0) (F : Finset ℕ) (hF : F ⊆ L.primeFactors) :
    block L F * block L (L.primeFactors \ F) = L := by
  classical
  have hd : Disjoint F (L.primeFactors \ F) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp').2 hp
  have he : F ∪ (L.primeFactors \ F) = L.primeFactors := by
    ext p
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hp|⟨hp,_⟩)
      · exact hF hp
      · exact hp
    · intro hp
      by_cases h : p ∈ F
      · exact Or.inl h
      · exact Or.inr ⟨hp,h⟩
  unfold block
  rw [← Finset.prod_union hd,he,← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hL

theorem block_coprime (L : ℕ) (F : Finset ℕ) (hF : F ⊆ L.primeFactors) :
    Nat.Coprime (block L F) (block L (L.primeFactors \ F)) := by
  classical
  by_contra h
  obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hFa := block_pos L F hF
  have hFb := block_pos L (L.primeFactors \ F) Finset.sdiff_subset
  have ha : q ∈ (block L F).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqa,hFa.ne'⟩
  have hb : q ∈ (block L (L.primeFactors \ F)).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqb,hFb.ne'⟩
  rw [block_primeFactors L F hF] at ha
  rw [block_primeFactors L (L.primeFactors \ F) Finset.sdiff_subset] at hb
  exact (Finset.mem_sdiff.mp hb).2 ha

/-- A divisor whose prime support is contained in F divides the full block. -/
theorem dvd_block (L r : ℕ) (hL : L ≠ 0) (hr : r ≠ 0) (hrL : r ∣ L)
    (F : Finset ℕ) (hF : F ⊆ L.primeFactors) (hrF : r.primeFactors ⊆ F) :
    r ∣ block L F := by
  classical
  apply (Nat.factorization_le_iff_dvd hr (block_pos L F hF).ne').mp
  have hd := (Nat.factorization_le_iff_dvd hr hL).mpr hrL
  intro p
  rw [block_factor L F hF]
  by_cases hp : p ∈ F
  · rw [if_pos hp]
    exact hd p
  · rw [if_neg hp]
    have hz : r.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact fun hm => hp (hrF hm)
    rw [hz]

#print axioms block_factor
#print axioms block_split
#print axioms block_coprime
#print axioms dvd_block

/-! Natural representative formulation of uniform reduction. -/
def reducedRange (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun r => Nat.Coprime r n)

theorem reducedRange_card (n : ℕ) : (reducedRange n).card = n.totient := by
  unfold reducedRange Nat.totient
  simp only [Nat.coprime_comm]

/-- Counting units by their least nonnegative representatives. -/
theorem units_card_val (n : ℕ) [NeZero n] (P : ℕ → Prop) :
    (((Finset.univ : Finset (ZMod n)ˣ).filter
      (fun u : (ZMod n)ˣ => P (u:ZMod n).val)).card) = ((reducedRange n).filter P).card := by
  apply Finset.card_bij (fun (u : (ZMod n)ˣ) _ => (u:ZMod n).val)
  · intro u hu
    have hP := (Finset.mem_filter.mp hu).2
    have hcop : Nat.Coprime (u:ZMod n).val n := by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      rw [ZMod.natCast_zmod_val]
      exact Units.isUnit u
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _),hcop⟩,hP⟩
  · intro u _ v _ he
    apply Units.ext
    have h := congrArg (fun r : ℕ => (r:ZMod n)) he
    simpa only [ZMod.natCast_zmod_val] using h
  · intro r hr
    obtain ⟨hr0,hP⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrlt,hcop⟩ := Finset.mem_filter.mp hr0
    let u := ZMod.unitOfCoprime r hcop
    have hv : (u:ZMod n).val = r := by
      simp [u,ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hrlt)]
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hv] using hP⟩,hv⟩

/-- Reduction to a divisor is exactly uniform on reduced natural residues. -/
theorem reduced_uniform_projection (L R : ℕ) (hL : 0 < L) (hR : 0 < R)
    (h : R ∣ L) (P : ℕ → Prop) :
    (((reducedRange L).filter (fun x => P (x%R))).card:ℝ)/(L.totient:ℝ) =
      (((reducedRange R).filter P).card:ℝ)/(R.totient:ℝ) := by
  classical
  letI : NeZero L := ⟨hL.ne'⟩
  letI : NeZero R := ⟨hR.ne'⟩
  let T := (Finset.univ : Finset (ZMod R)ˣ).filter (fun u : (ZMod R)ˣ => P (u:ZMod R).val)
  have hval (u : (ZMod L)ˣ) : ((ZMod.unitsMap h u : (ZMod R)ˣ):ZMod R).val =
      (u:ZMod L).val % R := by
    rw [ZMod.unitsMap_val]
    conv_lhs => rw [← ZMod.natCast_zmod_val (u:ZMod L)]
    rw [ZMod.cast_natCast h,ZMod.val_natCast]
  have hpre : ((Finset.univ : Finset (ZMod L)ˣ).filter (fun u => ZMod.unitsMap h u ∈ T)) =
      (Finset.univ : Finset (ZMod L)ˣ).filter (fun u : (ZMod L)ˣ => P ((u:ZMod L).val%R)) := by
    ext u
    simp [T,hval]
  have hu := units_uniform_preimage h T
  rw [hpre,units_card_val L (fun x => P (x%R)),ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient] at hu
  simpa only [T,units_card_val R P] using hu

/-- Equal positive fibers for reduced classes, even when L/R and R are
    not coprime. -/
theorem reduced_fiber_ratio (L R a : ℕ) (hL : 0 < L) (hR : 0 < R)
    (h : R ∣ L) (ha : a ∈ reducedRange R) :
    (((reducedRange L).filter (fun x => x%R=a)).card:ℝ)/(L.totient:ℝ) = (R.totient:ℝ)⁻¹ := by
  have he : (reducedRange R).filter (fun x => x=a) = {a} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · exact And.right
    · intro hx; subst x; exact ⟨ha,rfl⟩
  calc
    _ = (((reducedRange R).filter (fun x => x=a)).card:ℝ)/(R.totient:ℝ) :=
      by
        convert reduced_uniform_projection L R hL hR h (fun x => x=a) using 1 <;>
          congr 2 <;> apply congrArg Finset.card <;> ext x <;> simp only [Finset.mem_filter]
    _ = _ := by rw [he,Finset.card_singleton,Nat.cast_one,one_div]

#print axioms reduced_uniform_projection
#print axioms reduced_fiber_ratio

#print axioms pair_card
#print axioms pair_mass_mul
#print axioms pair_singleton_card
end
end ESCDepthCRTCounting
