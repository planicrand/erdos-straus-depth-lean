-- Affine Rankin clone: derived from ESCShiftedRankinCover.lean.
import V13RankinArithmetic

/-! Explicit finite majorants and the sorted-prime cut for RankinCoverInput.
The uniform tilted harmonic mass estimate is isolated at the bottom. -/
namespace ESCAffineRankin
open ESCDensityShifted ESCDensityK7
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def smoothPairs (T : ℕ) (z : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc 0 T) ×ˢ (Finset.Ioc 0 T)).filter
    (fun a => a.1*a.2 ≤ T ∧ ∀ p ∈ (a.1*a.2).primeFactors, (p:ℝ) ≤ z)

theorem smoothPairs_spec {T : ℕ} {z : ℝ} {a : ℕ × ℕ}
    (ha : a ∈ smoothPairs T z) : 0 < a.1 ∧ 0 < a.2 ∧ a.1*a.2 ≤ T := by
  have h := Finset.mem_filter.mp ha
  have h' := Finset.mem_product.mp h.1
  exact ⟨(Finset.mem_Ioc.mp h'.1).1,(Finset.mem_Ioc.mp h'.2).1,h.2.1⟩

theorem smoothPairs_divisor_rect {T a b : ℕ} {z : ℝ} (hab : a*b ≤ T)
    (hs : ∀ p ∈ (a*b).primeFactors, (p:ℝ) ≤ z) :
    a.divisors ×ˢ b.divisors ⊆ smoothPairs T z := by
  intro x hx
  obtain ⟨hd,he⟩ := Finset.mem_product.mp hx
  have hd0 := Nat.pos_of_mem_divisors hd
  have he0 := Nat.pos_of_mem_divisors he
  have ha0 : a ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hb0 : b ≠ 0 := (Nat.mem_divisors.mp he).2
  have hda := Nat.dvd_of_mem_divisors hd
  have heb := Nat.dvd_of_mem_divisors he
  have hprod := Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hda)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) heb)
  have hT := hprod.trans hab
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hd0,?_⟩,
    Finset.mem_Ioc.mpr ⟨he0,?_⟩⟩,hT,?_⟩
  · exact (Nat.le_mul_of_pos_right _ he0).trans hT
  · exact (Nat.le_mul_of_pos_left _ hd0).trans hT
  · intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact hs p (Nat.mem_primeFactors.mpr ⟨h.1,h.2.1.trans (Nat.mul_dvd_mul hda heb),mul_ne_zero ha0 hb0⟩)

def concreteTerm (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) (T : ℕ)
    (r z scale : ℝ) (hr : 0 ≤ r) (hscale : 0 ≤ scale) : RankinTerm T where
  S := smoothPairs T z
  g := coeff (firstWeight c) r
  h := coeff secondWeight r
  scale := scale
  hg := coeff_nonneg _ (firstWeight_mul c) (firstWeight_nonneg c (by linarith))
    (firstWeight_local_mono c hc hc3) r hr
  hh := coeff_nonneg _ secondWeight_mul secondWeight_nonneg secondWeight_local_mono r hr
  hscale := hscale
  hS := fun _ ha => smoothPairs_spec ha

theorem concreteTerm_eval_nonneg {T : ℕ} (a : RankinTerm T) (m : ℕ) : 0 ≤ a.eval m :=
  mul_nonneg a.hscale (majorant_nonneg a.S a.g a.h a.hg a.hh m)

/-- The tilted truncated divisor sum contains the entire divisor rectangle of
    a small smooth pair, not just the pair (a,b) itself. -/
theorem prefix_in_majorant (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) (T m a b : ℕ)
    (r z : ℝ) (hr : 0 ≤ r) (ha : a ∣ 4*m-1) (hb : b ∣ m) (hab : a*b ≤ T)
    (hs : ∀ p ∈ (a*b).primeFactors,(p:ℝ) ≤ z) :
    ((a*b:ℕ):ℝ)^r * (firstWeight c a*secondWeight b) ≤
      majorant (smoothPairs T z) (coeff (firstWeight c) r) (coeff secondWeight r) m := by
  let R := concreteTerm c hc hc3 T r z 1 hr (by norm_num)
  have h := majorant_of_divisors R.S R.g R.h m a b R.hg R.hh ha hb (smoothPairs_divisor_rect hab hs)
  change (∑ d ∈ a.divisors, coeff (firstWeight c) r d)*
    (∑ e ∈ b.divisors, coeff secondWeight r e) ≤ _ at h
  rw [coeff_sum,coeff_sum] at h
  calc
    _ = ((a:ℝ)^r*firstWeight c a)*((b:ℝ)^r*secondWeight b) := by
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ _ := h

/-- A direct finite cut: tag each prime in the factorization of the product
    by the linear form it divides. The tags partition the prime list. -/
def leftList (a : ℕ) (l : List ℕ) := l.filter (fun p => decide (p ∣ a))
def rightList (a : ℕ) (l : List ℕ) := l.filter (fun p => !decide (p ∣ a))

theorem tag_prod (a : ℕ) (l : List ℕ) : (leftList a l).prod*(rightList a l).prod = l.prod := by
  induction l with
  | nil => simp [leftList,rightList]
  | cons p l ih =>
    by_cases h : p ∣ a
    · simpa [leftList, rightList, h, mul_assoc] using congrArg (p * ·) ih
    · simpa [leftList, rightList, h, mul_assoc, mul_left_comm] using congrArg (p * ·) ih

theorem tag_length (a : ℕ) (l : List ℕ) : (leftList a l).length+(rightList a l).length = l.length := by
  induction l with
  | nil => simp [leftList,rightList]
  | cons p l ih =>
    by_cases h : p ∣ a <;> simp [leftList,rightList,h] at * <;> omega

theorem tag_prime {a : ℕ} {l : List ℕ} (h : ∀ p ∈ l,p.Prime) :
    (∀ p ∈ leftList a l,p.Prime) ∧ (∀ p ∈ rightList a l,p.Prime) := by
  constructor <;> intro p hp <;> exact h p (List.mem_of_mem_filter hp)

/-- Filtering a product's sorted factors recovers the factors of each of
    the two coprime inputs, with multiplicities. -/
theorem tag_full (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    (leftList a (a*b).primeFactorsList).prod = a ∧
    (rightList a (a*b).primeFactorsList).prod = b := by
  have hyes : ∀ p ∈ a.primeFactorsList, p ∣ a := fun p hp => Nat.dvd_of_mem_primeFactorsList hp
  have hno : ∀ p ∈ b.primeFactorsList, ¬ p ∣ a := by
    intro p hp hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactorsList hp,hd,
      Nat.dvd_of_mem_primeFactorsList hp⟩) hc
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  have hleft := (hperm.filter (fun p => decide (p ∣ a))).prod_eq
  have hright := (hperm.filter (fun p => !decide (p ∣ a))).prod_eq
  have h1 : leftList a a.primeFactorsList = a.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [hyes p hp]
  have h2 : leftList a b.primeFactorsList = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [hno p hp]
  have h3 : rightList a a.primeFactorsList = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [hyes p hp]
  have h4 : rightList a b.primeFactorsList = b.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [hno p hp]
  change (leftList a (a*b).primeFactorsList).prod = (leftList a (a.primeFactorsList ++ b.primeFactorsList)).prod at hleft
  change (rightList a (a*b).primeFactorsList).prod = (rightList a (a.primeFactorsList ++ b.primeFactorsList)).prod at hright
  have hl : leftList a (a.primeFactorsList ++ b.primeFactorsList) = a.primeFactorsList := by
    simp only [leftList,List.filter_append]
    change leftList a a.primeFactorsList ++ leftList a b.primeFactorsList = _
    simp [h1,h2]
  have hr : rightList a (a.primeFactorsList ++ b.primeFactorsList) = b.primeFactorsList := by
    simp only [rightList,List.filter_append]
    change rightList a a.primeFactorsList ++ rightList a b.primeFactorsList = _
    simp [h3,h4]
  exact ⟨hleft.trans (by rw [hl,Nat.prod_primeFactorsList ha]),hright.trans (by rw [hr,Nat.prod_primeFactorsList hb])⟩

/-- Prefix/suffix split retaining the actual two factors. -/
structure TaggedCut (a b : ℕ) where
  pre : List ℕ
  post : List ℕ
  hlist : (a*b).primeFactorsList = pre ++ post

def TaggedCut.a₀ {a b : ℕ} (C : TaggedCut a b) := (leftList a C.pre).prod
def TaggedCut.b₀ {a b : ℕ} (C : TaggedCut a b) := (rightList a C.pre).prod
def TaggedCut.a₁ {a b : ℕ} (C : TaggedCut a b) := (leftList a C.post).prod
def TaggedCut.b₁ {a b : ℕ} (C : TaggedCut a b) := (rightList a C.post).prod

theorem TaggedCut.split {a b : ℕ} (C : TaggedCut a b) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    C.a₀*C.a₁ = a ∧ C.b₀*C.b₁ = b := by
  obtain ⟨hl,hr⟩ := tag_full a b ha hb hc
  rw [C.hlist] at hl hr
  unfold leftList at hl
  unfold rightList at hr
  simp only [List.filter_append,List.prod_append] at hl hr
  exact ⟨hl,hr⟩

theorem TaggedCut.pre_prod {a b : ℕ} (C : TaggedCut a b) : C.a₀*C.b₀ = C.pre.prod := tag_prod a C.pre
theorem TaggedCut.post_prod {a b : ℕ} (C : TaggedCut a b) : C.a₁*C.b₁ = C.post.prod := tag_prod a C.post

theorem TaggedCut.prime_pre {a b : ℕ} (C : TaggedCut a b) : ∀ p ∈ C.pre,p.Prime := by
  intro p hp
  apply Nat.prime_of_mem_primeFactorsList (n:=a*b)
  rw [C.hlist]
  simp [hp]

theorem TaggedCut.prime_post {a b : ℕ} (C : TaggedCut a b) : ∀ p ∈ C.post,p.Prime := by
  intro p hp
  apply Nat.prime_of_mem_primeFactorsList (n:=a*b)
  rw [C.hlist]
  simp [hp]

/-- The residual weights cost at most 6^length(post). -/
theorem TaggedCut.rough_weight {a b : ℕ} (C : TaggedCut a b) (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    firstWeight c C.a₁ * secondWeight C.b₁ ≤ (6:ℝ)^C.post.length := by
  obtain ⟨hleft,hright⟩ := tag_prime (a:=a) C.prime_post
  have ha := weight_prime_list_le (firstWeight c) (firstWeight_one c) (firstWeight_nonneg c (by linarith))
    (firstWeight_submul c hc hc3) (fun p hp => by
      rw [show firstWeight c p = c*(p:ℝ)/((p:ℝ)-1) by simpa using firstWeight_local c p hp 0]
      exact (firstWeight_local_bounds c hc hc3 p hp).2)
    (leftList a C.post) hleft
  have hb := weight_prime_list_le secondWeight secondWeight_one secondWeight_nonneg secondWeight_submul
    (fun p hp => by
      have h : secondWeight p = 3 := by
        have h := secondWeight_local_formula p hp 1
        norm_num at h
        exact h
      rw [h]; norm_num)
    (rightList a C.post) hright
  calc
    _ ≤ (6:ℝ)^(leftList a C.post).length*(6:ℝ)^(rightList a C.post).length :=
      mul_le_mul ha hb (secondWeight_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add,tag_length]

/-- The two linear forms are coprime for every positive m. -/
theorem shifted_coprime (m : ℕ) (hm : 0 < m) : (4*m-1).Coprime m :=
  (compatible_moduli hm (dvd_refl (4*m-1)) (dvd_refl m)).1

/-- The smooth cutoff comes directly from the ordered list; no probability
    or analytic result is involved in producing this cut. -/
theorem tagged_cut_exists (a b : ℕ) (Y : ℝ) (hY : 1 ≤ Y) :
    (∃ C : TaggedCut a b, (C.pre.prod:ℝ) ≤ Y ∧ C.post = []) ∨
    ∃ (pre post : List ℕ) (p : ℕ), (a*b).primeFactorsList = pre++p::post ∧
      (pre.prod:ℝ) ≤ Y ∧ Y < (pre.prod:ℝ)*(p:ℝ) ∧
      (∀ q ∈ pre,q ≤ p) ∧ (∀ q ∈ post,p ≤ q) := by
  classical
  rcases first_crossing (a*b).primeFactorsList 1 Y hY with h | ⟨pre,p,post,he,hpre,hcross⟩
  · left
    refine ⟨⟨(a*b).primeFactorsList,[],by simp⟩,?_,rfl⟩
    simpa using h
  · right
    have hs := Nat.primeFactorsList_sorted (a*b)
    rw [he] at hs
    have hpairs : (pre++p::post).Pairwise (fun x y => x ≤ y) := by exact hs.pairwise
    have happ := List.pairwise_append.mp hpairs
    have hpre' : ∀ q ∈ pre,q ≤ p := fun q hq => happ.2.2 q hq p (by simp)
    have hpost' : ∀ q ∈ post,p ≤ q := (List.pairwise_cons.mp happ.2.1).1
    exact ⟨pre,post,p,he,by simpa using hpre,by simpa using hcross,hpre',hpost'⟩

#print axioms smoothPairs_divisor_rect
#print axioms prefix_in_majorant
#print axioms tag_full
#print axioms TaggedCut.split
#print axioms TaggedCut.rough_weight
#print axioms tagged_cut_exists
end
end ESCAffineRankin
