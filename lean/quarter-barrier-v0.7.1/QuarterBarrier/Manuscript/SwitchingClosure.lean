import QuarterBarrier.Manuscript.WeightedClosure
import QuarterBarrier.Manuscript.SamplingClosure

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev SwitchRestriction (J : Type*) := J → Option Bool

/-- A queried set with one actual branch value per queried bit. Values on
unqueried coordinates are not stored. -/
abbrev SwitchMark (J : Type*) := Σ U : Finset J, (↥U → Bool)

def applySwitchMark {J : Type*} [DecidableEq J] (a : SwitchMark J) (ρ : SwitchRestriction J) :
    SwitchRestriction J :=
  fun i => if h : i ∈ a.1 then some (a.2 ⟨i,h⟩) else ρ i

def CanonicalSwitchPath {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J) :
    List (Fin s × SwitchMark J) → Prop
  | [] => True
  | (j,a)::xs =>
      FirstSurvivingTerm terms ρ j ∧ a.1.Nonempty ∧
      (∀ i, i ∈ a.1 ↔ ρ i = none ∧ ∃ b, terms j i = some b) ∧
      CanonicalSwitchPath terms (applySwitchMark a ρ) xs

/-- Encode every queried free coordinate with the literal of the term that
caused it to be queried, leaving all originally fixed coordinates untouched. -/
def switchEncode {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J) :
    List (Fin s × SwitchMark J) → SwitchRestriction J
  | [] => ρ
  | (j,a)::xs => markBlock a.1 (fun i => (terms j i).getD false)
      (switchEncode terms (applySwitchMark a ρ) xs)

def switchRecover {J : Type*} [DecidableEq J] (σ : SwitchRestriction J) :
    List (SwitchMark J) → SwitchRestriction J
  | [] => σ
  | a::xs => freeBlock a.1 (switchRecover (applySwitchMark a σ) xs)

theorem switchEncode_extends {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (xs : List (Fin s × SwitchMark J)) (hx : CanonicalSwitchPath terms ρ xs) :
    RestrictionExtends ρ (switchEncode terms ρ xs) := by
  induction xs generalizing ρ with
  | nil => exact fun _ _ h => h
  | cons a xs ih =>
    rcases a with ⟨j,a⟩
    obtain ⟨_,_,hfree,ht⟩ := hx
    intro i b hb
    have hi : i ∉ a.1 := fun hi => by
      have hn := ((hfree i).mp hi).1
      rw [hb] at hn
      contradiction
    have hpath : (applySwitchMark a ρ) i = some b := by simp [applySwitchMark,hi,hb]
    have henc := ih _ ht i b hpath
    simpa [switchEncode,markBlock,hi] using henc

theorem switchEncode_first {J : Type*} [DecidableEq J] {s : ℕ}
    {terms : Fin s → SwitchRestriction J} {ρ : SwitchRestriction J}
    {j : Fin s} {a : SwitchMark J} {xs : List (Fin s × SwitchMark J)}
    (hx : CanonicalSwitchPath terms ρ ((j,a)::xs)) :
    FirstSurvivingTerm terms (switchEncode terms ρ ((j,a)::xs)) j := by
  have hcopy := hx
  obtain ⟨hj,_,hfree,_⟩ := hcopy
  refine firstSurviving_preserved_by_satisfying_free_bits hj (switchEncode_extends _ _ _ hx)
    (fun i b hb hρ => ?_)
  have hi := (hfree i).mpr ⟨hρ,b,hb⟩
  simp [switchEncode,markBlock,hi,hb]

theorem applySwitchMark_encoded_head {J : Type*} [DecidableEq J] {s : ℕ}
    {terms : Fin s → SwitchRestriction J} {ρ : SwitchRestriction J}
    {j : Fin s} {a : SwitchMark J} {xs : List (Fin s × SwitchMark J)}
    (hx : CanonicalSwitchPath terms ρ ((j,a)::xs)) :
    applySwitchMark a (switchEncode terms ρ ((j,a)::xs)) =
      switchEncode terms (applySwitchMark a ρ) xs := by
  have ht := hx.2.2.2
  funext i
  by_cases hi : i ∈ a.1
  · have hpath : (applySwitchMark a ρ) i = some (a.2 ⟨i,hi⟩) := by
      simp [applySwitchMark,hi]
    have henc := switchEncode_extends terms _ _ ht i _ hpath
    simp [applySwitchMark,hi,henc]
  · simp [applySwitchMark,switchEncode,markBlock,hi]

theorem switchRecover_encode {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (xs : List (Fin s × SwitchMark J)) (hx : CanonicalSwitchPath terms ρ xs) :
    switchRecover (switchEncode terms ρ xs) (xs.map Prod.snd) = ρ := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨j,a⟩
    have hcopy := hx
    obtain ⟨_,_,hfree,ht⟩ := hcopy
    simp only [List.map_cons,switchRecover]
    rw [applySwitchMark_encoded_head hx,ih _ ht]
    funext i
    by_cases hi : i ∈ a.1
    · simp [freeBlock,hi,((hfree i).mp hi).1]
    · simp [freeBlock,applySwitchMark,hi]

/-- The actual canonical encoding, with term indices omitted from the
certificate, is injective as a map of valid source/path pairs. -/
theorem switchEncode_injective {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ τ : SwitchRestriction J)
    (xs ys : List (Fin s × SwitchMark J))
    (hx : CanonicalSwitchPath terms ρ xs) (hy : CanonicalSwitchPath terms τ ys)
    (he : switchEncode terms ρ xs = switchEncode terms τ ys)
    (hm : xs.map Prod.snd = ys.map Prod.snd) :
    ρ = τ ∧ xs = ys := by
  have hr : ρ = τ := by
    rw [← switchRecover_encode terms ρ xs hx, ← switchRecover_encode terms τ ys hy,he,hm]
  refine ⟨hr,?_⟩
  subst τ
  induction xs generalizing ρ ys with
  | nil => simpa using hm
  | cons a xs ih =>
    rcases a with ⟨j,a⟩
    cases ys with
    | nil => simp at hm
    | cons b ys =>
      rcases b with ⟨k,b⟩
      have ha : a = b := (List.cons.inj hm).1
      subst b
      have hj := switchEncode_first hx
      have hk := switchEncode_first hy
      rw [he] at hj
      have hjk := FirstSurvivingTerm.unique hj hk
      subst k
      have ht := congrArg (applySwitchMark a) he
      rw [applySwitchMark_encoded_head hx, applySwitchMark_encoded_head hy] at ht
      have hxs : xs = ys := by
        have hm' := (List.cons.inj hm).2
        have hxt := hx.2.2.2
        have hyt := hy.2.2.2
        apply ih <;> assumption
      rw [hxs]

#print axioms switchEncode_injective
#print axioms switchEncode_first
def switchLocalWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

def switchProbability {J : Type*} [Fintype J] (p : J → ℝ) (ρ : SwitchRestriction J) : ℝ :=
  ∏ i, switchLocalWeight (p i) (ρ i)

theorem switchProbability_nonneg {J : Type*} [Fintype J] {p : J → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (ρ : SwitchRestriction J) :
    0 ≤ switchProbability p ρ := by
  apply Finset.prod_nonneg
  intro i _
  cases h : ρ i with
  | none => exact hp₀ i
  | some x => exact div_nonneg (sub_nonneg.mpr (hp₁ i)) (by norm_num)

theorem switchProbability_total {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) :
    ∑ ρ : SwitchRestriction J, switchProbability p ρ = 1 := by
  unfold switchProbability
  rw [← Fintype.prod_sum]
  have h (i : J) : ∑ b : Option Bool, switchLocalWeight (p i) b = 1 := by
    rw [Fintype.sum_option]
    simp [switchLocalWeight,Fintype.sum_bool]
    ring
  simp_rw [h,Finset.prod_const_one]

def switchTermSupport {J : Type*} [Fintype J] (term : SwitchRestriction J) : Finset J :=
  Finset.univ.filter fun i => term i ≠ none

theorem canonicalMark_subset {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    {terms : Fin s → SwitchRestriction J} {ρ : SwitchRestriction J}
    {j : Fin s} {a : SwitchMark J} {xs : List (Fin s × SwitchMark J)}
    (hx : CanonicalSwitchPath terms ρ ((j,a)::xs)) :
    a.1 ⊆ switchTermSupport (terms j) := by
  intro i hi
  obtain ⟨_,b,hb⟩ := (hx.2.2.1 i).mp hi
  simp [switchTermSupport,hb]

def switchMarkedWeight {J : Type*} (p : J → ℝ) (a : SwitchMark J) : ℝ :=
  ∏ i ∈ a.1, 4*(p i/(1-p i))

def switchPathDepth {J : Type*} (marks : List (SwitchMark J)) : ℕ :=
  (marks.map fun a => a.1.card).sum

def switchPathMarkedWeight {J : Type*} (p : J → ℝ) (marks : List (SwitchMark J)) : ℝ :=
  (marks.map (switchMarkedWeight p)).prod

theorem switchProbability_applyMark {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℝ) (ρ : SwitchRestriction J) (a : SwitchMark J)
    (hfree : ∀ i ∈ a.1, ρ i = none) (hp : ∀ i ∈ a.1, p i < 1) :
    switchProbability p ρ = (1/2:ℝ)^a.1.card *
      switchProbability p (applySwitchMark a ρ) * switchMarkedWeight p a := by
  let c := fun i => if i ∈ a.1 then 2*(p i/(1-p i)) else 1
  calc
    _ = ∏ i, switchLocalWeight (p i) ((applySwitchMark a ρ) i) * c i := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ a.1
      · have hd : 1-p i ≠ 0 := by linarith [hp i hi]
        simp [c,applySwitchMark,hi,hfree i hi,switchLocalWeight]
        field_simp
      · simp [c,applySwitchMark,hi]
    _ = switchProbability p (applySwitchMark a ρ) * ∏ i,c i := Finset.prod_mul_distrib
    _ = _ := by
      have h : (∏ i,c i) = ∏ i ∈ a.1, 2*(p i/(1-p i)) := by
        rw [← Finset.prod_subset (show a.1 ⊆ Finset.univ from Finset.subset_univ _) (f := c)
          (fun i _ hi => by simp [c,hi])]
        apply Finset.prod_congr rfl
        intro i hi
        simp [c,hi]
      rw [h]
      simp_rw [show ∀ i, 2*(p i/(1-p i)) = (1/2:ℝ)*(4*(p i/(1-p i))) from fun _ => by ring]
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      unfold switchMarkedWeight
      ring

theorem switchProbability_encode_head {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) {terms : Fin s → SwitchRestriction J} {ρ : SwitchRestriction J}
    {j : Fin s} {a : SwitchMark J} {xs : List (Fin s × SwitchMark J)}
    (hx : CanonicalSwitchPath terms ρ ((j,a)::xs)) :
    switchProbability p (switchEncode terms ρ ((j,a)::xs)) =
      switchProbability p (switchEncode terms (applySwitchMark a ρ) xs) := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ a.1
  · have hpath : (applySwitchMark a ρ) i = some (a.2 ⟨i,hi⟩) := by
      simp [applySwitchMark,hi]
    have henc := switchEncode_extends terms _ _ hx.2.2.2 i _ hpath
    simp [switchEncode,markBlock,hi,henc,switchLocalWeight]
  · simp [switchEncode,markBlock,hi]

theorem switchProbability_encode {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (xs : List (Fin s × SwitchMark J)) (hx : CanonicalSwitchPath terms ρ xs)
    (hp : ∀ j i, i ∈ switchTermSupport (terms j) → p i < 1) :
    switchProbability p ρ = (1/2:ℝ)^switchPathDepth (xs.map Prod.snd) *
      switchProbability p (switchEncode terms ρ xs) * switchPathMarkedWeight p (xs.map Prod.snd) := by
  induction xs generalizing ρ with
  | nil => simp [switchPathDepth,switchEncode,switchPathMarkedWeight]
  | cons a xs ih =>
    rcases a with ⟨j,a⟩
    have h₁ := switchProbability_applyMark p ρ a (fun i hi => ((hx.2.2.1 i).mp hi).1)
      (fun i hi => hp j i (canonicalMark_subset hx hi))
    rw [h₁, ih _ hx.2.2.2, switchProbability_encode_head p hx]
    simp only [List.map_cons, switchPathMarkedWeight, switchPathDepth, List.sum_cons, List.prod_cons, pow_add]
    ring

#print axioms switchProbability_encode
#print axioms switchProbability_total

def switchAdmissibleMark {J : Type*} [Fintype J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (σ : SwitchRestriction J) (a : SwitchMark J) : Prop :=
  ∃ j : Fin s, FirstSurvivingTerm terms σ j ∧
    a.1.Nonempty ∧ a.1 ⊆ switchTermSupport (terms j)

def switchRowWeight {J : Type*} [Fintype J] {s : ℕ}
    (p : J → ℝ) (terms : Fin s → SwitchRestriction J) (σ : SwitchRestriction J) (a : SwitchMark J) : ℝ :=
  if switchAdmissibleMark terms σ a then switchMarkedWeight p a else 0

def switchDecodedWeight {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (terms : Fin s → SwitchRestriction J) (σ : SwitchRestriction J) :
    List (SwitchMark J) → ℝ
  | [] => 1
  | a::as => switchRowWeight p terms σ a * switchDecodedWeight p terms (applySwitchMark a σ) as

theorem switchMarkedWeight_nonneg {J : Type*} {p : J → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (a : SwitchMark J) :
    0 ≤ switchMarkedWeight p a :=
  Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (div_nonneg (hp₀ i) (sub_nonneg.mpr (hp₁ i)))

theorem switchRowWeight_nonneg {J : Type*} [Fintype J] {s : ℕ} {p : J → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (terms : Fin s → SwitchRestriction J) (σ : SwitchRestriction J) (a : SwitchMark J) :
    0 ≤ switchRowWeight p terms σ a := by
  unfold switchRowWeight
  split_ifs
  · exact switchMarkedWeight_nonneg hp₀ hp₁ a
  · exact le_rfl

theorem switchDecodedWeight_nonneg {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ} {p : J → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (terms : Fin s → SwitchRestriction J) (σ : SwitchRestriction J) (as : List (SwitchMark J)) :
    0 ≤ switchDecodedWeight p terms σ as := by
  induction as generalizing σ with
  | nil => norm_num [switchDecodedWeight]
  | cons a as ih =>
    exact mul_nonneg (switchRowWeight_nonneg hp₀ hp₁ terms σ a) (ih _)

theorem switchDecodedWeight_encode {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (xs : List (Fin s × SwitchMark J)) (hx : CanonicalSwitchPath terms ρ xs) :
    switchDecodedWeight p terms (switchEncode terms ρ xs) (xs.map Prod.snd) =
      switchPathMarkedWeight p (xs.map Prod.snd) := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨j,a⟩
    have hmark : switchAdmissibleMark terms (switchEncode terms ρ ((j,a)::xs)) a :=
      ⟨j,switchEncode_first hx,hx.2.1,canonicalMark_subset hx⟩
    simp only [List.map_cons,switchDecodedWeight,switchRowWeight,if_pos hmark,
      applySwitchMark_encoded_head hx,ih _ hx.2.2.2,switchPathMarkedWeight,List.prod_cons]

theorem switchRowWeight_sum {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (terms : Fin s → SwitchRestriction J)
    (hp : ∀ j, ∑ i ∈ switchTermSupport (terms j),p i ≤ 1/100)
    (σ : SwitchRestriction J) :
    (∑ a : SwitchMark J,switchRowWeight p terms σ a) ≤ 1/2 := by
  classical
  by_cases hex : ∃ j, FirstSurvivingTerm terms σ j
  · obtain ⟨j,hj⟩ := hex
    let C := switchTermSupport (terms j)
    have h (a : SwitchMark J) :
        switchAdmissibleMark terms σ a ↔ a.1 ∈ C.powerset.erase ∅ := by
      simp only [Finset.mem_erase,Finset.mem_powerset]
      constructor
      · rintro ⟨k,hk,ha,hsub⟩
        rw [FirstSurvivingTerm.unique hk hj] at hsub
        exact ⟨ha.ne_empty,hsub⟩
      · rintro ⟨ha,hsub⟩
        exact ⟨j,hj,Finset.nonempty_iff_ne_empty.mpr ha,hsub⟩
    have hsum (U : Finset J) :
        (∑ v : ↥U → Bool,switchRowWeight p terms σ (⟨U,v⟩ : SwitchMark J)) =
          if U ∈ C.powerset.erase ∅ then ∏ i ∈ U, 8*(p i/(1-p i)) else 0 := by
      simp only [switchRowWeight,h,switchMarkedWeight]
      by_cases hu : U ∈ C.powerset.erase ∅
      · simp only [if_pos hu,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        ring
      · simp [hu]
    rw [Fintype.sum_sigma]
    simp_rw [hsum]
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun U : Finset J => U ∈ C.powerset.erase ∅) =
        C.powerset.erase ∅ := by ext U; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hset]
    convert switching_marked_row C p (fun i _ => hp₀ i) (hp j) using 1
    congr 1
    ext U
    simp only [Finset.mem_erase]
  · have h (a : SwitchMark J) : ¬ switchAdmissibleMark terms σ a := by
      rintro ⟨j,hj,_,_⟩
      exact hex ⟨j,hj⟩
    simp [switchRowWeight,h]

#print axioms switchDecodedWeight_encode
#print axioms switchRowWeight_sum

/-- Explicit finite sets of mark words of a given length. -/
def switchWords (J : Type*) [Fintype J] [DecidableEq J] : ℕ → Finset (List (SwitchMark J))
  | 0 => {[]}
  | k+1 => (Finset.univ ×ˢ switchWords J k).image fun p => p.1 :: p.2

theorem mem_switchWords {J : Type*} [Fintype J] [DecidableEq J]
    (a : List (SwitchMark J)) (k : ℕ) : a ∈ switchWords J k ↔ a.length = k := by
  induction k generalizing a with
  | zero => simp [switchWords]
  | succ k ih =>
    cases a with
    | nil => simp [switchWords]
    | cons a as => simp [switchWords,ih]

theorem sum_switchDecodedWeight_words {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (terms : Fin s → SwitchRestriction J)
    (hp : ∀ j, ∑ i ∈ switchTermSupport (terms j),p i ≤ 1/100)
    (σ : SwitchRestriction J) (k : ℕ) :
    (∑ as ∈ switchWords J k,switchDecodedWeight p terms σ as) ≤ (1/2:ℝ)^k := by
  classical
  induction k generalizing σ with
  | zero => simp [switchWords,switchDecodedWeight]
  | succ k ih =>
    rw [switchWords,Finset.sum_image (f := switchDecodedWeight p terms σ)
      (fun a _ b _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
    rw [Finset.sum_product]
    simp only [switchDecodedWeight,← Finset.mul_sum]
    calc
      _ ≤ ∑ a : SwitchMark J,switchRowWeight p terms σ a*(1/2:ℝ)^k :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (switchRowWeight_nonneg hp₀ hp₁ terms σ a)
      _ = (∑ a : SwitchMark J,switchRowWeight p terms σ a)*(1/2:ℝ)^k := by rw [Finset.sum_mul]
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (switchRowWeight_sum p hp₀ terms hp σ) (by positivity)

def switchBoundedWords (J : Type*) [Fintype J] [DecidableEq J] (N : ℕ) :
    Finset (List (SwitchMark J)) :=
  (Finset.range N).biUnion (fun k => switchWords J (k+1))

theorem switchBoundedWords_mem {J : Type*} [Fintype J] [DecidableEq J]
    {a : List (SwitchMark J)} {N : ℕ} (h₀ : 0 < a.length) (hN : a.length ≤ N) :
    a ∈ switchBoundedWords J N := by
  unfold switchBoundedWords
  exact Finset.mem_biUnion.mpr ⟨a.length-1,Finset.mem_range.mpr (by omega),
    (mem_switchWords a _).mpr (by omega)⟩

theorem switchBoundedWords_sum {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (terms : Fin s → SwitchRestriction J)
    (hp : ∀ j, ∑ i ∈ switchTermSupport (terms j),p i ≤ 1/100)
    (σ : SwitchRestriction J) (N : ℕ) :
    (∑ as ∈ switchBoundedWords J N,switchDecodedWeight p terms σ as) ≤ 1 := by
  classical
  have hdis : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k => switchWords J (k+1)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro as hi hj
    have hi' := (mem_switchWords as _).mp hi
    have hj' := (mem_switchWords as _).mp hj
    exact hij (by omega)
  rw [switchBoundedWords,Finset.sum_biUnion hdis]
  clear hdis
  have hgeom : (∑ k ∈ Finset.range N, (1/2:ℝ)^(k+1)) ≤ 1-(1/2:ℝ)^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      nlinarith [show (1/2:ℝ)^(N+1) = (1/2)^N*(1/2) by rw [pow_succ]]
  apply (Finset.sum_le_sum (fun k _ => sum_switchDecodedWeight_words p hp₀ hp₁ terms hp σ (k+1))).trans
  exact hgeom.trans (sub_le_self _ (by positivity))

#print axioms switchBoundedWords_sum
def switchDeep {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (t : ℕ) (ρ : SwitchRestriction J) : Prop :=
  ∃ xs, CanonicalSwitchPath terms ρ xs ∧ t ≤ switchPathDepth (xs.map Prod.snd)

/-- Unequal-retention switching for the actual canonical DNF transcript.
A DNF decision tree may also stop early when already constant, so existence
of a depth-t decision tree path implies the event bounded here. -/
theorem switching_tail_of_canonical_paths {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ}
    (p : J → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (terms : Fin s → SwitchRestriction J)
    (hp : ∀ j, ∑ i ∈ switchTermSupport (terms j),p i ≤ 1/100)
    (t : ℕ) (ht : 0 < t) :
    (∑ ρ ∈ Finset.univ.filter (switchDeep terms t),switchProbability p ρ) ≤ (1/2:ℝ)^t := by
  classical
  let bad : Finset (SwitchRestriction J) := Finset.univ.filter (switchDeep terms t)
  change (∑ ρ ∈ bad,switchProbability p ρ) ≤ _
  by_cases hb : bad.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hb,Finset.sum_empty]
    positivity
  obtain ⟨ρ₀,hρ₀⟩ := hb
  let tr (ρ : SwitchRestriction J) : List (Fin s × SwitchMark J) :=
    if h : switchDeep terms t ρ then Classical.choose h else []
  have hv (ρ : SwitchRestriction J) (hρ : ρ ∈ bad) :
      CanonicalSwitchPath terms ρ (tr ρ) ∧ t ≤ switchPathDepth ((tr ρ).map Prod.snd) := by
    have hdeep : switchDeep terms t ρ := (Finset.mem_filter.mp hρ).2
    have hchoose := Classical.choose_spec hdeep
    simpa only [tr,dif_pos hdeep] using hchoose
  let N := (Finset.univ : Finset (SwitchRestriction J)).sup fun ρ => (tr ρ).length
  let C := switchBoundedWords J N
  have hwords (ρ : SwitchRestriction J) (hρ : ρ ∈ bad) : (tr ρ).map Prod.snd ∈ C := by
    apply switchBoundedWords_mem
    · cases hh : tr ρ with
      | nil =>
        have := (hv ρ hρ).2
        simp [hh,switchPathDepth] at this
        omega
      | cons a as => simp [hh]
    · simp only [List.length_map]
      exact Finset.le_sup (f := fun ρ => (tr ρ).length) (Finset.mem_univ _)
  let E (ρ : SwitchRestriction J) : SwitchRestriction J × ↥C :=
    if h : ρ ∈ bad then (switchEncode terms ρ (tr ρ),⟨(tr ρ).map Prod.snd,hwords ρ h⟩)
    else (ρ₀,⟨(tr ρ₀).map Prod.snd,hwords ρ₀ hρ₀⟩)
  have hE : Set.InjOn E ↑bad := by
    intro ρ hρ σ hσ h
    change ρ ∈ bad at hρ
    change σ ∈ bad at hσ
    simp only [E,dif_pos hρ,dif_pos hσ,Prod.mk.injEq,Subtype.mk.injEq] at h
    exact (switchEncode_injective terms ρ σ _ _ (hv ρ hρ).1 (hv σ hσ).1 h.1 h.2).1
  let w (σ : SwitchRestriction J) (c : ↥C) := switchDecodedWeight p terms σ c.val
  have hw (σ : SwitchRestriction J) (c : ↥C) : 0 ≤ w σ c :=
    switchDecodedWeight_nonneg hp₀ hp₁ terms σ c.val
  have hrow (σ : SwitchRestriction J) : (∑ c : ↥C,w σ c) ≤ 1 := by
    exact (Finset.sum_coe_sort C (switchDecodedWeight p terms σ)).trans_le
      (switchBoundedWords_sum p hp₀ hp₁ terms hp σ N)
  have hpret (j : Fin s) (i : J) (hi : i ∈ switchTermSupport (terms j)) : p i < 1 := by
    have hs := (Finset.single_le_sum (fun k (_ : k ∈ switchTermSupport (terms j)) => hp₀ k) hi).trans (hp j)
    linarith
  refine switching_mass_from_injective_encoding bad (switchProbability p)
    (switchProbability_nonneg hp₀ hp₁) (switchProbability_total p) E hE w hw hrow t ?_
  intro ρ hρ
  have hvt := hv ρ hρ
  have hprob := switchProbability_encode p terms ρ (tr ρ) hvt.1 hpret
  have hpow : (1/2:ℝ)^switchPathDepth ((tr ρ).map Prod.snd) ≤ (1/2:ℝ)^t :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hvt.2
  rw [hprob]
  simp only [E,dif_pos hρ,w,switchDecodedWeight_encode p terms ρ (tr ρ) hvt.1]
  have hmarked : 0 ≤ switchPathMarkedWeight p ((tr ρ).map Prod.snd) := by
    rw [← switchDecodedWeight_encode p terms ρ (tr ρ) hvt.1]
    exact switchDecodedWeight_nonneg hp₀ hp₁ terms _ _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (switchProbability_nonneg hp₀ hp₁ _)) hmarked

#print axioms switching_tail_of_canonical_paths
def switchFill {J : Type*} (ρ : SwitchRestriction J) (x : J → Bool) : J → Bool :=
  fun i => (ρ i).getD (x i)

def switchDNFSign {J : Type*} {s : ℕ} (terms : Fin s → SwitchRestriction J)
    (ρ : SwitchRestriction J) (x : J → Bool) : ℝ :=
  if ∃ j : Fin s, ∀ i b, terms j i = some b → switchFill ρ x i = b then -1 else 1

theorem firstSurviving_exists {J : Type*} {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (h : ∃ j, RestrictionCompatible (terms j) ρ) :
    ∃ j, FirstSurvivingTerm terms ρ j := by
  classical
  let C := Finset.univ.filter fun j => RestrictionCompatible (terms j) ρ
  have hne : C.Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let j := C.min' hne
  refine ⟨j,(Finset.mem_filter.mp (C.min'_mem hne)).2,?_⟩
  intro k hk hc
  exact (not_le_of_gt hk) (C.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))

theorem switch_sign_of_no_survivor {J : Type*} {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (h : ¬ ∃ j, RestrictionCompatible (terms j) ρ) :
    switchDNFSign terms ρ = fun _ => 1 := by
  funext x
  unfold switchDNFSign
  apply if_neg
  rintro ⟨j,hj⟩
  apply h
  refine ⟨j,fun i b c hb hc => ?_⟩
  have hx := hj i b hb
  simpa [switchFill,hc] using hx.symm

theorem switch_sign_of_satisfied {J : Type*} {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (j : Fin s) (h : ∀ i b, terms j i = some b → ρ i = some b) :
    switchDNFSign terms ρ = fun _ => -1 := by
  funext x
  unfold switchDNFSign
  apply if_pos
  exact ⟨j,fun i b hb => by simp [switchFill,h i b hb]⟩

theorem switch_sign_applyMark_eval {J : Type*} [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) {ρ : SwitchRestriction J} (x : J → Bool)
    {U : Finset J} (hU : ∀ i ∈ U, ρ i = none) :
    switchDNFSign terms ρ x =
      switchDNFSign terms (applySwitchMark ((⟨U,fun i => x i.val⟩ : SwitchMark J)) ρ) x := by
  have he : switchFill ρ x = switchFill (applySwitchMark ((⟨U,fun i => x i.val⟩ : SwitchMark J)) ρ) x := by
    funext i
    by_cases hi : i ∈ U
    · simp [switchFill,applySwitchMark,hi,hU i hi]
    · simp [switchFill,applySwitchMark,hi]
  unfold switchDNFSign
  rw [he]

def switchBranchTest {J : Type*} {U : Finset J} (v : ↥U → Bool) (x : J → Bool) : ℝ :=
  if (fun i : ↥U => x i.val) = v then 1 else 0

theorem switchBranchTest_support {J : Type*} [DecidableEq J] [Fintype J]
    (U : Finset J) (v : ↥U → Bool) :
    AlphabetSupport (fun _ : J => Bool) (fun _ => 1) (U.card : ℝ) (switchBranchTest v) := by
  apply alphabetSupport_of_depends (S := U) (by simp)
  intro x y hxy
  have he : (fun i : ↥U => x i.val) = fun i : ↥U => y i.val :=
    funext fun i => hxy i.val i.property
  simp only [switchBranchTest,he]

/-- The explicit finite support certificate promised by the decision-tree
step in the switching argument. The induction accounts for the whole
query block at once without a uniform bound on its size. -/
theorem switch_sign_support_of_not_deep {J : Type*} [DecidableEq J] [Fintype J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (ρ : SwitchRestriction J)
    (t : ℕ) (ht : 0 < t) (h : ¬ switchDeep terms t ρ) :
    AlphabetSupport (fun _ : J => Bool) (fun _ => 1) ((t:ℝ)-1) (switchDNFSign terms ρ) := by
  classical
  induction t using Nat.strong_induction_on generalizing ρ with
  | ind t ih =>
    have htR : 0 ≤ (t:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast ht)
    by_cases hs : ∃ j, RestrictionCompatible (terms j) ρ
    swap
    · rw [switch_sign_of_no_survivor _ _ hs]
      exact alphabetSupport_const 1 htR
    obtain ⟨j,hj⟩ := firstSurviving_exists terms ρ hs
    let U := Finset.univ.filter (fun i => ρ i = none ∧ ∃ b, terms j i = some b)
    have hU (i : J) : i ∈ U ↔ ρ i = none ∧ ∃ b, terms j i = some b := by
      simp [U]
    by_cases hne : U.Nonempty
    swap
    · have hs' (i : J) (b : Bool) (hb : terms j i = some b) : ρ i = some b := by
        cases hr : ρ i with
        | none => exact (hne ⟨i,(hU i).mpr ⟨hr,b,hb⟩⟩).elim
        | some c =>
          have he := hj.1 i b c hb hr
          simp [he]
      rw [switch_sign_of_satisfied terms ρ j hs']
      exact alphabetSupport_const (-1) htR
    let a (v : ↥U → Bool) : SwitchMark J := ⟨U,v⟩
    let ρ' (v : ↥U → Bool) := applySwitchMark (a v) ρ
    have H (v : ↥U → Bool) (xs : List (Fin s × SwitchMark J))
        (hx : CanonicalSwitchPath terms (ρ' v) xs) :
        CanonicalSwitchPath terms ρ ((j,a v)::xs) :=
      ⟨hj,hne,hU,hx⟩
    have hUcard : U.card < t := by
      by_contra! he
      have hh := H (fun _ => false) [] (by trivial)
      apply h
      exact ⟨[(j,a (fun _ => false))], hh, by simpa [switchPathDepth,a] using he⟩
    have hpU : 0 < U.card := Finset.card_pos.mpr hne
    let t' := t-U.card
    have ht' : 0 < t' := Nat.sub_pos_of_lt hUcard
    have ht'lt : t' < t := by dsimp [t']; omega
    have hnxt (v : ↥U → Bool) : ¬ switchDeep terms t' (ρ' v) := by
      rintro ⟨xs,hx,hd⟩
      apply h
      refine ⟨(j,a v)::xs,H v xs hx,?_⟩
      change t ≤ U.card+switchPathDepth (xs.map Prod.snd)
      dsimp [t'] at hd
      omega
    let f (v : ↥U → Bool) (x : J → Bool) :=
      switchBranchTest v x * switchDNFSign terms (ρ' v) x
    have hf (v : ↥U → Bool) : AlphabetSupport (fun _ : J => Bool) (fun _ => 1) ((t:ℝ)-1) (f v) := by
      have hsub := ih t' ht'lt (ρ' v) ht' (hnxt v)
      have hmul := alphabetSupport_mul (fun _ : J => by norm_num : ∀ _ : J, (0:ℝ) ≤ 1)
        (switchBranchTest_support U v) hsub
      refine alphabetSupport_mono hmul ?_
      dsimp only [t']
      rw [Nat.cast_sub hUcard.le]
      linarith
    have hsum : switchDNFSign terms ρ = fun x => ∑ v : ↥U → Bool, f v x := by
      funext x
      let v₀ : ↥U → Bool := fun i => x i.val
      rw [Finset.sum_eq_single v₀]
      · change _ = f v₀ x
        have e := switch_sign_applyMark_eval terms x (fun i hi => ((hU i).mp hi).1)
        simpa [f,switchBranchTest,v₀,a,ρ'] using e
      · intro v _ hv
        have hv' : (fun i : ↥U => x i.val) ≠ v := fun he => hv he.symm
        simp [f,switchBranchTest,hv']
      · simp
    rw [hsum]
    exact alphabetSupport_finset_sum Finset.univ f htR (fun v _ => hf v)

#print axioms switch_sign_support_of_not_deep
section Walsh
variable {J : Type*} [Fintype J] [DecidableEq J]

def switchWalshCoeff (f : (J → Bool) → ℝ) (U : Finset J) : ℝ :=
  avg (fun x => f x * boolWalsh U x)

theorem boolWalsh_prod_support (S : Finset J) (x : J → Bool) :
    boolWalsh S x = ∏ i ∈ S, if x i then (-1:ℝ) else 1 := by
  unfold boolWalsh
  rw [← Finset.prod_subset (show S ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ hi => by simp [hi])]
  exact Finset.prod_congr rfl (fun i hi => by simp [hi])

theorem switchWalsh_kernel (x y : J → Bool) :
    (∑ U : Finset J, boolWalsh U x * boolWalsh U y) =
      if x = y then (Fintype.card (J → Bool):ℝ) else 0 := by
  classical
  let a (i : J) := (if x i then (-1:ℝ) else 1)*(if y i then (-1:ℝ) else 1)
  simp_rw [boolWalsh_prod_support,← Finset.prod_mul_distrib]
  change (∑ U : Finset J, ∏ i ∈ U,a i) = _
  have hv := Fintype.prod_add a (fun _ => (1:ℝ))
  simp only [Finset.prod_const_one,mul_one] at hv
  rw [← hv]
  by_cases h : x = y
  · subst y
    have ha (i : J) : a i = 1 := by unfold a; split_ifs <;> norm_num
    simp only [ha,if_pos rfl]
    norm_num [Finset.prod_const,Fintype.card_fun,Nat.cast_pow]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      unfold a
      cases hx : x i <;> cases hy : y i <;> simp_all)

theorem switchWalsh_inversion (f : (J → Bool) → ℝ) (x : J → Bool) :
    f x = ∑ U : Finset J, switchWalshCoeff f U * boolWalsh U x := by
  classical
  symm
  unfold switchWalshCoeff avg integral
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (y : J → Bool) (U : Finset J) :
      (weight y*(f y*boolWalsh U y))*boolWalsh U x =
      (weight y*f y)*(boolWalsh U y*boolWalsh U x) := by ring
  simp_rw [he,← Finset.mul_sum,switchWalsh_kernel]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    have hw : weight x * (Fintype.card (J → Bool):ℝ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    calc
      _ = (weight x * (Fintype.card (J → Bool):ℝ))*f x := by ring
      _ = _ := by rw [hw,one_mul]
  · intro y _ h
    simp [h]
  · simp

theorem switchWalshCoeff_from_expansion (f : (J → Bool) → ℝ) (a : Finset J → ℝ)
    (hf : ∀ x, f x = ∑ U : Finset J, a U * boolWalsh U x) (U : Finset J) :
    switchWalshCoeff f U = a U := by
  classical
  unfold switchWalshCoeff avg integral
  simp_rw [hf,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (S : Finset J) :
      (∑ x, weight x * (a S * boolWalsh S x * boolWalsh U x)) =
      a S*avg (fun x => boolWalsh S x*boolWalsh U x) := by
    unfold avg integral
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  simp_rw [he,boolWalsh_orthogonal,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem switchWalsh_parseval (f : (J → Bool) → ℝ) :
    (∑ U : Finset J,(switchWalshCoeff f U)^2) = avg (fun x => (f x)^2) := by
  classical
  calc
    _ = ∑ U : Finset J, switchWalshCoeff f U * avg (fun x => f x*boolWalsh U x) := by
      simp only [pow_two,switchWalshCoeff]
    _ = avg (fun x => f x*(∑ U : Finset J,switchWalshCoeff f U*boolWalsh U x)) := by
      unfold avg integral
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by simp_rw [← switchWalsh_inversion f,pow_two]

def switchFixOutside (S : Finset J) (x : J → Bool) : SwitchRestriction J :=
  fun i => if i ∈ S then none else some (x i)

theorem switchWalsh_fill_product (U S : Finset J) (x y : J → Bool) :
    boolWalsh U (switchFill (switchFixOutside S y) x) =
      boolWalsh (U ∩ S) x * boolWalsh (U \ S) y := by
  unfold boolWalsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> by_cases hui : i ∈ U <;> simp [hi,hui,switchFill,switchFixOutside]

theorem switchWalshCoeff_restriction_eq (f : (J → Bool) → ℝ) (S U : Finset J) (y : J → Bool) :
    switchWalshCoeff (fun x => f (switchFill (switchFixOutside S y) x)) U =
      restrictedWalsh (switchWalshCoeff f) S U y := by
  apply switchWalshCoeff_from_expansion
  intro x
  calc
    _ = ∑ V : Finset J, switchWalshCoeff f V *
      (boolWalsh (V ∩ S) x * boolWalsh (V \ S) y) := by
      rw [switchWalsh_inversion f (switchFill (switchFixOutside S y) x)]
      simp_rw [switchWalsh_fill_product]
    _ = ∑ U : Finset J, restrictedWalsh (switchWalshCoeff f) S U y * boolWalsh U x := by
      symm
      unfold restrictedWalsh
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro V _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      ring

#print axioms switchWalsh_inversion
#print axioms switchWalsh_parseval
#print axioms switchWalshCoeff_restriction_eq

def switchFlip (i : J) : (J → Bool) ≃ (J → Bool) where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv x := by funext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by funext j; by_cases hj : j = i <;> simp [hj]

theorem boolWalsh_switchFlip {U : Finset J} {i : J} (hi : i ∈ U) (x : J → Bool) :
    boolWalsh U (switchFlip i x) = -boolWalsh U x := by
  classical
  simp only [boolWalsh_prod_support]
  let f (x : J → Bool) (j : J) : ℝ := if x j then -1 else 1
  change (∏ j ∈ U,f (switchFlip i x) j) = -(∏ j ∈ U,f x j)
  rw [← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul _ _ hi]
  have he : (∏ j ∈ U.erase i,f (switchFlip i x) j) = ∏ j ∈ U.erase i,f x j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp [f,switchFlip,hne]
  rw [he]
  have hf : f (switchFlip i x) i = -f x i := by
    cases hx : x i <;> norm_num [f,switchFlip,hx]
  rw [hf,mul_neg]

theorem switchWalshCoeff_zero_of_depends (f : (J → Bool) → ℝ) (S U : Finset J)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (hU : ¬ U ⊆ S) :
    switchWalshCoeff f U = 0 := by
  classical
  obtain ⟨i,hi,his⟩ : ∃ i ∈ U, i ∉ S := by
    by_contra! hn
    exact hU (fun i hi => hn i hi)
  have he (x : J → Bool) : f (switchFlip i x) = f x := by
    apply hf
    intro j hj
    have hne : j ≠ i := fun h => his (h ▸ hj)
    simp [switchFlip,hne]
  unfold switchWalshCoeff avg integral
  have hs := (switchFlip i).bijective.sum_comp
    (fun x : J → Bool => weight x*(f x*boolWalsh U x))
  change (∑ x, (weight (switchFlip i x) : ℝ)*(f (switchFlip i x)*boolWalsh U (switchFlip i x))) = _ at hs
  simp_rw [show ∀ x : J → Bool, weight (switchFlip i x) = weight x from fun _ => rfl,
    he,boolWalsh_switchFlip hi,mul_neg,Finset.sum_neg_distrib] at hs
  linarith

theorem switchWalshCoeff_zero_of_support {f : (J → Bool) → ℝ} {D : ℝ}
    (hf : AlphabetSupport (fun _ : J => Bool) (fun _ => 1) D f)
    (U : Finset J) (hU : D < (U.card:ℝ)) : switchWalshCoeff f U = 0 := by
  classical
  obtain ⟨a,ha,hzero,hdep⟩ := hf
  have he (S : Finset J) : switchWalshCoeff (a S) U = 0 := by
    by_cases hc : D < (S.card:ℝ)
    · have hz (x : J → Bool) : a S x = 0 := hzero S (by simpa using hc) x
      simp [switchWalshCoeff,avg,integral,hz]
    · apply switchWalshCoeff_zero_of_depends (a S) S U (hdep S)
      intro hsub
      have hcard : (U.card:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      exact hc (hU.trans_le hcard)
  unfold switchWalshCoeff avg integral
  simp_rw [ha,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun S _ => he S

def switchDegreeTail (t : ℕ) (f : (J → Bool) → ℝ) : ℝ :=
  ∑ U : Finset J, if t ≤ U.card then (switchWalshCoeff f U)^2 else 0

theorem switchDegreeTail_zero_of_not_deep {s : ℕ} (terms : Fin s → SwitchRestriction J)
    (ρ : SwitchRestriction J) (t : ℕ) (ht : 0 < t) (h : ¬ switchDeep terms t ρ) :
    switchDegreeTail t (switchDNFSign terms ρ) = 0 := by
  unfold switchDegreeTail
  apply Finset.sum_eq_zero
  intro U _
  split_ifs with hU
  swap
  · rfl
  have hUr : (t:ℝ) ≤ (U.card:ℝ) := by exact_mod_cast hU
  rw [switchWalshCoeff_zero_of_support (switch_sign_support_of_not_deep terms ρ t ht h) U (by linarith)]
  norm_num

theorem switchDegreeTail_le_one {s : ℕ} (terms : Fin s → SwitchRestriction J)
    (ρ : SwitchRestriction J) (t : ℕ) : switchDegreeTail t (switchDNFSign terms ρ) ≤ 1 := by
  unfold switchDegreeTail
  calc
    _ ≤ ∑ U : Finset J,(switchWalshCoeff (switchDNFSign terms ρ) U)^2 := by
      apply Finset.sum_le_sum
      intro U _
      split_ifs
      · exact le_rfl
      · positivity
    _ = _ := by
      rw [switchWalsh_parseval]
      have h (x : J → Bool) : (switchDNFSign terms ρ x)^2 = 1 := by
        unfold switchDNFSign
        split_ifs <;> norm_num
      simp [avg,integral,h,weight_total]

theorem switchDegreeTail_restriction_avg (f : (J → Bool) → ℝ) (S : Finset J) (t : ℕ) :
    avg (fun y => switchDegreeTail t (fun x => f (switchFill (switchFixOutside S y) x))) =
      ∑ U : Finset J, if t ≤ (U ∩ S).card then (switchWalshCoeff f U)^2 else 0 := by
  classical
  unfold switchDegreeTail
  have havg (g : Finset J → (J → Bool) → ℝ) :
      avg (fun x => ∑ U : Finset J, g U x) = ∑ U : Finset J,avg (g U) := by
    unfold avg integral
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [havg]
  simp_rw [switchWalshCoeff_restriction_eq]
  have h (U : Finset J) :
      (avg fun y => if t ≤ U.card then (restrictedWalsh (switchWalshCoeff f) S U y)^2 else 0) =
        ∑ V : Finset J, if t ≤ U.card ∧ V ∩ S = U then (switchWalshCoeff f V)^2 else 0 := by
    by_cases hU : t ≤ U.card
    · simpa only [if_pos hU,true_and,hU,ite_true] using restrictedWalsh_diagonal (switchWalshCoeff f) S U
    · simp [hU,avg,integral]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V _
  by_cases hV : t ≤ (V∩S).card
  · rw [Finset.sum_eq_single (V∩S)]
    · simp [hV]
    · intro U _ hu
      simp [Ne.symm hu]
    · simp
  · rw [if_neg hV]
    apply Finset.sum_eq_zero
    intro U _
    split_ifs with hU
    swap
    · rfl
    exact (hV (hU.2.symm ▸ hU.1)).elim

#print axioms switchDegreeTail_zero_of_not_deep
#print axioms switchDegreeTail_restriction_avg

def switchRetainedWeight (p : J → ℝ) (S : Finset J) : ℝ :=
  ∏ i, if i ∈ S then p i else 1-p i

def switchPairEquiv : Finset J × (J → Bool) ≃ (J → Bool × Bool) where
  toFun a i := (decide (i ∈ a.1),a.2 i)
  invFun a := (Finset.univ.filter fun i => (a i).1,(fun i => (a i).2))
  left_inv a := by
    apply Prod.ext
    · ext i
      simp
    · rfl
  right_inv a := by
    funext i
    apply Prod.ext
    · by_cases h : (a i).1 = true <;> simp [h]
    · rfl

def switchPairRestriction (b : Bool × Bool) : Option Bool :=
  if b.1 then none else some b.2

def switchPairWeight (p : ℝ) (b : Bool × Bool) : ℝ :=
  (if b.1 then p else 1-p)/2

theorem switchPairWeight_fiber (p : ℝ) (r : Option Bool) :
    (∑ b : Bool × Bool, if switchPairRestriction b = r then switchPairWeight p b else 0) =
      switchLocalWeight p r := by
  rw [Fintype.sum_prod_type]
  cases r with
  | none => norm_num [Fintype.sum_bool,switchPairRestriction,switchPairWeight,switchLocalWeight]
  | some b => cases b <;> norm_num [Fintype.sum_bool,switchPairRestriction,switchPairWeight,switchLocalWeight]

theorem switchPairRestriction_pushforward (p : J → ℝ) (f : SwitchRestriction J → ℝ) :
    (∑ y : J → Bool × Bool, f (fun i => switchPairRestriction (y i)) *
      ∏ i,switchPairWeight (p i) (y i)) =
      ∑ r : SwitchRestriction J,f r * switchProbability p r := by
  classical
  let W := fun (r : SwitchRestriction J) (y : J → Bool × Bool) =>
    ∏ i, if switchPairRestriction (y i) = r i then switchPairWeight (p i) (y i) else 0
  have hW (r : SwitchRestriction J) : (∑ y,W r y) = switchProbability p r := by
    unfold W switchProbability
    rw [← Fintype.prod_sum (fun i b => if switchPairRestriction b = r i then switchPairWeight (p i) b else 0)]
    simp only [switchPairWeight_fiber]
  have h (y : J → Bool × Bool) :
      (∑ r,f r * W r y) = f (fun i => switchPairRestriction (y i)) *
        ∏ i,switchPairWeight (p i) (y i) := by
    rw [Finset.sum_eq_single (fun i => switchPairRestriction (y i))]
    · simp [W]
    · intro r _ hr
      obtain ⟨i,hi⟩ : ∃ i, switchPairRestriction (y i) ≠ r i := by
        by_contra! hh
        exact hr (funext fun i => (hh i).symm)
      unfold W
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]
    · simp
  simp_rw [← h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hW]

theorem switchRestriction_expectation (p : J → ℝ) (f : SwitchRestriction J → ℝ) :
    (∑ S : Finset J,switchRetainedWeight p S * avg (fun y => f (switchFixOutside S y))) =
      ∑ r : SwitchRestriction J,switchProbability p r * f r := by
  classical
  have hw (y : J → Bool) : weight y = ∏ (_i : J), (1/2:ℝ) := by
    unfold weight
    rw [Fintype.card_fun]
    simp [Finset.prod_const,Nat.cast_pow,one_div,inv_pow]
  calc
    _ = ∑ a : Finset J × (J → Bool),
        f (fun i => switchPairRestriction (switchPairEquiv a i)) *
          ∏ i, switchPairWeight (p i) (switchPairEquiv a i) := by
      rw [Fintype.sum_prod_type]
      unfold avg integral
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro y _
      have e : (fun i => switchPairRestriction (switchPairEquiv (S,y) i)) = switchFixOutside S y := by
        funext i
        by_cases hi : i ∈ S <;> simp [switchPairEquiv,switchPairRestriction,switchFixOutside,hi]
      rw [e,hw,switchRetainedWeight,← mul_assoc,← Finset.prod_mul_distrib]
      unfold switchPairWeight
      change _ = _ * ∏ i, ((if decide (i∈S) = true then p i else 1-p i)/2)
      simp only [decide_eq_true_eq,div_eq_mul_inv,one_mul]
      ring
    _ = ∑ y : J → Bool × Bool,
        f (fun i => switchPairRestriction (y i)) * ∏ i,switchPairWeight (p i) (y i) :=
      switchPairEquiv.bijective.sum_comp
        (fun y : J → Bool × Bool => f (fun i => switchPairRestriction (y i)) *
          ∏ i,switchPairWeight (p i) (y i))
    _ = _ := by rw [switchPairRestriction_pushforward]; simp_rw [mul_comm]

/-- The total restricted squared Walsh mass above degree t has the exact
weight on each original coefficient predicted by the restriction model. -/
theorem switchExpectedTail_eq (p : J → ℝ) (f : (J → Bool) → ℝ) (t : ℕ) :
    (∑ ρ : SwitchRestriction J,switchProbability p ρ *
        switchDegreeTail t (fun x => f (switchFill ρ x))) =
      ∑ U : Finset J,(switchWalshCoeff f U)^2 *
        (∑ S : Finset J,if t ≤ (U∩S).card then switchRetainedWeight p S else 0) := by
  rw [← switchRestriction_expectation p
    (fun ρ => switchDegreeTail t (fun x => f (switchFill ρ x)))]
  simp_rw [switchDegreeTail_restriction_avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> ring

#print axioms switchRestriction_expectation
#print axioms switchExpectedTail_eq

theorem switchExpectedTail_sign_le {s : ℕ}
    (p : J → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (terms : Fin s → SwitchRestriction J)
    (hp : ∀ j, ∑ i ∈ switchTermSupport (terms j),p i ≤ 1/100)
    (t : ℕ) (ht : 0 < t) :
    (∑ U : Finset J,(switchWalshCoeff (switchDNFSign terms (fun _ => none)) U)^2 *
       (∑ S : Finset J,if t ≤ (U ∩ S).card then switchRetainedWeight p S else 0)) ≤ (1/2:ℝ)^t := by
  classical
  rw [← switchExpectedTail_eq]
  have hcomp (ρ : SwitchRestriction J) :
      (fun x => switchDNFSign terms (fun _ => none) (switchFill ρ x)) = switchDNFSign terms ρ := by
    funext x
    simp [switchDNFSign,switchFill]
  simp_rw [hcomp]
  calc
    _ ≤ ∑ ρ : SwitchRestriction J, if switchDeep terms t ρ then switchProbability p ρ else 0 := by
      apply Finset.sum_le_sum
      intro ρ _
      by_cases hd : switchDeep terms t ρ
      · rw [if_pos hd]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (switchDegreeTail_le_one terms ρ t)
          (switchProbability_nonneg hp₀ hp₁ ρ)
      · rw [switchDegreeTail_zero_of_not_deep terms ρ t ht hd,if_neg hd,mul_zero]
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      exact switching_tail_of_canonical_paths p hp₀ hp₁ terms hp t ht

/-- Exact Bernoulli estimate used to pass from restricted degree to weighted
cost in the original Fourier expansion. -/
def SwitchRetentionLower : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ) (U : Finset I) (t : ℕ),
    (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
    2*((t:ℝ)+1) ≤ ∑ i ∈ U,p i →
    (1/2:ℝ) ≤ ∑ S : Finset I,if t ≤ (U∩S).card then switchRetainedWeight p S else 0

def switchRelevant {s : ℕ} (terms : Fin s → SwitchRestriction J) : Finset J :=
  Finset.univ.filter fun i => ∃ j, i ∈ switchTermSupport (terms j)

theorem switchSign_depends_relevant {s : ℕ} (terms : Fin s → SwitchRestriction J)
    (x y : J → Bool) (hxy : ∀ i ∈ switchRelevant terms, x i = y i) :
    switchDNFSign terms (fun _ => none) x = switchDNFSign terms (fun _ => none) y := by
  have he : (∃ j : Fin s, ∀ i b, terms j i = some b → x i = b) ↔
      (∃ j : Fin s, ∀ i b, terms j i = some b → y i = b) := by
    have hr (j : Fin s) (i : J) (b : Bool) (hb : terms j i = some b) : i ∈ switchRelevant terms :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,by simp [switchTermSupport,hb]⟩
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,fun i b hb => (hxy i (hr j i b hb)).symm.trans (hj i b hb)⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,fun i b hb => (hxy i (hr j i b hb)).trans (hj i b hb)⟩
  unfold switchDNFSign
  have hf : (∃ j : Fin s, ∀ i b, terms j i = some b → switchFill (fun _ => none) x i = b) ↔
      (∃ j : Fin s, ∀ i b, terms j i = some b → switchFill (fun _ => none) y i = b) := by
    simpa only [switchFill,Option.getD_none] using he
  by_cases hx : ∃ j : Fin s, ∀ i b, terms j i = some b → switchFill (fun _ => none) x i = b
  · rw [if_pos hx,if_pos (hf.mp hx)]
  · rw [if_neg hx,if_neg (fun hy => hx (hf.mpr hy))]

theorem switchRetainedWeight_nonneg (p : J → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (S : Finset J) :
    0 ≤ switchRetainedWeight p S := by
  unfold switchRetainedWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [hp₀ i,hp₁ i]

end Walsh

/-- The weighted Boolean sign estimate, retaining only the separately stated
Bernoulli concentration inequality as an input. -/
theorem switchLiteralSignTail_of_retention (hret : SwitchRetentionLower)
    {J : Type} [Fintype J] [DecidableEq J] {s : ℕ}
    (terms : Fin s → SwitchRestriction J) (m : J → ℝ) (W : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hW : 0 < W)
    (hWterms : ∀ j, ∑ i ∈ switchTermSupport (terms j),m i ≤ W) (t : ℕ) :
    (∑ U : Finset J, if 200*W*(1+(t:ℝ)) < ∑ i ∈ U,m i then
      (switchWalshCoeff (switchDNFSign terms (fun _ => none)) U)^2 else 0) ≤
      2*Real.exp (-(t:ℝ)*Real.log 2) := by
  classical
  let f := switchDNFSign terms (fun _ => none)
  let T := switchRelevant terms
  let p (i : J) := if i ∈ T then m i/(100*W) else 0
  let P (U : Finset J) := ∑ S : Finset J,if t ≤ (U∩S).card then switchRetainedWeight p S else 0
  have hp₀ (i : J) : 0 ≤ p i := by unfold p; split_ifs <;> positivity [hm i]
  have hp₁ (i : J) : p i ≤ 1 := by
    unfold p
    split_ifs with hi
    · obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
      have hmi := (Finset.single_le_sum (fun k (_ : k ∈ switchTermSupport (terms j)) => hm k) hj).trans (hWterms j)
      exact (div_le_one (by positivity)).mpr (by linarith)
    · norm_num
  have he (V : Finset J) (hVT : V ⊆ T) : (∑ i ∈ V,p i) = (∑ i ∈ V,m i)/(100*W) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i hi => if_pos (hVT hi))
  have hP₀ (U : Finset J) : 0 ≤ P U := by
    apply Finset.sum_nonneg
    intro S _
    split_ifs
    · exact switchRetainedWeight_nonneg p hp₀ hp₁ S
    · exact le_rfl
  have hpow : (1/2:ℝ)^t = Real.exp (-(t:ℝ)*Real.log 2) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_one]
    congr 1
    ring
  by_cases ht : 0 < t
  swap
  · have ht0 : t = 0 := by omega
    subst t
    calc
      _ ≤ ∑ U : Finset J,(switchWalshCoeff f U)^2 := by
        apply Finset.sum_le_sum
        intro U _
        split_ifs
        · exact le_rfl
        · positivity
      _ = 1 := by
        rw [switchWalsh_parseval]
        have hs (x : J → Bool) : (f x)^2 = 1 := by
          unfold f switchDNFSign
          split_ifs <;> norm_num
        simp [avg,integral,hs,weight_total]
      _ ≤ _ := by norm_num
  have hpt (j : Fin s) : (∑ i ∈ switchTermSupport (terms j),p i) ≤ 1/100 := by
    rw [he (switchTermSupport (terms j)) (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hi⟩)]
    apply (div_le_iff₀ (by positivity)).mpr
    convert hWterms j using 1
    ring
  calc
    _ ≤ 2*(∑ U : Finset J,(switchWalshCoeff f U)^2*P U) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U _
      by_cases hUT : U ⊆ T
      swap
      · have hz := switchWalshCoeff_zero_of_depends f T U (switchSign_depends_relevant terms) hUT
        simp [f] at hz
        simp [f,hz]
      split_ifs with hcost
      · have hμ : 2*((t:ℝ)+1) ≤ ∑ i ∈ U,p i := by
          rw [he U hUT]
          apply (le_div_iff₀ (by positivity)).mpr
          calc
            _ = 200*W*(1+(t:ℝ)) := by ring
            _ ≤ _ := hcost.le
        have hplo := hret J p U t hp₀ hp₁ hμ
        have hmul : (1:ℝ) ≤ 2*P U := by change (1/2:ℝ) ≤ P U at hplo; linarith
        calc
          _ ≤ (switchWalshCoeff f U)^2*(2*P U) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul (sq_nonneg (switchWalshCoeff f U))
          _ = _ := by ring
      · positivity [hP₀ U]
    _ ≤ 2*(1/2:ℝ)^t := mul_le_mul_of_nonneg_left (switchExpectedTail_sign_le p hp₀ hp₁ terms hpt t ht) (by norm_num)
    _ = _ := by rw [hpow]

#print axioms switchExpectedTail_sign_le
#print axioms switchLiteralSignTail_of_retention

end
end QuarterBarrier.Manuscript
