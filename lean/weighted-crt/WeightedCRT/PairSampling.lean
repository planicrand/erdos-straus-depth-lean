import WeightedCRT.WeightedFourierConcentration

/-! Exact second moment of the two-sample Boolean restriction of a product
orthonormal basis. The coordinate basis may be any real orthonormal basis
with constant first vector. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

private theorem sum_prod_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (f : ∀ i, A i → ℝ) :
    (∑ x : (∀ i, A i), ∏ i, f i (x i)) = ∏ i, ∑ a : A i, f i a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

def mean {A : Type*} [Fintype A] (μ f : A → ℝ) : ℝ := ∑ x, μ x*f x

def pairMean {A : Type*} [Fintype A] (μ : A → ℝ) (f : A × A → ℝ) : ℝ :=
  ∑ x, (μ x.1*μ x.2)*f x

def signedHalf (b : Bool) : ℝ := if b then -1 else 1

def pairLocal {A : Type*} (f : A → ℝ) (b : Bool) (x : A × A) : ℝ :=
  (f x.1 + signedHalf b*f x.2)/2

private theorem signedHalf_sq (b : Bool) : signedHalf b ^ 2 = 1 := by
  cases b <;> norm_num [signedHalf]

private theorem pairMean_separate {A : Type*} [Fintype A]
    (μ f g : A → ℝ) : pairMean μ (fun x => f x.1*g x.2) = mean μ f*mean μ g := by
  unfold pairMean mean
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _; ring

private theorem pairMean_add {A : Type*} [Fintype A] (μ : A → ℝ) (f g : A × A → ℝ) :
    pairMean μ (fun x => f x+g x) = pairMean μ f+pairMean μ g := by
  simp only [pairMean, mul_add, Finset.sum_add_distrib]

private theorem pairMean_smul {A : Type*} [Fintype A] (μ : A → ℝ) (f : A × A → ℝ) (c : ℝ) :
    pairMean μ (fun x => c*f x) = c*pairMean μ f := by
  unfold pairMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _; ring

/-- Two independent samples give the local covariance identity. -/
theorem pairLocal_cross {A : Type*} [Fintype A] (μ f g : A → ℝ) (b : Bool)
    (hn : mean μ (fun _ => 1)=1) :
    pairMean μ (fun x => pairLocal f b x * pairLocal g b x) =
      (mean μ (fun x => f x*g x) + signedHalf b*mean μ f*mean μ g)/2 := by
  have he : (fun x : A × A => pairLocal f b x * pairLocal g b x) =
      fun x => (1/4:ℝ)*(((f x.1*g x.1)*1+1*(f x.2*g x.2))+
        signedHalf b*(f x.1*g x.2+g x.1*f x.2)) := by
    funext x
    cases b <;> simp [pairLocal,signedHalf] <;> ring
  rw [he]
  simp_rw [pairMean_smul, pairMean_add]
  rw [pairMean_separate μ (fun x => f x*g x) (fun _ => 1),
      pairMean_separate μ (fun _ => 1) (fun x => f x*g x), hn]
  rw [pairMean_smul μ (fun x => f x.1*g x.2+g x.1*f x.2) (signedHalf b),
    pairMean_add μ (fun x => f x.1*g x.2) (fun x => g x.1*f x.2),
    pairMean_separate μ f g, pairMean_separate μ g f]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A J : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (J i)]

def basisSupport (z : ∀ i, J i) (k : ∀ i, J i) : Finset ι :=
  Finset.univ.filter (fun i => k i ≠ z i)

def basisProd (ψ : ∀ i, J i → A i → ℝ) (k : ∀ i, J i) (x : ∀ i, A i) : ℝ :=
  ∏ i, ψ i (k i) (x i)

def pairLaw (μ : ∀ i, A i → ℝ) (x : ∀ i, A i × A i) : ℝ :=
  ∏ i, μ i (x i).1 * μ i (x i).2

def pairedBasis (ψ : ∀ i, J i → A i → ℝ) (k : ∀ i, J i)
    (T : Finset ι) (x : ∀ i, A i × A i) : ℝ :=
  ∏ i, pairLocal (ψ i (k i)) (decide (i ∈ T)) (x i)

def sample (x : ∀ i, A i × A i) (b : ι → Bool) (i : ι) : A i :=
  if b i then (x i).2 else (x i).1

def boolFactor (T : Finset ι) (i : ι) (b : Bool) : ℝ :=
  if i ∈ T then signedHalf b/2 else 1/2

/-- A normalized Walsh coefficient of the random two-sample function. -/
def sampledCoeff (f : (∀ i, A i) → ℝ) (T : Finset ι) (x : ∀ i, A i × A i) : ℝ :=
  ∑ b : ι → Bool, f (sample x b) * ∏ i, boolFactor T i (b i)

-- The following factorization is written independently of a Boolean basis
-- implementation, to avoid any dependency on an enumeration of ι.
theorem sampledCoeff_basis (ψ : ∀ i, J i → A i → ℝ) (k : ∀ i, J i)
    (T : Finset ι) (x : ∀ i, A i × A i) :
    sampledCoeff (basisProd ψ k) T x = pairedBasis ψ k T x := by
  classical
  unfold sampledCoeff basisProd pairedBasis
  simp only [← Finset.prod_mul_distrib]
  let q (i : ι) (v : Bool) : ℝ := ψ i (k i) (if v then (x i).2 else (x i).1) * boolFactor T i v
  change (∑ b : ι → Bool, ∏ i, q i (b i)) = _
  rw [sum_prod_factor q]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ T <;>
    simp [q, Fintype.sum_bool, sample, boolFactor, pairLocal, signedHalf, hi] <;> ring

theorem sampledCoeff_expansion (ψ : ∀ i, J i → A i → ℝ)
    (c : (∀ i, J i) → ℝ) (f : (∀ i, A i) → ℝ)
    (hf : ∀ x, f x = ∑ k, c k * basisProd ψ k x)
    (T : Finset ι) (x : ∀ i, A i × A i) :
    sampledCoeff f T x = ∑ k, c k * pairedBasis ψ k T x := by
  classical
  simp_rw [← sampledCoeff_basis]
  unfold sampledCoeff
  -- rewrite only f, not basisProd on the right-hand side
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _; ring

/-- The per-coordinate covariance of the sampled basis is zero for distinct
indices; for a nonconstant basis vector both signs have energy 1/2. -/
theorem local_pair_orthogonal (μ : ∀ i, A i → ℝ) (ψ : ∀ i, J i → A i → ℝ)
    (z : ∀ i, J i)
    (hn : ∀ i, mean (μ i) (fun _ => 1)=1)
    (hm : ∀ i j, mean (μ i) (ψ i j) = if j=z i then 1 else 0)
    (ho : ∀ i j k, mean (μ i) (fun x => ψ i j x*ψ i k x) = if j=k then 1 else 0)
    (i : ι) (j k : J i) (b : Bool) :
    pairMean (μ i) (fun x => pairLocal (ψ i j) b x*pairLocal (ψ i k) b x) =
      if j=k then (if j=z i then (if b then 0 else 1) else 1/2) else 0 := by
  rw [pairLocal_cross _ _ _ _ (hn i), hm, hm, ho]
  by_cases h : j=k
  · subst k
    by_cases hz : j=z i <;> cases b <;> norm_num [hz,signedHalf]
  · have hh : j ≠ z i ∨ k ≠ z i := by by_contra! H; exact h (H.1.trans H.2.symm)
    rcases hh with hh | hh <;> simp [h,hh]

/-- Global covariance, before expanding the squared spectral sum. -/
theorem pairedBasis_cross (μ : ∀ i, A i → ℝ) (ψ : ∀ i, J i → A i → ℝ)
    (z : ∀ i, J i)
    (hn : ∀ i, mean (μ i) (fun _ => 1)=1)
    (hm : ∀ i j, mean (μ i) (ψ i j) = if j=z i then 1 else 0)
    (ho : ∀ i j k, mean (μ i) (fun x => ψ i j x*ψ i k x) = if j=k then 1 else 0)
    (k l : ∀ i, J i) (T : Finset ι) :
    (∑ x, pairLaw μ x * pairedBasis ψ k T x * pairedBasis ψ l T x) =
      if k=l then (if T ⊆ basisSupport z k then (1/2:ℝ)^(basisSupport z k).card else 0) else 0 := by
  classical
  have he : (∑ x, pairLaw μ x * pairedBasis ψ k T x * pairedBasis ψ l T x) =
      ∏ i, pairMean (μ i) (fun x => pairLocal (ψ i (k i)) (decide (i ∈ T)) x*
          pairLocal (ψ i (l i)) (decide (i ∈ T)) x) := by
    unfold pairLaw pairedBasis pairMean
    calc
      _ = ∑ x : (∀ i, A i × A i), ∏ i, (μ i (x i).1*μ i (x i).2)*
          (pairLocal (ψ i (k i)) (decide (i ∈ T)) (x i)*
           pairLocal (ψ i (l i)) (decide (i ∈ T)) (x i)) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [Finset.prod_mul_distrib]
        ring
      _ = _ := sum_prod_factor (fun i (y : A i × A i) => (μ i y.1*μ i y.2) *
          (pairLocal (ψ i (k i)) (decide (i ∈ T)) y *
           pairLocal (ψ i (l i)) (decide (i ∈ T)) y))
  rw [he]
  simp_rw [local_pair_orthogonal μ ψ z hn hm ho]
  by_cases hkl : k=l
  · subst l
    rw [if_pos rfl]
    simp only [if_true]
    by_cases hT : T ⊆ basisSupport z k
    · rw [if_pos hT]
      have hp : (∏ i, if k i=z i then (if decide (i ∈ T) then (0:ℝ) else 1) else 1/2) =
          ∏ i, if i ∈ basisSupport z k then (1/2:ℝ) else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hki : k i=z i
        · have hnT : i ∉ T := fun hi => (Finset.mem_filter.mp (hT hi)).2 hki
          simp [basisSupport,hki,hnT]
        · simp [basisSupport,hki]
      rw [hp, ← Finset.prod_filter]
      simp
    · rw [if_neg hT]
      obtain ⟨i,hiT,hiS⟩ : ∃ i ∈ T, i ∉ basisSupport z k := by
        by_contra! h; exact hT h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hki : k i=z i := by simpa [basisSupport] using hiS
      simp [hki,hiT]
  · rw [if_neg hkl]
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! h; exact hkl (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The exact two-sample thinning identity for a real product orthonormal
basis, including all cross terms. `hf` is Fourier inversion, not a tail bound. -/
theorem sampledCoeff_sq (μ : ∀ i, A i → ℝ) (ψ : ∀ i, J i → A i → ℝ)
    (z : ∀ i, J i)
    (hn : ∀ i, mean (μ i) (fun _ => 1)=1)
    (hm : ∀ i j, mean (μ i) (ψ i j) = if j=z i then 1 else 0)
    (ho : ∀ i j k, mean (μ i) (fun x => ψ i j x*ψ i k x) = if j=k then 1 else 0)
    (c : (∀ i, J i) → ℝ) (f : (∀ i, A i) → ℝ)
    (hf : ∀ x, f x = ∑ k, c k * basisProd ψ k x) (T : Finset ι) :
    (∑ x, pairLaw μ x * (sampledCoeff f T x)^2) =
      ∑ k, if T ⊆ basisSupport z k then (1/2:ℝ)^(basisSupport z k).card * (c k)^2 else 0 := by
  classical
  simp_rw [sampledCoeff_expansion ψ c f hf]
  have hsum : (∑ x, pairLaw μ x * (∑ k, c k * pairedBasis ψ k T x)^2) =
      ∑ k, ∑ l, c k*c l*(∑ x, pairLaw μ x*pairedBasis ψ k T x*pairedBasis ψ l T x) := by
    calc
      _ = ∑ x, ∑ k, ∑ l, c k*c l*(pairLaw μ x*pairedBasis ψ k T x*pairedBasis ψ l T x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        -- expand both finite sums, then move the scalar factor into them
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _; ring
      _ = ∑ k, ∑ x, ∑ l, c k*c l*(pairLaw μ x*pairedBasis ψ k T x*pairedBasis ψ l T x) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  rw [hsum]
  simp_rw [pairedBasis_cross μ ψ z hn hm ho]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · simp only [if_pos rfl]
    split_ifs <;> ring
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- Normalization of the independent two-sample law. -/
theorem pairLaw_total (μ : ∀ i, A i → ℝ)
    (hn : ∀ i, mean (μ i) (fun _ => 1)=1) : (∑ x, pairLaw μ x)=1 := by
  unfold pairLaw
  rw [sum_prod_factor (fun i (y : A i × A i) => μ i y.1 * μ i y.2)]
  have h (i : ι) : (∑ x : A i × A i, μ i x.1*μ i x.2)=1 := by
    rw [Fintype.sum_prod_type]
    have hh : (∑ a, μ i a)=1 := by simpa [mean] using hn i
    simp_rw [← Finset.mul_sum]
    simp [hh]
  simp [h]

theorem pairLaw_nonneg (μ : ∀ i, A i → ℝ) (h : ∀ i x, 0 ≤ μ i x)
    (x : ∀ i, A i × A i) : 0 ≤ pairLaw μ x :=
  Finset.prod_nonneg fun i _ => mul_nonneg (h i _) (h i _)

/-- Half-subset symmetry in weighted degree: if a support has weight >2D,
then at least half its subsets have weight >D. No concentration estimate
for the individual weights is required. -/
theorem weighted_half_subsets (S : Finset ι) (w : ι → ℝ) (D : ℝ)
    (hS : 2*D < ∑ i ∈ S, w i) :
    (1:ℝ)/2 ≤ ((S.powerset.filter (fun T => D < ∑ i ∈ T, w i)).card:ℝ)*(1/2:ℝ)^S.card := by
  classical
  let L := S.powerset.filter (fun T => (∑ i ∈ T, w i) ≤ D)
  let H := S.powerset.filter (fun T => D < ∑ i ∈ T, w i)
  have hinj : L.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn (fun T => S \ T)
    · intro T hT
      obtain ⟨ht,hw⟩ := Finset.mem_filter.mp hT
      have hsub := Finset.mem_powerset.mp ht
      have hsum := Finset.sum_sdiff (f := w) hsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, by linarith⟩
    · intro T hT U hU he
      have ht := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      ext i
      by_cases hi : i ∈ S
      · change S \ T = S \ U at he
        have hmem : i ∈ S \ T ↔ i ∈ S \ U := by rw [he]
        simp [hi] at hmem
        tauto
      · exact iff_of_false (fun h => hi (ht h)) (fun h => hi (hu h))
  have hdis : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro T hT hH
    exact (not_lt_of_ge (Finset.mem_filter.mp hT).2) (Finset.mem_filter.mp hH).2
  have hUnion : L ∪ H = S.powerset := by
    ext T
    simp only [L,H,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hT
      rcases le_or_gt (∑ i ∈ T, w i) D with h | h
      · exact Or.inl ⟨hT,h⟩
      · exact Or.inr ⟨hT,h⟩
  have hc : L.card+H.card=2^S.card := by
    rw [← Finset.card_union_of_disjoint hdis,hUnion,Finset.card_powerset]
  have hc' : (2:ℝ)^S.card ≤ 2*(H.card:ℝ) := by exact_mod_cast (show 2^S.card ≤ 2*H.card by omega)
  have hh := mul_le_mul_of_nonneg_right hc' (show 0 ≤ (1/2:ℝ)^S.card by positivity)
  have he : (2:ℝ)^S.card*(1/2:ℝ)^S.card=1 := by rw [← mul_pow]; norm_num
  have hh' : 1 ≤ 2*((H.card:ℝ)*(1/2:ℝ)^S.card) := by
    calc
      1 = (2:ℝ)^S.card*(1/2:ℝ)^S.card := he.symm
      _ ≤ (2*(H.card:ℝ))*(1/2:ℝ)^S.card := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by ring
  change (1:ℝ)/2 ≤ (H.card:ℝ)*(1/2:ℝ)^S.card
  linarith

/-- If every random-pair Boolean function has weighted Fourier tail ≤δ,
then the original finite-alphabet function has tail ≤2δ at twice the
cutoff. This is the route that needs only ordinary Boolean LMN after parity
lifting. The premise is about the actual sampled functions, not an abstract
spectral measure. -/
theorem alphabet_tail_of_sampled (μ : ∀ i, A i → ℝ) (ψ : ∀ i, J i → A i → ℝ)
    (z : ∀ i, J i) (w : ι → ℝ) (D δ : ℝ)
    (hn : ∀ i, mean (μ i) (fun _ => 1)=1) (hμ : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i j, mean (μ i) (ψ i j) = if j=z i then 1 else 0)
    (ho : ∀ i j k, mean (μ i) (fun x => ψ i j x*ψ i k x) = if j=k then 1 else 0)
    (c : (∀ i, J i) → ℝ) (f : (∀ i, A i) → ℝ)
    (hf : ∀ x, f x = ∑ k, c k * basisProd ψ k x)
    (ht : ∀ x, (∑ T : Finset ι, if D < ∑ i ∈ T, w i then (sampledCoeff f T x)^2 else 0) ≤ δ) :
    (∑ k, if 2*D < ∑ i ∈ basisSupport z k, w i then (c k)^2 else 0) ≤ 2*δ := by
  classical
  let I : Finset (Finset ι) := Finset.univ.filter (fun T => D < ∑ i ∈ T, w i)
  have havg : (∑ x, pairLaw μ x * ∑ T ∈ I, (sampledCoeff f T x)^2) ≤ δ := by
    calc
      _ ≤ ∑ x, pairLaw μ x * δ := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (pairLaw_nonneg μ hμ x)
        simpa [I,Finset.sum_filter] using ht x
      _ = _ := by rw [← Finset.sum_mul, pairLaw_total μ hn, one_mul]
  have heq : (∑ x, pairLaw μ x * ∑ T ∈ I, (sampledCoeff f T x)^2) =
      ∑ k, (c k)^2 * (((basisSupport z k).powerset.filter (fun T => D < ∑ i ∈ T, w i)).card:ℝ)*
        (1/2:ℝ)^(basisSupport z k).card := by
    calc
      _ = ∑ T ∈ I, ∑ x, pairLaw μ x * (sampledCoeff f T x)^2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ T ∈ I, ∑ k, if T ⊆ basisSupport z k then (1/2:ℝ)^(basisSupport z k).card*(c k)^2 else 0 := by
        apply Finset.sum_congr rfl
        intro T _; exact sampledCoeff_sq μ ψ z hn hm ho c f hf T
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hs : I.filter (fun T => T ⊆ basisSupport z k) =
            (basisSupport z k).powerset.filter (fun T => D < ∑ i ∈ T, w i) := by
          ext T; simp [I, and_comm]
        rw [hs]; ring
  rw [heq] at havg
  have hmain : (1/2:ℝ)*(∑ k, if 2*D < ∑ i ∈ basisSupport z k, w i then (c k)^2 else 0) ≤ δ := by
    rw [Finset.mul_sum]
    apply le_trans _ havg
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : 2*D < ∑ i ∈ basisSupport z k, w i
    · rw [if_pos hk]
      rw [mul_comm (1/2:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (weighted_half_subsets (basisSupport z k) w D hk) (sq_nonneg _)
    · rw [if_neg hk,mul_zero]; positivity
  linarith

end
end WeightedCRT
