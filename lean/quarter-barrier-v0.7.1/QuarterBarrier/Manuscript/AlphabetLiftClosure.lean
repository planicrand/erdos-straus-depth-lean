import QuarterBarrier.Manuscript.WeightedClosure
import QuarterBarrier.Manuscript.SamplingClosure
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem avg_scale {Y : Type*} [Fintype Y] (a : ℝ) (f : Y → ℝ) :
    avg (fun x => a*f x) = a*avg f := by
  unfold avg integral
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

private theorem avg_sum {Y J : Type*} [Fintype Y] [Fintype J] (f : J → Y → ℝ) :
    avg (fun x => ∑ j, f j x) = ∑ j, avg (f j) := by
  unfold avg integral
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem avg_prod_pi {J : Type*} [Fintype J] [DecidableEq J]
    {Y : J → Type*} [∀ j, Fintype (Y j)] (f : ∀ j, Y j → ℝ) :
    avg (fun x : ∀ j, Y j => ∏ j, f j (x j)) = ∏ j, avg (f j) := by
  have hw (x : ∀ j, Y j) : weight x = ∏ j, weight (x j) := by
    simp [weight,Fintype.card_pi,Nat.cast_prod,Finset.prod_inv_distrib]
  unfold avg integral
  simp_rw [hw,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (y : Y i) => weight y*f i y)).symm

private theorem avg_weight_card {Y : Type*} [Fintype Y] [Nonempty Y] (y : Y) :
    weight y * (Fintype.card Y : ℝ) = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem avg_bilinear {Y J : Type*} [Fintype Y] [Fintype J]
    (a b : J → ℝ) (u v : J → Y → ℝ) :
    avg (fun x => (∑ j, a j * u j x)*(∑ j, b j * v j x)) =
      ∑ j, ∑ k, a j*b k*avg (fun x => u j x*v k x) := by
  calc
    _ = avg (fun x => ∑ j, ∑ k, (a j*b k)*(u j x*v k x)) := by
      congr 1
      ext x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by simp_rw [avg_sum,avg_scale]

/-- Orthonormal finite alphabet basis under normalized counting measure,
including its completeness kernel and distinguished constant index. -/
structure UniformAlphabetBasis (Y : Type*) [Fintype Y] where
  constant : Y
  value : Y → Y → ℝ
  constant_value : ∀ x, value constant x = 1
  pairing : ∀ a b, avg (fun x => value a x * value b x) =
    if a = b then 1 else 0
  kernel : ∀ x y, (∑ a, value a x * value a y) =
    if x = y then (Fintype.card Y : ℝ) else 0

private theorem local_basis_exists (Y : Type*) [Fintype Y] [Nonempty Y] :
    Nonempty (UniformAlphabetBasis Y) := by
  classical
  let N : ℝ := Fintype.card Y
  let c : ℝ := Real.sqrt N
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < c := Real.sqrt_pos.mpr hN
  have hcc : c*c = N := by rw [← pow_two]; exact Real.sq_sqrt hN.le
  let a : Y := Classical.choice ‹Nonempty Y›
  let e : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun _ => c⁻¹)
  have hself : inner ℝ e e = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    change (∑ _ : Y, c⁻¹*c⁻¹) = 1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change N*(c⁻¹*c⁻¹) = 1
    rw [← mul_inv,hcc,mul_inv_cancel₀ hN.ne']
  let V : Y → EuclideanSpace ℝ Y := fun _ => e
  have hv : Orthonormal ℝ (({a} : Set Y).domRestrict V) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    rw [if_pos hij]
    exact hself
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb₀ : b a = e := hb a rfl
  have bpair (i j : Y) : (∑ x, b i x*b j x) = if i = j then 1 else 0 := by
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial, mul_comm] using h
  have bkernel (x y : Y) :
      (∑ j, b j x * b j y) = if x = y then 1 else 0 := by
    have h := b.sum_repr (EuclideanSpace.single x (1:ℝ))
    have hh := congrArg (fun z : EuclideanSpace ℝ Y => z y) h
    simp only [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq, mul_one] at hh
    simpa [WithLp.ofLp_sum,WithLp.ofLp_smul, mul_comm, eq_comm] using hh
  refine ⟨⟨a,fun j x => c*b j x,fun x => ?_,fun i j => ?_,fun x y => ?_⟩⟩
  · change c*b a x = 1
    rw [hb₀]
    exact mul_inv_cancel₀ hc.ne'
  · unfold avg integral
    have he (x : Y) : weight x*(c*b i x*(c*b j x)) = b i x*b j x := by
      change N⁻¹*(c*b i x*(c*b j x)) = _
      calc _ = (N⁻¹*(c*c))*(b i x*b j x) := by ring
           _ = _ := by rw [hcc,inv_mul_cancel₀ hN.ne',one_mul]
    simp_rw [he]
    exact bpair i j
  · have hh (j : Y) : c*b j x*(c*b j y) = N*(b j x*b j y) := by
      rw [← hcc]; ring
    simp_rw [hh, ← Finset.mul_sum, bkernel]
    split_ifs <;> simp [N]

section Tensor

variable {I : Type*} [Fintype I] [DecidableEq I]
  {Y : I → Type*} [∀ i, Fintype (Y i)]
  (b : ∀ i, UniformAlphabetBasis (Y i))

private def tensorValue (k x : ∀ i, Y i) : ℝ :=
  ∏ i, (b i).value (k i) (x i)

private def tensorSupports (k : ∀ i, Y i) : Finset I :=
  Finset.univ.filter fun i => k i ≠ (b i).constant

private def tensorCoeff (f : (∀ i, Y i) → ℝ) (k : ∀ i, Y i) : ℝ :=
  avg (fun x => f x * tensorValue b k x)

def walshCoeff (f : (I → Bool) → ℝ) (U : Finset I) : ℝ :=
  avg (fun x => f x * boolWalsh U x)

private theorem tensor_orthogonality (k l : ∀ i, Y i) :
    avg (fun x => tensorValue b k x*tensorValue b l x) = if k = l then 1 else 0 := by
  classical
  unfold tensorValue
  simp_rw [← Finset.prod_mul_distrib]
  rw [avg_prod_pi (fun i (x : Y i) => (b i).value (k i) x * (b i).value (l i) x)]
  simp_rw [UniformAlphabetBasis.pairing]
  by_cases h : k = l
  · subst l; simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! ht
      exact h (funext ht)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem tensor_kernel (x y : ∀ i, Y i) :
    (∑ k, tensorValue b k x*tensorValue b k y) =
      if x = y then (Fintype.card (∀ i, Y i) : ℝ) else 0 := by
  classical
  unfold tensorValue
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => (b i).value k (x i)*(b i).value k (y i))]
  simp_rw [UniformAlphabetBasis.kernel]
  by_cases h : x = y
  · subst y; simp [Fintype.card_pi,Nat.cast_prod]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! ht
      exact h (funext ht)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem tensor_reconstruct [∀ i, Nonempty (Y i)] (f : (∀ i, Y i) → ℝ)
    (x : ∀ i, Y i) : f x = ∑ k, tensorCoeff b f k * tensorValue b k x := by
  classical
  symm
  unfold tensorCoeff avg integral
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (y k : ∀ i, Y i) :
      (weight y*(f y*tensorValue b k y))*tensorValue b k x =
        (weight y*f y)*(tensorValue b k y*tensorValue b k x) := by ring
  simp_rw [he,← Finset.mul_sum,tensor_kernel]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    calc _ = (weight x* (Fintype.card (∀ i, Y i):ℝ))*f x := by ring
         _ = _ := by rw [avg_weight_card,one_mul]
  · intro y _ h
    simp [h]
  · simp

private def samplePoint (samples : ∀ i, Y i × Y i) (bits : I → Bool) : ∀ i, Y i :=
  fun i => if bits i then (samples i).2 else (samples i).1

private def sampleFactor (k : ∀ i, Y i) (U : Finset I) (samples : ∀ i, Y i × Y i) : ℝ :=
  ∏ i, halfSample ((b i).value (k i)) (decide (i ∈ U)) (samples i)

private theorem sampled_tensor_walsh (k : ∀ i, Y i) (U : Finset I)
    (samples : ∀ i, Y i × Y i) :
    walshCoeff (fun bits => tensorValue b k (samplePoint samples bits)) U =
      sampleFactor b k U samples := by
  classical
  unfold walshCoeff tensorValue boolWalsh sampleFactor samplePoint
  simp_rw [← Finset.prod_mul_distrib]
  rw [avg_prod_pi (fun i (x : Bool) =>
    (b i).value (k i) (if x then (samples i).2 else (samples i).1) *
      (if i ∈ U ∧ x = true then (-1:ℝ) else 1))]
  apply Finset.prod_congr rfl
  intro i _
  unfold avg integral
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ U <;> norm_num [weight,halfSample,hi,samplePoint] <;> ring

private theorem basis_avg (i : I) (k : Y i) :
    avg ((b i).value k) = if k = (b i).constant then 1 else 0 := by
  have he := (b i).pairing k (b i).constant
  simpa only [UniformAlphabetBasis.constant_value,mul_one] using he

private theorem sampled_factors_pair [∀ i, Nonempty (Y i)]
    (k l : ∀ i, Y i) (U : Finset I) :
    avg (fun samples => sampleFactor b k U samples*sampleFactor b l U samples) =
      if k = l ∧ U ⊆ tensorSupports b k then (1/2:ℝ)^(tensorSupports b k).card else 0 := by
  classical
  unfold sampleFactor
  simp_rw [← Finset.prod_mul_distrib]
  rw [avg_prod_pi (fun i (x : Y i × Y i) =>
    halfSample ((b i).value (k i)) (decide (i ∈ U)) x *
      halfSample ((b i).value (l i)) (decide (i ∈ U)) x)]
  simp_rw [halfSample_pairing, UniformAlphabetBasis.pairing, basis_avg]
  by_cases hkl : k = l
  · subst l
    let S := tensorSupports b k
    have he (i : I) :
        ((if k i = k i then (1:ℝ) else 0) +
          (if decide (i ∈ U) then -1 else 1) *
          (if k i = (b i).constant then 1 else 0) *
          (if k i = (b i).constant then 1 else 0))/2 =
        if i ∈ S then 1/2 else if i ∈ U then 0 else 1 := by
      by_cases h : k i = (b i).constant <;> by_cases hi : i ∈ U <;>
        simp [S,tensorSupports,h,hi] <;> norm_num
    refine (Finset.prod_congr rfl (fun i _ => he i)).trans ?_
    by_cases hUS : U ⊆ S
    · rw [if_pos ⟨rfl,hUS⟩]
      have he' (i : I) : (if i ∈ S then (1/2:ℝ) else if i ∈ U then 0 else 1) =
          if i ∈ S then 1/2 else 1 := by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi,show i ∉ U from fun h => hi (hUS h)]
      simp_rw [he']
      rw [← Finset.prod_filter]
      simp [S]
    · rw [if_neg (fun h => hUS h.2)]
      obtain ⟨i,hiU,hiS⟩ : ∃ i, i ∈ U ∧ i ∉ S := Finset.not_subset.mp hUS
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiU,hiS])
  · rw [if_neg (fun h => hkl h.1)]
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! hh
      exact hkl (funext hh)
    have he : ¬ (k i = (b i).constant ∧ l i = (b i).constant) :=
      fun h => hi (h.1.trans h.2.symm)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases h₁ : k i = (b i).constant
    · have h₂ : l i ≠ (b i).constant := fun h => he ⟨h₁,h⟩
      simp [hi,h₁,h₂,Ne.symm h₂]
    · simp [hi,h₁]

/-- Averaging sampled Walsh energy kills the cross terms and distributes the
energy of a tensor word uniformly across subsets of its active coordinates. -/
theorem sampled_walsh_energy [∀ i, Nonempty (Y i)]
    (f : (∀ i, Y i) → ℝ) (U : Finset I) :
    avg (fun samples => (walshCoeff (fun bits => f (samplePoint samples bits)) U)^2) =
      ∑ k, if U ⊆ tensorSupports b k then (tensorCoeff b f k)^2 *
        (1/2:ℝ)^(tensorSupports b k).card else 0 := by
  classical
  have hlin (samples : ∀ i, Y i × Y i) :
      walshCoeff (fun bits => f (samplePoint samples bits)) U =
        ∑ k, tensorCoeff b f k * sampleFactor b k U samples := by
    unfold walshCoeff
    conv_lhs => enter [1,bits,1]; change f (samplePoint samples bits); rw [tensor_reconstruct b f]
    simp_rw [Finset.sum_mul,avg_sum,mul_assoc,avg_scale]
    exact Finset.sum_congr rfl (fun k _ => by rw [← sampled_tensor_walsh]; rfl)
  simp_rw [hlin,pow_two]
  rw [avg_bilinear]
  simp_rw [sampled_factors_pair]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · by_cases h : U ⊆ tensorSupports b k <;> simp [h,pow_two]
  · intro l _ hkl
    simp [Ne.symm hkl]
  · simp

private theorem tensor_tail_projection [∀ i, Nonempty (Y i)]
    (f : (∀ i, Y i) → ℝ) (m : I → ℝ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ P : (∀ i, Y i) → ℝ, AlphabetSupport Y m D P ∧
      avg (fun x => (P x - f x)^2) =
        ∑ k, if D < ∑ i ∈ tensorSupports b k, m i then (tensorCoeff b f k)^2 else 0 := by
  classical
  let p (k : ∀ i, Y i) := if D < ∑ i ∈ tensorSupports b k, m i then 0 else tensorCoeff b f k
  let P (x : ∀ i, Y i) := ∑ k, p k * tensorValue b k x
  refine ⟨P, ?_, ?_⟩
  · apply alphabetSupport_finset_sum Finset.univ (fun k x => p k * tensorValue b k x) hD
    intro k _
    by_cases hk : D < ∑ i ∈ tensorSupports b k, m i
    · simpa [p,hk] using (alphabetSupport_const (X := Y) (m := m) 0 hD)
    · apply alphabetSupport_of_depends (S := tensorSupports b k) (not_lt.mp hk)
      intro x y hxy
      congr 1
      unfold tensorValue
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : k i = (b i).constant
      · rw [hi,UniformAlphabetBasis.constant_value,UniformAlphabetBasis.constant_value]
      · rw [hxy i (by simp [tensorSupports,hi])]
  · let a (k : ∀ i, Y i) := p k - tensorCoeff b f k
    have he x : P x - f x = ∑ k, a k * tensorValue b k x := by
      simp_rw [P,a,sub_mul,Finset.sum_sub_distrib]
      rw [← tensor_reconstruct b f]
    simp_rw [he,pow_two]
    rw [avg_bilinear]
    simp_rw [tensor_orthogonality]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · by_cases hk : D < ∑ i ∈ tensorSupports b k, m i <;> simp [a,p,hk,pow_two]
    · intro l _ h
      simp [Ne.symm h]
    · simp

private theorem half_cost_mass (m : I → ℝ) (D : ℝ) (S : Finset I)
    (hS : 2*D < ∑ i ∈ S, m i) :
    (1/2:ℝ) ≤ ∑ U : Finset I,
      if D < ∑ i ∈ U, m i then if U ⊆ S then (1/2:ℝ)^S.card else 0 else 0 := by
  let F := S.powerset.filter (fun U => D < ∑ i ∈ U, m i)
  have hc : (Finset.univ.filter (fun U : Finset I => (D < ∑ i ∈ U,m i) ∧ U ⊆ S)) = F := by
    ext U
    simp [F,and_comm]
  have he (U : Finset I) :
      (if D < ∑ i ∈ U, m i then if U ⊆ S then (1/2:ℝ)^S.card else 0 else 0) =
      if (D < ∑ i ∈ U,m i) ∧ U ⊆ S then (1/2:ℝ)^S.card else 0 := by
    by_cases hu : D < ∑ i ∈ U,m i <;> by_cases huv : U ⊆ S <;> simp [hu,huv]
  simp_rw [he]
  rw [← Finset.sum_filter, hc, Finset.sum_const, nsmul_eq_mul]
  have hcards : (S.powerset.card : ℝ) ≤ 2*F.card := by
    exact_mod_cast expensive_half_subsets S m D hS
  have htot : (S.powerset.card : ℝ)*(1/2:ℝ)^S.card = 1 := by
    rw [Finset.card_powerset,Nat.cast_pow,← mul_pow]
    norm_num
  have hh := mul_le_mul_of_nonneg_right hcards (show 0 ≤ (1/2:ℝ)^S.card by positivity)
  rw [htot] at hh
  linarith

include b in
private theorem tensor_tail_from_sampling [∀ i, Nonempty (Y i)]
    (f : (∀ i, Y i) → ℝ) (m : I → ℝ) (D E : ℝ) (hD : 0 ≤ D)
    (h : ∀ samples : ∀ i, Y i × Y i, (∑ U : Finset I,
      if D < ∑ i ∈ U,m i then (walshCoeff (fun bits => f (samplePoint samples bits)) U)^2 else 0) ≤ E) :
    ∃ P : (∀ i, Y i) → ℝ, AlphabetSupport Y m (2*D) P ∧
      avg (fun x => (P x-f x)^2) ≤ 2*E := by
  classical
  obtain ⟨P,hP,hEq⟩ := tensor_tail_projection b f m (2*D) (by positivity)
  refine ⟨P,hP,?_⟩
  let S := fun k => tensorSupports b k
  let a := tensorCoeff b f
  let T := fun samples : ∀ i, Y i × Y i => ∑ U : Finset I,
    if D < ∑ i ∈ U,m i then (walshCoeff (fun bits => f (samplePoint samples bits)) U)^2 else 0
  have hu : avg T ≤ E := by
    unfold avg integral
    calc
      _ ≤ ∑ samples, weight samples * E := Finset.sum_le_sum fun samples _ =>
        mul_le_mul_of_nonneg_left (h samples) (weight_nonneg samples)
      _ = _ := by rw [← Finset.sum_mul,weight_total,one_mul]
  have hAvg : avg T = ∑ k, (a k)^2 *
      (∑ U : Finset I, if D < ∑ i ∈ U,m i then if U ⊆ S k then (1/2:ℝ)^(S k).card else 0 else 0) := by
    dsimp [T]
    rw [avg_sum]
    have he (U : Finset I) : (avg (fun samples : ∀ i, Y i × Y i =>
      if D < ∑ i ∈ U,m i then (walshCoeff (fun bits => f (samplePoint samples bits)) U)^2 else 0)) =
        ∑ k, (a k)^2 * (if D < ∑ i ∈ U,m i then if U ⊆ S k then (1/2:ℝ)^(S k).card else 0 else 0) := by
      by_cases hd : D < ∑ i ∈ U,m i
      · simp only [hd,ite_true]
        rw [sampled_walsh_energy b f U]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : U ⊆ S k <;> simp [a,S,hk]
      · simp [hd,avg,integral]
    simp_rw [he]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hL : (1/2:ℝ)*avg (fun x => (P x-f x)^2) ≤ avg T := by
    rw [hEq,hAvg,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : 2*D < ∑ i ∈ tensorSupports b k,m i
    · simp only [S,a,hk,ite_true]
      have hh := half_cost_mass m D (tensorSupports b k) hk
      rw [mul_comm (1/2:ℝ)]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    · simp only [S,a,hk,ite_false,mul_zero]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun U _ => by
        split_ifs <;> positivity))
  linarith

end Tensor

/-- Boolean spectral bound required of the switching argument. With the
indicator g instead of ±1 sign, the exact manuscript constant is halved
from the final alphabet error. -/
def WeightedBooleanFourierTail : Prop :=
  ∃ K : ℝ, 0 < K ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I] (m : I → ℝ) (W : ℝ) (s : ℕ)
    (C : Fin s → Finset I) (A : Fin s → I → Set Bool),
    (∀ i, 0 ≤ m i) → 0 < W → (∀ j, ∑ i ∈ C j,m i ≤ W) →
      ∀ t : ℕ, (∑ U : Finset I, if K*W*(1+(t:ℝ)) < ∑ i ∈ U,m i then
        (walshCoeff (unionOfTests (fun _ => Bool) C A) U)^2 else 0) ≤
          (1/2:ℝ)*Real.exp (-(t:ℝ)*Real.log 2)

/-- Equivalent sign-function form of the Boolean spectral estimate,
matching the manuscript's f = 1 - 2g convention. -/
def WeightedBooleanSignTail : Prop :=
  ∃ K : ℝ, 0 < K ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I] (m : I → ℝ) (W : ℝ) (s : ℕ)
    (C : Fin s → Finset I) (A : Fin s → I → Set Bool),
    (∀ i, 0 ≤ m i) → 0 < W → (∀ j, ∑ i ∈ C j,m i ≤ W) →
      ∀ t : ℕ, (∑ U : Finset I, if K*W*(1+(t:ℝ)) < ∑ i ∈ U,m i then
        (walshCoeff (fun x => 1-2*unionOfTests (fun _ => Bool) C A x) U)^2 else 0) ≤
          2*Real.exp (-(t:ℝ)*Real.log 2)

private theorem walsh_sign_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    (g : (I → Bool) → ℝ) (U : Finset I) (hU : U ≠ ∅) :
    walshCoeff (fun x => 1-2*g x) U = -2*walshCoeff g U := by
  have h₀ : avg (fun x => boolWalsh U x) = 0 := by
    have he (x : I → Bool) : boolWalsh (∅ : Finset I) x = 1 := by simp [boolWalsh]
    simpa only [he,one_mul,if_neg (Ne.symm hU)] using
      boolWalsh_orthogonal (∅ : Finset I) U
  have h₁ : walshCoeff (fun x => 1-2*g x) U =
      avg (fun x => boolWalsh U x) - 2*walshCoeff g U := by
    unfold walshCoeff avg integral
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [h₁,h₀]
  ring

theorem boolean_fourier_tail_from_sign_tail (hSign : WeightedBooleanSignTail) :
    WeightedBooleanFourierTail := by
  obtain ⟨K,hK,hSign⟩ := hSign
  refine ⟨K,hK,?_⟩
  intro I _ _ m W s C A hm hW hC t
  let D := K*W*(1+(t:ℝ))
  let g := unionOfTests (fun _ => Bool) C A
  have hD : 0 ≤ D := by unfold D; positivity
  have he :
      (∑ U : Finset I, if D < ∑ i ∈ U,m i then (walshCoeff g U)^2 else 0) =
      (1/4:ℝ)*(∑ U : Finset I, if D < ∑ i ∈ U,m i then
         (walshCoeff (fun x => 1-2*g x) U)^2 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : D < ∑ i ∈ U,m i
    · rw [if_pos hU,if_pos hU]
      have hne : U ≠ ∅ := fun he => not_lt_of_ge hD (by simpa [he] using hU)
      rw [walsh_sign_nonempty g U hne]
      ring
    · rw [if_neg hU,if_neg hU,mul_zero]
  change (∑ U : Finset I, if D < ∑ i ∈ U,m i then (walshCoeff g U)^2 else 0) ≤ _
  rw [he]
  have h := hSign I m W s C A hm hW hC t
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

#print axioms boolean_fourier_tail_from_sign_tail

/-- A verified Boolean tail bound lifts to the manuscript's one-sided
approximation pipeline on arbitrary finite alphabets. -/
theorem alphabet_projection_from_boolean_tail (hBool : WeightedBooleanFourierTail) :
    WeightedAlphabetProjection := by
  obtain ⟨K,hK,hB⟩ := hBool
  refine ⟨2*K,by positivity,?_⟩
  intro I _ _ Y _ _ m W s C A hm hW hC t
  let b : ∀ i, UniformAlphabetBasis (Y i) := fun i => Classical.choice (local_basis_exists (Y i))
  let D := K*W*(1+(t:ℝ))
  have hr := tensor_tail_from_sampling b (unionOfTests Y C A) m D
    ((1/2:ℝ)*Real.exp (-(t:ℝ)*Real.log 2)) (by unfold D; positivity) ?_
  · obtain ⟨P,hP,hErr⟩ := hr
    have he : 2*D = 2*K*W*(1+(t:ℝ)) := by unfold D; ring
    rw [he] at hP
    refine ⟨P,hP,hErr.trans_eq ?_⟩
    ring
  · intro samples
    let As : Fin s → I → Set Bool := fun j i =>
      {bit | (if bit then (samples i).2 else (samples i).1) ∈ A j i}
    have he : (fun bits => unionOfTests Y C A (samplePoint samples bits)) =
        unionOfTests (fun _ => Bool) C As := by
      funext bits
      rfl
    rw [he]
    exact hB I m W s C As hm hW hC t

theorem weighted_minorant_from_boolean_tail (hBool : WeightedBooleanFourierTail) :
    WeightedAlphabetMinorant :=
  weightedAlphabetMinorant_from_projection (alphabet_projection_from_boolean_tail hBool)

#print axioms alphabet_projection_from_boolean_tail
#print axioms weighted_minorant_from_boolean_tail


#print axioms sampled_walsh_energy
#print axioms local_basis_exists
end
end QuarterBarrier.Manuscript
