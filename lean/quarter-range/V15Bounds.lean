import V15Regular

/-! Quantitative deterministic bounds with all finite sums eliminated. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

abbrev L (B : ℕ) : ℝ := 1+Real.log (B:ℝ)

def crudeC (y k T : ℕ) : ℝ := kernelBudget y (k-1)*(6*HB 4 T)^(k-1)*GB k 1 T

def exceptionC (B y k : ℕ) (S u : ℝ) : ℝ :=
  kernelBudget y (k-1)*(6*HB 4 B)^(k-1)*
    Real.sqrt (L B*(S^(-u)*(Real.exp 6*(1+Real.log (y:ℝ)))^12)*GB k 2 B)

def regularC (B y k : ℕ) (c C : ℝ) : ℝ := kernelBudget y k*(C*(L B)^(c+2))^k

def shortSet (I : Finset ℕ) (T : ℕ) := I.filter (fun R => R≤T)
def exceptionSet (I : Finset ℕ) (y : ℕ) (S : ℝ) := I.filter (fun R => S<(smallPart y R:ℝ))
def regularSet (I : Finset ℕ) (y T : ℕ) (S : ℝ) := I.filter (fun R => T<R ∧ (smallPart y R:ℝ)≤S)

theorem GB_nonneg (k l T : ℕ) (hT : 1≤T) : 0≤GB k l T := by
  unfold GB
  exact mul_nonneg (by positivity) (add_nonneg (HB_nonneg _ _ hT) (mul_nonneg (by norm_num) (HB_nonneg _ _ hT)))

theorem D_nonneg (B y k : ℕ) (c : ℝ) (hc : 0≤c) (I : Finset ℕ) :
    0≤deterministicMoment W840 B y c I k := by
  unfold deterministicMoment
  exact Finset.sum_nonneg (fun d _ => mul_nonneg (fiberKernel_nonneg d) (pow_nonneg (coveredEnvelope_nonneg W840 y c I d hc) k))

theorem crude_bound (B y k T q : ℕ) (c : ℝ) (I : Finset ℕ)
    (hy : 2≤y) (hk : 0<k) (hT : 2≤T) (hc : 1<c) (hc3 : c≤3)
    (hq : q=1 ∨ q.Prime) (hI : I⊆Finset.Icc 2 T)
    (hdiv : ∀ R∈I,q∣roughPart y R) :
    deterministicMoment W840 B y c I k ≤ crudeC y k T/(q:ℝ)^(k-1) := by
  let U := (6/(q:ℝ))*HB 4 T
  have hU : 0≤U := mul_nonneg (by positivity) (HB_nonneg _ _ (by omega))
  have hb := deterministic_crude_bound W840 B y k c U I hy hk (by linarith) hU (fun s _ =>
    perPart_rawBase_bound y T q s c I hT hc hc3 hq (fun R hR => ⟨by have := (Finset.mem_Icc.mp (hI hR)).1; omega,(Finset.mem_Icc.mp (hI hR)).2,hdiv R hR⟩))
  have hj := (crude_J_le T y k c hc hc3 hk I hI).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hI (fun R _ _ => div_nonneg (G_nonneg k R) (by positivity))).trans (by simpa using G_harmonic k 1 T hk (by decide) hT))
  refine hb.trans ((mul_le_mul_of_nonneg_left hj (mul_nonneg (kernelBudget_nonneg y _ hy) (pow_nonneg hU _))).trans_eq ?_)
  unfold crudeC U
  rw [mul_pow,div_pow,mul_pow]
  ring

theorem exception_bound (B y k q : ℕ) (c S u : ℝ) (I : Finset ℕ)
    (hB : 2≤B) (hy : 2≤y) (hk : 0<k) (hc : 1<c) (hc3 : c≤3)
    (hq : q=1 ∨ q.Prime) (hI : I⊆Finset.Icc 2 B)
    (hdiv : ∀ R∈I,q∣roughPart y R) (hS : 0<S) (hu : 0≤u) (hu2 : u≤1/2)
    (hcost : u*Real.log (y:ℝ)≤1) (hsmall : ∀ R∈I,S<(smallPart y R:ℝ)) :
    deterministicMoment W840 B y c I k ≤ exceptionC B y k S u/(q:ℝ)^(k-1) := by
  let U := (6/(q:ℝ))*HB 4 B
  let V := L B*(S^(-u)*(Real.exp 6*(1+Real.log (y:ℝ)))^12)
  have hU : 0≤U := mul_nonneg (by positivity) (HB_nonneg _ _ (by omega))
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hV : 0≤V := by dsimp [V,L]; have := Real.log_nonneg hB1; positivity
  have hb := deterministic_crude_bound W840 B y k c U I hy hk (by linarith) hU (fun s _ =>
    perPart_rawBase_bound y B q s c I hB hc hc3 hq (fun R hR => ⟨by have := (Finset.mem_Icc.mp (hI hR)).1; omega,(Finset.mem_Icc.mp (hI hR)).2,hdiv R hR⟩))
  have hsub : I⊆(Finset.Icc 2 B).filter (fun R => S<(smallPart y R:ℝ)) := fun R hR => Finset.mem_filter.mpr ⟨hI hR,hsmall R hR⟩
  have hm := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun (R : ℕ) _ _ => (show 0 ≤ (R:ℝ)⁻¹ by positivity))).trans
    (large_smallPart_harmonic B y S u (by omega) hS hy hu hu2 hcost)
  have hj := (crude_J_le B y k c hc hc3 hk I hI).trans (G_exception_bound k B hk hB I hI V hV hm)
  refine hb.trans ((mul_le_mul_of_nonneg_left hj (mul_nonneg (kernelBudget_nonneg y _ hy) (pow_nonneg hU _))).trans_eq ?_)
  unfold exceptionC U V
  rw [mul_pow,div_pow,mul_pow]
  ring

theorem regular_bound (c C : ℝ) (hc : 1<c) (hC : 0<C)
    (hreg : ∀ (B y q s : ℕ) (I : Finset ℕ), 2≤B → (q=1 ∨ q.Prime) →
      I⊆Finset.Icc 2 B → (∀ R∈I,R≠840 ∧ q∣roughPart y R ∧ 8*(smallPart y R*q)*(smallPart y R*q)≤R) →
      (∑ R∈I,if smallPart y R=s then rawEnvelope W840 y c R else 0) ≤ C/(q:ℝ)*(L B)^(c+2))
    (B y k q : ℕ) (I : Finset ℕ) (hB : 2≤B) (hy : 2≤y)
    (hq : q=1 ∨ q.Prime) (hI : I⊆Finset.Icc 2 B)
    (hR : ∀ R∈I,R≠840 ∧ q∣roughPart y R ∧ 8*(smallPart y R*q)*(smallPart y R*q)≤R) :
    deterministicMoment W840 B y c I k ≤ regularC B y k c C/(q:ℝ)^k := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hL : 0≤L B := by unfold L; linarith [Real.log_nonneg hB1]
  have hU : 0≤C/(q:ℝ)*(L B)^(c+2) := mul_nonneg (by positivity) (Real.rpow_nonneg hL _)
  refine (deterministic_regular_bound W840 B y k c _ I hy (by linarith) hU (fun s _ => hreg B y q s I hB hq hI hR)).trans_eq ?_
  unfold regularC
  rw [mul_pow,div_pow,mul_pow]
  ring

/-- Uniform three-piece bound, for q=1 as well as free primes below Q. -/
theorem three_region_bound (B y k T q : ℕ) (c C S u Q : ℝ) (I : Finset ℕ)
    (hB : 2≤B) (hy : 2≤y) (hk : 0<k) (hT : 840≤T) (hc : 1<c) (hc3 : c≤3)
    (hC : 0<C) (hS : 0<S) (hu : 0≤u) (hu2 : u≤1/2) (hcost : u*Real.log (y:ℝ)≤1)
    (hq : q=1 ∨ q.Prime) (hqQ : (q:ℝ)≤Q) (hsize : 8*(S*Q)^2≤(T:ℝ))
    (hI : I⊆Finset.Icc 2 B) (hdiv : ∀ R∈I,q∣roughPart y R)
    (hreg : ∀ (B y q s : ℕ) (I : Finset ℕ), 2≤B → (q=1 ∨ q.Prime) →
      I⊆Finset.Icc 2 B → (∀ R∈I,R≠840 ∧ q∣roughPart y R ∧ 8*(smallPart y R*q)*(smallPart y R*q)≤R) →
      (∑ R∈I,if smallPart y R=s then rawEnvelope W840 y c R else 0) ≤ C/(q:ℝ)*(L B)^(c+2)) :
    deterministicMoment W840 B y c I k ≤ (4:ℝ)^k*
      (crudeC y k T/(q:ℝ)^(k-1)+exceptionC B y k S u/(q:ℝ)^(k-1)+regularC B y k c C/(q:ℝ)^k) := by
  classical
  let I₁ := shortSet I T
  let I₂ := exceptionSet I y S
  let I₃ := regularSet I y T S
  have hcover : I⊆((I₁∪I₂)∪I₃)∪(∅:Finset ℕ) := by
    intro R hR
    by_cases ht : R≤T
    · simp [I₁,shortSet,hR,ht]
    · by_cases hs : S<(smallPart y R:ℝ)
      · simp [I₂,exceptionSet,hR,hs]
      · simp [I₃,regularSet,hR,lt_of_not_ge ht,le_of_not_gt hs]
  have h1 : I₁⊆Finset.Icc 2 T := by
    intro R hR
    obtain ⟨hRI,hRT⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hI hRI)).1,hRT⟩
  have h2 : I₂⊆Finset.Icc 2 B := (Finset.filter_subset _ _).trans hI
  have h3 : I₃⊆Finset.Icc 2 B := (Finset.filter_subset _ _).trans hI
  have hshort := crude_bound B y k T q c I₁ hy hk (by omega) hc hc3 hq h1 (fun R hR => hdiv R (Finset.mem_filter.mp hR).1)
  have hexc := exception_bound B y k q c S u I₂ hB hy hk hc hc3 hq h2 (fun R hR => hdiv R (Finset.mem_filter.mp hR).1) hS hu hu2 hcost (fun R hR => (Finset.mem_filter.mp hR).2)
  have hregular := regular_bound c C hc hC hreg B y k q I₃ hB hy hq h3 (fun R hR => by
    obtain ⟨hRI,hRT,hs⟩ := Finset.mem_filter.mp hR
    refine ⟨by omega,hdiv R hRI,?_⟩
    have hh : (smallPart y R:ℝ)*(q:ℝ)≤S*Q := mul_le_mul hs hqQ (by positivity) hS.le
    have hh2 := pow_le_pow_left₀ (by positivity : 0≤(smallPart y R:ℝ)*(q:ℝ)) hh 2
    have hRr : (T:ℝ)≤R := by exact_mod_cast hRT.le
    have hh3 : 8*((smallPart y R:ℝ)*(q:ℝ))^2≤R := (mul_le_mul_of_nonneg_left hh2 (by norm_num)).trans (hsize.trans hRr)
    exact_mod_cast (by simpa [pow_two,mul_assoc] using hh3 : (8:ℝ)*(smallPart y R*q)*(smallPart y R*q)≤R))
  have hzero : deterministicMoment W840 B y c ∅ k=0 := by simp [deterministicMoment,coveredEnvelope,hk.ne']
  have hh := deterministicMoment_split_four W840 B y k c I I₁ I₂ I₃ ∅ (by linarith) hcover
  rw [hzero,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hshort hexc) hregular) (by positivity))

end
end PrimeAvoidanceV11
