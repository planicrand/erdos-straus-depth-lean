import BazziRazborov
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Direct sandwich polynomials from the supplied finite Bazzi--Razborov library.
    No use of LP duality, exact fairness of the prime law, or extra axioms.
    The only analytic input to the finite theorem is the explicitly stated
    squared-error approximation of prefix DNFs.  UNCHECKED new source. -/

namespace ESCDepthBRBridge
open BazziRazborov
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- The upper polynomial for a DNF from its zero-constrained approximant.
    This is the pointwise part of the supplied bias_of_zero_approximation,
    exposed as an actual function for use with approximate prime moments. -/
theorem upper_of_zero {n m s d : ℕ} (ν : Distribution (Cube n))
    (A : Fin m → Cube n → Prop) (g : Cube n → ℝ) (ε : ℝ)
    (hA : ∀ i, DegreeLE n s (fun x => ind (A i x)))
    (hg : DegreeLE n d g)
    (hz : ∀ x, dnf A x = 0 → g x = 0)
    (he : expect ν.mass (fun x => (dnf A x - g x)^2) ≤ ε) :
    ∃ U : Cube n → ℝ, DegreeLE n (s+(d+d)) U ∧
      (∀ x, dnf A x ≤ U x) ∧
      expect ν.mass (fun x => U x-dnf A x) ≤ (m:ℝ)*ε := by
  classical
  let low : Cube n → ℝ := fun x => g x*(2-g x)
  let err : Cube n → ℝ := fun x => (1-g x)^2
  let gap : Cube n → ℝ := fun x => ∑ i, ind (A i x)*err x
  let high : Cube n → ℝ := fun x => low x+gap x
  have hl : DegreeLE n (s+(d+d)) low :=
    (hg.mul ((DegreeLE.const 2).sub hg)).weaken (by omega)
  have herr : DegreeLE n (d+d) err := by
    simpa only [err,pow_two] using (((DegreeLE.const 1).sub hg).mul ((DegreeLE.const 1).sub hg))
  have hh : DegreeLE n (s+(d+d)) high :=
    hl.add (DegreeLE.sum Finset.univ _ (fun i _ => (hA i).mul herr))
  have hbound (x : Cube n) : low x ≤ dnf A x ∧ dnf A x ≤ high x := by
    by_cases h : ∃ i, A i x
    · have hf : dnf A x = 1 := by unfold dnf ind; exact ite_eq_left h
      obtain ⟨i,hi⟩ := h
      have hle : err x ≤ gap x := by
        have hb : ind (A i x) = 1 := by unfold ind; exact ite_eq_left hi
        simpa only [hb,one_mul] using
          (Finset.single_le_sum (f := fun j => ind (A j x)*err x)
            (fun j _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      rw [hf]
      dsimp [low,high,err] at *
      constructor <;> nlinarith [sq_nonneg (1-g x)]
    · have hf : dnf A x = 0 := by unfold dnf ind; exact ite_eq_right h
      have hng := hz x hf
      have hn : ∀ i, ¬ A i x := fun i hi => h ⟨i,hi⟩
      simp [hf,high,low,gap,ind,hng,hn]
  have hpt (x : Cube n) : gap x ≤ (m:ℝ)*(dnf A x-g x)^2 := by
    by_cases h : ∃ i, A i x
    · have hf : dnf A x = 1 := by unfold dnf ind; exact ite_eq_left h
      unfold gap
      calc
        _ ≤ ∑ _i : Fin m, err x := Finset.sum_le_sum (fun i _ => by
          by_cases hi : A i x <;> simp [ind,hi,err,sq_nonneg])
        _ = _ := by simp [err,hf]
    · have hn : ∀ i, ¬ A i x := fun i hi => h ⟨i,hi⟩
      have h0 : (0:ℝ) ≤ (m:ℝ)*(dnf A x-g x)^2 := by positivity
      simpa [gap,ind,hn] using h0
  have hgap : expect ν.mass gap ≤ (m:ℝ)*ε := by
    calc
      _ ≤ expect ν.mass (fun x => (m:ℝ)*(dnf A x-g x)^2) := expect_mono ν hpt
      _ = (m:ℝ)*expect ν.mass (fun x => (dnf A x-g x)^2) := by
        simp only [expect,mul_left_comm _ (m:ℝ),Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  refine ⟨high,hh,fun x => (hbound x).2,?_⟩
  exact (expect_mono ν (fun x => by dsimp [high]; linarith [(hbound x).1])).trans hgap

/-- A direct lower sandwich for the complement of a width-s DNF.
    The supplied deterministic prefix reduction supplies the zero constraint. -/
theorem lower_of_prefix {n m s d : ℕ} (ν : Distribution (Cube n))
    (A : Fin m → Cube n → Prop) (g : Fin m → Cube n → ℝ) (ε : ℝ)
    (hA : ∀ i, DegreeLE n s (fun x => ind (A i x)))
    (hg : ∀ i, DegreeLE n d (g i))
    (he : ∀ i, expect ν.mass (fun x => (prefixOR A i x-g i x)^2) ≤ ε) :
    ∃ P : Cube n → ℝ, DegreeLE n (s+((s+d)+(s+d))) P ∧
      (∀ x, P x ≤ 1-dnf A x) ∧
      expect ν.mass (fun x => (1-dnf A x)-P x) ≤ (m:ℝ)^3*ε := by
  obtain ⟨G,hG,hzero,herr⟩ := prefix_zero_approximation ν A g s d ε hA hg he
  obtain ⟨U,hU,hupper,hgap⟩ := upper_of_zero ν A G ((m:ℝ)^2*ε) hA hG hzero herr
  refine ⟨fun x => 1-U x,(DegreeLE.const 1).sub hU,fun x => sub_le_sub_left (hupper x) _,?_⟩
  have heq : (fun x => (1-dnf A x)-(1-U x)) = (fun x => U x-dnf A x) := by
    funext x; ring
  rw [heq]
  convert hgap using 1 <;> ring

/-- Replace every wide term by a width-s cylinder containing it.  This is
    a pointwise majorant of the discarded terms, rather than a comparison of
    two exactly k-wise independent measures. -/
theorem wide_tail_exists {n m : ℕ} (ν : Distribution (Cube n))
    (A : Fin m → Term n) (s : ℕ) (hν : KWiseFair s ν) :
    ∃ T : Cube n → ℝ, DegreeLE n s T ∧
      (∀ x, 0 ≤ T x) ∧
      (∀ x, dnf (fun i => (A i).holds) x ≤ dnf (truncate A s) x+T x) ∧
      expect ν.mass T ≤ (m:ℝ)*(1/2:ℝ)^s := by
  classical
  have each (i : Fin m) : ∃ f : Cube n → ℝ,
      DegreeLE n s f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, s < (A i).support.card → (A i).holds x → 1 ≤ f x) ∧
      expect ν.mass f ≤ (1/2:ℝ)^s := by
    by_cases h : s < (A i).support.card
    · obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq h.le
      let C : Term n := ⟨S,(A i).bits⟩
      refine ⟨fun x => ind (C.holds x),?_,fun x => ind_nonneg _,?_,?_⟩
      · exact C.ind_degree.weaken (by simpa [C,hcard])
      · intro x _ hx
        have hh : C.holds x := fun j hj => hx j (hS hj)
        simp [ind,hh]
      · change expect ν.mass (fun x => ind (∀ j ∈ S,x j = (A i).bits j)) ≤ _
        rw [hν S (A i).bits (by omega),hcard]
    · refine ⟨fun _ => 0,DegreeLE.const 0,fun _ => le_rfl,?_,?_⟩
      · intro x hw _; exact (h hw).elim
      · simp only [expect,mul_zero,Finset.sum_const_zero]; positivity
  choose f hf using each
  let T : Cube n → ℝ := fun x => ∑ i, f i x
  refine ⟨T,DegreeLE.sum Finset.univ _ (fun i _ => (hf i).1),?_,?_,?_⟩
  · intro x; exact Finset.sum_nonneg (fun i _ => (hf i).2.1 x)
  · intro x
    have hT : 0 ≤ T x := Finset.sum_nonneg (fun i _ => (hf i).2.1 x)
    by_cases htr : ∃ i, truncate A s i x
    · obtain ⟨i,hi⟩ := htr
      have htr' : ∃ i, truncate A s i x := ⟨i,hi⟩
      have hall : ∃ i, (A i).holds x := ⟨i,hi.2⟩
      simp [dnf,ind,htr',hall,hT]
    · by_cases hall : ∃ i, (A i).holds x
      · obtain ⟨i,hi⟩ := hall
        have hw : s < (A i).support.card := lt_of_not_ge (fun h => htr ⟨i,h,hi⟩)
        have h1 : 1 ≤ f i x := (hf i).2.2.1 x hw hi
        have hle : f i x ≤ T x := Finset.single_le_sum
          (fun j _ => (hf j).2.1 x) (Finset.mem_univ i)
        have hone : 1 ≤ T x := h1.trans hle
        simp [dnf,ind,htr,show ∃ j, (A j).holds x from ⟨i,hi⟩,hone]
      · simp [dnf,ind,htr,hall,hT]
  · calc
      expect ν.mass T = ∑ i, expect ν.mass (f i) := expect_sum ν.mass Finset.univ f
      _ ≤ ∑ _i : Fin m, (1/2:ℝ)^s := Finset.sum_le_sum (fun i _ => (hf i).2.2.2)
      _ = _ := by simp

/-- The exact finite lower-sandwich theorem needed in the ESC transfer.
    Unlike the library's bias theorem, this has a pointwise lower polynomial
    and does not require any fairness assumption on the target (prime) law. -/
theorem lower_of_truncated_prefix {n m : ℕ} (ν : Distribution (Cube n))
    (A : Fin m → Term n) (g : Fin m → Cube n → ℝ) (s d : ℕ) (ε : ℝ)
    (hν : KWiseFair s ν) (hg : ∀ i, DegreeLE n d (g i))
    (he : ∀ i, expect ν.mass (fun x => (prefixOR (truncate A s) i x-g i x)^2) ≤ ε) :
    ∃ P : Cube n → ℝ, DegreeLE n (s+((s+d)+(s+d))) P ∧
      (∀ x, P x ≤ 1-dnf (fun i => (A i).holds) x) ∧
      expect ν.mass (fun x => (1-dnf (fun i => (A i).holds) x)-P x) ≤
        (m:ℝ)^3*ε+(m:ℝ)*(1/2:ℝ)^s := by
  obtain ⟨P,hP,hlo,herr⟩ := lower_of_prefix ν (truncate A s) g ε (truncate_degree A s) hg he
  obtain ⟨T,hT,_,hdom,hmean⟩ := wide_tail_exists ν A s hν
  refine ⟨fun x => P x-T x,hP.sub (hT.weaken (by omega)),?_,?_⟩
  · intro x; linarith [hlo x,hdom x]
  · have hp (x : Cube n) :
        (1-dnf (fun i => (A i).holds) x)-(P x-T x) ≤
          ((1-dnf (truncate A s) x)-P x)+T x := by
        have htr : dnf (truncate A s) x ≤ dnf (fun i => (A i).holds) x := by
          by_cases h : ∃ i, truncate A s i x
          · obtain ⟨i,hi⟩ := h
            have hh : ∃ i, (A i).holds x := ⟨i,hi.2⟩
            simp [dnf,ind,show ∃ j, truncate A s j x from ⟨i,hi⟩,hh]
          · simp [dnf,ind,h]
            split_ifs <;> norm_num
        linarith
    calc
      _ ≤ expect ν.mass (fun x => ((1-dnf (truncate A s) x)-P x)+T x) := expect_mono ν hp
      _ = expect ν.mass (fun x => (1-dnf (truncate A s) x)-P x)+expect ν.mass T := by
        simp only [expect,mul_add,Finset.sum_add_distrib]
      _ ≤ _ := add_le_add herr hmean

/-- Quantitative parameter interface.  This is the precise part of LMN and
    parameter choice still required for the full theorem, not a GRH assumption. -/
def QuantitativePrefixApproximation : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (ν : Distribution (Cube n))
    (A : Fin m → Term n) (η : ℝ),
    0 < η → η < 1 → KWiseFair n ν →
    ∃ (s d : ℕ) (ε : ℝ) (g : Fin m → Cube n → ℝ),
      ((s+((s+d)+(s+d)):ℕ):ℝ) ≤ K*(Real.log ((m:ℝ)+2)+Real.log η⁻¹)^2 ∧
      (∀ i, DegreeLE n d (g i)) ∧
      (∀ i, expect ν.mass (fun x => (prefixOR (truncate A s) i x-g i x)^2) ≤ ε) ∧
      (m:ℝ)^3*ε+(m:ℝ)*(1/2:ℝ)^s ≤ η

/-- The sole analytic input still missing on the BR side.  A standard
width-truncated DNF corollary of the Linial--Mansour--Nisan theorem.
The log(s+1) term allows size to count literal occurrences, not just gates.
The fair-law hypothesis identifies the uniform law. -/
def PrefixLMN : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n m s : ℕ) (ν : Distribution (Cube n))
    (A : Fin m → Term n) (δ : ℝ), 0 < δ → δ < 1 → KWiseFair n ν →
    ∃ (d : ℕ) (g : Fin m → Cube n → ℝ),
      (d:ℝ) ≤ K*(Real.log ((m:ℝ)+2)+Real.log δ⁻¹+Real.log ((s:ℝ)+1))^2 ∧
      (∀ i, DegreeLE n d (g i)) ∧
      (∀ i, expect ν.mass (fun x => (prefixOR (truncate A s) i x-g i x)^2) ≤ δ)

private theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

/-- Numerical parameters for the Razborov reduction.  All constants are
absolute.  No part of the LMN approximation is proved by this lemma. -/
theorem quantitative_of_LMN (hLMN : PrefixLMN) : QuantitativePrefixApproximation := by
  classical
  obtain ⟨K,hK,hLMN⟩ := hLMN
  refine ⟨36+450*K,by positivity,?_⟩
  intro n m ν A η hη hη1 hν
  let T : ℝ := Real.log ((m:ℝ)+2)+Real.log η⁻¹
  have hηinv : 1 ≤ η⁻¹ := (le_inv_comm₀ (by norm_num) hη).mpr (by simpa using hη1.le)
  have hlogη : 0 ≤ Real.log η⁻¹ := Real.log_nonneg hηinv
  have hlogm : (1:ℝ)/2 ≤ Real.log ((m:ℝ)+2) :=
    log_two_half.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hT : (1:ℝ)/2 ≤ T := by dsimp [T]; linarith
  have hT2 : Real.log 2 ≤ T := by
    dsimp [T]
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤(m:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  let s : ℕ := ⌈4*T⌉₊
  have hslo : 4*T ≤ (s:ℝ) := Nat.le_ceil _
  have hshi : (s:ℝ) ≤ 6*T := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 4*T by linarith)).le
    change (s:ℝ) ≤ 4*T+1 at h
    linarith
  let δ : ℝ := η/(2*((m:ℝ)+1)^3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hm1 : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm3 : (1:ℝ) ≤ ((m:ℝ)+1)^3 := by
    exact one_le_pow₀ hm1
  have hden : (1:ℝ) ≤ 2*((m:ℝ)+1)^3 := by linarith
  have hδ1 : δ < 1 := by
    dsimp [δ]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨d,g,hd,hg,he⟩ := hLMN n m s ν A δ hδ hδ1 hν
  have hlogδ : Real.log δ⁻¹ = Real.log η⁻¹+Real.log 2+3*Real.log ((m:ℝ)+1) := by
    dsimp [δ]
    rw [Real.log_inv,Real.log_div hη.ne' (by positivity : (2*((m:ℝ)+1)^3:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (((m:ℝ)+1)^3:ℝ)≠0),
      Real.log_pow,Real.log_inv]
    norm_num; ring
  have hmLog : Real.log ((m:ℝ)+1) ≤ Real.log ((m:ℝ)+2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogδhi : Real.log δ⁻¹ ≤ 5*T := by
    rw [hlogδ]
    dsimp [T] at *
    linarith
  have hlogs : Real.log ((s:ℝ)+1) ≤ 6*T := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(s:ℝ)+1 by positivity)
    linarith
  have hlogδ0 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg
    ((le_inv_comm₀ (by norm_num) hδ).mpr (by simpa using hδ1.le))
  have harg0 : 0 ≤ Real.log ((m:ℝ)+2)+Real.log δ⁻¹+Real.log ((s:ℝ)+1) := by
    have h := Real.log_nonneg (show (1:ℝ)≤(s:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith
  have harg : Real.log ((m:ℝ)+2)+Real.log δ⁻¹+Real.log ((s:ℝ)+1) ≤ 15*T := by
    have hmT : Real.log ((m:ℝ)+2) ≤ T := by dsimp [T]; linarith
    linarith
  have hdhi : (d:ℝ) ≤ K*(15*T)^2 := hd.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ harg0 harg 2) hK.le)
  have hdeg : ((s+((s+d)+(s+d)):ℕ):ℝ) ≤ (36+450*K)*T^2 := by
    push_cast
    have hh := mul_nonneg (show 0≤T by linarith) (show 0≤2*T-1 by linarith)
    have hsquad : 18*T ≤ 36*T^2 := by nlinarith only [hh]
    nlinarith only [hshi, hdhi, hsquad]
  have hδerr : (m:ℝ)^3*δ ≤ η/2 := by
    dsimp [δ]
    have hpow : (m:ℝ)^3 ≤ ((m:ℝ)+1)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc
      _ ≤ ((m:ℝ)+1)^3*(η/(2*((m:ℝ)+1)^3)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = η/2 := by field_simp
  have hmul : 2*T ≤ (s:ℝ)*Real.log 2 := by
    have hh := mul_le_mul hslo log_two_half (by norm_num : (0:ℝ)≤1/2)
      (show 0≤(s:ℝ) by positivity)
    linarith
  have hexp : Real.exp (-T) = η/((m:ℝ)+2) := by
    dsimp [T]
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log (by positivity : (0:ℝ)<(m:ℝ)+2),Real.exp_log (by positivity : (0:ℝ)<η⁻¹)]
    rw [inv_inv]; ring
  have hhalf : Real.exp (-T) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have htail : (1/2:ℝ)^s ≤ (η/((m:ℝ)+2))/2 := by
    have hrew : (1/2:ℝ)^s = Real.exp (-(s:ℝ)*Real.log 2) := by
      rw [show -(s:ℝ)*Real.log 2 = (s:ℝ)*(-Real.log 2) by ring,
        Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    calc
      _ = Real.exp (-(s:ℝ)*Real.log 2) := hrew
      _ ≤ Real.exp (-2*T) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-T)*Real.exp (-T) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-T)*(1/2) := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
      _ = _ := by rw [hexp]; ring
  have hterr : (m:ℝ)*(1/2:ℝ)^s ≤ η/2 := by
    calc
      _ ≤ (m:ℝ)*(η/((m:ℝ)+2)/2) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ ((m:ℝ)+2)*(η/((m:ℝ)+2)/2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η/2 := by field_simp
  exact ⟨s,d,δ,g,hdeg,hg,he,by linarith⟩

#print axioms quantitative_of_LMN

/-- All finite steps after the explicit quantitative prefix input. -/
theorem lower_of_quantitative_prefix (hLMN : QuantitativePrefixApproximation)
    {n m : ℕ} (ν : Distribution (Cube n)) (A : Fin m → Term n)
    (hν : KWiseFair n ν) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∃ P : Cube n → ℝ,
      (k:ℝ) ≤ K*(Real.log ((m:ℝ)+2)+Real.log η⁻¹)^2 ∧
      DegreeLE n k P ∧ (∀ x, P x ≤ 1-dnf (fun i => (A i).holds) x) ∧
      expect ν.mass (fun x => (1-dnf (fun i => (A i).holds) x)-P x) ≤ η := by
  obtain ⟨K,hK,h⟩ := hLMN
  obtain ⟨s,d,ε,g,hdegree,hg,he,herror⟩ := h n m ν A η hη hη1 hν
  have hsν : KWiseFair s ν := fun S b _ => hν S b (by simpa using Finset.card_le_univ S)
  obtain ⟨P,hP,hbelow,herr⟩ := lower_of_truncated_prefix ν A g s d ε hsν hg he
  exact ⟨K,hK,s+((s+d)+(s+d)),P,hdegree,hP,hbelow,herr.trans herror⟩

#print axioms upper_of_zero
#print axioms lower_of_prefix
#print axioms wide_tail_exists
#print axioms lower_of_truncated_prefix
#print axioms lower_of_quantitative_prefix
end
end ESCDepthBRBridge
