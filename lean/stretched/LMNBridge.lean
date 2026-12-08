import BazziRazborov
import TCSlib.BooleanAnalysis.LMN.FourierConcentration
import TCSlib.BooleanAnalysis.LMN.SwitchingBernoulli

/-!
# DNF low-degree approximation, through the switching lemma

Uses the DNF path of TCSlib at bd4707b52833a95f69aee974661742a69bd8da05.
Instead of the general circuit-depth induction, we combine the DNF switching
theorem with the Fourier concentration result. BazziRazborov's indicators
use 0/1 values; the upstream result uses +1 and -1 values.
-/

open scoped BigOperators
open BooleanAnalysis BoolCircuit SwitchingLemma RestrictionFourier

noncomputable section
namespace BazziRazborov

def uniform (n : ℕ) : Distribution (Cube n) where
  mass := fun _ => uniformWeight n
  nonneg := fun _ => by unfold uniformWeight; positivity
  total := by
    simp [uniformWeight, Fintype.card_pi, Fintype.card_bool]

theorem uniform_expect (f : Cube n → ℝ) :
    expect (uniform n).mass f = BooleanAnalysis.expect f := by
  simp only [expect, uniform, BooleanAnalysis.expect, Finset.mul_sum]

private theorem sign_degree (i : Fin n) :
    DegreeLE n 1 (fun x => boolToSign (x i)) := by
  have hm : DegreeLE n 1 (monomial {i}) := DegreeLE.mono _ (by simp)
  have he : (fun x : Cube n => boolToSign (x i)) =
      (fun x => 1-2*monomial {i} x) := by
    funext x
    cases hx : x i <;> norm_num [boolToSign, monomial, ind, hx]
  rw [he]
  exact (DegreeLE.const 1).sub (.smul 2 hm)

theorem chi_degree (S : Finset (Fin n)) : DegreeLE n S.card (chiS S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.card_empty, chiS_empty] using
      (DegreeLE.const (n := n) (k := 0) 1)
  | @insert i S hi ih =>
      have he : chiS (insert i S) = fun x => boolToSign (x i) * chiS S x := by
        funext x
        simp only [chiS, Finset.prod_insert hi]
      rw [he, Finset.card_insert_of_notMem hi, Nat.add_comm]
      exact (sign_degree i).mul ih

def fourierTruncate (d : ℕ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
    fourierCoeff f S * chiS S x

theorem fourierTruncate_degree (d : ℕ) (f : Cube n → ℝ) :
    DegreeLE n d (fourierTruncate d f) :=
  DegreeLE.sum _ _ fun S hS =>
    .smul _ ((chi_degree S).weaken (Finset.mem_filter.mp hS).2)

private theorem coeff_finite_sum (s : Finset ι) (f : ι → Cube n → ℝ)
    (T : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ i ∈ s, f i x) T = ∑ i ∈ s, fourierCoeff (f i) T := by
  simp only [fourierCoeff, innerProduct, BooleanAnalysis.expect, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_comm

private theorem coeff_multiples (a : ℝ) (S T : Finset (Fin n)) :
    fourierCoeff (fun x => a * chiS S x) T = a * (if S = T then 1 else 0) := by
  classical
  rw [← fourier_coeff_chi]
  simp only [fourierCoeff, innerProduct, BooleanAnalysis.expect,
    mul_assoc, ← Finset.mul_sum]
  ring

private theorem coeff_truncate (d : ℕ) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (fourierTruncate d f) T =
      if T.card ≤ d then fourierCoeff f T else 0 := by
  classical
  unfold fourierTruncate
  rw [coeff_finite_sum]
  simp only [coeff_multiples]
  by_cases ht : T.card ≤ d
  · have hmem : T ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d) := by simp [ht]
    rw [ite_eq_left ht, Finset.sum_eq_single_of_mem T hmem]
    · simp
    · intro b _ h
      simp [h]
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : b ≠ T := fun h => ht (h ▸ (Finset.mem_filter.mp hb).2)
    simp [hn]

private theorem coeff_sub (f g : Cube n → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) T = fourierCoeff f T - fourierCoeff g T := by
  simp only [fourierCoeff, innerProduct, BooleanAnalysis.expect, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

theorem fourierTruncate_error (d : ℕ) (f : Cube n → ℝ) :
    expect (uniform n).mass (fun x => (f x - fourierTruncate d f x)^2) =
      ∑ S : Finset (Fin n), if d < S.card then fourierCoeff f S ^ 2 else 0 := by
  classical
  rw [uniform_expect]
  have hp := parseval (fun x => f x - fourierTruncate d f x)
  rw [innerProduct_eq] at hp
  simp only [← pow_two] at hp
  rw [hp]
  apply Finset.sum_congr rfl
  intro S _
  rw [coeff_sub, coeff_truncate]
  by_cases hs : S.card ≤ d
  · simp [hs, Nat.not_lt.mpr hs]
  · simp [hs, Nat.lt_of_not_ge hs]

private theorem half_pow_exp (t : ℕ) (a : ℝ) (ha : (t : ℝ) ≤ a) :
    Real.exp (-a) ≤ (1/2 : ℝ)^t := by
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h₂
  calc
    Real.exp (-a) ≤ Real.exp (-(t : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-1) ^ t := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h _

/-- DNF specialization: cut off at degree 120w(t+1). If the cube is
smaller than this cutoff the tail is empty; otherwise the Bernoulli
restriction's exponential error is at most 2^(-t). -/
theorem dnf_sign_fourier_tail (f : _root_.DNF n) (w t : ℕ)
    (hw : f.width ≤ w) (hw0 : 0 < w)
    (hnd : ∀ u ∈ f.terms, ∀ l₁ ∈ u, ∀ l₂ ∈ u, l₁.var = l₂.var → l₁ = l₂)
    (hnodup : ∀ u ∈ f.terms, u.Nodup) :
    expect (uniform n).mass (fun x =>
      (boolToSign (f.eval x) -
        fourierTruncate (120*w*(t+1)) (fun y => boolToSign (f.eval y)) x)^2)
      ≤ 8 * (1/2 : ℝ)^t := by
  classical
  rw [fourierTruncate_error]
  let d := 120*w*(t+1)
  change (∑ S : Finset (Fin n), if d < S.card then _ else 0) ≤ _
  by_cases hn : n ≤ d
  · have H : ∀ S : Finset (Fin n), ¬d < S.card := by
      intro S
      have h : S.card ≤ n := by simpa using S.card_le_univ
      exact not_lt_of_ge (h.trans hn)
    simp only [H, ite_false, Finset.sum_const_zero]
    positivity
  · have hn' : d < n := Nat.lt_of_not_ge hn
    let p : ℝ := 1/(40*(w:ℝ))
    have hwR : (0:ℝ) < w := by exact_mod_cast hw0
    have hp : 0 < p := by dsimp [p]; positivity
    have hp1 : p ≤ 1 := by
      dsimp [p]
      apply (div_le_iff₀ (by positivity : (0:ℝ)<40*w)).2
      have : (1:ℝ) ≤ w := by exact_mod_cast hw0
      linarith
    have hsw := SwitchingBernoulli.switching_bernoulli_dtDepth_dnf f w hw hw0 hnd hnodup
      (by omega : 0 < n) p hp le_rfl hp1 t
    have hF := odonnell_lemma_4_21 f.eval p hp.le hp1 (t+1) (by omega)
    have hcast : (d:ℝ) = 3*((t:ℝ)+1)*(40*(w:ℝ)) := by dsimp [d]; push_cast; ring
    have hpt : ∀ S : Finset (Fin n), d < S.card → 3 * ((t+1:ℕ):ℝ) ≤ p*S.card := by
      intro S hS
      have hS' : (d:ℝ) ≤ S.card := by exact_mod_cast hS.le
      dsimp [p]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ)<40*w)]
      push_cast
      rw [← hcast]
      exact hS'
    have hβ : (t:ℝ) ≤ (n:ℝ)*p/3 := by
      have hnr : (d:ℝ) ≤ n := by exact_mod_cast hn'.le
      rw [hcast] at hnr
      dsimp [p]
      rw [mul_one_div, div_div, le_div_iff₀ (by positivity : (0:ℝ)<40*w*3)]
      linarith [mul_nonneg (by norm_num : (0:ℝ)≤120) hwR.le]
    calc
      _ ≤ _ := Finset.sum_le_sum (fun S _ => by
        by_cases hs : d < S.card
        · rw [ite_eq_left hs, ite_eq_left (hpt S hs)]
        · rw [ite_eq_right hs]
          split_ifs <;> positivity)
      _ ≤ _ := hF
      _ ≤ 4*((1/2:ℝ)^t + Real.exp (-(↑n*p/3))) := by
        exact mul_le_mul_of_nonneg_left hsw (by norm_num)
      _ ≤ _ := by linarith [half_pow_exp t _ hβ]

/-- Low-degree approximation for 0/1-valued normalized DNFs. -/
theorem dnf_low_degree_approximation (f : _root_.DNF n) (w t : ℕ)
    (hw : f.width ≤ w) (hw0 : 0 < w)
    (hnd : ∀ u ∈ f.terms, ∀ l₁ ∈ u, ∀ l₂ ∈ u, l₁.var = l₂.var → l₁ = l₂)
    (hnodup : ∀ u ∈ f.terms, u.Nodup) :
    ∃ g : Cube n → ℝ, DegreeLE n (120*w*(t+1)) g ∧
      expect (uniform n).mass (fun x => (ind (f.eval x = true)-g x)^2)
        ≤ 2*(1/2:ℝ)^t := by
  let G := fourierTruncate (120*w*(t+1)) (fun x => boolToSign (f.eval x))
  refine ⟨fun x => (1/2:ℝ)*(1-G x), .smul _ ((DegreeLE.const 1).sub
      (fourierTruncate_degree _ _)), ?_⟩
  have he : (fun x => (ind (f.eval x = true) - (1/2:ℝ)*(1-G x))^2) =
      (fun x => (1/4:ℝ)*(boolToSign (f.eval x)-G x)^2) := by
    funext x
    cases hx : f.eval x <;> norm_num [ind, boolToSign, hx] <;> ring
  rw [he]
  simp only [expect, mul_left_comm _ (1/4:ℝ), ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (dnf_sign_fourier_tail f w t hw hw0 hnd hnodup)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

#print axioms SwitchingBernoulli.switching_bernoulli_dtDepth_dnf
#print axioms RestrictionFourier.odonnell_lemma_4_21
#print axioms dnf_low_degree_approximation
end BazziRazborov
