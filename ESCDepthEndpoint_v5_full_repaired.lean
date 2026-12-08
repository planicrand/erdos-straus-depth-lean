import BachSorenson.Orthogonality
import BachSorenson.PrimePowers
import Mathlib.NumberTheory.Harmonic.Bounds

/-! An adapter to the actual BachSorenson/Erdos985 API, as retrieved from
    senamakel/bach-sorenson-grh (Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
    The upstream lower bound is used directly; its upper counterpart is
    derived from orthogonality and the principal/nonprincipal bounds.
    Requires the pinned BachSorenson project (Lean 4.36.0). -/

namespace ESCAnalyticBridge
open Complex ArithmeticFunction Finset Erdos985 Ankeny
open scoped BigOperators Classical
noncomputable section

private theorem principal_upper (hGRH : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (x : ℕ) (hx : 1 ≤ x) :
    (bachSum (1 : DirichletCharacter ℂ q) x).re ≤
      (x : ℝ)/2 + Real.sqrt x/20 + 3 := by
  have h := (abs_le.mp (Analytic.bach_principal_of_GRH hGRH x hx)).2
  apply le_trans _ (show (∑ n ∈ range x, (Λ n : ℝ)*(1-(n:ℝ)/x)) ≤ _ by linarith)
  rw [re_bachSum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hw0, hw1⟩ := weight_mem (mem_range.mp hn)
  have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
  by_cases hc : n.Coprime q
  · have h1 : ((1 : DirichletCharacter ℂ q) n) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hc)
    simp [h1]
  · have h0 : ((1 : DirichletCharacter ℂ q) n) = 0 :=
      MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h))
    simp only [h0, Complex.zero_re, mul_zero, zero_mul]
    positivity

/-- Companion upper bound to BachSorenson.totient_mul_classSum_ge. -/
theorem totient_mul_classSum_le (hGRH : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℕ) (hx : 144 ≤ x) :
    (q.totient : ℝ) * BachSorenson.classSum q a x ≤
      (x : ℝ)/2 + Real.sqrt x/20 + 3 +
        ((q.totient : ℝ)-1)*BachSorenson.charBound q x := by
  have horth := congrArg Complex.re (BachSorenson.classSum_orthogonality ha x)
  rw [show ((q.totient : ℂ) * (BachSorenson.classSum q a x : ℂ)) =
      (((q.totient : ℝ)*BachSorenson.classSum q a x : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re] at horth
  rw [horth, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have hu : IsUnit a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  rw [show ((1 : DirichletCharacter ℂ q) a⁻¹) = 1 from MulChar.one_apply hu, one_mul]
  have hprin := principal_upper hGRH (q := q) x (by omega)
  have hrest : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      (χ a⁻¹ * bachSum χ x).re) ≤
      (((univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ)*BachSorenson.charBound q x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun χ hχ => ?_
    have hnorm := BachSorenson.norm_bachSum_le_charBound hGRH χ (mem_erase.mp hχ).1 x hx
    have hχ := DirichletCharacter.norm_le_one χ a⁻¹
    have hre := Complex.abs_re_le_norm (χ a⁻¹ * bachSum χ x)
    rw [norm_mul] at hre
    exact ((abs_le.mp hre).2.trans (mul_le_of_le_one_left (norm_nonneg _) hχ)).trans hnorm
  have hcard : (((univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) =
      (q.totient : ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ _), BachSorenson.card_dirichletCharacter]
    have h : 1 ≤ q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    push_cast [h]
    ring
  rw [hcard] at hrest
  linarith

/-- Prime-only Cesàro count. The explicit weight log p is essential. -/
def primeCesaro (q : ℕ) (a : ZMod q) (x : ℕ) : ℝ :=
  ∑ n ∈ (range x).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a),
    Real.log n * (1-(n:ℝ)/x)

/-- The only difference between the upstream count and the prime count is
    nonnegative higher-prime-power mass. -/
theorem primePower_difference (q : ℕ) (a : ZMod q) (x : ℕ) :
    0 ≤ BachSorenson.classSum q a x - primeCesaro q a x ∧
      BachSorenson.classSum q a x - primeCesaro q a x ≤ BachSorenson.ppSum x := by
  classical
  unfold BachSorenson.classSum primeCesaro BachSorenson.ppSum
  simp only [sum_filter, ← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro n hn
    obtain ⟨hw0, hw1⟩ := weight_mem (mem_range.mp hn)
    by_cases hp : n.Prime <;> by_cases ha : (n : ZMod q) = a <;>
      simp [hp, ha, vonMangoldt_apply_prime, vonMangoldt_nonneg, hw0, mul_nonneg]
  · apply sum_le_sum
    intro n hn
    obtain ⟨hw0, hw1⟩ := weight_mem (mem_range.mp hn)
    have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
    by_cases hp : n.Prime <;> by_cases ha : (n : ZMod q) = a <;>
      simp [hp, ha, vonMangoldt_apply_prime, hΛ] <;>
      nlinarith [mul_le_mul_of_nonneg_left hw1 hΛ]

/-- Explicit two-sided bound, with no new analytic assumption. -/
def explicitError (q x : ℕ) : ℝ :=
  Real.sqrt x/20 + 3 + (q.primeFactors.card : ℝ)*Real.log x +
    BachSorenson.charBound q x + BachSorenson.ppBound x

theorem primeCesaro_error_explicit (hGRH : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℕ) (hx : 144 ≤ x) :
    |primeCesaro q a x - (x : ℝ)/(2*(q.totient : ℝ))| ≤ explicitError q x := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi : (1:ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hphip : (0:ℝ) < (q.totient : ℝ) := by linarith
  have hB := BachSorenson.charBound_nonneg q x (by omega) (by omega)
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  let E : ℝ := Real.sqrt x/20+3+(q.primeFactors.card:ℝ)*Real.log x+BachSorenson.charBound q x
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlo := BachSorenson.totient_mul_classSum_ge hGRH ha x hx
  have hhi := totient_mul_classSum_le hGRH ha x hx
  have hmain : (q.totient : ℝ) * ((x:ℝ)/(2*(q.totient:ℝ))) = (x:ℝ)/2 := by
    field_simp [ne_of_gt hphip] <;> ring
  have hbase : 0 ≤ Real.sqrt x/20+3+(q.primeFactors.card:ℝ)*Real.log x := by positivity
  have hleft : -E ≤ BachSorenson.classSum q a x - (x:ℝ)/(2*(q.totient:ℝ)) := by
    apply (mul_le_mul_iff_right₀ hphip).mp
    dsimp [E]
    nlinarith [mul_nonneg (sub_nonneg.mpr hphi) hbase, hmain]
  have hright : BachSorenson.classSum q a x - (x:ℝ)/(2*(q.totient:ℝ)) ≤ E := by
    apply (mul_le_mul_iff_right₀ hphip).mp
    dsimp [E]
    nlinarith [mul_nonneg (sub_nonneg.mpr hphi) hbase,
      mul_nonneg (show 0 ≤ (q.primeFactors.card:ℝ) * Real.log x by positivity) hphip.le, hmain]
  obtain ⟨hd0, hd⟩ := primePower_difference q a x
  have hpp := hd.trans (BachSorenson.ppSum_le x (by omega))
  have hpp0 := hd0.trans hpp
  rw [abs_le]
  unfold explicitError
  dsimp [E] at hleft hright
  constructor <;> linarith

/-- A deliberately coarse uniform error bound suffices for the sieve. -/
private theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

private theorem omega_log_bound (q : ℕ) (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ 2*Real.log q := by
  classical
  have hpos : ∀ p ∈ q.primeFactors, (p:ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ q.primeFactors, (p:ℝ)) ≤ (q:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hs : (q.primeFactors.card:ℝ)*(1/2) ≤ ∑ p ∈ q.primeFactors, Real.log p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_le_sum
    intro p hp
    exact log_two_half.trans (Real.log_le_log (by norm_num) (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
  have hpr : 0 < ∏ p ∈ q.primeFactors, (p:ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod hpos] at hs
  linarith [hs.trans (Real.log_le_log hpr hprod)]

theorem explicitError_le (q x : ℕ) (hq : 0 < q) (hx : 144 ≤ x) :
    explicitError q x ≤ 200 * Real.sqrt x * (Real.log ((x:ℝ)*(q:ℝ)))^2 := by
  let l := Real.log ((x:ℝ)*(q:ℝ))
  let s := Real.sqrt (x:ℝ)
  have hxR : (144:ℝ) ≤ x := by exact_mod_cast hx
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hl : l = Real.log x + Real.log q := by
    dsimp [l]; rw [Real.log_mul (by positivity) (by positivity)]
  have hlx : Real.log x ≤ l := by linarith
  have hlq : Real.log q ≤ l := by linarith
  have hlhalf : (1:ℝ)/2 ≤ l := log_two_half.trans ((Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ x)).trans hlx)
  have hl0 : 0 ≤ l := by linarith
  have hs1 : 1 ≤ s := by
    dsimp [s]; simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ x by linarith)
  have h3x : (3:ℝ)/x ≤ 1 := (div_le_one (by linarith : (0:ℝ)<x)).2 (by linarith)
  have hlin : l ≤ 2*l^2 := by nlinarith [mul_nonneg hl0 (show 0 ≤ 2*l-1 by linarith)]
  have hconst : (1:ℝ) ≤ 4*l^2 := by nlinarith [sq_nonneg (l-1/2)]
  have hsl : l^2 ≤ s*l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg l)]
  have hconstS : (1:ℝ) ≤ 4*s*l^2 := by linarith
  have hsc : s ≤ 4*s*l^2 := by nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ 4*l^2-1 by linarith)]
  have hll : s*l ≤ 2*s*l^2 := by nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hlin)]
  have hch : BachSorenson.charBound q x ≤ 40*s*l^2 := by
    unfold BachSorenson.charBound
    change (s+2+3/(x:ℝ)) * (2/3*(Real.log q+5/3)) + (Real.log x+1)+0.6 ≤ _
    calc
      _ ≤ (4*s)*(2/3*(l+5/3)) + (l+1) + 0.6 := by
        gcongr <;> linarith
      _ ≤ _ := by nlinarith
  have hpow3 : (x:ℝ)^((1:ℝ)/3) ≤ s := by
    dsimp [s]; rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpow4 : (x:ℝ)^((1:ℝ)/4) ≤ s := by
    dsimp [s]; rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlogdiv : Real.log x / Real.log 2 ≤ 2*l := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
    nlinarith [mul_nonneg hl0 (show 0 ≤ 2*Real.log 2-1 by linarith [log_two_half])]
  have hpp : BachSorenson.ppBound x ≤ 40*s*l^2 := by
    unfold BachSorenson.ppBound
    change Real.log 4 * (s + (x:ℝ)^((1:ℝ)/3) + (x:ℝ)^((1:ℝ)/4)*(Real.log x/Real.log 2)) ≤ _
    have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    calc
      _ ≤ 3*(s+s+s*(2*l)) := by
        gcongr <;> linarith
      _ ≤ _ := by nlinarith
  have homega := omega_log_bound q hq
  have hom : (q.primeFactors.card:ℝ)*Real.log x ≤ 2*l^2 := by
    calc
      _ ≤ (2*l)*l := by gcongr <;> linarith
      _ = _ := by ring
  change explicitError q x ≤ 200*s*l^2
  unfold explicitError
  change s/20+3+(q.primeFactors.card:ℝ)*Real.log x+BachSorenson.charBound q x+BachSorenson.ppBound x ≤ _
  nlinarith

theorem primeCesaro_error (hGRH : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℕ) (hx : 144 ≤ x) :
    |primeCesaro q a x - (x:ℝ)/(2*(q.totient:ℝ))| ≤
      200*Real.sqrt x*(Real.log ((x:ℝ)*(q:ℝ)))^2 :=
  (primeCesaro_error_explicit hGRH ha x hx).trans (explicitError_le q x (Nat.pos_of_ne_zero (NeZero.ne q)) hx)

end
end ESCAnalyticBridge

#print axioms ESCAnalyticBridge.primeCesaro_error


/-! Integer divisor bounds for the ESC depth sieve. No analytic assumptions.
    Toolchain: Lean 4.36.0 (BachSorenson project). -/
namespace ESCDepthDivisorBounds
open scoped BigOperators

private theorem succ_le_two_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

/-- Bound any fixed power of e+1 by a constant times 2^e. -/
theorem exponent_block_bound (k e : ℕ) (hk : 0 < k) :
    (e+1)^k ≤ k^k * 2^e := by
  have hr := Nat.mod_lt e hk
  have hdiv := Nat.mod_add_div e k
  have hstep : e+1 ≤ k*(e/k+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    (e+1)^k ≤ (k*(e/k+1))^k := Nat.pow_le_pow_left hstep k
    _ = k^k*(e/k+1)^k := by rw [mul_pow]
    _ ≤ k^k*(2^(e/k))^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (succ_le_two_pow _) k)
    _ = k^k*2^((e/k)*k) := by rw [pow_mul]
    _ ≤ k^k*2^e := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by
        rw [Nat.mul_comm (e/k) k]
        omega))

/-- For p large enough no constant is needed. -/
theorem exponent_large_prime_bound (k e p : ℕ) (hp : 2^k ≤ p) :
    (e+1)^k ≤ p^e := by
  calc
    _ ≤ (2^e)^k := Nat.pow_le_pow_left (succ_le_two_pow e) k
    _ = (2^k)^e := by simp only [← pow_mul, Nat.mul_comm e k]
    _ ≤ _ := Nat.pow_le_pow_left hp e

/-- An explicit (very coarse) uniform constant. -/
def divisorConstant (k : ℕ) : ℕ := (k^k)^(2^k)

/-- The integer version of tau(m)=O_epsilon(m^epsilon). -/
theorem card_divisors_pow_le (m k : ℕ) (hm : m ≠ 0) (hk : 0 < k) :
    m.divisors.card^k ≤ divisorConstant k * m := by
  classical
  let S := m.primeFactors
  let c : ℕ → ℕ := fun p => if p < 2^k then k^k else 1
  have hk1 : 1 ≤ k^k := by
    have hp : 0 < k^k := by positivity
    omega
  have hc1 (p : ℕ) : 1 ≤ c p := by
    by_cases hp : p < 2^k <;> simp [c, hp, hk1]
  have hlocal (p : ℕ) (hp : p ∈ S) :
      (m.factorization p+1)^k ≤ c p * p^(m.factorization p) := by
    have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    by_cases hsmall : p < 2^k
    · rw [show c p = k^k by simp [c, hsmall]]
      exact (exponent_block_bound k _ hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hprime.two_le _))
    · rw [show c p = 1 by simp [c, hsmall], one_mul]
      exact exponent_large_prime_bound k _ p (le_of_not_gt hsmall)
  have hc : (∏ p ∈ S, c p) ≤ divisorConstant k := by
    let U := S ∪ Finset.range (2^k)
    have h1 : (∏ p ∈ S, c p) ≤ ∏ p ∈ U, c p :=
      Finset.prod_le_prod_of_subset_of_one_le (by
        intro p hp; exact Finset.mem_union_left _ hp) (fun p _ _ => hc1 p)
    have h2 : (∏ p ∈ U, c p) = ∏ p ∈ Finset.range (2^k), c p := by
      symm
      apply Finset.prod_subset
      · intro p hp; exact Finset.mem_union_right _ hp
      · intro p _ hp
        have hnot : ¬ p < 2^k := fun h => hp (Finset.mem_range.mpr h)
        simp [c, hnot]
    have h3 : (∏ p ∈ Finset.range (2^k), c p) = divisorConstant k := by
      calc
        _ = ∏ _p ∈ Finset.range (2^k), k^k := by
          apply Finset.prod_congr rfl
          intro p hp
          simp [c, Finset.mem_range.mp hp]
        _ = divisorConstant k := by simp [divisorConstant]
    exact h1.trans (h2.trans h3).le
  have hprod : (∏ p ∈ S, p^(m.factorization p)) = m := by
    simpa [S, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
  calc
    m.divisors.card^k = ∏ p ∈ S, (m.factorization p+1)^k := by
      rw [Nat.card_divisors hm]
      simp [S, Finset.prod_pow]
    _ ≤ ∏ p ∈ S, c p * p^(m.factorization p) := Finset.prod_le_prod' hlocal
    _ = (∏ p ∈ S, c p) * m := by rw [Finset.prod_mul_distrib, hprod]
    _ ≤ divisorConstant k*m := Nat.mul_le_mul_right _ hc

/-- For the ordered divisor pairs, the same bound with exponent 2k. -/
theorem divisor_pairs_pow_le (m k : ℕ) (hm : m ≠ 0) (hk : 0 < k) :
    (m.divisors.card^2)^k ≤ divisorConstant (2*k) * m := by
  rw [← pow_mul]
  exact card_divisors_pow_le m (2*k) hm (by omega)

/-- Real exponent formulation for the divisor-pair count, derived from
    the integer estimate. The constant depends only on eta. -/
theorem divisor_pairs_rpow_bound (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      (m.divisors.card : ℝ)^2 ≤ C*(m:ℝ)^eta := by
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (1/eta)
  have hkR : 0 < (k:ℝ) := (by positivity : 0 < (1:ℝ)/eta).trans hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hke : (k:ℝ)⁻¹ ≤ eta := by
    have hm : 1 < (k:ℝ)*eta := (div_lt_iff₀ heta).mp hk
    rw [← one_div]
    exact (div_le_iff₀ hkR).2 (by simpa [mul_comm] using hm.le)
  let C : ℝ := (divisorConstant (2*k):ℝ)
  have hC : 1 ≤ C := by
    have hc : 0 < divisorConstant (2*k) := by unfold divisorConstant; positivity
    dsimp [C]
    exact_mod_cast (show 1 ≤ divisorConstant (2*k) by omega)
  refine ⟨C, hC, ?_⟩
  intro m hm
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow : ((m.divisors.card:ℝ)^2)^k ≤ C*(m:ℝ) := by
    dsimp [C]
    exact_mod_cast divisor_pairs_pow_le m k (ne_of_gt hm) hkN
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ ((m.divisors.card:ℝ)^2)^k)
    hpow (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (ne_of_gt hkN),
    Real.mul_rpow (by linarith : 0 ≤ C) (by positivity : 0 ≤ (m:ℝ))] at hroot
  have hkinv : (k:ℝ)⁻¹ ≤ 1 := by
    have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    simpa only [one_div] using (div_le_iff₀ hkR).2 (by linarith : (1:ℝ) ≤ 1*(k:ℝ))
  have hCroot : C^((k:ℝ)⁻¹) ≤ C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hkinv
  exact hroot.trans (mul_le_mul hCroot (Real.rpow_le_rpow_of_exponent_le hm1 hke)
    (by positivity) (by linarith))

#print axioms exponent_block_bound
#print axioms card_divisors_pow_le
#print axioms divisor_pairs_pow_le
#print axioms divisor_pairs_rpow_bound
end ESCDepthDivisorBounds


/-!
# ESC depth lower bound: finite sieve core and precise analytic interface

WORK IN PROGRESS, NOT A COMPLETED FORMAL PROOF.
This file makes Dirichlet GRH the sole explicit hypothesis of the target theorem.
Historical note: revision 6 separated the AP-conditional finite sieve from its analytic input. The current file connects the analytic input to Dirichlet GRH below.
This source has not been run through Lean in the authoring environment.
-/

namespace ESCDepthMain

open scoped BigOperators
set_option maxHeartbeats 1000000
noncomputable section

/-- The congruence witness, written without modular inverses. -/
def Witness (p R : ℕ) : Prop :=
  R % 4 = 3 ∧ ∃ a t : ℕ, 0 < a ∧ 0 < t ∧
    a * t ∣ (R + 1) / 4 ∧ R ∣ p * t + a

/-- Equivalent to the claimed limsup lower bound (in the unbounded-witness
    convention), stated without using extended-real limits. -/
def DepthLowerBound : Prop :=
  ∀ A : ℝ, 0 < A → A < 2 → ∀ N : ℕ,
    ∃ p : ℕ, Nat.Prime p ∧ N < p ∧ p % 840 = 1 ∧
      ∀ R : ℕ, Witness p R → (Real.log (p : ℝ)) ^ A < (R : ℝ)

/-- Ordered subsets; this avoids requiring bounds for arbitrary lists
    with repeated or irrelevant primes. -/
inductive Pick : List ℕ → List ℕ → Prop
  | nil : Pick [] []
  | skip {s qs : List ℕ} (q : ℕ) : Pick s qs → Pick s (q :: qs)
  | take {s qs : List ℕ} (q : ℕ) : Pick s qs → Pick (q :: s) (q :: qs)

theorem pick_nil (qs : List ℕ) : Pick [] qs := by
  induction qs with
  | nil => exact Pick.nil
  | cons q qs ih => exact Pick.skip q ih

/-- Truncated inclusion-exclusion, applied to an arbitrary moment function. -/
def ie : List ℕ → ℕ → (List ℕ → ℝ) → ℝ
  | [], _, f => f []
  | _ :: _, 0, f => f []
  | q :: qs, k+1, f => ie qs (k+1) f - ie qs k (fun s => f (q :: s))

/-- Number of signed terms in the truncated expansion, with multiplicity. -/
def termCount : List ℕ → ℕ → ℝ
  | [], _ => 1
  | _ :: _, 0 => 1
  | _ :: qs, k+1 => termCount qs (k+1) + termCount qs k

/-- Truncation of the product ∏(1-x), in elementary symmetric degrees. -/
def trunc : List ℝ → ℕ → ℝ
  | [], _ => 1
  | _ :: _, 0 => 1
  | x :: xs, k+1 => trunc xs (k+1) - x * trunc xs k

def compProd : List ℝ → ℝ
  | [] => 1
  | x :: xs => (1-x) * compProd xs

def prodMoment (w : ℕ → ℝ) (s : List ℕ) : ℝ := (s.map w).prod

theorem compProd_bounds (xs : List ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ compProd xs ∧ compProd xs ≤ 1 := by
  induction xs with
  | nil => simp [compProd]
  | cons x xs ih =>
    have hx := hw x (by simp)
    have ht := ih (fun z hz => hw z (by simp [hz]))
    have hnx : 0 ≤ 1-x := by linarith [hx.2]
    constructor
    · exact mul_nonneg hnx ht.1
    · calc
        compProd (x :: xs) = (1-x)*compProd xs := rfl
        _ ≤ 1*compProd xs := mul_le_mul_of_nonneg_right (by linarith [hx.1]) ht.1
        _ ≤ 1 := by simpa using ht.2

/-- Bonferroni inequalities, proved by elementary induction on the list. -/
theorem bonferroni (xs : List ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (n : ℕ) :
    trunc xs (2*n+1) ≤ compProd xs ∧ compProd xs ≤ trunc xs (2*n) := by
  induction xs generalizing n with
  | nil => simp [trunc, compProd]
  | cons x xs ih =>
    have hx := hw x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1 := fun z hz => hw z (by simp [hz])
    have h := ih ht n
    constructor
    · calc
        trunc (x :: xs) (2*n+1) = trunc xs (2*n+1) - x*trunc xs (2*n) := rfl
        _ ≤ compProd xs - x*compProd xs :=
          sub_le_sub h.1 (mul_le_mul_of_nonneg_left h.2 hx.1)
        _ = compProd (x :: xs) := by simp only [compProd]; ring
    · cases n with
      | zero => simpa [trunc] using (compProd_bounds (x :: xs) hw).2
      | succ n =>
        have hn : 2*(n+1) = (2*n+1)+1 := by omega
        calc
          compProd (x :: xs) = compProd xs - x*compProd xs := by
            simp only [compProd]; ring
          _ ≤ trunc xs (2*(n+1)) - x*trunc xs (2*n+1) :=
            sub_le_sub (ih ht (n+1)).2
              (mul_le_mul_of_nonneg_left (ih ht n).1 hx.1)
          _ = trunc (x :: xs) (2*(n+1)) := by rw [hn]; rfl

/-- Unsigned elementary symmetric sums, including the first omitted degree. -/
def elem : List ℝ → ℕ → ℝ
  | _, 0 => 1
  | [], _+1 => 0
  | x :: xs, k+1 => elem xs (k+1) + x * elem xs k

theorem trunc_zero (xs : List ℝ) : trunc xs 0 = 1 := by
  cases xs <;> rfl

theorem elem_zero (xs : List ℝ) : elem xs 0 = 1 := by
  cases xs <;> rfl

/-- Adjacent truncated products differ by exactly one signed degree. -/
theorem trunc_diff (xs : List ℝ) (k : ℕ) :
    trunc xs (k+1) - trunc xs k = (-1 : ℝ)^(k+1) * elem xs (k+1) := by
  induction xs generalizing k with
  | nil => simp [trunc, elem]
  | cons x xs ih =>
    cases k with
    | zero =>
      have h : trunc xs 1 - 1 = -elem xs 1 := by
        simpa [trunc_zero] using ih 0
      change (trunc xs 1 - x*trunc xs 0) - trunc (x :: xs) 0 =
        (-1 : ℝ)^1 * (elem xs 1 + x*elem xs 0)
      rw [trunc_zero xs, trunc_zero (x :: xs), elem_zero xs, pow_one]
      linarith
    | succ k =>
      change (trunc xs (k+1+1) - x*trunc xs (k+1)) -
        (trunc xs (k+1) - x*trunc xs k) =
          (-1 : ℝ)^(k+1+1) * (elem xs (k+1+1) + x*elem xs (k+1))
      calc
        _ = (trunc xs (k+1+1) - trunc xs (k+1)) -
              x*(trunc xs (k+1)-trunc xs k) := by ring
        _ = _ := by rw [ih (k+1), ih k, pow_succ (-1 : ℝ) (k+1)]; ring

/-- The odd truncation loses at most the next elementary symmetric sum. -/
theorem odd_trunc_tail (xs : List ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (n : ℕ) :
    compProd xs - elem xs (2*n+2) ≤ trunc xs (2*n+1) := by
  have h := trunc_diff xs (2*n+1)
  have hidx : 2*n+1+1 = 2*(n+1) := by omega
  have hp : (-1 : ℝ)^(2*n+1+1) = 1 := by
    rw [hidx, pow_mul]
    norm_num
  rw [hp, one_mul] at h
  have hu := (bonferroni xs hw (n+1)).2
  rw [← hidx] at hu
  change compProd xs - elem xs (2*n+1+1) ≤ trunc xs (2*n+1)
  linarith

/-- A sufficient numerical margin using the full density and the tail. -/
theorem margin_of_density (qs : List ℕ) (w : ℕ → ℝ) (n : ℕ) (C e : ℝ)
    (hw : ∀ q ∈ qs, 0 ≤ w q ∧ w q ≤ 1) (hC : 0 ≤ C)
    (hmargin : termCount qs (2*n+1)*e <
      C * (compProd (qs.map w) - elem (qs.map w) (2*n+2))) :
    termCount qs (2*n+1)*e < C * trunc (qs.map w) (2*n+1) := by
  apply lt_of_lt_of_le hmargin
  apply mul_le_mul_of_nonneg_left (odd_trunc_tail _ ?_ n) hC
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact hw q hq

/-- Linearity in the moment function: multiplication by a constant. -/
theorem ie_smul (qs : List ℕ) (k : ℕ) (c : ℝ) (f : List ℕ → ℝ) :
    ie qs k (fun s => c * f s) = c * ie qs k f := by
  induction qs generalizing k f with
  | nil => simp [ie]
  | cons q qs ih =>
    cases k with
    | zero => simp [ie]
    | succ k =>
      simp only [ie, ih]
      ring

/-- Linearity in the moment function: finite summation. -/
theorem ie_sum (qs : List ℕ) (k : ℕ) (P : Finset ℕ)
    (f : ℕ → List ℕ → ℝ) :
    ie qs k (fun s => ∑ p ∈ P, f p s) = ∑ p ∈ P, ie qs k (f p) := by
  induction qs generalizing k f with
  | nil => simp [ie]
  | cons q qs ih =>
    cases k with
    | zero => simp [ie]
    | succ k =>
      simp only [ie, ih, Finset.sum_sub_distrib]

/-- Independent product moments evaluate to the truncated product. -/
theorem ie_product (qs : List ℕ) (k : ℕ) (w : ℕ → ℝ) :
    ie qs k (prodMoment w) = trunc (qs.map w) k := by
  induction qs generalizing k with
  | nil => simp [ie, trunc, prodMoment]
  | cons q qs ih =>
    cases k with
    | zero => simp [ie, trunc, prodMoment]
    | succ k =>
      have hf : (fun s => prodMoment w (q :: s)) =
          (fun s => w q * prodMoment w s) := by
        funext s
        simp [prodMoment]
      simp only [ie, List.map_cons, trunc, hf, ie_smul, ih]

/-- Uniform errors in the individual moments accumulate at most linearly
    in the number of terms, even though inclusion-exclusion is signed. -/
theorem ie_error (qs : List ℕ) (k : ℕ) (f g : List ℕ → ℝ) (e : ℝ)
    (h : ∀ s, Pick s qs → s.length ≤ k → |f s - g s| ≤ e) :
    |ie qs k f - ie qs k g| ≤ termCount qs k * e := by
  induction qs generalizing k f g with
  | nil => simpa [ie, termCount] using h [] Pick.nil (by simp)
  | cons q qs ih =>
    cases k with
    | zero => simpa [ie, termCount] using h [] (pick_nil (q :: qs)) (by simp)
    | succ k =>
      have h0 := ih (k+1) f g (fun s hs hl => h s (Pick.skip q hs) hl)
      have h1 := ih k (fun s => f (q :: s)) (fun s => g (q :: s))
        (fun s hs hl => h (q :: s) (Pick.take q hs) (by simpa using hl))
      simp only [ie, termCount]
      calc
        |(ie qs (k+1) f - ie qs k (fun s => f (q :: s))) -
            (ie qs (k+1) g - ie qs k (fun s => g (q :: s)))| =
          |(ie qs (k+1) f - ie qs (k+1) g) +
            (ie qs k (fun s => g (q :: s)) - ie qs k (fun s => f (q :: s)))| := by
              congr 1; ring
        _ ≤ |ie qs (k+1) f - ie qs (k+1) g| +
            |ie qs k (fun s => g (q :: s)) - ie qs k (fun s => f (q :: s))| :=
              abs_add_le _ _
        _ ≤ termCount qs (k+1)*e + termCount qs k*e := by
          rw [abs_sub_comm (ie qs k (fun s => g (q :: s)))]
          exact add_le_add h0 h1
        _ = (termCount qs (k+1) + termCount qs k)*e := by ring

def indicator (bad : ℕ → ℕ → Bool) (p q : ℕ) : ℝ :=
  if bad p q = true then 1 else 0

theorem indicator_bounds (bad : ℕ → ℕ → Bool) (p q : ℕ) :
    0 ≤ indicator bad p q ∧ indicator bad p q ≤ 1 := by
  cases h : bad p q <;> simp [indicator, h]

theorem compProd_zero_of_one (xs : List ℝ) (h : (1 : ℝ) ∈ xs) :
    compProd xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hx | ht
    · subst x
      simp [compProd]
    · simp [compProd, ih ht]

/-- The actual finite sieve. This is not an assumption of survival: its
    hypotheses concern individual intersection counts and the main term. -/
theorem sieve_lower (P : Finset ℕ) (qs : List ℕ)
    (bad : ℕ → ℕ → Bool) (w : ℕ → ℝ) (n : ℕ) (C e : ℝ)
    (hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, prodMoment (indicator bad p) s) - C * prodMoment w s| ≤ e) :
    C * trunc (qs.map w) (2*n+1) - termCount qs (2*n+1)*e ≤
      ∑ p ∈ P, compProd (qs.map (indicator bad p)) := by
  let f : List ℕ → ℝ := fun s => ∑ p ∈ P, prodMoment (indicator bad p) s
  let g : List ℕ → ℝ := fun s => C * prodMoment w s
  have he := ie_error qs (2*n+1) f g e hm
  have hf : ie qs (2*n+1) f = ∑ p ∈ P, trunc (qs.map (indicator bad p)) (2*n+1) := by
    dsimp [f]
    rw [ie_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact ie_product qs (2*n+1) (indicator bad p)
  have hg : ie qs (2*n+1) g = C * trunc (qs.map w) (2*n+1) := by
    dsimp [g]
    rw [ie_smul, ie_product]
  rw [hf, hg] at he
  have hl := (abs_le.mp he).1
  have hs : (∑ p ∈ P, trunc (qs.map (indicator bad p)) (2*n+1)) ≤
      ∑ p ∈ P, compProd (qs.map (indicator bad p)) := by
    apply Finset.sum_le_sum
    intro p _
    apply (bonferroni _ ?_ n).1
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact indicator_bounds bad p q
  linarith

theorem sieve_survivor (P : Finset ℕ) (qs : List ℕ)
    (bad : ℕ → ℕ → Bool) (w : ℕ → ℝ) (n : ℕ) (C e : ℝ)
    (hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, prodMoment (indicator bad p) s) - C * prodMoment w s| ≤ e)
    (hmargin : termCount qs (2*n+1)*e < C * trunc (qs.map w) (2*n+1)) :
    ∃ p ∈ P, ∀ q ∈ qs, bad p q = false := by
  classical
  have hlow := sieve_lower P qs bad w n C e hm
  by_contra hn
  have hz : ∀ p ∈ P, compProd (qs.map (indicator bad p)) = 0 := by
    intro p hp
    by_contra hne
    apply hn
    refine ⟨p, hp, ?_⟩
    intro q hq
    cases hb : bad p q with
    | false => rfl
    | true =>
      exfalso
      apply hne
      apply compProd_zero_of_one
      exact List.mem_map.mpr ⟨q, hq, by simp [indicator, hb]⟩
  have hsum : (∑ p ∈ P, compProd (qs.map (indicator bad p))) = 0 :=
    Finset.sum_eq_zero hz
  rw [hsum] at hlow
  linarith

/-- Concrete analytic input: the standard uniform prime counting estimate
    expected from Dirichlet GRH. This is NOT a definition of GRH itself. -/
def APCount (X Q a : ℕ) : ℕ :=
  ((Finset.range (X+1)).filter (fun p => Nat.Prime p ∧ p % Q = a % Q)).card

def Li (X : ℕ) : ℝ := ∫ t in (2 : ℝ)..(X : ℝ), (Real.log t)⁻¹

def GRHPrimeAP : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X Q a : ℕ,
    2 ≤ X → 0 < Q → Nat.Coprime a Q →
      |(APCount X Q a : ℝ) - Li X / (Nat.totient Q : ℝ)| ≤
        K * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ)*(Q : ℝ)))^2

/-- Projection of all witness classes onto a prime divisor of their modulus.
    The witness variable w ranges over natural representatives; the predicate
    is equivalent to taking representatives modulo R. -/
def ProjectedForbidden (B p q : ℕ) : Prop :=
  ∃ R : ℕ, R ≤ B ∧ q ∣ R ∧ ∃ w : ℕ, Witness w R ∧ w % q = p % q

noncomputable def projectedBad (B p q : ℕ) : Bool :=
  @decide (ProjectedForbidden B p q) (Classical.propDecidable _)

/-- The projection implication itself needs no analytic number theory.
    The premise is precisely the large-prime splitting step, after the
    smooth moduli have been removed by quadratic reciprocity. -/
theorem projection_coverage (B p : ℕ) (qs : List ℕ)
    (hsplit : ∀ R, Witness p R → R ≤ B → ∃ q ∈ qs, q ∣ R)
    (R : ℕ) (hR : Witness p R) (hB : R ≤ B) :
    ∃ q ∈ qs, projectedBad B p q = true := by
  obtain ⟨q, hq, hd⟩ := hsplit R hR hB
  refine ⟨q, hq, ?_⟩
  have h : ProjectedForbidden B p q := ⟨R, hB, hd, p, hR, rfl⟩
  simp [projectedBad, h]

/-- The two-large-factors inequality used to ensure unique large prime. -/
theorem large_factor_product (B y q r : ℕ)
    (hy : B < y*y) (hq : y < q) (hr : y < r) : B < q*r := by
  exact lt_of_lt_of_le hy (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt hr))

/-- A finite collection of arithmetic sieve data. Coverage is the elementary
    large-prime projection step; moments and margin are the analytic steps.
    None of the fields assumes the existence of a surviving prime. -/
structure SieveInput (A : ℝ) (N : ℕ) where
  P : Finset ℕ
  qs : List ℕ
  bad : ℕ → ℕ → Bool
  w : ℕ → ℝ
  n : ℕ
  C : ℝ
  e : ℝ
  candidates : ∀ p ∈ P, Nat.Prime p ∧ N < p ∧ p % 840 = 1
  coverage : ∀ p ∈ P, ∀ R : ℕ, Witness p R →
    (R : ℝ) ≤ (Real.log (p : ℝ)) ^ A → ∃ q ∈ qs, bad p q = true
  moments : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
    |(∑ p ∈ P, prodMoment (indicator bad p) s) - C * prodMoment w s| ≤ e
  margin : termCount qs (2*n+1)*e < C * trunc (qs.map w) (2*n+1)

theorem depth_of_input {A : ℝ} {N : ℕ} (I : SieveInput A N) :
    ∃ p : ℕ, Nat.Prime p ∧ N < p ∧ p % 840 = 1 ∧
      ∀ R : ℕ, Witness p R → (Real.log (p : ℝ)) ^ A < (R : ℝ) := by
  obtain ⟨p, hp, hgood⟩ := sieve_survivor I.P I.qs I.bad I.w I.n I.C I.e I.moments I.margin
  obtain ⟨hprime, hN, hmod⟩ := I.candidates p hp
  refine ⟨p, hprime, hN, hmod, ?_⟩
  intro R hR
  by_contra hn
  obtain ⟨q, hq, hb⟩ := I.coverage p hp R hR (le_of_not_gt hn)
  exact Bool.noConfusion (hb.symm.trans (hgood q hq))

/-! ## Arithmetic bridge: quadratic reciprocity removes smooth moduli. -/

private theorem jacobi_neg_one_mod4 (b : ℕ) (hb : b % 2 = 1) :
    jacobiSym (-1) b = if b % 4 = 3 then -1 else 1 := by
  have ho : Odd b := ⟨b / 2, by omega⟩
  rw [jacobiSym.at_neg_one ho]
  by_cases h : b % 4 = 3
  · have hc : (b : ZMod 4) = (3 : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' b 3 4).2 (by simpa using h)
    rw [hc, if_pos h]
    decide
  · have h1 : b % 4 = 1 := by omega
    have hc : (b : ZMod 4) = (1 : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' b 1 4).2 (by simpa using h1)
    rw [hc, if_neg h]
    decide

/-- If 4a divides R+1, then a has Jacobi symbol +1 modulo R.
    Proof by halving a when even, and quadratic reciprocity when odd. -/
theorem jacobi_div_four_succ (R a : ℕ) (hR : R % 4 = 3)
    (ha : 0 < a) (hd : 4*a ∣ R+1) : jacobiSym (a : ℤ) R = 1 := by
  induction' a using Nat.strong_induction_on with a ih
  obtain ⟨k, hk⟩ := hd
  have hr2 : R % 2 = 1 := by omega
  by_cases he : a % 2 = 0
  · have haeq : a = 2 * (a/2) := by omega
    have hk8 : R+1 = 8 * ((a/2)*k) := by
      calc
        R+1 = (4*a)*k := hk
        _ = 8*((a/2)*k) := by
          calc
            (4*a)*k = (4*(2*(a/2)))*k := by nth_rw 1 [haeq]
            _ = _ := by ring
    have hr8 : R % 8 = 7 := by omega
    have hdiv : 4*(a/2) ∣ R+1 := by
      refine ⟨2*k, ?_⟩
      rw [hk8]
      ring
    have hsmall := ih (a/2) (by omega) (by omega) hdiv
    have hez : (a : ℤ) % 2 = 0 := by exact_mod_cast he
    have hhalf : (a : ℤ) / 2 = ((a/2 : ℕ) : ℤ) := by omega
    have h := jacobiSym.even_odd hez hr2
    rw [hr8, if_neg (by decide), hhalf, hsmall] at h
    exact h.symm
  · have ha2 : a % 2 = 1 := by omega
    have hkz : (R : ℤ)+1 = 4*(a : ℤ)*(k : ℤ) := by exact_mod_cast hk
    have hmod : (R : ℤ) ≡ (-1 : ℤ) [ZMOD (a : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-4*(k : ℤ), ?_⟩
      linarith [hkz]
    have hj : jacobiSym (R : ℤ) a = jacobiSym (-1) a :=
      jacobiSym.mod_left' hmod
    have hrec := jacobiSym.quadratic_reciprocity_if ha2 hr2
    rw [hR, hj, jacobi_neg_one_mod4 a ha2] at hrec
    by_cases h3 : a % 4 = 3
    · simpa [h3] using hrec.symm
    · simpa [h3] using hrec.symm

/-- Every admissible witness class is a Jacobi nonresidue. -/
theorem witness_jacobi (p R : ℕ) (hw : Witness p R) :
    jacobiSym (p : ℤ) R = -1 := by
  obtain ⟨hR, a, t, ha, ht, hat, hp⟩ := hw
  obtain ⟨h, hh⟩ := hat
  have heq : R+1 = 4*(a*t*h) := by omega
  have hda : 4*a ∣ R+1 := ⟨t*h, by rw [heq]; ring⟩
  have hdt : 4*t ∣ R+1 := ⟨a*h, by rw [heq]; ring⟩
  have ja := jacobi_div_four_succ R a hR ha hda
  have jt := jacobi_div_four_succ R t hR ht hdt
  have jn : jacobiSym (-1) R = -1 := by
    rw [jacobi_neg_one_mod4 R (by omega), if_pos hR]
  obtain ⟨d, hd⟩ := hp
  have hdz : (p : ℤ)*(t : ℤ)+(a : ℤ) = (R : ℤ)*(d : ℤ) := by
    exact_mod_cast hd
  have hmod : (p : ℤ)*(t : ℤ) ≡ -(a : ℤ) [ZMOD (R : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(d : ℤ), ?_⟩
    linarith
  have h := jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, show -(a : ℤ) = (-1 : ℤ)*(a : ℤ) by ring,
      jacobiSym.mul_left, ja, jt, jn] at h
  simpa using h

/-- A witness must contain a prime factor outside the fixed smooth range. -/
theorem witness_large_prime (p R y : ℕ) (hw : Witness p R)
    (hsmall : ∀ q : ℕ, Nat.Prime q → q ≤ y → p % q = 1) :
    ∃ q : ℕ, Nat.Prime q ∧ y < q ∧ q ∣ R := by
  obtain ⟨q, hq, hd, hj⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one (witness_jacobi p R hw)
  refine ⟨q, hq, ?_, hd⟩
  by_contra hn
  have hm := hsmall q hq (le_of_not_gt hn)
  have hz : (p : ℤ) % (q : ℤ) = 1 := by exact_mod_cast hm
  rw [jacobiSym.mod_left (p : ℤ) q, hz, jacobiSym.one_left] at hj
  norm_num at hj

/-! ## GRH proper, not merely an AP estimate. -/

/-- Dirichlet GRH in the open critical strip, for every modulus. -/
def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2

/-! The finite sieve below is first formulated with an AP estimate as input.
    Later sections derive analytic inputs from Dirichlet GRH. -/

/-! ## The AP-to-sieve bridge: error propagation is a theorem, not an axiom. -/

/-- The prime-counting error envelope at a given endpoint and modulus. -/
def apError (K : ℝ) (X Q : ℕ) : ℝ :=
  K * Real.sqrt (X : ℝ) * (Real.log ((X : ℝ)*(Q : ℝ)))^2

def intervalAP (L X Q a : ℕ) : ℝ :=
  (APCount X Q a : ℝ) - (APCount L Q a : ℝ)

def intervalLi (L X : ℕ) : ℝ := Li X - Li L

/-- Pointwise interval estimate, obtained by subtracting endpoint counts. -/
theorem intervalAP_error (K : ℝ) (L X Q a : ℕ)
    (hX : |(APCount X Q a : ℝ) - Li X/(Nat.totient Q : ℝ)| ≤ apError K X Q)
    (hL : |(APCount L Q a : ℝ) - Li L/(Nat.totient Q : ℝ)| ≤ apError K L Q) :
    |intervalAP L X Q a - intervalLi L X/(Nat.totient Q : ℝ)| ≤
      apError K X Q + apError K L Q := by
  calc
    _ = |((APCount X Q a : ℝ) - Li X/(Nat.totient Q : ℝ)) -
          ((APCount L Q a : ℝ) - Li L/(Nat.totient Q : ℝ))| := by
      congr 1
      unfold intervalAP intervalLi
      rw [sub_div]
      ring
    _ ≤ |(APCount X Q a : ℝ) - Li X/(Nat.totient Q : ℝ)| +
          |(APCount L Q a : ℝ) - Li L/(Nat.totient Q : ℝ)| := by
      let u : ℝ := (APCount X Q a : ℝ) - Li X/(Nat.totient Q : ℝ)
      let v : ℝ := (APCount L Q a : ℝ) - Li L/(Nat.totient Q : ℝ)
      change |u-v| ≤ |u| + |v|
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le u (-v))
    _ ≤ _ := add_le_add hX hL

/-- Summing an AP estimate over any finite set of reduced classes. -/
theorem classSum_error (K : ℝ) (L X Q : ℕ) (S : Finset ℕ)
    (hAP : ∀ a ∈ S,
      |intervalAP L X Q a - intervalLi L X/(Nat.totient Q : ℝ)| ≤
        apError K X Q + apError K L Q) :
    |(∑ a ∈ S, intervalAP L X Q a) -
        (S.card : ℝ)*(intervalLi L X/(Nat.totient Q : ℝ))| ≤
      (S.card : ℝ)*(apError K X Q + apError K L Q) := by
  classical
  calc
    _ = |∑ a ∈ S, (intervalAP L X Q a - intervalLi L X/(Nat.totient Q : ℝ))| := by
      rw [Finset.sum_sub_distrib]
      simp
    _ ≤ ∑ a ∈ S, |intervalAP L X Q a - intervalLi L X/(Nat.totient Q : ℝ)| :=
      by exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S, (apError K X Q + apError K L Q) :=
      Finset.sum_le_sum hAP
    _ = _ := by simp; ring

/-- Exact CRT data for one moment. The first identity is a partition into
    disjoint residue classes, the second is Euler-totient multiplicativity. -/
structure MomentCRT (L X : ℕ) (C : ℝ) (P : Finset ℕ)
    (bad : ℕ → ℕ → Bool) (w : ℕ → ℝ) (s : List ℕ) where
  Q : ℕ
  S : Finset ℕ
  Qpos : 0 < Q
  reduced : ∀ a ∈ S, Nat.Coprime a Q
  count_eq : (∑ p ∈ P, prodMoment (indicator bad p) s) =
    ∑ a ∈ S, intervalAP L X Q a
  main_eq : C * prodMoment w s =
    (S.card : ℝ)*(intervalLi L X/(Nat.totient Q : ℝ))

/-- Given exact CRT data, the GRH AP estimate proves the moment estimate. -/
theorem moment_error_from_AP (K : ℝ) (L X : ℕ) (C : ℝ) (P : Finset ℕ)
    (bad : ℕ → ℕ → Bool) (w : ℕ → ℝ) (s : List ℕ)
    (D : MomentCRT L X C P bad w s) (hL : 2 ≤ L) (hX : 2 ≤ X)
    (hAP : ∀ Z Q a : ℕ, 2 ≤ Z → 0 < Q → Nat.Coprime a Q →
      |(APCount Z Q a : ℝ) - Li Z/(Nat.totient Q : ℝ)| ≤ apError K Z Q) :
    |(∑ p ∈ P, prodMoment (indicator bad p) s) - C * prodMoment w s| ≤
      (D.S.card : ℝ)*(apError K X D.Q + apError K L D.Q) := by
  rw [D.count_eq, D.main_eq]
  apply classSum_error
  intro a ha
  exact intervalAP_error K L X D.Q a
    (hAP X D.Q a hX D.Qpos (D.reduced a ha))
    (hAP L D.Q a hL D.Qpos (D.reduced a ha))

/-- The actual finite parameters; no moment estimate or survivor is assumed.
    All witnesses are covered via their large prime divisors. -/
structure SieveParameters (A : ℝ) (N : ℕ) (K : ℝ) where
  L : ℕ
  X : ℕ
  B : ℕ
  y : ℕ
  M : ℕ
  P : Finset ℕ
  qs : List ℕ
  w : ℕ → ℝ
  n : ℕ
  C : ℝ
  e : ℝ
  hL : 2 ≤ L
  hX : 2 ≤ X
  candidates : ∀ p ∈ P, Nat.Prime p ∧ N < p ∧ p % 840 = 1
  small_fixed : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ≤ y → p % q = 1
  depth_bound : ∀ p ∈ P, (Real.log (p : ℝ)) ^ A ≤ (B : ℝ)
  primes_mem : ∀ q : ℕ, Nat.Prime q → y < q → q ≤ B → q ∈ qs
  crt : ∀ s : List ℕ, Pick s qs → s.length ≤ 2*n+1 →
    MomentCRT L X C P (projectedBad B) w s
  crt_error : ∀ s (hs : Pick s qs) (hl : s.length ≤ 2*n+1),
    let D := crt s hs hl
    (D.S.card : ℝ)*(apError K X D.Q + apError K L D.Q) ≤ e
  margin : termCount qs (2*n+1)*e < C * trunc (qs.map w) (2*n+1)

/-- The AP-to-SieveInput implication for the explicit finite parameters.
    In particular the coverage and moment fields are proved here. -/
def parameters_to_input {A : ℝ} {N : ℕ} {K : ℝ}
    (J : SieveParameters A N K)
    (hAP : ∀ Z Q a : ℕ, 2 ≤ Z → 0 < Q → Nat.Coprime a Q →
      |(APCount Z Q a : ℝ) - Li Z/(Nat.totient Q : ℝ)| ≤ apError K Z Q) :
    SieveInput A N where
  P := J.P
  qs := J.qs
  bad := projectedBad J.B
  w := J.w
  n := J.n
  C := J.C
  e := J.e
  candidates := J.candidates
  coverage := by
    intro p hp R hR hdepth
    have hB : R ≤ J.B := by
      exact_mod_cast (hdepth.trans (J.depth_bound p hp))
    obtain ⟨q, hq, hqy, hd⟩ := witness_large_prime p R J.y hR (J.small_fixed p hp)
    have hRp : 0 < R := by have := hR.1; omega
    have hqB := (Nat.le_of_dvd hRp hd).trans hB
    refine ⟨q, J.primes_mem q hq hqy hqB, ?_⟩
    have hb : ProjectedForbidden J.B p q := ⟨R, hB, hd, p, hR, rfl⟩
    simp [projectedBad, hb]
  moments := by
    intro s hs hl
    exact (moment_error_from_AP K J.L J.X J.C J.P (projectedBad J.B) J.w s
      (J.crt s hs hl) J.hL J.hX hAP).trans (J.crt_error s hs hl)
  margin := J.margin

/-! ## Remaining construction.

Fix 0<A<2 and choose η>0 with A(1/2+η)<1.
For X→∞ use L=floor(X/2), B=ceil((log X)^A),
y=ceil(B^(1/2+η)), M=840*y!.
Let P be the primes in (L,X] with p≡1 mod M and qs be primes in (y,B].
For q in qs put F_q={w mod q : exists R≤B, q|R, Witness w R}.
CRT: for s⊆qs, Q=M*∏q∈s q and S consists of the reduced CRT
solutions to a≡1 mod M and a mod q∈F_q for q∈s.
All F_q are reduced, since R|pt+a and at|(R+1)/4 imply gcd(p,R)=1.
Then card S=∏|F_q| and φ(Q)=φ(M)*∏(q−1).
Use w(q)=|F_q|/(q−1), C=(Li X−Li L)/φ(M).
The witness-class bound |W_R|≤τ_3((R+1)/4)≪_η R^η gives
|F_q|≪ B^(1+η)/q and μ=∑w(q)≪B^(1/2).
Choose odd k=2n+1≥10(μ+1) and k=O(μ+1).
Then each w(q)=o(1), product(1−w(q))≥exp(−2μ), and
sum of omitted elementary symmetric terms ≤∑_{j>k} μ^j/j!
< (1/2) exp(−2μ). Thus the truncation has a positive lower bound.
Finally log M=O(y log y), log Q=O(y log y+k log B)=o(log X), and
card S≤B^k, termCount≤(1+B)^k, so the total AP error is X^(1/2+o(1)).
The main term is X^(1−o(1)), hence the margin holds eventually.
The CRT proof is now written below; the Lean construction of the growth estimates remains open.
-/

/-- A factorial is sufficient for the small-prime constraint; this avoids
    any use of the prime number theorem in bounding the base modulus. -/
def baseMod (y : ℕ) : ℕ := 840 * y.factorial

noncomputable def candidatePrimes (L X y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc L X).filter (fun p => Nat.Prime p ∧ p % baseMod y = 1)

noncomputable def largePrimes (B y : ℕ) : List ℕ := by
  classical
  exact ((Finset.Ioc y B).filter Nat.Prime).toList

noncomputable def forbiddenClasses (B q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range q).filter (fun a => ProjectedForbidden B a q)

noncomputable def concreteWeight (B q : ℕ) : ℝ :=
  ((forbiddenClasses B q).card : ℝ) / ((q : ℝ)-1)

def concreteMain (L X y : ℕ) : ℝ := intervalLi L X/(Nat.totient (baseMod y) : ℝ)

def crtModulus (y : ℕ) (s : List ℕ) : ℕ := baseMod y * s.prod

noncomputable def crtClasses (B y : ℕ) (s : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (crtModulus y s)).filter (fun a =>
    a % baseMod y = 1 ∧ ∀ q ∈ s, a % q ∈ forbiddenClasses B q)

private theorem baseMod_gt_one (y : ℕ) : 1 < baseMod y := by
  have h := Nat.factorial_pos y
  unfold baseMod
  omega

private theorem candidate_spec {p L X y : ℕ} (hp : p ∈ candidatePrimes L X y) :
    (L < p ∧ p ≤ X) ∧ (Nat.Prime p ∧ p % baseMod y = 1) := by
  classical
  simpa [candidatePrimes, and_assoc] using hp

private theorem candidate_mod {p L X y q : ℕ} (hp : p ∈ candidatePrimes L X y)
    (hq : 1 < q) (hd : q ∣ baseMod y) : p % q = 1 := by
  have hm : p ≡ 1 [MOD baseMod y] := by
    change p % baseMod y = 1 % baseMod y
    rw [(candidate_spec hp).2.2, Nat.mod_eq_of_lt (baseMod_gt_one y)]
  have hmq := hm.of_dvd hd
  change p % q = 1 % q at hmq
  simpa [Nat.mod_eq_of_lt hq] using hmq

private theorem candidate_fixed {p L X y : ℕ} (hp : p ∈ candidatePrimes L X y) :
    ∀ q : ℕ, Nat.Prime q → q ≤ y → p % q = 1 := by
  intro q hq hqy
  apply candidate_mod hp hq.one_lt
  apply dvd_trans (Nat.dvd_factorial hq.pos hqy)
  exact ⟨840, by simp [baseMod, Nat.mul_comm]⟩

private theorem candidate_840 {p L X y : ℕ} (hp : p ∈ candidatePrimes L X y) :
    p % 840 = 1 :=
  candidate_mod hp (by decide) ⟨y.factorial, rfl⟩

private theorem largePrimes_mem {B y q : ℕ} (hq : Nat.Prime q)
    (hy : y < q) (hB : q ≤ B) : q ∈ largePrimes B y := by
  classical
  simp [largePrimes, hq, hy, hB]

/-! ## Exact finite CRT proof (revision 2). -/

private theorem pick_sublist {s qs : List ℕ} (h : Pick s qs) : s.Sublist qs := by
  induction h with
  | nil => exact List.Sublist.slnil
  | skip q _ ih => exact List.Sublist.cons q ih
  | take q _ ih => exact List.Sublist.cons₂ q ih

private theorem dvd_list_product (s : List ℕ) (q : ℕ) (hq : q ∈ s) : q ∣ s.prod := by
  induction s with
  | nil => simp at hq
  | cons r s ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hq with h | h
    · subst r
      exact dvd_mul_right q s.prod
    · exact dvd_trans (ih h) (dvd_mul_left s.prod r)

private theorem coprime_list_product (q : ℕ) (s : List ℕ)
    (h : ∀ r ∈ s, Nat.Coprime q r) : Nat.Coprime q s.prod := by
  induction s with
  | nil => simp
  | cons r s ih =>
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (ih (fun a ha => h a (by simp [ha])))

private theorem modulus_pos (y : ℕ) (s : List ℕ)
    (h : ∀ q ∈ s, Nat.Prime q) : 0 < crtModulus y s := by
  have hs : 0 < s.prod := by
    induction s with
    | nil => simp
    | cons q s ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (h q (by simp)).pos (ih (fun r hr => h r (by simp [hr])))
  exact Nat.mul_pos (by have := baseMod_gt_one y; omega) hs

private theorem base_dvd_modulus (y : ℕ) (s : List ℕ) : baseMod y ∣ crtModulus y s :=
  dvd_mul_right _ _

private theorem prime_dvd_modulus (y : ℕ) (s : List ℕ) (q : ℕ) (hq : q ∈ s) :
    q ∣ crtModulus y s :=
  dvd_trans (dvd_list_product s q hq) (dvd_mul_left _ _)

private theorem modulus_cons (y q : ℕ) (s : List ℕ) :
    crtModulus y (q :: s) = crtModulus y s * q := by
  simp only [crtModulus, List.prod_cons]
  ring

private theorem coprime_base (y q : ℕ) (hy : 7 ≤ y) (hq : Nat.Prime q) (hqy : y < q) :
    Nat.Coprime q (baseMod y) := by
  have h7 : 7 < q := by omega
  have h840 : 840 ∣ Nat.factorial 7 := by decide
  unfold baseMod
  exact (Nat.Coprime.coprime_dvd_right h840 (hq.coprime_factorial_of_lt h7)).mul_right
    (hq.coprime_factorial_of_lt hqy)

private theorem witness_coprime (p R : ℕ) (hw : Witness p R) : Nat.Coprime p R := by
  by_contra hn
  have hj := witness_jacobi p R hw
  have hR : R ≠ 0 := by have := hw.1; omega
  letI : NeZero R := ⟨hR⟩
  have hz : jacobiSym (p : ℤ) R = 0 := by
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    simpa [Nat.Coprime, Int.gcd_natCast_natCast] using hn
  rw [hj] at hz
  norm_num at hz

private theorem forbidden_reduced (B q a : ℕ) (ha : a ∈ forbiddenClasses B q) :
    Nat.Coprime a q := by
  classical
  obtain ⟨_, hp⟩ := Finset.mem_filter.mp ha
  obtain ⟨R, _, hd, w, hw, hmod⟩ := hp
  have hc : Nat.Coprime w q := Nat.Coprime.coprime_dvd_right hd (witness_coprime w R hw)
  have heq : w ≡ a [MOD q] := hmod
  unfold Nat.Coprime at hc ⊢
  rw [← heq.gcd_eq]
  exact hc

private theorem mem_crtClasses_raw (B y : ℕ) (s : List ℕ) (a : ℕ) :
    a ∈ crtClasses B y s ↔ a < crtModulus y s ∧ a % baseMod y = 1 ∧
      ∀ q ∈ s, a % q ∈ forbiddenClasses B q := by
  classical
  simp [crtClasses]

private theorem mem_crtClasses_mod (B y : ℕ) (s : List ℕ) (a : ℕ)
    (hpos : 0 < crtModulus y s) :
    a % crtModulus y s ∈ crtClasses B y s ↔ a % baseMod y = 1 ∧
      ∀ q ∈ s, a % q ∈ forbiddenClasses B q := by
  rw [mem_crtClasses_raw]
  rw [Nat.mod_mod_of_dvd _ (base_dvd_modulus y s)]
  simp only [Nat.mod_lt _ hpos, true_and]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun q hq => ?_⟩
    simpa only [Nat.mod_mod_of_dvd _ (prime_dvd_modulus y s q hq)] using h q hq
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun q hq => ?_⟩
    simpa only [Nat.mod_mod_of_dvd _ (prime_dvd_modulus y s q hq)] using h q hq

private noncomputable def crtPair (m n : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Finset.range (m*n)).filter (fun a => a % m ∈ S ∧ a % n ∈ T)

private theorem crtPair_mem (m n : ℕ) (S T : Finset ℕ) (a : ℕ) :
    a ∈ crtPair m n S T ↔ a < m*n ∧ a % m ∈ S ∧ a % n ∈ T := by
  simp [crtPair]

/-- Restricted two-modulus CRT: the cardinality is the product of the two
    numbers of allowed residues. This is a genuine finite bijection. -/
private theorem crtPair_card (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.Coprime m n) (S T : Finset ℕ)
    (hS : ∀ a ∈ S, a < m) (hT : ∀ b ∈ T, b < n) :
    (crtPair m n S T).card = S.card * T.card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a % m, a % n))
  · intro a ha
    have h := (crtPair_mem m n S T a).mp ha
    exact Finset.mem_product.mpr ⟨h.2.1, h.2.2⟩
  · intro a ha b hb heq
    have h1 : a ≡ b [MOD m] := congrArg Prod.fst heq
    have h2 : a ≡ b [MOD n] := congrArg Prod.snd heq
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩
    exact h.eq_of_lt_of_lt ((crtPair_mem m n S T a).mp ha).1
      ((crtPair_mem m n S T b).mp hb).1
  · rintro ⟨a,b⟩ hab
    have hab' := Finset.mem_product.mp hab
    let c := Nat.chineseRemainder hco a b
    have h1 : (c : ℕ) % m = a := (show (c : ℕ) % m = a % m from c.property.1).trans (Nat.mod_eq_of_lt (hS a hab'.1))
    have h2 : (c : ℕ) % n = b := (show (c : ℕ) % n = b % n from c.property.2).trans (Nat.mod_eq_of_lt (hT b hab'.2))
    have hc : (c : ℕ) < m*n := Nat.chineseRemainder_lt_mul hco a b hm.ne' hn.ne'
    refine ⟨c, (crtPair_mem m n S T c).mpr ⟨hc, ?_, ?_⟩, Prod.ext h1 h2⟩
    · simpa only [h1] using hab'.1
    · simpa only [h2] using hab'.2

private theorem crtClasses_cons (B y q : ℕ) (s : List ℕ)
    (hm : 0 < crtModulus y s) :
    crtClasses B y (q :: s) =
      crtPair (crtModulus y s) q (crtClasses B y s) (forbiddenClasses B q) := by
  classical
  ext a
  rw [mem_crtClasses_raw, crtPair_mem, modulus_cons, mem_crtClasses_mod B y s a hm]
  simp only [List.mem_cons]
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact ⟨ha, ⟨hb, fun r hr => hc r (Or.inr hr)⟩, hc q (Or.inl rfl)⟩
  · rintro ⟨ha, ⟨hb,hc⟩, hq⟩
    refine ⟨ha, hb, fun r hr => ?_⟩
    rcases hr with hr | hr
    · subst r; exact hq
    · exact hc r hr

private theorem crtClasses_nil (B y : ℕ) : crtClasses B y [] = {1} := by
  classical
  ext a
  rw [mem_crtClasses_raw]
  simp only [crtModulus, List.prod_nil, mul_one, List.not_mem_nil, false_implies,
    implies_true, and_true, Finset.mem_singleton]
  constructor
  · rintro ⟨ha,h⟩
    rwa [Nat.mod_eq_of_lt ha] at h
  · intro h
    subst a
    exact ⟨baseMod_gt_one y, Nat.mod_eq_of_lt (baseMod_gt_one y)⟩

/-- The CRT set consists of reduced classes, and its normalized cardinality
    factors into the local weights. No AP estimate is used here. -/
private theorem crtClasses_stats (B y : ℕ) (hy : 7 ≤ y) (s : List ℕ)
    (hnd : s.Nodup) (hpr : ∀ q ∈ s, Nat.Prime q ∧ y < q) :
    (∀ a ∈ crtClasses B y s, Nat.Coprime a (crtModulus y s)) ∧
    ((crtClasses B y s).card : ℝ) / (Nat.totient (crtModulus y s) : ℝ) =
      (1 / (Nat.totient (baseMod y) : ℝ)) * prodMoment (concreteWeight B) s := by
  classical
  induction s with
  | nil =>
    rw [crtClasses_nil]
    simp only [crtModulus, List.prod_nil, mul_one, prodMoment, List.map_nil,
      Finset.card_singleton, Nat.cast_one]
    constructor
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      subst a
      exact Nat.coprime_one_left _
    · exact True.intro
  | cons q s ih =>
    obtain ⟨hqnot, hnds⟩ := List.nodup_cons.mp hnd
    have hq := hpr q (by simp)
    have htail : ∀ r ∈ s, Nat.Prime r ∧ y < r := fun r hr => hpr r (by simp [hr])
    obtain ⟨hred, hden⟩ := ih hnds htail
    have hm := modulus_pos y s (fun r hr => (htail r hr).1)
    have hco : Nat.Coprime (crtModulus y s) q := by
      apply Nat.Coprime.symm
      apply (coprime_base y q hy hq.1 hq.2).mul_right
      apply coprime_list_product
      intro r hr
      exact (Nat.coprime_primes hq.1 (htail r hr).1).mpr (fun he => hqnot (he.symm ▸ hr))
    have heq := crtClasses_cons B y q s hm
    have hcard : (crtClasses B y (q :: s)).card =
        (crtClasses B y s).card * (forbiddenClasses B q).card := by
      rw [heq]
      apply crtPair_card _ _ hm hq.1.pos hco
      · intro a ha; exact ((mem_crtClasses_raw B y s a).mp ha).1
      · intro a ha; exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    constructor
    · intro a ha
      rw [heq] at ha
      obtain ⟨_, haS, haT⟩ := (crtPair_mem _ _ _ _ _).mp ha
      have h1 : a ≡ a % crtModulus y s [MOD crtModulus y s] := by
        simp [Nat.ModEq]
      have h2 : a ≡ a % q [MOD q] := by simp [Nat.ModEq]
      rw [modulus_cons]
      apply Nat.Coprime.mul_right
      · change Nat.gcd a _ = 1
        rw [h1.gcd_eq]
        exact hred _ haS
      · change Nat.gcd a q = 1
        rw [h2.gcd_eq]
        exact forbidden_reduced B q _ haT
    · rw [hcard, modulus_cons, Nat.totient_mul hco, Nat.totient_prime hq.1]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.1.one_lt.le, Nat.cast_one]
      change (((crtClasses B y s).card : ℝ) * (forbiddenClasses B q).card) /
          ((Nat.totient (crtModulus y s) : ℝ) * ((q : ℝ)-1)) =
        (1 / (Nat.totient (baseMod y) : ℝ)) *
          (concreteWeight B q * prodMoment (concreteWeight B) s)
      rw [← div_mul_div_comm, hden]
      unfold concreteWeight
      ring

private theorem bad_iff_residue (B p q : ℕ) (hq : 0 < q) :
    projectedBad B p q = true ↔ p % q ∈ forbiddenClasses B q := by
  classical
  unfold projectedBad forbiddenClasses
  rw [decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  simp only [Nat.mod_lt _ hq, true_and, ProjectedForbidden, Nat.mod_mod]

private theorem moment_indicator (bad : ℕ → ℕ → Bool) (p : ℕ) (s : List ℕ) :
    prodMoment (indicator bad p) s = if (∀ q ∈ s, bad p q = true) then 1 else 0 := by
  classical
  induction s with
  | nil => simp [prodMoment]
  | cons q s ih =>
    change indicator bad p q * prodMoment (indicator bad p) s = _
    rw [ih]
    by_cases hq : bad p q = true <;> by_cases hs : ∀ r ∈ s, bad p r = true <;>
      simp [indicator, hq, hs]

private noncomputable def primeWindow (L X : ℕ) : Finset ℕ :=
  (Finset.Ioc L X).filter Nat.Prime

private theorem intervalAP_card (L X Q a : ℕ) (hLX : L ≤ X) (ha : a < Q) :
    intervalAP L X Q a = (((primeWindow L X).filter (fun p => p % Q = a)).card : ℝ) := by
  classical
  let U := (Finset.range (L+1)).filter (fun p => Nat.Prime p ∧ p % Q = a % Q)
  let V := (primeWindow L X).filter (fun p => p % Q = a)
  have heq : (Finset.range (X+1)).filter (fun p => Nat.Prime p ∧ p % Q = a % Q) = U ∪ V := by
    ext p
    simp only [U, V, primeWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ioc, Nat.mod_eq_of_lt ha]
    by_cases hp : Nat.Prime p <;> by_cases hm : p % Q = a <;> (simp [hp, hm]; try omega)
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [U, V, primeWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp hq
    omega
  unfold intervalAP APCount
  rw [heq, Finset.card_union_of_disjoint hd, Nat.cast_add]
  change (U.card : ℝ) + V.card - U.card = V.card
  ring

private theorem concrete_count_eq (L X B y : ℕ) (hLX : L ≤ X) (s : List ℕ)
    (hpr : ∀ q ∈ s, Nat.Prime q) :
    (∑ p ∈ candidatePrimes L X y, prodMoment (indicator (projectedBad B) p) s) =
      (∑ a ∈ crtClasses B y s, intervalAP L X (crtModulus y s) a) := by
  classical
  let U := primeWindow L X
  let S := crtClasses B y s
  let Q := crtModulus y s
  have hQ := modulus_pos y s hpr
  have hcan : candidatePrimes L X y = U.filter (fun p => p % baseMod y = 1) := by
    ext p
    simp [candidatePrimes, U, primeWindow, and_assoc]
  have hright : (∑ a ∈ S, intervalAP L X Q a) =
      ∑ p ∈ U with p % Q ∈ S, (1 : ℝ) := by
    calc
      _ = ∑ a ∈ S, ∑ p ∈ U with p % Q = a, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hal := ((mem_crtClasses_raw B y s a).mp ha).1
        rw [intervalAP_card L X Q a hLX hal]
        simp [U]
      _ = _ := Finset.sum_fiberwise_eq_sum_filter U S (fun p => p % Q) (fun _ => (1 : ℝ))
  change (∑ p ∈ candidatePrimes L X y, _) = ∑ a ∈ S, intervalAP L X Q a
  rw [hright, hcan, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [moment_indicator]
  have hmem : p % Q ∈ S ↔ p % baseMod y = 1 ∧ ∀ q ∈ s, projectedBad B p q = true := by
    rw [mem_crtClasses_mod B y s p hQ]
    constructor
    · rintro ⟨hb,h⟩
      exact ⟨hb, fun q hq => (bad_iff_residue B p q (hpr q hq).pos).mpr (h q hq)⟩
    · rintro ⟨hb,h⟩
      exact ⟨hb, fun q hq => (bad_iff_residue B p q (hpr q hq).pos).mp (h q hq)⟩
  have equ : (if p % Q ∈ S then (1 : ℝ) else 0) =
      if p % baseMod y = 1 ∧ (∀ q ∈ s, projectedBad B p q = true) then 1 else 0 :=
    ite_congr (propext hmem) (fun _ => rfl) (fun _ => rfl)
  rw [equ]
  by_cases hb : p % baseMod y = 1 <;>
    by_cases hgood : ∀ q ∈ s, projectedBad B p q = true <;> simp [hb,hgood]

/-- Exact CRT identities for the concrete sieve. -/
theorem concrete_crt_identities (L X B y : ℕ) (hLX : L ≤ X) (hy : 7 ≤ y) (s : List ℕ)
    (hs : Pick s (largePrimes B y)) :
    0 < crtModulus y s ∧
    (∀ a ∈ crtClasses B y s, Nat.Coprime a (crtModulus y s)) ∧
    (∑ p ∈ candidatePrimes L X y, prodMoment (indicator (projectedBad B) p) s) =
      (∑ a ∈ crtClasses B y s, intervalAP L X (crtModulus y s) a) ∧
    concreteMain L X y * prodMoment (concreteWeight B) s =
      ((crtClasses B y s).card : ℝ) *
        (intervalLi L X/(Nat.totient (crtModulus y s) : ℝ)) := by
  classical
  have hsub := pick_sublist hs
  have hnd : s.Nodup := by
    apply List.Nodup.sublist hsub
    exact Finset.nodup_toList _
  have hpr : ∀ q ∈ s, Nat.Prime q ∧ y < q := by
    intro q hq
    have hm := hsub.subset hq
    have hh : (y < q ∧ q ≤ B) ∧ Nat.Prime q := by simpa [largePrimes] using hm
    exact ⟨hh.2, hh.1.1⟩
  have hp : ∀ q ∈ s, Nat.Prime q := fun q hq => (hpr q hq).1
  obtain ⟨hred,hden⟩ := crtClasses_stats B y hy s hnd hpr
  refine ⟨modulus_pos y s hp, hred, concrete_count_eq L X B y hLX s hp, ?_⟩
  unfold concreteMain
  calc
    _ = intervalLi L X * ((1 / (Nat.totient (baseMod y) : ℝ)) *
        prodMoment (concreteWeight B) s) := by ring
    _ = intervalLi L X * (((crtClasses B y s).card : ℝ) /
        (Nat.totient (crtModulus y s) : ℝ)) := by rw [hden]
    _ = _ := by ring

noncomputable def concreteCRT (L X B y : ℕ) (hLX : L ≤ X) (hy : 7 ≤ y) (s : List ℕ)
    (hs : Pick s (largePrimes B y)) :
    MomentCRT L X (concreteMain L X y) (candidatePrimes L X y)
      (projectedBad B) (concreteWeight B) s where
  Q := crtModulus y s
  S := crtClasses B y s
  Qpos := (concrete_crt_identities L X B y hLX hy s hs).1
  reduced := (concrete_crt_identities L X B y hLX hy s hs).2.1
  count_eq := (concrete_crt_identities L X B y hLX hy s hs).2.2.1
  main_eq := (concrete_crt_identities L X B y hLX hy s hs).2.2.2

/-! ## Quantitative finite bounds needed by the asymptotic construction. -/

private theorem sum_nonneg_of_mem (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonneg (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

/-- The linear term of the binomial expansion gives a lower bound. -/
private theorem pow_linear_lower (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    a^(k+1) + ((k+1 : ℕ) : ℝ)*b*a^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hextra : 0 ≤ ((k+1 : ℕ) : ℝ)*b^2*a^k := by positivity
    calc
      _ ≤ (a^(k+1) + ((k+1 : ℕ) : ℝ)*b*a^k)*(a+b) := by
        have heq : (a^(k+1) + ((k+1 : ℕ) : ℝ)*b*a^k)*(a+b) =
            a^(k+1+1) + ((k+1+1 : ℕ) : ℝ)*b*a^(k+1) +
              ((k+1 : ℕ) : ℝ)*b^2*a^k := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ]
          ring
        rw [heq]
        exact le_add_of_nonneg_right hextra
      _ ≤ (a+b)^(k+1)*(a+b) := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = _ := (pow_succ (a+b) (k+1)).symm

/-- k! times the k-th elementary symmetric sum is at most the kth power of
    the sum. Thus the first omitted Bonferroni term has the factorial bound. -/
theorem elem_factorial_le (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) (k : ℕ) :
    elem xs k * (k.factorial : ℝ) ≤ xs.sum^k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z := fun z hz => h z (by simp [hz])
    have hs := sum_nonneg_of_mem xs ht
    cases k with
    | zero => simp [elem]
    | succ k =>
      calc
        _ = elem xs (k+1)*((k+1).factorial : ℝ) +
            (x*((k+1 : ℕ) : ℝ))*(elem xs k*(k.factorial : ℝ)) := by
          simp only [elem, Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ xs.sum^(k+1) + (x*((k+1 : ℕ) : ℝ))*xs.sum^k :=
          add_le_add (ih ht (k+1))
            (mul_le_mul_of_nonneg_left (ih ht k) (by positivity))
        _ = xs.sum^(k+1) + ((k+1 : ℕ) : ℝ)*x*xs.sum^k := by ring
        _ ≤ (xs.sum+x)^(k+1) := pow_linear_lower xs.sum x hs hx k
        _ = _ := by simp [List.sum_cons, add_comm]

/-- For local weights between zero and one half, the Euler product is bounded
    below by exp(-2 times the sum of weights). -/
theorem compProd_exp_lower (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1/2) : Real.exp (-2*xs.sum) ≤ compProd xs := by
  induction xs with
  | nil => simp [compProd]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1/2 := fun z hz => h z (by simp [hz])
    have hnx : 0 ≤ 1-x := by linarith [hx.2]
    have hmul : 1 ≤ (1-x)*(1+2*x) := by
      nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-2*x by linarith [hx.2])]
    have hprod : 1 ≤ (1-x)*Real.exp (2*x) :=
      hmul.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2*x)]) hnx)
    have hlocal : Real.exp (-2*x) ≤ 1-x := by
      rw [show -2*x = -(2*x) by ring, Real.exp_neg, ← one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr hprod
    calc
      _ = Real.exp (-2*x)*Real.exp (-2*xs.sum) := by
        rw [List.sum_cons, show -2*(x+xs.sum) = -2*x + -2*xs.sum by ring, Real.exp_add]
      _ ≤ (1-x)*Real.exp (-2*xs.sum) :=
        mul_le_mul_of_nonneg_right hlocal (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ht) hnx

/-- An explicit finite lower bound on the odd truncation, prior to choosing k. -/
theorem trunc_exp_factorial_lower (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1/2) (n : ℕ) :
    Real.exp (-2*xs.sum) - xs.sum^(2*n+2)/((2*n+2).factorial : ℝ) ≤
      trunc xs (2*n+1) := by
  have hp : (0 : ℝ) < ((2*n+2).factorial : ℝ) := by positivity
  have he := (le_div_iff₀ hp).mpr (elem_factorial_le xs (fun x hx => (h x hx).1) (2*n+2))
  have hw : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := fun x hx => ⟨(h x hx).1, by linarith [(h x hx).2]⟩
  exact (sub_le_sub (compProd_exp_lower xs h) he).trans (odd_trunc_tail xs hw n)

/-- Bound the number of signed terms with the polynomial in the list length
    that is needed to sum the AP errors. -/
theorem termCount_length_bound (qs : List ℕ) (k : ℕ) :
    termCount qs k ≤ (1+(qs.length : ℝ))^k := by
  induction qs generalizing k with
  | nil => simp [termCount]
  | cons q qs ih =>
    cases k with
    | zero => simp [termCount]
    | succ k =>
      have hp : (1+(qs.length : ℝ))^k ≤ (1+(qs.length : ℝ)+1)^k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      calc
        _ = termCount qs (k+1) + termCount qs k := rfl
        _ ≤ (1+(qs.length : ℝ))^(k+1) + (1+(qs.length : ℝ))^k :=
          add_le_add (ih (k+1)) (ih k)
        _ = (1+(qs.length : ℝ)+1)*(1+(qs.length : ℝ))^k := by rw [pow_succ]; ring
        _ ≤ (1+(qs.length : ℝ)+1)*(1+(qs.length : ℝ)+1)^k :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by simp only [List.length_cons, Nat.cast_succ, pow_succ]; ring

/-! ## Revision 3: quantitative separation of the growth obligation. -/

/-- Exponential series estimate; no Stirling approximation is needed. -/
theorem factorial_tail_half (mu : ℝ) (hmu : 0 ≤ mu) (n : ℕ)
    (hn : 4*mu ≤ (n : ℝ)) :
    mu^(2*n+2)/((2*n+2).factorial : ℝ) ≤ Real.exp (-2*mu)/2 := by
  let k : ℕ := 2*n+2
  have hk : (k : ℝ) = 2*(n : ℝ)+2 := by simp [k]
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hk1 : 0 ≤ (k : ℝ)-1 := by
    rw [hk]
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hmul : 0 ≤ ((k : ℝ)-1)*(Real.log 2-1/2) :=
    mul_nonneg hk1 (sub_nonneg.mpr hlog)
  have harg : 2*mu ≤ -2*mu + (k : ℝ)*Real.log 2 - Real.log 2 := by
    rw [hk] at hmul ⊢
    nlinarith
  have hex := Real.exp_le_exp.mpr harg
  rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul] at hex
  simp only [Real.exp_log (by norm_num : (0 : ℝ)<2)] at hex
  have hseries := Real.pow_div_factorial_le_exp (2*mu) (by positivity) k
  rw [mul_pow] at hseries
  have hden : 0 < (k.factorial : ℝ) := by positivity
  have hpow : 0 < (2 : ℝ)^k := by positivity
  change mu^k/(k.factorial : ℝ) ≤ Real.exp (-2*mu)/2
  apply (mul_le_mul_iff_right₀ hpow).mp
  calc
    (2 : ℝ)^k * (mu^k/(k.factorial : ℝ)) =
        (2 : ℝ)^k*mu^k/(k.factorial : ℝ) := by ring
    _ ≤ Real.exp (2*mu) := hseries
    _ ≤ Real.exp (-2*mu)*(2 : ℝ)^k/2 := hex
    _ = (2 : ℝ)^k * (Real.exp (-2*mu)/2) := by ring

/-- The exact choice of truncation depth yields at least half the
    exponential lower bound for the density. -/
theorem trunc_half_exp (xs : List ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1/2) (n : ℕ)
    (hn : 4*xs.sum ≤ (n : ℝ)) :
    Real.exp (-2*xs.sum)/2 ≤ trunc xs (2*n+1) := by
  have hmu := sum_nonneg_of_mem xs (fun x hx => (hw x hx).1)
  have ht := factorial_tail_half xs.sum hmu n hn
  have hb := trunc_exp_factorial_lower xs hw n
  linarith

/-- The last scalar growth comparison, with fixed slack in the exponents.
    T will be log X. E bounds each CRT moment error, H counts terms. -/
theorem scalar_growth_margin (T C E H u V : ℝ)
    (hT : 0 < T) (hE : 0 ≤ E) (_hH : 0 ≤ H)
    (hC : Real.exp (7*T/8) ≤ C)
    (he : E ≤ Real.exp (5*T/8))
    (hh : H ≤ Real.exp (T/16))
    (hu : u ≤ T/32)
    (hTwo : 2 ≤ Real.exp (T/16))
    (hV : Real.exp (-2*u)/2 ≤ V) : H*E < C*V := by
  have hCpos : 0 < C := (Real.exp_pos _).trans_le hC
  have hVpos : 0 < V := (by positivity : 0 < Real.exp (-2*u)/2).trans_le hV
  have hlow : Real.exp (-T/8) ≤ V := by
    have h1 : Real.exp (-T/16) ≤ Real.exp (-2*u) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 2*Real.exp (-T/8) ≤ Real.exp (-T/16) := by
      calc
        _ ≤ Real.exp (T/16)*Real.exp (-T/8) :=
          mul_le_mul_of_nonneg_right hTwo (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    linarith
  calc
    H*E ≤ Real.exp (T/16)*Real.exp (5*T/8) :=
      mul_le_mul hh he hE (Real.exp_pos _).le
    _ = Real.exp (11*T/16) := by rw [← Real.exp_add]; congr 1; ring
    _ < Real.exp (3*T/4) := Real.exp_lt_exp.mpr (by linarith)
    _ = Real.exp (7*T/8)*Real.exp (-T/8) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ C*V := mul_le_mul hC hlow (Real.exp_pos _).le hCpos.le

/-- The sign-free term counter is nonnegative. -/
theorem termCount_nonneg (qs : List ℕ) (k : ℕ) : 0 ≤ termCount qs k := by
  induction qs generalizing k with
  | nil => simp [termCount]
  | cons q qs ih =>
    cases k with
    | zero => simp [termCount]
    | succ k => exact add_nonneg (ih (k+1)) (ih k)

/-! ## Revision 4: divisor-pair and projection bounds.
    These lemmas remove the need for a separate tau_3 implementation. -/

private noncomputable def projectedPairClasses (q R : ℕ) : Finset ℕ := by
  classical
  exact ((((R+1)/4).divisors.product ((R+1)/4).divisors).image
    (fun pair => ((-(pair.1 : ZMod q))*(pair.2 : ZMod q)⁻¹).val))

private theorem projectedPairClasses_card (q R : ℕ) :
    (projectedPairClasses q R).card ≤ ((R+1)/4).divisors.card^2 := by
  classical
  unfold projectedPairClasses
  refine Finset.card_image_le.trans ?_
  change (((R+1)/4).divisors ×ˢ ((R+1)/4).divisors).card ≤ _
  rw [Finset.card_product, pow_two]

/-- The pairs of divisors of (R+1)/4 cover every witness residue modulo a
    prime q dividing R.  We deliberately count extra pairs: at | S is
    stronger than a | S and t | S. -/
private theorem witness_mem_projectedPairClasses (p R q : ℕ)
    (hq : Nat.Prime q) (hd : q ∣ R) (hw : Witness p R) :
    p % q ∈ projectedPairClasses q R := by
  classical
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨hR, a, t, ha, ht, hat, hpt⟩ := hw
  let m := (R+1)/4
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hR4 : R+1 = 4*m := by dsimp [m]; omega
  have had : a ∣ m := dvd_trans (dvd_mul_right a t) hat
  have htd : t ∣ m := dvd_trans (dvd_mul_left t a) hat
  have htq : (t : ZMod q) ≠ 0 := by
    intro hz
    have hqt : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp hz
    have hqm : q ∣ m := dvd_trans hqt htd
    have hqR1 : q ∣ R+1 := by
      rw [hR4]
      exact dvd_trans hqm (dvd_mul_left m 4)
    have hq1 : q ∣ 1 := by
      have hh := Nat.dvd_sub hqR1 hd
      simpa using hh
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hq1
    exact (not_le_of_gt hq.one_lt) hle
  have hz : (p : ZMod q)*(t : ZMod q)+(a : ZMod q) = 0 := by
    have hd' := dvd_trans hd hpt
    have h := (ZMod.natCast_eq_zero_iff (p*t+a) q).mpr hd'
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have heq : (p : ZMod q) = -(a : ZMod q)/(t : ZMod q) :=
    (eq_div_iff htq).2 (eq_neg_of_add_eq_zero_left hz)
  unfold projectedPairClasses
  refine Finset.mem_image.mpr ⟨(a,t), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Nat.mem_divisors.mpr ⟨had, hm0⟩
  · exact Nat.mem_divisors.mpr ⟨htd, hm0⟩
  · change ((-(a : ZMod q))*(t : ZMod q)⁻¹).val = p % q
    rw [← div_eq_mul_inv, ← heq, ZMod.val_natCast]

/-- Uniform finite cap for the forbidden residue set.  D need only bound
    the square of the ordinary divisor count up to B. -/
theorem forbidden_card_le_cap (B q D : ℕ) (hq : Nat.Prime q)
    (hD : ∀ m : ℕ, m ≤ B → m.divisors.card^2 ≤ D) :
    (forbiddenClasses B q).card ≤ (B/q)*D := by
  classical
  let U := Finset.Icc 1 (B/q)
  let f : ℕ → Finset ℕ := fun s => projectedPairClasses q (q*s)
  have hsub : forbiddenClasses B q ⊆ U.biUnion f := by
    intro b hb
    obtain ⟨hb0, R, hRB, hqR, p, hw, hbmod⟩ := Finset.mem_filter.mp hb
    obtain ⟨s, hs⟩ := hqR
    have hRpos : 0 < R := by have := hw.1; omega
    have hspos : 1 ≤ s := by
      by_contra hn
      have : s = 0 := by omega
      simp [this] at hs
      omega
    have hsB : s ≤ B/q := (Nat.le_div_iff_mul_le hq.pos).2 (by
      rw [Nat.mul_comm, ← hs]; exact hRB)
    have hmem := witness_mem_projectedPairClasses p R q hq ⟨s, hs⟩ hw
    have hbeq : b % q = b := Nat.mod_eq_of_lt (Finset.mem_range.mp hb0)
    rw [hbmod, hbeq, hs] at hmem
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hspos, hsB⟩, hmem⟩
  have hcard : ∀ s ∈ U, (f s).card ≤ D := by
    intro s hs
    have hsB := (Finset.mem_Icc.mp hs).2
    have hqs : q*s ≤ B := by
      have hh := (Nat.le_div_iff_mul_le hq.pos).mp hsB
      simpa [Nat.mul_comm] using hh
    have hsmall : (q*s+1)/4 ≤ B := by omega
    exact (projectedPairClasses_card q (q*s)).trans (hD _ hsmall)
  calc
    _ ≤ (U.biUnion f).card := Finset.card_le_card hsub
    _ ≤ U.card*D := Finset.card_biUnion_le_card_mul U f D hcard
    _ = (B/q)*D := by simp [U, Nat.card_Icc]

/-- Pointwise density bound, valid before taking any asymptotic limit. -/
theorem concreteWeight_le_cap (B q D : ℕ) (hq : Nat.Prime q)
    (hD : ∀ m : ℕ, m ≤ B → m.divisors.card^2 ≤ D) :
    0 ≤ concreteWeight B q ∧
      concreteWeight B q ≤ ((D : ℝ)*(B : ℝ))/((q : ℝ)*((q : ℝ)-1)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hqsub : 0 < (q : ℝ)-1 := by linarith
  have hc : ((forbiddenClasses B q).card : ℝ) ≤ ((B/q : ℕ) : ℝ)*(D : ℝ) := by
    exact_mod_cast forbidden_card_le_cap B q D hq hD
  have hd : ((B/q : ℕ) : ℝ)*(q : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self B q
  have hD0 : 0 ≤ (D : ℝ) := by positivity
  have hbc : ((forbiddenClasses B q).card : ℝ)*(q : ℝ) ≤ (D : ℝ)*(B : ℝ) := by
    calc
      _ ≤ (((B/q : ℕ) : ℝ)*(D : ℝ))*(q : ℝ) := mul_le_mul_of_nonneg_right hc hq0.le
      _ = (D : ℝ)*(((B/q : ℕ) : ℝ)*(q : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hD0
  unfold concreteWeight
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_iff₀ hqsub (mul_pos hq0 hqsub)).2
  calc
    _ = (((forbiddenClasses B q).card : ℝ)*(q:ℝ))*((q:ℝ)-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbc hqsub.le

/-- Exact telescoping estimate; no prime number theorem or analytic sum
    over primes is required for the total local density. -/
private theorem reciprocal_Ioc (y n : ℕ) (hy : 0 < y) :
    (∑ q ∈ Finset.Ioc y (y+n), (1:ℝ)/((q:ℝ)*((q:ℝ)-1))) =
      1/(y:ℝ)-1/((y+n:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Finset.sum_Ioc_succ_top (by omega : y ≤ y+n), ih]
    push_cast
    have h : (0:ℝ) < (y:ℝ)+(n:ℝ) := by
      have hy' : (0:ℝ) < (y:ℝ) := by exact_mod_cast hy
      positivity
    have hyR : (0:ℝ) < (y:ℝ) := by exact_mod_cast hy
    field_simp [ne_of_gt hyR, ne_of_gt h, ne_of_gt (show 0 < (y:ℝ)+(n:ℝ)+1 by linarith)]
    ring

/-- Sum of local weights ≤ DB/y. This is the key bound for the
    truncation depth, derived from the finite divisor-pair cap. -/
theorem concreteWeight_sum_le_cap (B y D : ℕ) (hy : 0 < y)
    (hD : ∀ m : ℕ, m ≤ B → m.divisors.card^2 ≤ D) :
    ((largePrimes B y).map (concreteWeight B)).sum ≤
      (D:ℝ)*(B:ℝ)/(y:ℝ) := by
  classical
  unfold largePrimes
  rw [Finset.sum_map_toList]
  by_cases h : y ≤ B
  · have hs : (∑ q ∈ Finset.Ioc y B, (1:ℝ)/((q:ℝ)*((q:ℝ)-1))) =
        1/(y:ℝ)-1/(B:ℝ) := by
      have hh := reciprocal_Ioc y (B-y) hy
      rwa [Nat.add_sub_of_le h] at hh
    have hnonneg : ∀ q ∈ Finset.Ioc y B,
        0 ≤ (1:ℝ)/((q:ℝ)*((q:ℝ)-1)) := by
      intro q hq
      have hq' : (1:ℝ) < (q:ℝ) := by
        exact_mod_cast (show 1 < q by have := (Finset.mem_Ioc.mp hq).1; omega)
      exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hq'.le))
    have hsub : (Finset.Ioc y B).filter Nat.Prime ⊆ Finset.Ioc y B :=
      Finset.filter_subset _ _
    calc
      _ ≤ ∑ q ∈ (Finset.Ioc y B).filter Nat.Prime,
          (D:ℝ)*(B:ℝ)*(1/((q:ℝ)*((q:ℝ)-1))) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        have hh := (concreteWeight_le_cap B q D hq' hD).2
        simpa only [mul_one_div] using hh
      _ = (D:ℝ)*(B:ℝ)*∑ q ∈ (Finset.Ioc y B).filter Nat.Prime,
          (1:ℝ)/((q:ℝ)*((q:ℝ)-1)) := by rw [Finset.mul_sum]
      _ ≤ (D:ℝ)*(B:ℝ)*∑ q ∈ Finset.Ioc y B,
          (1:ℝ)/((q:ℝ)*((q:ℝ)-1)) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hnonneg q hq)) (by positivity)
      _ = (D:ℝ)*(B:ℝ)*(1/(y:ℝ)-1/(B:ℝ)) := by rw [hs]
      _ ≤ (D:ℝ)*(B:ℝ)*(1/(y:ℝ)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ (1:ℝ)/(B:ℝ))) (by positivity)
      _ = _ := mul_one_div _ _
  · have he : Finset.Ioc y B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have := Finset.mem_Ioc.mp hq
      omega
    rw [he]
    simp only [Finset.filter_empty, Finset.sum_empty]
    positivity

/-- Choose the integer cap from the real exponent divisor bound. -/
theorem exists_divisor_caps (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℕ, 0 < B → ∃ D : ℕ,
      (∀ m : ℕ, m ≤ B → m.divisors.card^2 ≤ D) ∧
      (D:ℝ) ≤ 2*C*(B:ℝ)^eta := by
  obtain ⟨C, hC, hc⟩ := ESCDepthDivisorBounds.divisor_pairs_rpow_bound eta heta
  refine ⟨C, hC, ?_⟩
  intro B hB
  let z : ℝ := C*(B:ℝ)^eta
  let D : ℕ := Nat.ceil z
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hp : 1 ≤ (B:ℝ)^eta := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB1 heta.le
  have hz : 1 ≤ z := by
    dsimp [z]
    calc
      1 = 1*1 := by ring
      _ ≤ C*(B:ℝ)^eta := mul_le_mul hC hp (by norm_num) (by linarith)
  refine ⟨D, ?_, ?_⟩
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmr : (m:ℝ) ≤ B := by exact_mod_cast hm
      have hpow := hc m hmpos
      have hh : (m.divisors.card:ℝ)^2 ≤ z := by
        exact hpow.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hmr heta.le) (by linarith))
      have hh' : (m.divisors.card:ℝ)^2 ≤ (D:ℝ) := hh.trans (Nat.le_ceil z)
      exact_mod_cast hh' 
  · have hd := (Nat.ceil_lt_add_one (show 0 ≤ z by linarith)).le
    change (D:ℝ) ≤ z+1 at hd
    change (D:ℝ) ≤ 2*C*(B:ℝ)^eta
    dsimp [z] at hz hd
    linarith

/-- The total density is O(sqrt B), directly from the divisor-pair bound
    and the exact telescoping inequality. No PNT is used. -/
theorem density_sqrt_bound (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B y : ℕ, 0 < B → 0 < y →
      (B:ℝ)^((1:ℝ)/2+eta) ≤ (y:ℝ) →
      ((largePrimes B y).map (concreteWeight B)).sum ≤
        2*C*(B:ℝ)^((1:ℝ)/2) := by
  obtain ⟨C, hC, hcap⟩ := exists_divisor_caps eta heta
  refine ⟨C, hC, ?_⟩
  intro B y hB hy hyB
  obtain ⟨D, hD, hDr⟩ := hcap B hB
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hyr : (0:ℝ) < y := by exact_mod_cast hy
  have hfac : (B:ℝ)^((1:ℝ)/2+eta)*(B:ℝ)^((1:ℝ)/2) =
      (B:ℝ)^eta*(B:ℝ) := by
    calc
      _ = (B:ℝ)^((1:ℝ)/2+eta+(1:ℝ)/2) :=
        (Real.rpow_add hBr _ _).symm
      _ = (B:ℝ)^(eta+1) := by congr 1; ring
      _ = (B:ℝ)^eta*(B:ℝ) := by rw [Real.rpow_add hBr, Real.rpow_one]
  calc
    _ ≤ (D:ℝ)*(B:ℝ)/(y:ℝ) := concreteWeight_sum_le_cap B y D hy hD
    _ ≤ 2*C*(B:ℝ)^eta*(B:ℝ)/(y:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDr hBr.le) hyr.le
    _ ≤ _ := by
      apply (div_le_iff₀ hyr).2
      calc
        _ = (2*C)*((B:ℝ)^((1:ℝ)/2+eta)*(B:ℝ)^((1:ℝ)/2)) := by rw [hfac]; ring
        _ ≤ (2*C)*((y:ℝ)*(B:ℝ)^((1:ℝ)/2)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyB (by positivity))
          linarith
        _ = _ := by ring


/-! Revision 5: explicit growth envelopes. -/
open Filter in
private theorem growth_power_large (r c : ℝ) (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, c ≤ t ^ r := by
  exact (tendsto_rpow_atTop hr).eventually_ge_atTop c

open Filter in
private theorem growth_power_small (r c eps : ℝ) (hr : r < 1)
    (he : 0 < eps) (_hc : 0 ≤ c) :
    ∀ᶠ t : ℝ in atTop, c*t^r ≤ eps*t := by
  filter_upwards [growth_power_large (1-r) (c/eps) (by linarith),
    eventually_ge_atTop (1:ℝ)] with t ht ht1
  have hp : 0 < t := by linarith
  have h := (div_le_iff₀ he).mp ht
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le r)
  rw [mul_right_comm (t^(1-r)) eps (t^r), ← Real.rpow_add hp,
    show 1-r+r = 1 by ring, Real.rpow_one] at hm
  simpa [mul_comm] using hm

open Filter in
private theorem growth_log_power_small (r c eps : ℝ) (hr : r < 1)
    (he : 0 < eps) (hc : 0 ≤ c) :
    ∀ᶠ t : ℝ in atTop, c*t^r*(1+Real.log t) ≤ eps*t := by
  let d := (1-r)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hrd : r+d < 1 := by dsimp [d]; linarith
  filter_upwards [growth_power_small (r+d) (c*(1+1/d)) eps hrd he (by positivity),
    eventually_ge_atTop (1:ℝ)] with t ht ht1
  have hp : 0 < t := by linarith
  have hpow : 1 ≤ t^d := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le ht1 hd.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp d)
  rw [Real.log_rpow hp] at hlog
  have hlog' : Real.log t ≤ t^d/d := by
    apply (le_div_iff₀ hd).2
    linarith
  calc
    _ ≤ (c*t^r)*(t^d+t^d/d) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow hlog') (by positivity)
    _ = (c*(1+1/d))*t^(r+d) := by rw [Real.rpow_add hp]; ring
    _ ≤ _ := ht

private theorem growth_log_le_of_le_exp {x t : ℝ} (hx : 0 < x)
    (h : x ≤ Real.exp t) : Real.log x ≤ t := by
  simpa only [Real.log_exp] using Real.log_le_log hx h

private theorem growth_exp_ge_pow (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    t^k/(k.factorial:ℝ) ≤ Real.exp t :=
  Real.pow_div_factorial_le_exp t ht k

private theorem growth_ceil_bounds (x : ℝ) (hx : 1 ≤ x) :
    x ≤ (Nat.ceil x:ℝ) ∧ (Nat.ceil x:ℝ) ≤ 2*x := by
  refine ⟨Nat.le_ceil x, ?_⟩
  have h := (Nat.ceil_lt_add_one (show 0 ≤ x by linarith)).le
  linarith

private theorem growth_interval_integrable (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.inv₀
  · exact Real.continuousOn_log.mono (fun t ht => by
      have h := (Set.mem_Icc.mp ht).1
      exact ne_of_gt (by linarith : 0 < t))
  · intro t ht
    exact ne_of_gt (Real.log_pos (by have := (Set.mem_Icc.mp ht).1; linarith))

private theorem growth_intervalLi_lower (X : ℕ) (hX : 2 ≤ X/2) :
    (X:ℝ)/(2*Real.log (X:ℝ)) ≤ intervalLi (X/2) X := by
  let L := X/2
  have hL : (2:ℝ) ≤ (L:ℝ) := by exact_mod_cast hX
  have hLX : (L:ℝ) ≤ (X:ℝ) := by exact_mod_cast Nat.div_le_self X 2
  have hT : 0 < Real.log (X:ℝ) := Real.log_pos (by linarith)
  have hhalf : (L:ℝ) ≤ (X:ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    exact_mod_cast Nat.div_mul_le_self X 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (growth_interval_integrable 2 (L:ℝ) (by norm_num) hL)
    (growth_interval_integrable (L:ℝ) (X:ℝ) hL hLX)
  have hmono := intervalIntegral.integral_mono_on hLX
    (intervalIntegrable_const (c := (Real.log (X:ℝ))⁻¹))
    (growth_interval_integrable (L:ℝ) (X:ℝ) hL hLX)
    (fun t ht => by
      have ht1 : 1 < t := by have := (Set.mem_Icc.mp ht).1; linarith
      exact inv_anti₀ (Real.log_pos ht1)
        (Real.log_le_log (by linarith : 0 < t) (Set.mem_Icc.mp ht).2))
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  change (X:ℝ)/(2*Real.log (X:ℝ)) ≤ Li X-Li L
  unfold Li
  have hhalf' : (X:ℝ)/2*(Real.log (X:ℝ))⁻¹ ≤
      ((X:ℝ)-(L:ℝ))*(Real.log (X:ℝ))⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have heq : (X:ℝ)/(2*Real.log (X:ℝ)) = (X:ℝ)/2*(Real.log (X:ℝ))⁻¹ := by ring
  rw [heq]
  linarith

private theorem growth_list_prod_le (s : List ℕ) (B : ℕ)
    (h : ∀ q ∈ s, q ≤ B) : s.prod ≤ B^s.length := by
  induction s with
  | nil => simp
  | cons q s ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    calc
      q*s.prod ≤ B*B^s.length := Nat.mul_le_mul (h q (by simp)) (ih (fun a ha => h a (by simp [ha])))
      _ = _ := by ring

private theorem growth_length_le (B y : ℕ) : (largePrimes B y).length ≤ B := by
  classical
  unfold largePrimes
  rw [Finset.length_toList]
  calc
    _ ≤ (Finset.Ioc y B).card := Finset.card_filter_le _ _
    _ ≤ B := by simp [Nat.card_Ioc]

private theorem growth_log_modulus (B y : ℕ) (s : List ℕ)
    (hy : 0 < y) (hB : 0 < B) (hs : Pick s (largePrimes B y)) :
    Real.log (crtModulus y s:ℝ) ≤
      Real.log 840 + (y:ℝ)*Real.log (y:ℝ) + (s.length:ℝ)*Real.log (B:ℝ) := by
  have hmem : ∀ q ∈ s, Nat.Prime q ∧ q ≤ B := by
    intro q hq
    have hh := (pick_sublist hs).subset hq
    have hh' : q ∈ (Finset.Ioc y B).filter Nat.Prime := by simpa [largePrimes] using hh
    exact ⟨(Finset.mem_filter.mp hh').2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hh').1).2⟩
  have hpos := modulus_pos y s (fun q hq => (hmem q hq).1)
  have hfac := Nat.factorial_le_pow y
  have hprod := growth_list_prod_le s B (fun q hq => (hmem q hq).2)
  have hnat : crtModulus y s ≤ 840*y^y*B^s.length := by
    unfold crtModulus baseMod
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac) hprod
  have hr : (crtModulus y s:ℝ) ≤ 840*(y:ℝ)^y*(B:ℝ)^s.length := by exact_mod_cast hnat
  have hl := Real.log_le_log (by exact_mod_cast hpos) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at hl
  exact hl

private theorem growth_crt_error (K : ℝ) (hK : 0 < K) (X B y : ℕ)
    (T : ℝ) (hT : 0 < T) (hTX : T = Real.log (X:ℝ)) (hL : 2 ≤ X/2)
    (s : List ℕ) (hs : Pick s (largePrimes B y))
    (hQ : Real.log (crtModulus y s:ℝ) ≤ T/32)
    (hsmall : 8*K*T^2 ≤ Real.exp (3*T/32)) :
    ((crtClasses B y s).card : ℝ) *
      (apError K X (crtModulus y s) + apError K (X/2) (crtModulus y s)) ≤
      Real.exp (5*T/8) := by
  let Q := crtModulus y s
  have hQp : 0 < Q := modulus_pos y s (fun q hq => by
    have hm := (pick_sublist hs).subset hq
    have hh : q ∈ (Finset.Ioc y B).filter Nat.Prime := by simpa [largePrimes] using hm
    exact (Finset.mem_filter.mp hh).2)
  have hQr : (0:ℝ) < (Q:ℝ) := by exact_mod_cast hQp
  have hQ1 : (1:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQp
  have hQexp : (Q:ℝ) ≤ Real.exp (T/32) := by
    have hh : Real.exp (Real.log (Q:ℝ)) ≤ Real.exp (T/32) := Real.exp_le_exp.mpr hQ
    rwa [Real.exp_log hQr] at hh
  have hc : ((crtClasses B y s).card:ℝ) ≤ Real.exp (T/32) := by
    apply le_trans _ hQexp
    exact_mod_cast (show (crtClasses B y s).card ≤ Q by
      unfold crtClasses Q
      simpa using (Finset.card_filter_le (s := Finset.range (crtModulus y s)) _))
  have hXp : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXe : (X:ℝ) = Real.exp T := by rw [hTX, Real.exp_log hXp]
  have hsqrt : Real.sqrt (X:ℝ) = Real.exp (T/2) := by
    rw [hXe, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hap : ∀ Z : ℕ, 2 ≤ Z → Z ≤ X → apError K Z Q ≤
      4*K*T^2*Real.exp (T/2) := by
    intro Z hZ hZX
    have hZr : (0:ℝ) < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
    have hZ1 : (1:ℝ) ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z by omega)
    have hZle : (Z:ℝ) ≤ (X:ℝ) := by exact_mod_cast hZX
    have hl : Real.log ((Z:ℝ)*(Q:ℝ)) ≤ 2*T := by
      rw [Real.log_mul (ne_of_gt hZr) (ne_of_gt hQr)]
      have := Real.log_le_log hZr hZle
      linarith
    have hl0 : 0 ≤ Real.log ((Z:ℝ)*(Q:ℝ)) :=
      Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hZ1) (sub_nonneg.mpr hQ1)])
    have hs : Real.sqrt (Z:ℝ) ≤ Real.exp (T/2) := by rw [← hsqrt]; exact Real.sqrt_le_sqrt hZle
    unfold apError
    calc
      _ ≤ (K*Real.exp (T/2))*(2*T)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hK.le)
          (pow_le_pow_left₀ hl0 hl 2) (by positivity) (by positivity)
      _ = _ := by ring
  have hsum := add_le_add (hap X (by omega) le_rfl) (hap (X/2) hL (Nat.div_le_self X 2))
  calc
    _ ≤ Real.exp (T/32) * (8*K*T^2*Real.exp (T/2)) :=
      mul_le_mul hc (by linarith only [hsum]) (by unfold apError; positivity) (by positivity)
    _ = (8*K*T^2)*Real.exp (17*T/32) := by
      rw [show 17*T/32 = T/32+T/2 by ring, Real.exp_add]; ring
    _ ≤ Real.exp (3*T/32)*Real.exp (17*T/32) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring

private theorem growth_main_lower (X y : ℕ) (T : ℝ) (hT : 0 < T)
    (hTX : T = Real.log (X:ℝ)) (hL : 2 ≤ X/2)
    (hM : Real.log (baseMod y:ℝ) ≤ T/32)
    (hsmall : 2*T ≤ Real.exp (T/16)) :
    Real.exp (7*T/8) ≤ concreteMain (X/2) X y := by
  have hXp : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXe : (X:ℝ) = Real.exp T := by rw [hTX, Real.exp_log hXp]
  have hm : 0 < baseMod y := by have := baseMod_gt_one y; omega
  have hmr : (0:ℝ) < (baseMod y:ℝ) := by exact_mod_cast hm
  have hmexp : (baseMod y:ℝ) ≤ Real.exp (T/32) := by
    simpa [Real.exp_log hmr] using Real.exp_le_exp.mpr hM
  have hphi : (0:ℝ) < (Nat.totient (baseMod y):ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hm)
  have hphile : (Nat.totient (baseMod y):ℝ) ≤ Real.exp (T/32) :=
    le_trans (by exact_mod_cast Nat.totient_le (baseMod y)) hmexp
  have hi := growth_intervalLi_lower X hL
  rw [← hTX, hXe] at hi
  unfold concreteMain
  apply (le_div_iff₀ hphi).2
  apply le_trans _ hi
  apply (le_div_iff₀ (by positivity : 0 < 2*T)).2
  calc
    _ ≤ Real.exp (7*T/8)*Real.exp (T/32)*Real.exp (T/16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hphile (by positivity)) hsmall (by positivity) (by positivity)
    _ = Real.exp (31*T/32) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1 <;> ring
    _ ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 2500000 in
open Filter in
theorem concrete_growth_envelopes (A : ℝ) (hA : 0 < A) (hA2 : A < 2)
    (N : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ (X B y n : ℕ) (e : ℝ),
      2 ≤ X/2 ∧ N < X/2 ∧ 2 ≤ X ∧ X % 4 = 0 ∧ 7 ≤ y ∧
      B = Nat.ceil ((Real.log (X : ℝ)) ^ A) ∧
      (∃ η : ℝ, 0 < η ∧ A*(1/2+η) < 1 ∧
        y = Nat.ceil ((B : ℝ) ^ (1/2+η))) ∧
      (∀ s : List ℕ, Pick s (largePrimes B y) → s.length ≤ 2*n+1 →
        ((crtClasses B y s).card : ℝ) *
          (apError K X (crtModulus y s) + apError K (X/2) (crtModulus y s)) ≤ e) ∧
      0 ≤ e ∧ 0 < Real.log (X : ℝ) ∧
      (∀ w ∈ (largePrimes B y).map (concreteWeight B), 0 ≤ w ∧ w ≤ 1/2) ∧
      4*((largePrimes B y).map (concreteWeight B)).sum ≤ (n : ℝ) ∧
      ((largePrimes B y).map (concreteWeight B)).sum ≤ Real.log (X : ℝ)/32 ∧
      2 ≤ Real.exp (Real.log (X : ℝ)/16) ∧
      Real.exp (7*Real.log (X : ℝ)/8) ≤ concreteMain (X/2) X y ∧
      e ≤ Real.exp (5*Real.log (X : ℝ)/8) ∧
      termCount (largePrimes B y) (2*n+1) ≤ Real.exp (Real.log (X : ℝ)/16) := by
  classical
  let eta : ℝ := (2-A)/8
  let b : ℝ := 1/2+eta
  let r : ℝ := A*b
  have heta : 0 < eta := by dsimp [eta]; linarith
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b, eta]; linarith
  have hr0 : 0 < r := mul_pos hA hb0
  have hr1 : r < 1 := by
    dsimp [r, b, eta]
    nlinarith [mul_pos (sub_pos.mpr hA2) (show 0 < 4-A by linarith)]
  have hrhalf : A/2 ≤ r := by dsimp [r, b]; nlinarith [mul_nonneg hA.le heta.le]
  obtain ⟨C₁, hC₁, hcap⟩ := exists_divisor_caps eta heta
  obtain ⟨C₂, hC₂, hdens⟩ := density_sqrt_bound eta heta
  let C := C₁+C₂+1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hC1 : C₁ ≤ C := by dsimp [C]; linarith
  have hC2 : C₂ ≤ C := by dsimp [C]; linarith
  have hlarge : ∀ᶠ T : ℝ in Filter.atTop,
      1 ≤ T ∧ 1024 ≤ T ∧ 8*K*6*(32/3:ℝ)^3 ≤ T ∧
      4*C ≤ T^(A*eta) ∧ 7 ≤ T^r ∧
      10000*C*T^r*(1+Real.log T) ≤ T/64 := by
    filter_upwards [Filter.eventually_ge_atTop (max 1024 (8*K*6*(32/3:ℝ)^3)),
      growth_power_large (A*eta) (4*C) (mul_pos hA heta),
      growth_power_large r 7 hr0,
      growth_log_power_small r (10000*C) (1/64) hr1 (by norm_num) (by positivity)] with T hT h1 h2 h3
    have ha := le_trans (le_max_left _ _) hT
    have hb := le_trans (le_max_right _ _) hT
    exact ⟨by linarith, ha, hb, h1, h2, by linarith only [h3]⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hlarge
  let X : ℕ := 4 * (Nat.ceil (Real.exp T₀) + N + 1)
  let T : ℝ := Real.log (X:ℝ)
  have hL : 2 ≤ X/2 := by dsimp [X]; omega
  have hN : N < X/2 := by dsimp [X]; omega
  have hX : 2 ≤ X := by omega
  have hXp : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hTX : Real.exp T = (X:ℝ) := Real.exp_log hXp
  have hTge : T₀ ≤ T := by
    have hle : Real.exp T₀ ≤ (X:ℝ) := by
      apply le_trans (Nat.le_ceil (Real.exp T₀))
      exact_mod_cast (show Nat.ceil (Real.exp T₀) ≤ X by dsimp [X]; omega)
    simpa [T] using Real.log_le_log (Real.exp_pos T₀) hle
  obtain ⟨hT1, hTbig, hTK, hTeta, hTr, hBudget⟩ := hT₀ T hTge
  have hT : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hTr1 : 1 ≤ T^r := by linarith
  let B : ℕ := Nat.ceil (T^A)
  have hTA : 1 ≤ T^A := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT1 hA.le
  obtain ⟨hBlo, hBhi⟩ := growth_ceil_bounds (T^A) hTA
  change T^A ≤ (B:ℝ) at hBlo
  change (B:ℝ) ≤ 2*T^A at hBhi
  have hB1 : 1 ≤ (B:ℝ) := hTA.trans hBlo
  have hB0 : 0 < B := by exact_mod_cast (show 0 < (B:ℝ) by linarith)
  have hBr : (0:ℝ) < (B:ℝ) := by positivity
  let y : ℕ := Nat.ceil ((B:ℝ)^b)
  have hBb : 1 ≤ (B:ℝ)^b := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB1 hb0.le
  obtain ⟨hylo, hyhi⟩ := growth_ceil_bounds ((B:ℝ)^b) hBb
  change (B:ℝ)^b ≤ (y:ℝ) at hylo
  change (y:ℝ) ≤ 2*(B:ℝ)^b at hyhi
  have hyl : T^r ≤ (y:ℝ) := by
    rw [show r = A*b by rfl, Real.rpow_mul hT.le]
    exact (Real.rpow_le_rpow (by positivity) hBlo hb0.le).trans hylo
  have hy7 : 7 ≤ y := by exact_mod_cast (hTr.trans hyl)
  have hy0 : 0 < y := by omega
  have hyr : (0:ℝ) < (y:ℝ) := by positivity
  have hyupper : (y:ℝ) ≤ 4*T^r := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (B:ℝ)) hBhi hb0.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hT.le] at hh
    have hh' : (2:ℝ)^b ≤ 2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb1
    have ht := mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hT.le r)
    change (2:ℝ)^b*T^r ≤ 2*T^r at ht
    linarith [hh.trans ht]
  obtain ⟨D, hD, hDr⟩ := hcap B hB0
  let qs := largePrimes B y
  let mu := (qs.map (concreteWeight B)).sum
  have hw : ∀ w ∈ qs.map (concreteWeight B), 0 ≤ w ∧ w ≤ 1/2 := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have hqm : q ∈ (Finset.Ioc y B).filter Nat.Prime := by simpa [qs, largePrimes] using hq
    have hqp := (Finset.mem_filter.mp hqm).2
    have hqy := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqm).1).1
    have hqr : (y:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast (show y+1 ≤ q by omega)
    have hden : (y:ℝ)^2 ≤ (q:ℝ)*((q:ℝ)-1) := by nlinarith [mul_nonneg hyr.le (show 0 ≤ (q:ℝ)-(y:ℝ) by linarith), mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (show 0 ≤ (q:ℝ)-1-(y:ℝ) by linarith)]
    have hBy : (B:ℝ)^(1+2*eta) ≤ (y:ℝ)^2 := by
      calc
        _ = ((B:ℝ)^b)^2 := by
          rw [← Real.rpow_mul_natCast hBr.le]
          congr 1 <;> norm_num <;> dsimp [b] <;> ring
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hBr.le b) hylo 2
    have hBeta : 4*C ≤ (B:ℝ)^eta := by
      apply hTeta.trans
      rw [Real.rpow_mul hT.le]
      exact Real.rpow_le_rpow (by positivity) hBlo heta.le
    have hprod : 4*C*((B:ℝ)^eta*(B:ℝ)) ≤ (B:ℝ)^(1+2*eta) := by
      calc
        _ ≤ (B:ℝ)^eta*((B:ℝ)^eta*(B:ℝ)) := mul_le_mul_of_nonneg_right hBeta (by positivity)
        _ = _ := by rw [show 1+2*eta = eta+(eta+1) by ring, Real.rpow_add hBr, Real.rpow_add hBr, Real.rpow_one]
    have hDb : (D:ℝ)*(B:ℝ) ≤ 2*C*((B:ℝ)^eta*(B:ℝ)) := by
      calc
        _ ≤ (2*C₁*(B:ℝ)^eta)*(B:ℝ) := mul_le_mul_of_nonneg_right hDr hBr.le
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (show 0 ≤ (B:ℝ)^eta*(B:ℝ) by positivity)]
    have hlocal := concreteWeight_le_cap B q D hqp hD
    refine ⟨hlocal.1, hlocal.2.trans ?_⟩
    apply (div_le_iff₀ (by nlinarith : 0 < (q:ℝ)*((q:ℝ)-1))).2
    linarith [hprod.trans (hBy.trans hden)]
  have hmu0 : 0 ≤ mu := sum_nonneg_of_mem _ (fun w hw' => (hw w hw').1)
  have hmuBound : mu ≤ 4*C*T^r := by
    have h := hdens B y hB0 hy0 hylo
    have hroot := Real.rpow_le_rpow hBr.le hBhi (by norm_num : (0:ℝ) ≤ 1/2)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hT.le] at hroot
    have h2 : (2:ℝ)^((1:ℝ)/2) ≤ 2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/2 ≤ 1)
    have ht := Real.rpow_le_rpow_of_exponent_le hT1 hrhalf
    have hroot' : (B:ℝ)^((1:ℝ)/2) ≤ 2*T^r := by
      apply hroot.trans
      have ht' : T^(A*((1:ℝ)/2)) ≤ T^r := by convert ht using 2 <;> ring
      exact mul_le_mul h2 ht' (by positivity) (by norm_num)
    change mu ≤ 2*C₂*(B:ℝ)^((1:ℝ)/2) at h
    calc
      _ ≤ _ := h
      _ ≤ (2*C)*(2*T^r) := mul_le_mul (by linarith) hroot' (by positivity) (by positivity)
      _ = _ := by ring
  let n : ℕ := Nat.ceil (4*mu)
  let k := 2*n+1
  have hn : 4*mu ≤ (n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ) ≤ 4*mu+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*mu)).le
  have hkhi : (k:ℝ) ≤ 35*C*T^r := by
    dsimp [k]; push_cast
    have hCT : 1 ≤ C*T^r := one_le_mul_of_one_le_of_one_le hC hTr1
    linarith only [hnhi, hmuBound, hCT]
  have hlogB : Real.log (1+(B:ℝ)) ≤ 3*(1+Real.log T) := by
    have h3 : 1+(B:ℝ) ≤ 3*T^A := by linarith
    have h := Real.log_le_log (by positivity : 0 < 1+(B:ℝ)) h3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT] at h
    have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    nlinarith [mul_nonneg (sub_nonneg.mpr hA2.le) hlogT]
  have hlogy : Real.log (y:ℝ) ≤ 4*(1+Real.log T) := by
    have h := Real.log_le_log hyr hyupper
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT] at h
    have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) hlogT]
  have hlog1 : 1 ≤ 1+Real.log T := by linarith only [hlogT]
  have hU1 : 1 ≤ T^r*(1+Real.log T) := one_le_mul_of_one_le_of_one_le hTr1 hlog1
  have hU : 0 ≤ T^r*(1+Real.log T) := by linarith only [hU1]
  have hCU : 0 ≤ C*T^r*(1+Real.log T) := by
    rw [mul_assoc]
    exact mul_nonneg (by linarith only [hC]) hU
  have hsmallBudget : 1000*C*T^r*(1+Real.log T) ≤ T/64 := by
    linarith only [hCU, hBudget]
  have hkl : (k:ℝ)*Real.log (1+(B:ℝ)) ≤ T/64 := by
    calc
      _ ≤ (35*C*T^r)*(3*(1+Real.log T)) := mul_le_mul hkhi hlogB (Real.log_nonneg (by linarith only [hB1])) (by positivity)
      _ ≤ 1000*C*T^r*(1+Real.log T) := by nlinarith only [hCU]
      _ ≤ _ := hsmallBudget
  have hQ : ∀ s : List ℕ, Pick s qs → s.length ≤ k → Real.log (crtModulus y s:ℝ) ≤ T/32 := by
    intro s hs hlen
    have h := growth_log_modulus B y s hy0 hB0 hs
    have hlog840 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<840)
    have hylog : (y:ℝ)*Real.log (y:ℝ) ≤ 16*T^r*(1+Real.log T) := by
      calc
        _ ≤ (4*T^r)*(4*(1+Real.log T)) := mul_le_mul hyupper hlogy (Real.log_nonneg (by exact_mod_cast hy0)) (by positivity)
        _ = _ := by ring
    have hsl : (s.length:ℝ)*Real.log (B:ℝ) ≤ T/64 := by
      have hl := Real.log_le_log hBr (show (B:ℝ) ≤ 1+(B:ℝ) by linarith)
      exact (mul_le_mul (by exact_mod_cast hlen) hl (Real.log_nonneg hB1) (by positivity)).trans hkl
    have hbase : Real.log 840+(y:ℝ)*Real.log (y:ℝ) ≤ T/64 := by
      apply le_trans _ hsmallBudget
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hU, hU1, hylog, hlog840]
    linarith
  have hM : Real.log (baseMod y:ℝ) ≤ T/32 := by simpa [crtModulus] using hQ [] (pick_nil qs) (by simp)
  have hSmallE : 8*K*T^2 ≤ Real.exp (3*T/32) := by
    apply le_trans _ (growth_exp_ge_pow (3*T/32) (by positivity) 3)
    norm_num [Nat.factorial]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hTK) (sq_nonneg T)]
  have hSmallM : 2*T ≤ Real.exp (T/16) := by
    apply le_trans _ (growth_exp_ge_pow (T/16) (by positivity) 2)
    norm_num [Nat.factorial]
    nlinarith only [mul_nonneg (show 0 ≤ T-1024 by linarith only [hTbig]) hT.le]
  have hTwo : 2 ≤ Real.exp (T/16) := by linarith only [hTbig, hSmallM]
  have hmuT : mu ≤ T/32 := by
    have h : 4*C*T^r ≤ 1000*C*T^r*(1+Real.log T) := by
      nlinarith only [mul_nonneg (show 0 ≤ C*T^r by positivity) hlogT,
        show 0 ≤ C*T^r by positivity]
    linarith only [hT, hmuBound.trans (h.trans hsmallBudget)]
  have hcount : termCount qs k ≤ Real.exp (T/16) := by
    have hlen : (qs.length:ℝ) ≤ (B:ℝ) := by exact_mod_cast growth_length_le B y
    calc
      _ ≤ (1+(qs.length:ℝ))^k := termCount_length_bound qs k
      _ ≤ (1+(B:ℝ))^k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = Real.exp ((k:ℝ)*Real.log (1+(B:ℝ))) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hT, hkl])
  refine ⟨X, B, y, n, Real.exp (5*T/8), hL, hN, hX, (by dsimp [X]; omega), hy7, rfl,
    ⟨eta, heta, hr1, rfl⟩, ?_, (Real.exp_pos _).le, hT, hw, hn, hmuT,
    hTwo, growth_main_lower X y T hT rfl hL hM hSmallM, le_rfl, hcount⟩
  intro s hs hl
  exact growth_crt_error K hK X B y T hT rfl hL s hs (hQ s hs hl) hSmallE

/-- The previous growth theorem is now reduced to explicit elementary
    envelopes; its Bonferroni and scalar margin proofs are written out.
    The envelope theorem is proved above. -/
theorem concrete_growth (A : ℝ) (hA : 0 < A) (hA2 : A < 2)
    (N : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ (X B y n : ℕ) (e : ℝ),
      2 ≤ X/2 ∧ N < X/2 ∧ 2 ≤ X ∧ X % 4 = 0 ∧ 7 ≤ y ∧
      B = Nat.ceil ((Real.log (X : ℝ)) ^ A) ∧
      (∃ η : ℝ, 0 < η ∧ A*(1/2+η) < 1 ∧
        y = Nat.ceil ((B : ℝ) ^ (1/2+η))) ∧
      (∀ s : List ℕ, Pick s (largePrimes B y) → s.length ≤ 2*n+1 →
        ((crtClasses B y s).card : ℝ) *
          (apError K X (crtModulus y s) + apError K (X/2) (crtModulus y s)) ≤ e) ∧
      termCount (largePrimes B y) (2*n+1)*e <
        concreteMain (X/2) X y * trunc ((largePrimes B y).map (concreteWeight B)) (2*n+1) := by
  obtain ⟨X, B, y, n, e, hL, hN, hX, h4, hy, hB, heta, herr,
    he0, hT, hw, hn, hu, hTwo, hC, he, hh⟩ :=
      concrete_growth_envelopes A hA hA2 N K hK
  refine ⟨X, B, y, n, e, hL, hN, hX, h4, hy, hB, heta, herr, ?_⟩
  exact scalar_growth_margin _ _ _ _ _ _ hT he0
    (termCount_nonneg _ _) hC he hh hu hTwo (trunc_half_exp _ hw n hn)

/-- The former opaque APToSieveInputs hypothesis has been eliminated.
    The finite inputs are now built from the explicit sets and the two
    isolated obligations above. -/
theorem construct_parameters (A : ℝ) (hA : 0 < A) (hA2 : A < 2)
    (N : ℕ) (K : ℝ) (hK : 0 < K) : Nonempty (SieveParameters A N K) := by
  obtain ⟨X, B, y, n, e, hL, hN, hX, h4, hy, hB, heta, herr, hmargin⟩ :=
    concrete_growth A hA hA2 N K hK
  refine ⟨{
    L := X/2
    X := X
    B := B
    y := y
    M := baseMod y
    P := candidatePrimes (X/2) X y
    qs := largePrimes B y
    w := concreteWeight B
    n := n
    C := concreteMain (X/2) X y
    e := e
    hL := hL
    hX := hX
    candidates := ?_
    small_fixed := fun p hp => candidate_fixed hp
    depth_bound := ?_
    primes_mem := fun q hq hqy hqB => largePrimes_mem hq hqy hqB
    crt := fun s hs _ => concreteCRT (X/2) X B y (Nat.div_le_self X 2) hy s hs
    crt_error := ?_
    margin := hmargin }⟩
  · intro p hp
    have h := candidate_spec hp
    exact ⟨h.2.1, hN.trans h.1.1, candidate_840 hp⟩
  · intro p hp
    have h := candidate_spec hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h.2.1.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2.1.one_lt.le
    have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast h.1.2
    calc
      (Real.log (p : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ A :=
        Real.rpow_le_rpow (Real.log_nonneg hp1) (Real.log_le_log hp0 hpX) hA.le
      _ ≤ (B : ℝ) := by rw [hB]; exact Nat.le_ceil _
  · intro s hs hl
    exact herr s hs hl

/-- The AP estimate alone suffices, once the unconditional parameter
    construction above has been fully formalized. No APToSieveInputs argument. -/
theorem depth_lower_bound_from_AP (hAP : GRHPrimeAP) : DepthLowerBound := by
  obtain ⟨K, hK, h⟩ := hAP
  intro A hA hA2 N
  obtain ⟨J⟩ := construct_parameters A hA hA2 N K hK
  exact depth_of_input (parameters_to_input J h)

#print axioms concrete_crt_identities
#print axioms elem_factorial_le
#print axioms compProd_exp_lower
#print axioms trunc_exp_factorial_lower
#print axioms termCount_length_bound
#print axioms factorial_tail_half
#print axioms trunc_half_exp
#print axioms scalar_growth_margin
#print axioms forbidden_card_le_cap
#print axioms concreteWeight_le_cap
#print axioms concreteWeight_sum_le_cap
#print axioms exists_divisor_caps
#print axioms density_sqrt_bound
#print axioms concrete_growth_envelopes
#print axioms concrete_growth
#print axioms construct_parameters
#print axioms witness_jacobi
#print axioms witness_large_prime
#print axioms classSum_error
#print axioms moment_error_from_AP
#print axioms parameters_to_input
#print axioms depth_lower_bound_from_AP

/-! ## Weighted analytic route (alternative to the unweighted AP estimate).
    The finite sieve needs only nonnegative weights and uniform intersection
    estimates. This avoids a sharp unsmoothing step in the analytic input.
    The external smoothed GRH theorem is not imported by this file. -/

theorem weighted_sieve_lower (P : Finset ℕ) (qs : List ℕ)
    (bad : ℕ → ℕ → Bool) (w W : ℕ → ℝ) (n : ℕ) (C e : ℝ)
    (hW : ∀ p ∈ P, 0 ≤ W p)
    (hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, W p * prodMoment (indicator bad p) s) -
        C * prodMoment w s| ≤ e) :
    C * trunc (qs.map w) (2*n+1) - termCount qs (2*n+1)*e ≤
      ∑ p ∈ P, W p * compProd (qs.map (indicator bad p)) := by
  let f : List ℕ → ℝ := fun s => ∑ p ∈ P, W p * prodMoment (indicator bad p) s
  let g : List ℕ → ℝ := fun s => C * prodMoment w s
  have he := ie_error qs (2*n+1) f g e hm
  have hf : ie qs (2*n+1) f =
      ∑ p ∈ P, W p * trunc (qs.map (indicator bad p)) (2*n+1) := by
    dsimp [f]
    rw [ie_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ie_smul, ie_product]
  have hg : ie qs (2*n+1) g = C * trunc (qs.map w) (2*n+1) := by
    dsimp [g]
    rw [ie_smul, ie_product]
  rw [hf, hg] at he
  have hl := (abs_le.mp he).1
  have hs : (∑ p ∈ P, W p * trunc (qs.map (indicator bad p)) (2*n+1)) ≤
      ∑ p ∈ P, W p * compProd (qs.map (indicator bad p)) := by
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (hW p hp)
    apply (bonferroni _ ?_ n).1
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact indicator_bounds bad p q
  linarith

theorem weighted_sieve_survivor (P : Finset ℕ) (qs : List ℕ)
    (bad : ℕ → ℕ → Bool) (w W : ℕ → ℝ) (n : ℕ) (C e : ℝ)
    (hW : ∀ p ∈ P, 0 ≤ W p)
    (hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, W p * prodMoment (indicator bad p) s) -
        C * prodMoment w s| ≤ e)
    (hmargin : termCount qs (2*n+1)*e < C * trunc (qs.map w) (2*n+1)) :
    ∃ p ∈ P, 0 < W p ∧ ∀ q ∈ qs, bad p q = false := by
  classical
  have hlow := weighted_sieve_lower P qs bad w W n C e hW hm
  by_contra hn
  have hz : ∀ p ∈ P, W p * compProd (qs.map (indicator bad p)) = 0 := by
    intro p hp
    by_cases hpos : 0 < W p
    · have hb : ∃ q ∈ qs, bad p q = true := by
        by_contra hbad
        apply hn
        refine ⟨p, hp, hpos, ?_⟩
        intro q hq
        cases hqv : bad p q with
        | false => rfl
        | true => exact False.elim (hbad ⟨q, hq, hqv⟩)
      obtain ⟨q, hq, hqv⟩ := hb
      have hz' : compProd (qs.map (indicator bad p)) = 0 := by
        apply compProd_zero_of_one
        exact List.mem_map.mpr ⟨q, hq, by simp [indicator, hqv]⟩
      rw [hz', mul_zero]
    · have hz' : W p = 0 := le_antisymm (le_of_not_gt hpos) (hW p hp)
      rw [hz', zero_mul]
  have hsum : (∑ p ∈ P, W p * compProd (qs.map (indicator bad p))) = 0 :=
    Finset.sum_eq_zero hz
  rw [hsum] at hlow
  linarith

/-- A compact tent, expressed using three integrated counting kernels.
    The parameter X is the right endpoint. -/
def tentKernel (X t : ℝ) : ℝ :=
  max (X-t) 0 - 2 * max (3*X/4-t) 0 + max (X/2-t) 0

theorem tent_piecewise (X t : ℝ) (hX : 0 ≤ X) :
    tentKernel X t =
      if t ≤ X/2 then 0 else if t ≤ 3*X/4 then t-X/2
      else if t ≤ X then X-t else 0 := by
  unfold tentKernel
  split_ifs with h1 h2 h3
  · rw [max_eq_left (by linarith : 0 ≤ X-t),
      max_eq_left (by linarith : 0 ≤ 3*X/4-t),
      max_eq_left (by linarith : 0 ≤ X/2-t)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ X-t),
      max_eq_left (by linarith : 0 ≤ 3*X/4-t),
      max_eq_right (by linarith : X/2-t ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ X-t),
      max_eq_right (by linarith : 3*X/4-t ≤ 0),
      max_eq_right (by linarith : X/2-t ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : X-t ≤ 0),
      max_eq_right (by linarith : 3*X/4-t ≤ 0),
      max_eq_right (by linarith : X/2-t ≤ 0)]
    ring

theorem tent_nonneg (X t : ℝ) (hX : 0 ≤ X) : 0 ≤ tentKernel X t := by
  rw [tent_piecewise X t hX]
  split_ifs <;> linarith

theorem tent_pos_support (X t : ℝ) (hX : 0 ≤ X)
    (ht : 0 < tentKernel X t) : X/2 < t ∧ t < X := by
  rw [tent_piecewise X t hX] at ht
  split_ifs at ht <;> constructor <;> linarith

/-- Finite weighted counts. No primality assumption is needed for this identity. -/
def integratedCount (P : Finset ℕ) (W : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ P, W n * max (x-(n:ℝ)) 0

theorem tent_count_identity (P : Finset ℕ) (W : ℕ → ℝ) (X : ℝ) :
    (∑ n ∈ P, W n * tentKernel X (n:ℝ)) =
      integratedCount P W X - 2*integratedCount P W (3*X/4) +
      integratedCount P W (X/2) := by
  calc
    (∑ n ∈ P, W n * tentKernel X (n:ℝ)) =
        ∑ n ∈ P, (W n * max (X-(n:ℝ)) 0 -
          2*(W n * max (3*X/4-(n:ℝ)) 0) +
          W n * max (X/2-(n:ℝ)) 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      unfold tentKernel
      ring
    _ = integratedCount P W X - 2*integratedCount P W (3*X/4) +
        integratedCount P W (X/2) := by
      simp only [integratedCount, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Three smoothed counts with a quadratic main term give a compactly
    supported count with a linear main term after dividing by X.
    This lemma is algebraic; its premises must be supplied by analytic NT. -/
theorem tent_error (X phi F0 F1 F2 E : ℝ)
    (hX : 0 < X) (hphi : 0 < phi)
    (h0 : |F0 - X^2/(2*phi)| ≤ E)
    (h1 : |F1 - (3*X/4)^2/(2*phi)| ≤ E)
    (h2 : |F2 - (X/2)^2/(2*phi)| ≤ E) :
    |(F0-2*F1+F2)/X - X/(16*phi)| ≤ 4*E/X := by
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have heq : X^2/(2*phi) - 2*((3*X/4)^2/(2*phi)) +
      (X/2)^2/(2*phi) = X*(X/(16*phi)) := by
    field_simp [ne_of_gt hphi] <;> ring
  have habs : |F0-2*F1+F2-X*(X/(16*phi))| ≤ 4*E := by
    rw [abs_le]
    constructor <;> linarith [h0'.1, h0'.2, h1'.1, h1'.2, h2'.1, h2'.2, heq]
  have hd : (F0-2*F1+F2)/X - X/(16*phi) =
      (F0-2*F1+F2-X*(X/(16*phi)))/X := by
    field_simp [ne_of_gt hX] <;> ring
  rw [hd, abs_div, abs_of_pos hX]
  exact div_le_div_of_nonneg_right habs hX.le

#print axioms weighted_sieve_lower
#print axioms weighted_sieve_survivor
#print axioms tent_piecewise
#print axioms tent_count_identity
#print axioms tent_error

/-! ## Connection from the imported Cesàro estimate to the actual sieve. -/

private theorem log_two_ge_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

private theorem grh_compatible (hGRH : DirichletGRH) :
    Erdos985.DirichletLNonvanishingRightOfHalf := by
  intro Q _ χ s hs hex hzero
  by_cases h : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hex h hzero
  · have hh := hGRH Q χ s (by linarith) (lt_of_not_ge h) hzero
    linarith

private theorem half_cast (X : ℕ) (h4 : X % 4 = 0) :
    ((X/2 : ℕ):ℝ) = (X:ℝ)/2 := by
  have h : (X/2)*2 = X := by omega
  have hr : ((X/2:ℕ):ℝ)*2 = (X:ℝ) := by exact_mod_cast h
  linarith

private theorem three_quarter_cast (X : ℕ) (h4 : X % 4 = 0) :
    ((3*X/4 : ℕ):ℝ) = 3*(X:ℝ)/4 := by
  have h : (3*X/4)*4 = 3*X := by omega
  have hr : ((3*X/4:ℕ):ℝ)*4 = 3*(X:ℝ) := by exact_mod_cast h
  linarith

private theorem error_mono (K : ℝ) (hK : 0 ≤ K) {Z X Q : ℕ}
    (hZ : 1 ≤ Z) (hZX : Z ≤ X) (hQ : 0 < Q) :
    apError K Z Q ≤ apError K X Q := by
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hle : (Z:ℝ) ≤ X := by exact_mod_cast hZX
  have hl0 : 0 ≤ Real.log ((Z:ℝ)*(Q:ℝ)) := Real.log_nonneg (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hq)])
  have hl := Real.log_le_log (show 0 < (Z:ℝ)*(Q:ℝ) by positivity)
    (mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ Q))
  unfold apError
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hK)
    (pow_le_pow_left₀ hl0 hl 2) (by positivity) (by positivity)

private noncomputable def fullPrimeClass (X Q a : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun p => p.Prime ∧ p % Q = a)

private theorem residue_iff (Q a p : ℕ) (ha : a < Q) :
    (p : ZMod Q) = (a : ZMod Q) ↔ p % Q = a := by
  rw [ZMod.natCast_eq_natCast_iff' p a Q, Nat.mod_eq_of_lt ha]

private theorem integrated_Cesaro (X Q a Z : ℕ) (hZ : 0 < Z)
    (hZX : Z ≤ X) (ha : a < Q) :
    integratedCount (fullPrimeClass X Q a) (fun p => Real.log p) (Z:ℝ) =
      (Z:ℝ)*ESCAnalyticBridge.primeCesaro Q (a:ZMod Q) Z := by
  classical
  let U := fullPrimeClass X Q a
  let V := (Finset.range Z).filter (fun p : ℕ => p.Prime ∧ (p:ZMod Q) = (a:ZMod Q))
  have hsub : V ⊆ U := by
    intro p hp
    simp only [V, Finset.mem_filter, Finset.mem_range] at hp
    simp only [U, fullPrimeClass, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2.1, (residue_iff Q a p ha).mp hp.2.2⟩
  have hzr : (0:ℝ) < Z := by exact_mod_cast hZ
  unfold integratedCount
  change (∑ p ∈ U, Real.log p * max ((Z:ℝ)-(p:ℝ)) 0) = _
  calc
    _ = ∑ p ∈ V, Real.log p * max ((Z:ℝ)-(p:ℝ)) 0 := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hpV
      have hp' := Finset.mem_filter.mp hp
      have hpZ : Z ≤ p := by
        by_contra hh
        apply hpV
        simp only [V, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp'.2.1, (residue_iff Q a p ha).mpr hp'.2.2⟩
      have hpzr : (Z:ℝ) ≤ p := by exact_mod_cast hpZ
      rw [max_eq_right (by linarith), mul_zero]
    _ = _ := by
      unfold ESCAnalyticBridge.primeCesaro
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpZ : p < Z := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hr : (p:ℝ) ≤ Z := by exact_mod_cast hpZ.le
      rw [max_eq_left (by linarith)]
      field_simp [ne_of_gt hzr] <;> ring

private theorem integrated_Cesaro_error
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (X Q a Z : ℕ) (hQ : 0 < Q) (ha : a < Q) (hcop : Nat.Coprime a Q)
    (hZ : 144 ≤ Z) (hZX : Z ≤ X) :
    |integratedCount (fullPrimeClass X Q a) (fun p => Real.log p) (Z:ℝ) -
      (Z:ℝ)^2/(2*(Q.totient:ℝ))| ≤ (X:ℝ)*apError 200 X Q := by
  letI : NeZero Q := ⟨ne_of_gt hQ⟩
  have hu := (ZMod.isUnit_iff_coprime a Q).mpr hcop
  have h := ESCAnalyticBridge.primeCesaro_error hGRH hu Z hZ
  have hz : (0:ℝ) ≤ Z := by positivity
  have hphi : (0:ℝ) < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  rw [integrated_Cesaro X Q a Z (by omega) hZX ha]
  have heq : (Z:ℝ)*ESCAnalyticBridge.primeCesaro Q (a:ZMod Q) Z -
      (Z:ℝ)^2/(2*(Q.totient:ℝ)) =
      (Z:ℝ)*(ESCAnalyticBridge.primeCesaro Q (a:ZMod Q) Z -
        (Z:ℝ)/(2*(Q.totient:ℝ))) := by
    field_simp [ne_of_gt hphi] <;> ring
  rw [heq, abs_mul, abs_of_nonneg hz]
  have hE := error_mono 200 (by norm_num) (show 1 ≤ Z by omega) hZX hQ
  exact mul_le_mul (by exact_mod_cast hZX) (h.trans hE) (abs_nonneg _) (by positivity)

private def unscaledWeight (X p : ℕ) : ℝ :=
  Real.log p * tentKernel (X:ℝ) (p:ℝ) / (X:ℝ)

private theorem window_tent_identity (X Q a : ℕ) (h4 : X % 4 = 0)
    (hX : 0 < X) :
    (∑ p ∈ (primeWindow (X/2) X).filter (fun p => p % Q = a), unscaledWeight X p) =
    (integratedCount (fullPrimeClass X Q a) (fun p => Real.log p) (X:ℝ) -
      2*integratedCount (fullPrimeClass X Q a) (fun p => Real.log p) (3*(X:ℝ)/4) +
      integratedCount (fullPrimeClass X Q a) (fun p => Real.log p) ((X:ℝ)/2))/(X:ℝ) := by
  classical
  let U := fullPrimeClass X Q a
  let V := (primeWindow (X/2) X).filter (fun p => p % Q = a)
  have hsub : V ⊆ U := by
    intro p hp
    simp only [V, primeWindow, Finset.mem_filter, Finset.mem_Ioc] at hp
    simp only [U, fullPrimeClass, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.1.2, hp.2⟩
  have heq : (∑ p ∈ V, unscaledWeight X p) = ∑ p ∈ U, unscaledWeight X p := by
    apply Finset.sum_subset hsub
    intro p hp hpV
    have hp' := Finset.mem_filter.mp hp
    have hpl : p ≤ X/2 := by
      by_contra hh
      apply hpV
      have hhi : p ≤ X := by
        have hh' := Finset.mem_range.mp hp'.1
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hhi⟩, hp'.2.1⟩, hp'.2.2⟩
    have hr : (p:ℝ) ≤ (X:ℝ)/2 := by rw [← half_cast X h4]; exact_mod_cast hpl
    simp [unscaledWeight, tent_piecewise _ _ (by positivity : (0:ℝ) ≤ X), hr]
  change (∑ p ∈ V, unscaledWeight X p) = _
  rw [heq]
  unfold unscaledWeight
  rw [← Finset.sum_div, tent_count_identity]

private theorem unscaled_window_error
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (X Q a : ℕ) (h4 : X % 4 = 0) (hL : 144 ≤ X/2)
    (hQ : 0 < Q) (ha : a < Q) (hcop : Nat.Coprime a Q) :
    |(∑ p ∈ (primeWindow (X/2) X).filter (fun p => p % Q = a), unscaledWeight X p) -
      (X:ℝ)/(16*(Q.totient:ℝ))| ≤ 4*apError 200 X Q := by
  have hX : 0 < X := by omega
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hphi : (0:ℝ) < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have h0 := integrated_Cesaro_error hGRH X Q a X hQ ha hcop (by omega) le_rfl
  have h1 := integrated_Cesaro_error hGRH X Q a (3*X/4) hQ ha hcop (by omega) (by omega)
  have h2 := integrated_Cesaro_error hGRH X Q a (X/2) hQ ha hcop hL (by omega)
  rw [three_quarter_cast X h4] at h1
  rw [half_cast X h4] at h2
  rw [window_tent_identity X Q a h4 hX]
  refine (tent_error (X:ℝ) (Q.totient:ℝ) _ _ _ _ hXr hphi h0 h1 h2).trans ?_
  have heq : 4*((X:ℝ)*apError 200 X Q)/(X:ℝ) = 4*apError 200 X Q := by
    field_simp [ne_of_gt hXr] <;> ring
  rw [heq]

-- Normalization preserves the main term and hence reuses the old growth proof.
private theorem intervalLi_upper (X : ℕ) (h4 : X % 4 = 0) (hL : 2 ≤ X/2) :
    intervalLi (X/2) X ≤ (X:ℝ) := by
  let L := X/2
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hLX : (L:ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (growth_interval_integrable 2 (L:ℝ) (by norm_num) hLr)
    (growth_interval_integrable (L:ℝ) (X:ℝ) hLr hLX)
  have hmono := intervalIntegral.integral_mono_on hLX
    (growth_interval_integrable (L:ℝ) (X:ℝ) hLr hLX)
    (intervalIntegrable_const (c := (2:ℝ))) (fun t ht => by
      have ht2 : (2:ℝ) ≤ t := hLr.trans (Set.mem_Icc.mp ht).1
      have hlog := log_two_ge_half.trans (Real.log_le_log (by norm_num) ht2)
      calc
        (Real.log t)⁻¹ ≤ ((1:ℝ)/2)⁻¹ := inv_anti₀ (by norm_num) hlog
        _ = 2 := by norm_num)
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  have hhalf : (L:ℝ) = (X:ℝ)/2 := half_cast X h4
  change Li X-Li L ≤ (X:ℝ)
  unfold Li
  linarith

private def scaleWeight (X : ℕ) : ℝ := 16*intervalLi (X/2) X/(X:ℝ)
private def actualWeight (X p : ℕ) : ℝ := scaleWeight X * unscaledWeight X p

private theorem scale_bounds (X : ℕ) (h4 : X%4=0) (hL : 2 ≤ X/2) :
    0 ≤ scaleWeight X ∧ scaleWeight X ≤ 16 := by
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hpos : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hi := growth_intervalLi_lower X hL
  have hi0 : 0 ≤ intervalLi (X/2) X := (by positivity : 0 ≤ (X:ℝ)/(2*Real.log (X:ℝ))).trans hi
  unfold scaleWeight
  exact ⟨by positivity, (div_le_iff₀ hX).2 (by linarith [intervalLi_upper X h4 hL])⟩

private theorem actual_window_error
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (X Q a : ℕ) (h4 : X%4=0) (hL : 144 ≤ X/2)
    (hQ : 0 < Q) (ha : a < Q) (hcop : Nat.Coprime a Q) :
    |(∑ p ∈ (primeWindow (X/2) X).filter (fun p => p % Q = a), actualWeight X p) -
      intervalLi (X/2) X/(Q.totient:ℝ)| ≤ apError 12800 X Q := by
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hphi : (0:ℝ) < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  obtain ⟨hs0, hs16⟩ := scale_bounds X h4 (by omega)
  have h := unscaled_window_error hGRH X Q a h4 hL hQ ha hcop
  have hmain : scaleWeight X * ((X:ℝ)/(16*(Q.totient:ℝ))) = intervalLi (X/2) X/(Q.totient:ℝ) := by
    unfold scaleWeight
    field_simp [ne_of_gt hX, ne_of_gt hphi] <;> ring
  simp only [actualWeight, ← Finset.mul_sum]
  rw [← hmain, ← mul_sub, abs_mul, abs_of_nonneg hs0]
  calc
    _ ≤ 16*(4*apError 200 X Q) := mul_le_mul hs16 h (abs_nonneg _) (by norm_num)
    _ = _ := by unfold apError; ring

private theorem weighted_count_eq_concrete (X B y : ℕ) (s : List ℕ)
    (hpr : ∀ q ∈ s, Nat.Prime q) :
    (∑ p ∈ candidatePrimes (X/2) X y, actualWeight X p *
      prodMoment (indicator (projectedBad B) p) s) =
      ∑ a ∈ crtClasses B y s, ∑ p ∈ (primeWindow (X/2) X).filter
        (fun p => p % crtModulus y s = a), actualWeight X p := by
  classical
  let U := primeWindow (X/2) X
  let S := crtClasses B y s
  let Q := crtModulus y s
  have hQ := modulus_pos y s hpr
  have hcan : candidatePrimes (X/2) X y = U.filter (fun p => p % baseMod y = 1) := by
    ext p; simp [candidatePrimes, U, primeWindow, and_assoc]
  have hright : (∑ a ∈ S, ∑ p ∈ U with p % Q = a, actualWeight X p) =
      ∑ p ∈ U with p % Q ∈ S, actualWeight X p :=
    Finset.sum_fiberwise_eq_sum_filter U S (fun p => p % Q) (actualWeight X)
  change (∑ p ∈ candidatePrimes (X/2) X y, _) = ∑ a ∈ S, ∑ p ∈ U with p % Q = a, actualWeight X p
  rw [hright, hcan, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [moment_indicator]
  have hmem : p % Q ∈ S ↔ p % baseMod y = 1 ∧ ∀ q ∈ s, projectedBad B p q = true := by
    rw [mem_crtClasses_mod B y s p hQ]
    constructor
    · rintro ⟨hb,h⟩
      exact ⟨hb, fun q hq => (bad_iff_residue B p q (hpr q hq).pos).mpr (h q hq)⟩
    · rintro ⟨hb,h⟩
      exact ⟨hb, fun q hq => (bad_iff_residue B p q (hpr q hq).pos).mp (h q hq)⟩
  by_cases hb : p % baseMod y = 1 <;>
    by_cases hgood : ∀ q ∈ s, projectedBad B p q = true <;>
    simp [hmem, hb, hgood]

private theorem weighted_moment_from_GRH
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (X B y : ℕ) (h4 : X%4=0) (hL : 144 ≤ X/2) (hy : 7 ≤ y)
    (s : List ℕ) (hs : Pick s (largePrimes B y)) :
    |(∑ p ∈ candidatePrimes (X/2) X y, actualWeight X p *
      prodMoment (indicator (projectedBad B) p) s) -
      concreteMain (X/2) X y * prodMoment (concreteWeight B) s| ≤
      ((crtClasses B y s).card:ℝ) * apError 12800 X (crtModulus y s) := by
  classical
  have hp : ∀ q ∈ s, Nat.Prime q := by
    intro q hq
    have hm := (pick_sublist hs).subset hq
    have hh : q ∈ (Finset.Ioc y B).filter Nat.Prime := by simpa [largePrimes] using hm
    exact (Finset.mem_filter.mp hh).2
  obtain ⟨hQ, hred, _, hmain⟩ := concrete_crt_identities (X/2) X B y (by omega) hy s hs
  rw [weighted_count_eq_concrete X B y s hp, hmain]
  let S := crtClasses B y s
  let Q := crtModulus y s
  let f : ℕ → ℝ := fun a => ∑ p ∈ (primeWindow (X/2) X).filter (fun p => p % Q = a), actualWeight X p
  let m : ℝ := intervalLi (X/2) X/(Q.totient:ℝ)
  change |(∑ a ∈ S, f a) - (S.card:ℝ)*m| ≤ (S.card:ℝ)*apError 12800 X Q
  calc
    _ = |∑ a ∈ S, (f a-m)| := by rw [Finset.sum_sub_distrib]; simp
    _ ≤ ∑ a ∈ S, |f a-m| := by first | exact Finset.abs_sum_le_sum_abs _ _ | exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S, apError 12800 X Q := by
      apply Finset.sum_le_sum
      intro a ha
      exact actual_window_error hGRH X Q a h4 hL hQ ((mem_crtClasses_raw B y s a).mp ha).1 (hred a ha)
    _ = _ := by simp

/-- Full target using the canonical external zero-free-half-plane statement.
    The analytic input is derived from the supplied zero-free-half-plane hypothesis. -/
theorem depth_lower_bound_from_external_GRH
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : DepthLowerBound := by
  intro A hA hA2 N
  obtain ⟨X,B,y,n,e,hL,hN,hX,h4,hy,hB,heta,herr,hmargin⟩ :=
    concrete_growth A hA hA2 (max N 144) 12800 (by norm_num)
  have hL144 : 144 ≤ X/2 := by omega
  let P := candidatePrimes (X/2) X y
  let qs := largePrimes B y
  have hW : ∀ p ∈ P, 0 ≤ actualWeight X p := by
    intro p hp
    have hprime := (candidate_spec hp).2.1
    have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have htent := tent_nonneg (X:ℝ) (p:ℝ) (by positivity)
    have hs := (scale_bounds X h4 hL).1
    unfold actualWeight unscaledWeight
    positivity
  have hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, actualWeight X p * prodMoment (indicator (projectedBad B) p) s) -
        concreteMain (X/2) X y * prodMoment (concreteWeight B) s| ≤ e := by
    intro s hs hlen
    apply (weighted_moment_from_GRH hGRH X B y h4 hL144 hy s hs).trans
    apply le_trans _ (herr s hs hlen)
    have hnon : 0 ≤ apError 12800 (X/2) (crtModulus y s) := by unfold apError; positivity
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnon) (by positivity)
  obtain ⟨p,hp,_,hgood⟩ := weighted_sieve_survivor P qs (projectedBad B)
    (concreteWeight B) (actualWeight X) n (concreteMain (X/2) X y) e hW hm hmargin
  have h := candidate_spec hp
  refine ⟨p,h.2.1,by omega,candidate_840 hp,?_⟩
  intro R hR
  by_contra hn
  have hp0 : (0:ℝ) < p := by exact_mod_cast h.2.1.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast h.2.1.one_lt.le
  have hpX : (p:ℝ) ≤ X := by exact_mod_cast h.1.2
  have hdepth : (Real.log (p:ℝ))^A ≤ (B:ℝ) := by
    calc
      _ ≤ (Real.log (X:ℝ))^A := Real.rpow_le_rpow (Real.log_nonneg hp1) (Real.log_le_log hp0 hpX) hA.le
      _ ≤ _ := by rw [hB]; exact Nat.le_ceil _
  have hRB : R ≤ B := by exact_mod_cast (le_of_not_gt hn).trans hdepth
  obtain ⟨q,hq,hqy,hd⟩ := witness_large_prime p R y hR (candidate_fixed hp)
  have hRp : 0 < R := by have := hR.1; omega
  have hqB := (Nat.le_of_dvd hRp hd).trans hRB
  have hb : ProjectedForbidden B p q := ⟨R,hRB,hd,p,hR,rfl⟩
  have htrue : projectedBad B p q = true := by simp [projectedBad,hb]
  exact Bool.noConfusion (htrue.symm.trans (hgood q (largePrimes_mem hq hqy hqB)))

/-- The original critical-strip GRH statement, unchanged. -/
theorem depth_lower_bound (hGRH : DirichletGRH) : DepthLowerBound :=
  depth_lower_bound_from_external_GRH (grh_compatible hGRH)

#print axioms grh_compatible
#print axioms weighted_moment_from_GRH
#print axioms depth_lower_bound_from_external_GRH
#print axioms depth_lower_bound

/-! ## Quantitative counting extension.
The growth proof is uniform in the endpoint; beta is an explicit input.
No prime distribution assumption is added here. -/
set_option maxHeartbeats 5000000 in
open Filter in
theorem quantitative_growth (A beta : ℝ) (hA : 0 < A)
    (hbeta : A/2 < beta) (hbeta1 : beta < 1)
    (K : ℝ) (hK : 0 < K) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ (B y n : ℕ) (e : ℝ),
      144 ≤ X/2 ∧ 7 ≤ y ∧
      B = Nat.ceil ((Real.log (X : ℝ)) ^ A) ∧
      (∀ s : List ℕ, Pick s (largePrimes B y) → s.length ≤ 2*n+1 →
        ((crtClasses B y s).card : ℝ) *
          (apError K X (crtModulus y s) + apError K (X/2) (crtModulus y s)) ≤ e) ∧
      0 ≤ e ∧ 0 < Real.log (X : ℝ) ∧
      (∀ w ∈ (largePrimes B y).map (concreteWeight B), 0 ≤ w ∧ w ≤ 1/2) ∧
      4*((largePrimes B y).map (concreteWeight B)).sum ≤ (n : ℝ) ∧
      ((largePrimes B y).map (concreteWeight B)).sum ≤ (Real.log (X : ℝ))^beta ∧
      2 ≤ Real.exp ((Real.log (X : ℝ))^beta) ∧
      (Real.log (X : ℝ))^beta ≤ Real.log (X : ℝ)/64 ∧
      8*Real.log (X : ℝ) ≤ Real.exp ((Real.log (X : ℝ))^beta) ∧
      Real.exp (Real.log (X : ℝ) - 2*(Real.log (X : ℝ))^beta) ≤ concreteMain (X/2) X y ∧
      e ≤ Real.exp (5*Real.log (X : ℝ)/8) ∧
      termCount (largePrimes B y) (2*n+1) ≤ Real.exp (Real.log (X : ℝ)/16) := by
  classical
  have hA2 : A < 2 := by linarith
  have hbpos : 0 < beta := by linarith
  let eta : ℝ := min ((2-A)/8) ((beta-A/2)/(2*A))
  let b : ℝ := 1/2+eta
  let r : ℝ := A*b
  have heta : 0 < eta := by
    dsimp [eta]
    exact lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hetaUpper : eta ≤ (2-A)/8 := min_le_left _ _
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hr0 : 0 < r := mul_pos hA hb0
  have hetaBeta : eta ≤ (beta-A/2)/(2*A) := min_le_right _ _
  have hrBeta : r < beta := by
    have hm := (le_div_iff₀ (by positivity : 0 < 2*A)).mp hetaBeta
    dsimp [r, b]
    nlinarith
  have hr1 : r < 1 := hrBeta.trans hbeta1
  have hrhalf : A/2 ≤ r := by dsimp [r, b]; nlinarith [mul_nonneg hA.le heta.le]
  obtain ⟨C₁, hC₁, hcap⟩ := exists_divisor_caps eta heta
  obtain ⟨C₂, hC₂, hdens⟩ := density_sqrt_bound eta heta
  let C := C₁+C₂+1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hC1 : C₁ ≤ C := by dsimp [C]; linarith
  have hC2 : C₂ ≤ C := by dsimp [C]; linarith
  -- The same elementary sublinear-growth lemma, with t replaced by
  -- t and exponent shifted by 1-beta, yields the sharper budget.
  have hbudgetBeta : ∀ᶠ T : ℝ in Filter.atTop,
      10000*C*T^r*(1+Real.log T) ≤ T^beta := by
    filter_upwards [growth_log_power_small (r+1-beta) (10000*C) 1
      (by linarith) (by norm_num) (by positivity),
      Filter.eventually_ge_atTop (1:ℝ)] with T h T1
    have Tp : 0 < T := by linarith
    have hpow : 0 < T^(1-beta) := Real.rpow_pos_of_pos Tp _
    have heq : T^(r+1-beta) = T^r*T^(1-beta) := by
      rw [show r+1-beta = r+(1-beta) by ring, Real.rpow_add Tp]
    rw [heq, one_mul] at h
    apply (mul_le_mul_iff_left₀ hpow).mp
    calc
      (10000*C*T^r*(1+Real.log T))*T^(1-beta) ≤ T := by
        nlinarith only [h]
      _ = T^beta*T^(1-beta) := by rw [← Real.rpow_add Tp, show beta+(1-beta)=1 by ring, Real.rpow_one]
  have hlarge : ∀ᶠ T : ℝ in Filter.atTop,
      1 ≤ T ∧ 1024 ≤ T ∧ 8*K*6*(32/3:ℝ)^3 ≤ T ∧
      4*C ≤ T^(A*eta) ∧ 7 ≤ T^r ∧
      10000*C*T^r*(1+Real.log T) ≤ T/64 ∧
      10000*C*T^r*(1+Real.log T) ≤ T^beta ∧ T^beta ≤ T/64 := by
    filter_upwards [Filter.eventually_ge_atTop (max 1024 (8*K*6*(32/3:ℝ)^3)),
      growth_power_large (A*eta) (4*C) (mul_pos hA heta),
      growth_power_large r 7 hr0,
      growth_log_power_small r (10000*C) (1/64) hr1 (by norm_num) (by positivity),
      hbudgetBeta,
      growth_power_small beta 1 (1/64) hbeta1 (by norm_num) (by norm_num)] with T hT h1 h2 h3 h4 h5
    have ha := le_trans (le_max_left _ _) hT
    have hb := le_trans (le_max_right _ _) hT
    exact ⟨by linarith, ha, hb, h1, h2, by linarith only [h3], h4, by linarith only [h5]⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hlarge
  refine ⟨max 288 (Nat.ceil (Real.exp T₀)), ?_⟩
  intro X hX₀
  let T : ℝ := Real.log (X:ℝ)
  have hX288 : 288 ≤ X := (le_max_left _ _).trans hX₀
  have hL144 : 144 ≤ X/2 := by omega
  have hL : 2 ≤ X/2 := by omega
  have hX : 2 ≤ X := by omega
  have hXp : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hTX : Real.exp T = (X:ℝ) := Real.exp_log hXp
  have hTge : T₀ ≤ T := by
    have hle : Real.exp T₀ ≤ (X:ℝ) := by
      apply le_trans (Nat.le_ceil (Real.exp T₀))
      exact_mod_cast ((le_max_right 288 (Nat.ceil (Real.exp T₀))).trans hX₀)
    simpa [T] using Real.log_le_log (Real.exp_pos T₀) hle
  obtain ⟨hT1, hTbig, hTK, hTeta, hTr, hBudget, hBudgetBeta, hBetaT⟩ := hT₀ T hTge
  have hT : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hTr1 : 1 ≤ T^r := by linarith
  let B : ℕ := Nat.ceil (T^A)
  have hTA : 1 ≤ T^A := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT1 hA.le
  obtain ⟨hBlo, hBhi⟩ := growth_ceil_bounds (T^A) hTA
  change T^A ≤ (B:ℝ) at hBlo
  change (B:ℝ) ≤ 2*T^A at hBhi
  have hB1 : 1 ≤ (B:ℝ) := hTA.trans hBlo
  have hB0 : 0 < B := by exact_mod_cast (show 0 < (B:ℝ) by linarith)
  have hBr : (0:ℝ) < (B:ℝ) := by positivity
  let y : ℕ := Nat.ceil ((B:ℝ)^b)
  have hBb : 1 ≤ (B:ℝ)^b := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB1 hb0.le
  obtain ⟨hylo, hyhi⟩ := growth_ceil_bounds ((B:ℝ)^b) hBb
  change (B:ℝ)^b ≤ (y:ℝ) at hylo
  change (y:ℝ) ≤ 2*(B:ℝ)^b at hyhi
  have hyl : T^r ≤ (y:ℝ) := by
    rw [show r = A*b by rfl, Real.rpow_mul hT.le]
    exact (Real.rpow_le_rpow (by positivity) hBlo hb0.le).trans hylo
  have hy7 : 7 ≤ y := by exact_mod_cast (hTr.trans hyl)
  have hy0 : 0 < y := by omega
  have hyr : (0:ℝ) < (y:ℝ) := by positivity
  have hyupper : (y:ℝ) ≤ 4*T^r := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (B:ℝ)) hBhi hb0.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hT.le] at hh
    have hh' : (2:ℝ)^b ≤ 2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb1
    have ht := mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hT.le r)
    change (2:ℝ)^b*T^r ≤ 2*T^r at ht
    linarith [hh.trans ht]
  obtain ⟨D, hD, hDr⟩ := hcap B hB0
  let qs := largePrimes B y
  let mu := (qs.map (concreteWeight B)).sum
  have hw : ∀ w ∈ qs.map (concreteWeight B), 0 ≤ w ∧ w ≤ 1/2 := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have hqm : q ∈ (Finset.Ioc y B).filter Nat.Prime := by simpa [qs, largePrimes] using hq
    have hqp := (Finset.mem_filter.mp hqm).2
    have hqy := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqm).1).1
    have hqr : (y:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast (show y+1 ≤ q by omega)
    have hden : (y:ℝ)^2 ≤ (q:ℝ)*((q:ℝ)-1) := by nlinarith [mul_nonneg hyr.le (show 0 ≤ (q:ℝ)-(y:ℝ) by linarith), mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (show 0 ≤ (q:ℝ)-1-(y:ℝ) by linarith)]
    have hBy : (B:ℝ)^(1+2*eta) ≤ (y:ℝ)^2 := by
      calc
        _ = ((B:ℝ)^b)^2 := by
          rw [← Real.rpow_mul_natCast hBr.le]
          congr 1 <;> norm_num <;> dsimp [b] <;> ring
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hBr.le b) hylo 2
    have hBeta : 4*C ≤ (B:ℝ)^eta := by
      apply hTeta.trans
      rw [Real.rpow_mul hT.le]
      exact Real.rpow_le_rpow (by positivity) hBlo heta.le
    have hprod : 4*C*((B:ℝ)^eta*(B:ℝ)) ≤ (B:ℝ)^(1+2*eta) := by
      calc
        _ ≤ (B:ℝ)^eta*((B:ℝ)^eta*(B:ℝ)) := mul_le_mul_of_nonneg_right hBeta (by positivity)
        _ = _ := by rw [show 1+2*eta = eta+(eta+1) by ring, Real.rpow_add hBr, Real.rpow_add hBr, Real.rpow_one]
    have hDb : (D:ℝ)*(B:ℝ) ≤ 2*C*((B:ℝ)^eta*(B:ℝ)) := by
      calc
        _ ≤ (2*C₁*(B:ℝ)^eta)*(B:ℝ) := mul_le_mul_of_nonneg_right hDr hBr.le
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (show 0 ≤ (B:ℝ)^eta*(B:ℝ) by positivity)]
    have hlocal := concreteWeight_le_cap B q D hqp hD
    refine ⟨hlocal.1, hlocal.2.trans ?_⟩
    apply (div_le_iff₀ (by nlinarith : 0 < (q:ℝ)*((q:ℝ)-1))).2
    linarith [hprod.trans (hBy.trans hden)]
  have hmu0 : 0 ≤ mu := sum_nonneg_of_mem _ (fun w hw' => (hw w hw').1)
  have hmuBound : mu ≤ 4*C*T^r := by
    have h := hdens B y hB0 hy0 hylo
    have hroot := Real.rpow_le_rpow hBr.le hBhi (by norm_num : (0:ℝ) ≤ 1/2)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← Real.rpow_mul hT.le] at hroot
    have h2 : (2:ℝ)^((1:ℝ)/2) ≤ 2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/2 ≤ 1)
    have ht := Real.rpow_le_rpow_of_exponent_le hT1 hrhalf
    have hroot' : (B:ℝ)^((1:ℝ)/2) ≤ 2*T^r := by
      apply hroot.trans
      have ht' : T^(A*((1:ℝ)/2)) ≤ T^r := by convert ht using 2 <;> ring
      exact mul_le_mul h2 ht' (by positivity) (by norm_num)
    change mu ≤ 2*C₂*(B:ℝ)^((1:ℝ)/2) at h
    calc
      _ ≤ _ := h
      _ ≤ (2*C)*(2*T^r) := mul_le_mul (by linarith) hroot' (by positivity) (by positivity)
      _ = _ := by ring
  let n : ℕ := Nat.ceil (4*mu)
  let k := 2*n+1
  have hn : 4*mu ≤ (n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ) ≤ 4*mu+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*mu)).le
  have hkhi : (k:ℝ) ≤ 35*C*T^r := by
    dsimp [k]; push_cast
    have hCT : 1 ≤ C*T^r := one_le_mul_of_one_le_of_one_le hC hTr1
    linarith only [hnhi, hmuBound, hCT]
  have hlogB : Real.log (1+(B:ℝ)) ≤ 3*(1+Real.log T) := by
    have h3 : 1+(B:ℝ) ≤ 3*T^A := by linarith
    have h := Real.log_le_log (by positivity : 0 < 1+(B:ℝ)) h3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT] at h
    have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    nlinarith [mul_nonneg (sub_nonneg.mpr hA2.le) hlogT]
  have hlogy : Real.log (y:ℝ) ≤ 4*(1+Real.log T) := by
    have h := Real.log_le_log hyr hyupper
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT] at h
    have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) hlogT]
  have hlog1 : 1 ≤ 1+Real.log T := by linarith only [hlogT]
  have hU1 : 1 ≤ T^r*(1+Real.log T) := one_le_mul_of_one_le_of_one_le hTr1 hlog1
  have hU : 0 ≤ T^r*(1+Real.log T) := by linarith only [hU1]
  have hCU : 0 ≤ C*T^r*(1+Real.log T) := by
    rw [mul_assoc]
    exact mul_nonneg (by linarith only [hC]) hU
  have hsmallBudget : 1000*C*T^r*(1+Real.log T) ≤ T/64 := by
    linarith only [hCU, hBudget]
  have hkl : (k:ℝ)*Real.log (1+(B:ℝ)) ≤ T/64 := by
    calc
      _ ≤ (35*C*T^r)*(3*(1+Real.log T)) := mul_le_mul hkhi hlogB (Real.log_nonneg (by linarith only [hB1])) (by positivity)
      _ ≤ 1000*C*T^r*(1+Real.log T) := by nlinarith only [hCU]
      _ ≤ _ := hsmallBudget
  have hQ : ∀ s : List ℕ, Pick s qs → s.length ≤ k → Real.log (crtModulus y s:ℝ) ≤ T/32 := by
    intro s hs hlen
    have h := growth_log_modulus B y s hy0 hB0 hs
    have hlog840 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<840)
    have hylog : (y:ℝ)*Real.log (y:ℝ) ≤ 16*T^r*(1+Real.log T) := by
      calc
        _ ≤ (4*T^r)*(4*(1+Real.log T)) := mul_le_mul hyupper hlogy (Real.log_nonneg (by exact_mod_cast hy0)) (by positivity)
        _ = _ := by ring
    have hsl : (s.length:ℝ)*Real.log (B:ℝ) ≤ T/64 := by
      have hl := Real.log_le_log hBr (show (B:ℝ) ≤ 1+(B:ℝ) by linarith)
      exact (mul_le_mul (by exact_mod_cast hlen) hl (Real.log_nonneg hB1) (by positivity)).trans hkl
    have hbase : Real.log 840+(y:ℝ)*Real.log (y:ℝ) ≤ T/64 := by
      apply le_trans _ hsmallBudget
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hU, hU1, hylog, hlog840]
    linarith only [h, hbase, hsl]
  have hM : Real.log (baseMod y:ℝ) ≤ T/32 := by simpa [crtModulus] using hQ [] (pick_nil qs) (by simp)
  have hSmallE : 8*K*T^2 ≤ Real.exp (3*T/32) := by
    apply le_trans _ (growth_exp_ge_pow (3*T/32) (by positivity) 3)
    norm_num [Nat.factorial]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hTK) (sq_nonneg T)]
  have hSmallM : 2*T ≤ Real.exp (T/16) := by
    apply le_trans _ (growth_exp_ge_pow (T/16) (by positivity) 2)
    norm_num [Nat.factorial]
    nlinarith only [mul_nonneg (show 0 ≤ T-1024 by linarith only [hTbig]) hT.le]
  have hcount : termCount qs k ≤ Real.exp (T/16) := by
    have hlen : (qs.length:ℝ) ≤ (B:ℝ) := by exact_mod_cast growth_length_le B y
    calc
      _ ≤ (1+(qs.length:ℝ))^k := termCount_length_bound qs k
      _ ≤ (1+(B:ℝ))^k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = Real.exp ((k:ℝ)*Real.log (1+(B:ℝ))) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hT, hkl])
  let U : ℝ := T^beta
  have hMbeta : Real.log (baseMod y:ℝ) ≤ U := by
    have h := growth_log_modulus B y [] hy0 hB0 (pick_nil qs)
    have hbmod : Real.log (baseMod y:ℝ) ≤ Real.log 840+(y:ℝ)*Real.log (y:ℝ) := by
      simpa [crtModulus] using h
    have hylog : (y:ℝ)*Real.log (y:ℝ) ≤ 16*T^r*(1+Real.log T) := by
      calc
        _ ≤ (4*T^r)*(4*(1+Real.log T)) := mul_le_mul hyupper hlogy (Real.log_nonneg (by exact_mod_cast hy0)) (by positivity)
        _ = _ := by ring
    have hlog840 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<840)
    have hcost : Real.log 840 + (y:ℝ)*Real.log (y:ℝ) ≤ 10000*C*T^r*(1+Real.log T) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hU, hU1, hylog, hlog840]
    exact hbmod.trans (hcost.trans hBudgetBeta)
  have hmuBeta : mu ≤ U := by
    apply hmuBound.trans
    apply le_trans _ hBudgetBeta
    nlinarith only [mul_nonneg (show 0 ≤ C*T^r by positivity) hlogT, show 0 ≤ C*T^r by positivity]
  have hUone : 1 ≤ U := by
    dsimp [U]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT1 hbpos.le
  have hlog8T : Real.log (8*T) ≤ U := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    have hfac : 1+Real.log T ≤ T^r*(1+Real.log T) := by
      simpa using mul_le_mul_of_nonneg_right hTr1 (show 0 ≤ 1+Real.log T by linarith)
    apply le_trans _ hBudgetBeta
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hU, hfac, h8, hU1]
  have h8T : 8*T ≤ Real.exp U := by
    simpa [Real.exp_log (show 0 < 8*T by positivity)] using Real.exp_le_exp.mpr hlog8T
  have hTwoU : 2 ≤ Real.exp U := by linarith
  have hmain : Real.exp (T-2*U) ≤ concreteMain (X/2) X y := by
    have hm : 0 < baseMod y := by have := baseMod_gt_one y; omega
    have hmr : (0:ℝ) < (baseMod y:ℝ) := by exact_mod_cast hm
    have hphi : (0:ℝ) < (Nat.totient (baseMod y):ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
    have hphile : (Nat.totient (baseMod y):ℝ) ≤ Real.exp U :=
      (by exact_mod_cast Nat.totient_le (baseMod y) : (Nat.totient (baseMod y):ℝ) ≤ (baseMod y:ℝ)).trans
        (by simpa [Real.exp_log hmr] using Real.exp_le_exp.mpr hMbeta)
    have hi := growth_intervalLi_lower X hL
    change (X:ℝ)/(2*T) ≤ intervalLi (X/2) X at hi
    unfold concreteMain
    apply (le_div_iff₀ hphi).2
    apply le_trans _ hi
    apply (le_div_iff₀ (by positivity : 0 < 2*T)).2
    calc
      _ ≤ Real.exp (T-2*U)*Real.exp U*Real.exp U := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hphile (by positivity))
          (by linarith : 2*T ≤ Real.exp U) (by positivity) (by positivity)
      _ = (X:ℝ) := by rw [← Real.exp_add, ← Real.exp_add, show T-2*U+U+U=T by ring, hTX]
  refine ⟨B, y, n, Real.exp (5*T/8), hL144, hy7, rfl, ?_, (Real.exp_pos _).le,
    hT, hw, hn, hmuBeta, hTwoU, hBetaT, h8T, hmain, le_rfl, hcount⟩
  intro s hs hl
  exact growth_crt_error K hK X B y T hT rfl hL s hs (hQ s hs hl) hSmallE


/-- The exact counting set, not a set of counterexamples to the conjecture. -/
noncomputable def deepPrimes (A : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (X/2) X).filter (fun p => Nat.Prime p ∧ p % 840 = 1 ∧
    ∀ R : ℕ, Witness p R → (Real.log (p:ℝ))^A < (R:ℝ))

/-- Stronger than the former infinitude statement, for each beta>A/2. -/
def DepthCountingBound : Prop :=
  ∀ A beta : ℝ, 0 < A → A/2 < beta → beta < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X:ℝ) * Real.exp (-C*(Real.log (X:ℝ))^beta) ≤ (deepPrimes A X).card

private theorem count_compProd_indicator (qs : List ℕ) (bad : ℕ → ℕ → Bool) (p : ℕ) :
    compProd (qs.map (indicator bad p)) = if (∀ q ∈ qs, bad p q = false) then 1 else 0 := by
  classical
  induction qs with
  | nil => simp [compProd]
  | cons q qs ih =>
    by_cases hq : bad p q = false
    · simp [compProd, indicator, hq, ih]
    · have ht : bad p q = true := by cases h : bad p q <;> simp_all
      simp [compProd, indicator, ht]

/-- Finite counting bridge: keep the entire lower bound, not just positivity. -/
theorem weighted_sieve_card_lower (P : Finset ℕ) (qs : List ℕ)
    (bad : ℕ → ℕ → Bool) (w W : ℕ → ℝ) (n : ℕ) (C e U : ℝ)
    (hW : ∀ p ∈ P, 0 ≤ W p ∧ W p ≤ U)
    (hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, W p * prodMoment (indicator bad p) s) -
        C * prodMoment w s| ≤ e) :
    C * trunc (qs.map w) (2*n+1) - termCount qs (2*n+1)*e ≤
      U * ((P.filter (fun p => ∀ q ∈ qs, bad p q = false)).card : ℝ) := by
  classical
  have hlow := weighted_sieve_lower P qs bad w W n C e (fun p hp => (hW p hp).1) hm
  apply hlow.trans
  calc
    _ = ∑ p ∈ P.filter (fun p => ∀ q ∈ qs, bad p q = false), W p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [count_compProd_indicator]
      split_ifs <;> simp
    _ ≤ ∑ _p ∈ P.filter (fun p => ∀ q ∈ qs, bad p q = false), U :=
      Finset.sum_le_sum (fun p hp => (hW p (Finset.mem_filter.mp hp).1).2)
    _ = _ := by simp [mul_comm]

private theorem actualWeight_bounds (X p y : ℕ) (h4 : X % 4 = 0)
    (hL : 2 ≤ X/2) (hp : p ∈ candidatePrimes (X/2) X y) :
    0 ≤ actualWeight X p ∧ actualWeight X p ≤ 4*Real.log (X:ℝ) := by
  have h := candidate_spec hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast h.2.1.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast h.2.1.one_lt.le
  have hpX : (p:ℝ) ≤ X := by exact_mod_cast h.1.2
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog := Real.log_nonneg hp1
  have hlogX := Real.log_le_log hp0 hpX
  have ht0 := tent_nonneg (X:ℝ) (p:ℝ) hX.le
  have ht4 : tentKernel (X:ℝ) (p:ℝ) ≤ (X:ℝ)/4 := by
    rw [tent_piecewise _ _ hX.le]
    split_ifs <;> linarith
  have hscaled : tentKernel (X:ℝ) (p:ℝ)/(X:ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hX).2
    linarith
  have hs := scale_bounds X h4 hL
  unfold actualWeight unscaledWeight
  constructor
  · exact mul_nonneg hs.1 (div_nonneg (mul_nonneg hlog ht0) hX.le)
  · rw [mul_div_assoc]
    calc
      _ ≤ 16*(Real.log (X:ℝ)*(1/4)) := by
        apply mul_le_mul hs.2
        · exact mul_le_mul hlogX hscaled (div_nonneg ht0 hX.le) (hlog.trans hlogX)
        · exact mul_nonneg hlog (div_nonneg ht0 hX.le)
        · norm_num
      _ = _ := by ring

private theorem count_scalar_lower (T U C V H e : ℝ)
    (hT : 0 < T) (hU : 0 ≤ U) (hUT : U ≤ T/64)
    (h2 : 2 ≤ Real.exp U) (h8 : 8*T ≤ Real.exp U)
    (hC : Real.exp (T-2*U) ≤ C) (hV : Real.exp (-3*U) ≤ V)
    (hH : 0 ≤ H) (he : 0 ≤ e)
    (hHup : H ≤ Real.exp (T/16)) (heup : e ≤ Real.exp (5*T/8)) :
    (4*T)*Real.exp (T-6*U) ≤ C*V-H*e := by
  have hCV : Real.exp (T-5*U) ≤ C*V := by
    calc
      _ = Real.exp (T-2*U)*Real.exp (-3*U) := by rw [← Real.exp_add]; congr 1 <;> ring
      _ ≤ _ := mul_le_mul hC hV (Real.exp_pos _).le ((Real.exp_pos _).le.trans hC)
  have hHE : H*e ≤ Real.exp (T-6*U) := by
    calc
      _ ≤ Real.exp (T/16)*Real.exp (5*T/8) := mul_le_mul hHup heup he (by positivity)
      _ = Real.exp (11*T/16) := by rw [← Real.exp_add]; congr 1 <;> ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hhalf : 2*Real.exp (T-6*U) ≤ Real.exp (T-5*U) := by
    calc
      _ ≤ Real.exp U*Real.exp (T-6*U) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hmain : 8*T*Real.exp (T-6*U) ≤ Real.exp (T-5*U) := by
    calc
      _ ≤ Real.exp U*Real.exp (T-6*U) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hsub : H*e ≤ Real.exp (T-5*U)/2 := by linarith
  linarith

/-- The quantitative result at endpoints divisible by four. This is the
    natural endpoint for the exact three-term tent-kernel identity. -/
theorem depth_counting_multiples_four_external
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (A beta : ℝ) (hA : 0 < A) (hbeta : A/2 < beta) (hbeta1 : beta < 1) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → X % 4 = 0 →
      Real.exp (Real.log (X:ℝ)-6*(Real.log (X:ℝ))^beta) ≤ (deepPrimes A X).card := by
  classical
  obtain ⟨X₀, hlarge⟩ := quantitative_growth A beta hA hbeta hbeta1 12800 (by norm_num)
  refine ⟨X₀, ?_⟩
  intro X hX₀ h4
  obtain ⟨B,y,n,e,hL,hy,hB,herr,he0,hT,hw,hn,hmu,h2,hUT,h8,hC,he,hH⟩ := hlarge X hX₀
  let P := candidatePrimes (X/2) X y
  let qs := largePrimes B y
  let T := Real.log (X:ℝ)
  let U := T^beta
  let S := P.filter (fun p => ∀ q ∈ qs, projectedBad B p q = false)
  have hm : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      |(∑ p ∈ P, actualWeight X p * prodMoment (indicator (projectedBad B) p) s) -
        concreteMain (X/2) X y * prodMoment (concreteWeight B) s| ≤ e := by
    intro s hs hlen
    apply (weighted_moment_from_GRH hGRH X B y h4 hL hy s hs).trans
    apply le_trans _ (herr s hs hlen)
    have hnon : 0 ≤ apError 12800 (X/2) (crtModulus y s) := by unfold apError; positivity
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnon) (by positivity)
  have hlow := weighted_sieve_card_lower P qs (projectedBad B) (concreteWeight B)
    (actualWeight X) n (concreteMain (X/2) X y) e (4*T)
    (fun p hp => actualWeight_bounds X p y h4 (by omega) hp) hm
  have hV : Real.exp (-3*U) ≤ trunc (qs.map (concreteWeight B)) (2*n+1) := by
    have hv := trunc_half_exp _ hw n hn
    have h1 : Real.exp (-2*U) ≤ Real.exp (-2*(qs.map (concreteWeight B)).sum) :=
      Real.exp_le_exp.mpr (by change (qs.map (concreteWeight B)).sum ≤ U at hmu; linarith)
    have h3 : 2*Real.exp (-3*U) ≤ Real.exp (-2*U) := by
      calc
        _ ≤ Real.exp U*Real.exp (-3*U) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
    linarith
  have hcount : Real.exp (T-6*U) ≤ (S.card:ℝ) := by
    have hs := count_scalar_lower T U (concreteMain (X/2) X y)
      (trunc (qs.map (concreteWeight B)) (2*n+1)) (termCount qs (2*n+1)) e
      hT (by dsimp [U,T]; positivity) hUT h2 h8 hC hV (termCount_nonneg _ _) he0 hH he
    change _ ≤ (4*T)*(S.card:ℝ) at hlow
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*T)).mp
    exact hs.trans hlow
  have hsub : S ⊆ deepPrimes A X := by
    intro p hp
    obtain ⟨hp,hgood⟩ := Finset.mem_filter.mp hp
    have h := candidate_spec hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr h.1, h.2.1, candidate_840 hp, ?_⟩
    intro R hR
    by_contra hnR
    have hp0 : (0:ℝ) < p := by exact_mod_cast h.2.1.pos
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast h.2.1.one_lt.le
    have hpX : (p:ℝ) ≤ X := by exact_mod_cast h.1.2
    have hdepth : (Real.log (p:ℝ))^A ≤ (B:ℝ) := by
      calc
        _ ≤ (Real.log (X:ℝ))^A := Real.rpow_le_rpow (Real.log_nonneg hp1) (Real.log_le_log hp0 hpX) hA.le
        _ ≤ _ := by rw [hB]; exact Nat.le_ceil _
    have hRB : R ≤ B := by exact_mod_cast (le_of_not_gt hnR).trans hdepth
    obtain ⟨q,hq,hqy,hd⟩ := witness_large_prime p R y hR (candidate_fixed hp)
    have hRp : 0 < R := by have := hR.1; omega
    have hqB := (Nat.le_of_dvd hRp hd).trans hRB
    have hb : ProjectedForbidden B p q := ⟨R,hRB,hd,p,hR,rfl⟩
    have ht : projectedBad B p q = true := by simp [projectedBad,hb]
    exact Bool.noConfusion (ht.symm.trans (hgood q (largePrimes_mem hq hqy hqB)))
  exact hcount.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- Rounding down the endpoint loses at most three integers at the lower
    endpoint. The witness predicate does not depend on X. -/
private theorem deepPrimes_rounding (A : ℝ) (X Y : ℕ) (hYX : Y ≤ X) (hgap : X ≤ Y+3) :
    (deepPrimes A Y).card ≤ (deepPrimes A X).card + 3 := by
  classical
  have hsub : deepPrimes A Y ⊆ deepPrimes A X ∪ Finset.Ioc (Y/2) (X/2) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp h.1
    apply Finset.mem_union.mpr
    by_cases hh : X/2 < p
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh,hi.2.trans hYX⟩,h.2⟩
    · right
      exact Finset.mem_Ioc.mpr ⟨hi.1,le_of_not_gt hh⟩
  calc
    _ ≤ (deepPrimes A X ∪ Finset.Ioc (Y/2) (X/2)).card := Finset.card_le_card hsub
    _ ≤ (deepPrimes A X).card + (Finset.Ioc (Y/2) (X/2)).card := Finset.card_union_le _ _
    _ ≤ _ := by rw [Nat.card_Ioc]; omega

/-- Remove the endpoint restriction and retain an explicit constant. -/
theorem depth_counting_from_external_GRH
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : DepthCountingBound := by
  intro A beta hA hbeta hbeta1
  have hb : 0 < beta := by linarith
  obtain ⟨X₀, hlarge⟩ := depth_counting_multiples_four_external hGRH A beta hA hbeta hbeta1
  have hEventually : ∀ᶠ T : ℝ in Filter.atTop, 64 ≤ T ∧ 1 ≤ T^beta ∧ T^beta ≤ T/64 := by
    filter_upwards [Filter.eventually_ge_atTop (64:ℝ),growth_power_large beta 1 hb,
      growth_power_small beta 1 (1/64) hbeta1 (by norm_num) (by norm_num)] with T hT h1 h2
    exact ⟨hT,h1,by linarith only [h2]⟩
  obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.1 hEventually
  refine ⟨8,by norm_num,max (X₀+8) (Nat.ceil (Real.exp T₀)),?_⟩
  intro X hX
  let Y := 4*(X/4)
  have hX8 : X₀+8 ≤ X := (le_max_left _ _).trans hX
  have hYX : Y ≤ X := by dsimp [Y]; omega
  have hgap : X ≤ Y+3 := by dsimp [Y]; omega
  have hY0 : X₀ ≤ Y := by omega
  have hY4 : Y % 4 = 0 := by dsimp [Y]; omega
  have hYp : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hXp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hTge : T₀ ≤ Real.log (X:ℝ) := by
    have hc : Nat.ceil (Real.exp T₀) ≤ X := (le_max_right _ _).trans hX
    have hle : Real.exp T₀ ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc)
    simpa using Real.log_le_log (Real.exp_pos T₀) hle
  let T := Real.log (X:ℝ)
  let U := T^beta
  obtain ⟨hT,hU,hUT⟩ := hT₀ T hTge
  have hTY : Real.log (Y:ℝ) ≤ T := Real.log_le_log hYp (by exact_mod_cast hYX)
  have hTYlower : T-1 ≤ Real.log (Y:ℝ) := by
    have h2 : (X:ℝ) ≤ 2*(Y:ℝ) := by exact_mod_cast (show X ≤ 2*Y by omega)
    have hh := Real.log_le_log hXp h2
    rw [Real.log_mul (by norm_num) hYp.ne'] at hh
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change Real.log (X:ℝ)-1 ≤ _
    linarith
  have hTY0 : 0 ≤ Real.log (Y:ℝ) := by linarith
  have hUY : (Real.log (Y:ℝ))^beta ≤ U := Real.rpow_le_rpow hTY0 hTY hb.le
  have hcompare : Real.exp (T-7*U) ≤ Real.exp (Real.log (Y:ℝ)-6*(Real.log (Y:ℝ))^beta) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlargeY := hlarge Y hY0 hY4
  have hround : ((deepPrimes A Y).card:ℝ) ≤ (deepPrimes A X).card + 3 := by
    exact_mod_cast deepPrimes_rounding A X Y hYX hgap
  have hExpU : 2 ≤ Real.exp U := by
    have he := Real.add_one_le_exp U
    linarith
  have htarget3 : 3 ≤ Real.exp (T-8*U) := by
    have he := Real.add_one_le_exp (T-8*U)
    linarith
  have hdouble : 2*Real.exp (T-8*U) ≤ Real.exp (T-7*U) := by
    calc
      _ ≤ Real.exp U*Real.exp (T-8*U) := mul_le_mul_of_nonneg_right hExpU (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hfinal : Real.exp (T-8*U) ≤ (deepPrimes A X).card := by
    linarith [hcompare.trans (hlargeY.trans hround)]
  change (X:ℝ)*Real.exp (-8*U) ≤ _
  calc
    _ = Real.exp T * Real.exp (-8*U) := by rw [show Real.exp T = (X:ℝ) from Real.exp_log hXp]
    _ = Real.exp (T-8*U) := by rw [← Real.exp_add]; congr 1 <;> ring
    _ ≤ _ := hfinal

/-- The counting theorem in the original critical-strip GRH formulation. -/
theorem depth_counting_bound (hGRH : DirichletGRH) : DepthCountingBound :=
  depth_counting_from_external_GRH (grh_compatible hGRH)

#print axioms quantitative_growth
#print axioms weighted_sieve_card_lower
#print axioms depth_counting_multiples_four_external
#print axioms depth_counting_bound


/-- A direct quantified form of the lower half of E_A(X)=X^{1-o(1)}. -/
def DepthCountingPower : Prop :=
  ∀ A : ℝ, 0 < A → A < 2 → ∀ eps : ℝ, 0 < eps →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X:ℝ)^(1-eps) ≤ (deepPrimes A X).card

theorem depth_counting_power (hGRH : DirichletGRH) : DepthCountingPower := by
  intro A hA hA2 eps heps
  let beta : ℝ := (A/2+1)/2
  have hb : A/2 < beta := by dsimp [beta]; linarith
  have hb1 : beta < 1 := by dsimp [beta]; linarith
  obtain ⟨C,hC,X₀,hcount⟩ := depth_counting_bound hGRH A beta hA hb hb1
  obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.1 (growth_power_small beta C eps hb1 heps hC.le)
  refine ⟨max (max X₀ 2) (Nat.ceil (Real.exp T₀)),?_⟩
  intro X hX
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 2).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right X₀ 2).trans ((le_max_left _ _).trans hX)
  have hXp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hceil : Nat.ceil (Real.exp T₀) ≤ X := (le_max_right _ _).trans hX
  have hle : Real.exp T₀ ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hT : T₀ ≤ Real.log (X:ℝ) := by simpa using Real.log_le_log (Real.exp_pos T₀) hle
  have hsmall := hT₀ (Real.log (X:ℝ)) hT
  calc
    _ = Real.exp (Real.log (X:ℝ)*(1-eps)) := Real.rpow_def_of_pos hXp _
    _ ≤ Real.exp (Real.log (X:ℝ)-C*(Real.log (X:ℝ))^beta) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = (X:ℝ)*Real.exp (-C*(Real.log (X:ℝ))^beta) := by
      simp only [sub_eq_add_neg, Real.exp_add, Real.exp_log hXp, neg_mul]
    _ ≤ _ := hcount X hX₀

theorem deepPrimes_card_le (A : ℝ) (X : ℕ) : (deepPrimes A X).card ≤ X := by
  classical
  calc
    _ ≤ (Finset.Ioc (X/2) X).card := Finset.card_filter_le _ _
    _ ≤ X := by rw [Nat.card_Ioc]; omega

#print axioms depth_counting_power

end
end ESCDepthMain



/-!
# Endpoint project: finite estimates

This section establishes the compatible projection, the residue-box bounds,
and the finite estimates used by the endpoint counting argument below.
-/

namespace ESCDepthEndpoint
open ESCDepthMain
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- The depth threshold used in the endpoint counting theorem. -/
def endpointDepth (delta : ℝ) (p : ℕ) : ℝ :=
  (Real.log (p : ℝ))^2 * (Real.log (Real.log (p : ℝ)))^(1-delta)

def endpointPrimes (delta : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (X/2) X).filter (fun p => Nat.Prime p ∧ p % 840 = 1 ∧
    ∀ R : ℕ, Witness p R → endpointDepth delta p < (R : ℝ))

def EndpointCountingBound : Prop :=
  ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) * Real.exp (-C * Real.log (X : ℝ) /
        (Real.log (Real.log (X : ℝ)))^(delta/2)) ≤ (endpointPrimes delta X).card

/-- Projection retaining the compatibility of the small cofactor s.
    In particular p' is not an arbitrary witness residue. -/
def CompatibleBad (B y q b : ℕ) : Prop :=
  ∃ s p' k : ℕ, 0 < s ∧ s ≤ y ∧ q*s ≤ B ∧
    p' = 1+s*k ∧ Witness p' (q*s) ∧ p' % q = b

def compatibleClasses (B y q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range q).filter (CompatibleBad B y q)

def compatibleWeight (B y q : ℕ) : ℝ :=
  ((compatibleClasses B y q).card : ℝ) / ((q : ℝ)-1)

/-- All witnesses have a prime divisor carrying a negative Jacobi symbol. -/
theorem negative_factor_above (p R z : ℕ) (hw : Witness p R)
    (hsmall : ∀ q : ℕ, Nat.Prime q → q ≤ z → jacobiSym (p : ℤ) q = 1) :
    ∃ q : ℕ, Nat.Prime q ∧ z < q ∧ q ∣ R := by
  obtain ⟨q,hq,hd,hj⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one (witness_jacobi p R hw)
  refine ⟨q,hq,?_,hd⟩
  by_contra hn
  have hh := hsmall q hq (le_of_not_gt hn)
  rw [hh] at hj
  norm_num at hj

/-- Coverage using the actual compatible projection (not the old projection). -/
theorem compatible_coverage (B y z p R : ℕ) (hp : 0 < p)
    (hByz : B ≤ y*z) (hR : R ≤ B) (hw : Witness p R)
    (hsmall : ∀ q : ℕ, Nat.Prime q → q ≤ z → jacobiSym (p : ℤ) q = 1)
    (hbase : ∀ s : ℕ, 0 < s → s ≤ y → s ∣ p-1) :
    ∃ q : ℕ, Nat.Prime q ∧ z < q ∧ q ≤ B ∧
      p % q ∈ compatibleClasses B y q := by
  classical
  obtain ⟨q,hq,hqz,hd⟩ := negative_factor_above p R z hw hsmall
  obtain ⟨s,hs⟩ := hd
  have hRpos : 0 < R := by have := hw.1; omega
  have hspos : 0 < s := by
    by_contra hn
    have hz : s = 0 := by omega
    simp [hz] at hs
    omega
  have hqs : q*s ≤ B := by rwa [← hs]
  have hsy : s ≤ y := by
    by_contra hn
    have hlt : y < s := by omega
    have h1 : z*s ≤ q*s := Nat.mul_le_mul_right s (le_of_lt hqz)
    have h2 : y*z < s*z := Nat.mul_lt_mul_of_pos_right hlt (by
      by_contra hz
      have : z = 0 := by omega
      simp [this] at hByz
      omega)
    rw [Nat.mul_comm s z] at h2
    omega
  obtain ⟨k,hk⟩ := hbase s hspos hsy
  have hpk : p = 1+s*k := by omega
  have hw' : Witness p (q*s) := by rw [← hs]; exact hw
  refine ⟨q,hq,hqz,(Nat.le_of_dvd hRpos ⟨s,hs⟩).trans hR,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq.pos),
    ⟨s,p,k,hspos,hsy,hqs,hpk,hw',rfl⟩⟩

/-- Every member of the compatible projection is a quadratic nonresidue.
    This is the reason the local bad density never needs a separate
    high-density-prime treatment. -/
theorem compatible_negative (B y q b : ℕ) (hq : Nat.Prime q) (hyq : y < q)
    (hb : b ∈ compatibleClasses B y q) : jacobiSym (b : ℤ) q = -1 := by
  classical
  obtain ⟨hbq,s,p,k,hs,hsy,hB,hpk,hw,hmod⟩ := Finset.mem_filter.mp hb
  obtain ⟨r,hr,hrdvd,hrneg⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one (witness_jacobi p (q*s) hw)
  have hrq : r = q := by
    rcases hr.dvd_mul.mp hrdvd with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
    · obtain ⟨j,hj⟩ := hd
      have hprepr : p = 1+r*(j*k) := by rw [hpk,hj]; ring
      have hrmod : p % r = 1 := by
        rw [hprepr, Nat.add_mod]
        simp [Nat.mod_eq_of_lt hr.one_lt]
      have hrmodZ : (p : ℤ) % (r : ℤ) = 1 := by exact_mod_cast hrmod
      rw [jacobiSym.mod_left (p : ℤ) r, hrmodZ, jacobiSym.one_left] at hrneg
      norm_num at hrneg
  subst r
  have hmodZ : (p : ℤ) % (q : ℤ) = (b : ℤ) := by exact_mod_cast hmod
  rwa [jacobiSym.mod_left (p : ℤ) q, hmodZ] at hrneg

/-- Multiplication by any member of a nonempty negative-character set
    sends it injectively into the disjoint positive-character set. -/
theorem compatible_card_half (B y q : ℕ) (hq : Nat.Prime q) (hyq : y < q) :
    2*(compatibleClasses B y q).card ≤ q-1 := by
  classical
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  let A := compatibleClasses B y q
  let S := A.image (fun b : ℕ => (b : ZMod q))
  have hinj : Set.InjOn (fun b : ℕ => (b : ZMod q)) ↑A := by
    intro a ha b hb hab
    have ha' : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using he
  have hcard : S.card = A.card := Finset.card_image_of_injOn hinj
  have hneg : ∀ a ∈ S, quadraticChar (ZMod q) a = -1 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    have hj := compatible_negative B y q b hq hyq hb
    rw [← jacobiSym.legendreSym.to_jacobiSym q (b:ℤ)] at hj
    simpa [legendreSym] using hj
  by_cases hS : S.Nonempty
  · obtain ⟨c,hc⟩ := hS
    have hzero : ∀ x ∈ S, x ≠ 0 := by
      intro x hx hz
      have h := hneg x hx
      rw [hz,quadraticChar_zero] at h
      norm_num at h
    have hc0 := hzero c hc
    let T := S.image (fun x => c*x)
    have hT : T.card = S.card := Finset.card_image_of_injective S
      (fun _ _ h => mul_left_cancel₀ hc0 h)
    have hd : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      have h := hneg (c*x) ha
      rw [map_mul,hneg c hc,hneg x hx] at h
      norm_num at h
    have hsub : S ∪ T ⊆ (Finset.univ : Finset (ZMod q)).erase 0 := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      rcases Finset.mem_union.mp ha with h | h
      · exact hzero a h
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        exact mul_ne_zero hc0 (hzero x hx)
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd,hT,hcard] at h
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0),Finset.card_univ,ZMod.card] at h
    change 2*A.card ≤ q-1
    omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    rw [hcard] at h0
    change 2*A.card ≤ q-1
    simp [h0]

theorem compatibleWeight_half (B y q : ℕ) (hq : Nat.Prime q) (hyq : y < q) :
    compatibleWeight B y q ≤ 1/2 := by
  unfold compatibleWeight
  have hqR : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have h := compatible_card_half B y q hq hyq
  have hcast : (2:ℝ)*(compatibleClasses B y q).card ≤ (q:ℝ)-1 := by
    have hh : (2:ℝ)*(compatibleClasses B y q).card+1 ≤ (q:ℝ) := by
      exact_mod_cast (show 2*(compatibleClasses B y q).card + 1 ≤ q by omega)
    linarith
  apply (div_le_iff₀ (sub_pos.mpr hqR)).2
  linarith

/-- Compatible triples: all three congruences are retained. -/
def GoodTriple (s a t h : ℕ) : Prop :=
  0 < a ∧ 0 < t ∧ 0 < h ∧ s ∣ a+t ∧ s ∣ 4*a^2*h+1 ∧ s ∣ 4*t^2*h+1

/-- The witness equation and p = 1 mod s force BOTH symmetric quadratic
    congruences. -/
theorem compatible_triple (q s p k : ℕ) (hp : p = 1+s*k)
    (hw : Witness p (q*s)) :
    ∃ a t h : ℕ, 4*a*t*h = q*s+1 ∧ GoodTriple s a t h := by
  obtain ⟨hR,a,t,ha,ht,hat,hpt⟩ := hw
  obtain ⟨h,hh⟩ := hat
  have hfour : q*s+1 = 4*(a*t*h) := by omega
  have hhpos : 0 < h := by
    by_contra hn
    have hz : h = 0 := by omega
    simp [hz] at hfour
  have hprod : 4*a*t*h = q*s+1 := by rw [hfour]; ring
  have hdR : s ∣ q*s := dvd_mul_left s q
  have hds : s ∣ p*t+a := dvd_trans hdR hpt
  have hterm : s ∣ s*(k*t) := dvd_mul_right s (k*t)
  have hsum : p*t+a = (a+t)+s*(k*t) := by rw [hp]; ring
  have hsadd : s ∣ a+t := by
    have hh' := Nat.dvd_sub hds hterm
    rwa [show p*t+a-s*(k*t) = a+t by omega] at hh'
  have hmulA : s ∣ (4*a*h)*(a+t) :=
    dvd_trans hsadd (dvd_mul_left (a+t) (4*a*h))
  have hmulT : s ∣ (4*t*h)*(a+t) :=
    dvd_trans hsadd (dvd_mul_left (a+t) (4*t*h))
  have heqA : (4*a*h)*(a+t) = (4*a^2*h+1)+q*s := by
    calc
      _ = 4*a^2*h+4*a*t*h := by ring
      _ = _ := by rw [hprod]; ring
  have heqT : (4*t*h)*(a+t) = (4*t^2*h+1)+q*s := by
    calc
      _ = 4*t^2*h+4*a*t*h := by ring
      _ = _ := by rw [hprod]; ring
  have hA : s ∣ 4*a^2*h+1 := by
    have hh' := Nat.dvd_sub hmulA hdR
    rwa [show (4*a*h)*(a+t)-q*s = 4*a^2*h+1 by omega] at hh'
  have hT : s ∣ 4*t^2*h+1 := by
    have hh' := Nat.dvd_sub hmulT hdR
    rwa [show (4*t*h)*(a+t)-q*s = 4*t^2*h+1 by omega] at hh'
  exact ⟨a,t,h,hprod,ha,ht,hhpos,hsadd,hA,hT⟩

/-- If v dominates any two coordinates, then s ≤ 5 v³. This is
    the crucial lower bound on the middle coordinate in a sorted triple. -/
theorem middle_cube (s a t h v : ℕ) (hg : GoodTriple s a t h)
    (hv : (a ≤ v ∧ t ≤ v) ∨ (a ≤ v ∧ h ≤ v) ∨ (t ≤ v ∧ h ≤ v)) :
    s ≤ 5*v^3 := by
  rcases hg with ⟨ha,ht,hh,hsum,hA,hT⟩
  have hv1 : 1 ≤ v := by rcases hv with h' | h' | h' <;> omega
  have hv3 : 1 ≤ v^3 := by
    have h : 0 < v := by omega
    exact Nat.succ_le_iff.mpr (pow_pos h 3)
  have hvle : v ≤ v^3 := by
    calc
      v = v*1 := by simp
      _ ≤ v*(v*v) := Nat.mul_le_mul_left v (Nat.mul_le_mul hv1 hv1)
      _ = _ := by ring
  rcases hv with hat | hah | hth
  · have hle := Nat.le_of_dvd (by omega : 0 < a+t) hsum
    omega
  · have hle := Nat.le_of_dvd (by positivity : 0 < 4*a^2*h+1) hA
    have hprod : a^2*h ≤ v^3 := by
      calc
        a^2*h ≤ v^2*v := Nat.mul_le_mul (by simpa only [pow_two] using Nat.mul_le_mul hah.1 hah.1) hah.2
        _ = _ := by ring
    calc
      s ≤ 4*a^2*h+1 := hle
      _ = 4*(a^2*h)+1 := by ring
      _ ≤ 4*v^3+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hprod) 1
      _ ≤ 5*v^3 := by omega
  · have hle := Nat.le_of_dvd (by positivity : 0 < 4*t^2*h+1) hT
    have hprod : t^2*h ≤ v^3 := by
      calc
        t^2*h ≤ v^2*v := Nat.mul_le_mul (by simpa only [pow_two] using Nat.mul_le_mul hth.1 hth.1) hth.2
        _ = _ := by ring
    calc
      s ≤ 4*t^2*h+1 := hle
      _ = 4*(t^2*h)+1 := by ring
      _ ≤ 4*v^3+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hprod) 1
      _ ≤ 5*v^3 := by omega

/-- Sorted triple hyperbola bounds (integer formulation). -/
theorem sorted_pair_size (u v w N : ℕ) (huv : u ≤ v) (hvw : v ≤ w)
    (hN : u*v*w ≤ N) : u^3 ≤ N ∧ (u*v)^3 ≤ N^2 := by
  have huw := huv.trans hvw
  constructor
  · calc
      u^3 = u*(u*u) := by ring
      _ ≤ u*(v*w) := Nat.mul_le_mul_left u (Nat.mul_le_mul huv huw)
      _ = u*v*w := by ring
      _ ≤ N := hN
  · have hv : u*v ≤ w*w := Nat.mul_le_mul huw hvw
    calc
      (u*v)^3 = (u*v)^2*(u*v) := by ring
      _ ≤ (u*v)^2*(w*w) := Nat.mul_le_mul_left _ hv
      _ = (u*v*w)^2 := by ring
      _ ≤ N^2 := by gcongr

/-- Quotient/residue encoding counts a union of residue classes in [0,V]. -/
theorem residue_box_card (s V : ℕ) (F : Finset ℕ) (hs : 0 < s) :
    ((Finset.range (V+1)).filter (fun n => n % s ∈ F)).card ≤
      (V/s+1)*F.card := by
  classical
  let C := (Finset.range (V/s+1)).product F
  let f : ℕ × ℕ → ℕ := fun x => x.2+s*x.1
  have hsub : (Finset.range (V+1)).filter (fun n => n % s ∈ F) ⊆ C.image f := by
    intro n hn
    obtain ⟨hnV,hnF⟩ := Finset.mem_filter.mp hn
    have hnle : n ≤ V := by have := Finset.mem_range.mp hnV; omega
    refine Finset.mem_image.mpr ⟨(n/s,n%s),Finset.mem_product.mpr ⟨?_,hnF⟩,?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnle))
    · exact Nat.mod_add_div n s
  calc
    _ ≤ (C.image f).card := Finset.card_le_card hsub
    _ ≤ C.card := Finset.card_image_le
    _ = _ := by simp [C,Finset.card_product]

/-- A dependent triple box. R(u) is the set of allowed residues for v;
    S(u,v) is the set of allowed residues for w. The proof counts an image
    of finite unions; it needs no root-count or distribution theorem. -/
def residueTripleBox (s U V W : ℕ) (R : ℕ → Finset ℕ)
    (S : ℕ → ℕ → Finset ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (Finset.range (U+1)).biUnion (fun u =>
    ((Finset.range (V+1)).filter (fun v => v % s ∈ R u)).biUnion (fun v =>
      ((Finset.range (W+1)).filter (fun w => w % s ∈ S u v)).image
        (fun w => (u,v,w))))

theorem residue_triple_box_card (s U V W D : ℕ) (hs : 0 < s)
    (R : ℕ → Finset ℕ) (S : ℕ → ℕ → Finset ℕ)
    (hR : ∀ u, (R u).card ≤ D) (hS : ∀ u v, (S u v).card ≤ 1) :
    (residueTripleBox s U V W R S).card ≤
      (U+1)*((V/s+1)*D)* (W/s+1) := by
  classical
  unfold residueTripleBox
  have hinner : ∀ u v : ℕ,
      (((Finset.range (W+1)).filter (fun w => w % s ∈ S u v)).image
        (fun w => (u,v,w))).card ≤ W/s+1 := by
    intro u v
    calc
      _ ≤ ((Finset.range (W+1)).filter (fun w => w % s ∈ S u v)).card :=
        Finset.card_image_le
      _ ≤ (W/s+1)*(S u v).card := residue_box_card s W (S u v) hs
      _ ≤ (W/s+1)*1 := Nat.mul_le_mul_left _ (hS u v)
      _ = _ := by simp
  have hmid : ∀ u : ℕ,
      (((Finset.range (V+1)).filter (fun v => v % s ∈ R u)).biUnion (fun v =>
        ((Finset.range (W+1)).filter (fun w => w % s ∈ S u v)).image
          (fun w => (u,v,w)))).card ≤ ((V/s+1)*D)*(W/s+1) := by
    intro u
    refine (Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => hinner u v)).trans ?_
    apply Nat.mul_le_mul_right
    exact (residue_box_card s V (R u) hs).trans (Nat.mul_le_mul_left _ (hR u))
  calc
    _ ≤ (Finset.range (U+1)).card * (((V/s+1)*D)*(W/s+1)) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hmid u)
    _ = _ := by simp [Nat.mul_assoc]

/-- Algebraic form of the dyadic box estimate.  The symbols r and n can
    subsequently be instantiated with s^(1/3) and (Q*s)^(1/3).
    No assumption on the distribution of primes appears here. -/
theorem box_scalar (Q s U V W r n : ℝ)
    (hQ : 0 ≤ Q) (hs : 0 < s) (hU : 0 ≤ U) (hV : 0 < V)
    (hW : 0 ≤ W) (hr : 0 < r) (hrs : r ≤ s) (hrV : r ≤ 2*V)
    (hprod : U*V*W ≤ 8*Q*s) (hpair : U*V ≤ 4*n^2)
    (hfirst : U ≤ 2*n) :
    U*(V/s+1)*(W/s+1) ≤ 24*Q/r + 4*n^2/s + 2*n := by
  have hp1 : U*V*W/s ≤ 8*Q := (div_le_iff₀ hs).2 hprod
  have h1 : U*V*W/s/s ≤ 8*Q/r := by
    calc
      _ ≤ 8*Q/s := div_le_div_of_nonneg_right hp1 hs.le
      _ ≤ 8*Q/r := by
        apply (div_le_div_iff₀ hs hr).2
        exact mul_le_mul_of_nonneg_left hrs (by positivity)
  have hp2 : U*W/s ≤ 8*Q/V := by
    apply (div_le_div_iff₀ hs hV).2
    calc
      U*W*V = U*V*W := by ring
      _ ≤ _ := hprod
  have h2 : U*W/s ≤ 16*Q/r := hp2.trans (by
    apply (div_le_div_iff₀ hV hr).2
    nlinarith [mul_le_mul_of_nonneg_left hrV (show 0 ≤ 8*Q by positivity)])
  have h3 : U*V/s ≤ 4*n^2/s := div_le_div_of_nonneg_right hpair hs.le
  calc
    U*(V/s+1)*(W/s+1) = U*V*W/s/s+U*W/s+U*V/s+U := by ring
    _ ≤ 8*Q/r+16*Q/r+4*n^2/s+2*n := add_le_add (add_le_add (add_le_add h1 h2) h3) hfirst
    _ = 24*Q/r+4*n^2/s+2*n := by ring

/-- Normalized binary character averaging.  This abstracts the expansion
    of ∏(1+χ_q(p))/2 without paying a factor 2^#q in the error bound. -/
def binaryAverage {ι : Type*} (F : (ι → ℂ) → ℂ) :
    List (ι → ℂ) → (ι → ℂ) → ℂ
  | [], g => F g
  | f::fs, g => (binaryAverage F fs g +
      binaryAverage F fs (fun p => g p*f p))/2

def binaryMask {ι : Type*} (fs : List (ι → ℂ)) (p : ι) : ℂ :=
  (fs.map (fun f => (1+f p)/2)).prod

theorem binaryAverage_sum {ι : Type*} (P : Finset ι) (W : ι → ℂ)
    (fs : List (ι → ℂ)) (g : ι → ℂ) :
    binaryAverage (fun h => ∑ p ∈ P, W p*h p) fs g =
      ∑ p ∈ P, W p*g p*binaryMask fs p := by
  induction fs generalizing g with
  | nil => simp [binaryAverage,binaryMask]
  | cons f fs ih =>
    rw [binaryAverage,ih,ih]
    simp only [binaryMask,List.map_cons,List.prod_cons]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    ring

/-- If all leaf moments have error ≤ E then the normalized average has
    error ≤ E as well. Define the leaf predicate recursively so no
    combinatorial enumeration theorem is needed. -/
def LeafBound {ι : Type*} (F G : (ι → ℂ) → ℂ) (E : ℝ) :
    List (ι → ℂ) → (ι → ℂ) → Prop
  | [], g => ‖F g-G g‖ ≤ E
  | f::fs, g => LeafBound F G E fs g ∧
      LeafBound F G E fs (fun p => g p*f p)

theorem binaryAverage_error {ι : Type*} (F G : (ι → ℂ) → ℂ) (E : ℝ)
    (fs : List (ι → ℂ)) (g : ι → ℂ) (h : LeafBound F G E fs g) :
    ‖binaryAverage F fs g-binaryAverage G fs g‖ ≤ E := by
  induction fs generalizing g with
  | nil => exact h
  | cons f fs ih =>
    rcases h with ⟨h0,h1⟩
    have e0 := ih g h0
    have e1 := ih (fun p => g p*f p) h1
    rw [binaryAverage,binaryAverage]
    rw [show (binaryAverage F fs g + binaryAverage F fs (fun p => g p*f p))/2 -
        (binaryAverage G fs g + binaryAverage G fs (fun p => g p*f p))/2 =
        ((binaryAverage F fs g-binaryAverage G fs g)+
          (binaryAverage F fs (fun p => g p*f p)-
            binaryAverage G fs (fun p => g p*f p)))/2 by ring]
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    exact (norm_add_le _ _).trans (by linarith)

/-- Remaining number-theoretic obligation: the global, compatible-projection
    density estimate. It is a proposition, NOT an assumed theorem. -/
def GlobalDensityBound : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 < C ∧
    ∀ B y z : ℕ, 1 ≤ y → y ≤ z → z*z > B → B ≤ y*z →
      (∑ q ∈ (Finset.Ioc z B).filter Nat.Prime, compatibleWeight B y q)
        ≤ C*(B:ℝ)^((1:ℝ)/3+eps)

/-- Remaining ultimate obligation. No proof of this proposition is asserted. -/
def GRHEndpointTheorem : Prop := DirichletGRH → EndpointCountingBound

#print axioms compatible_coverage
#print axioms compatible_negative
#print axioms compatible_card_half
#print axioms compatibleWeight_half
#print axioms compatible_triple
#print axioms middle_cube
#print axioms residue_triple_box_card
#print axioms box_scalar
#print axioms binaryAverage_sum
#print axioms binaryAverage_error

end
end ESCDepthEndpoint


/-!
Alternative global estimate: count the two smallest factors FIRST.
No bound for roots of a quadratic congruence, and no dyadic boxes, are needed.
This is proof source, not a kernel-checked build report.
-/
namespace ESCDepthEndpoint
open scoped BigOperators
open ESCDepthMain
noncomputable section
set_option maxHeartbeats 2000000

private def pairPoly (i : Fin 3) (u v : ℕ) : ℕ :=
  if i = 0 then u+v else 4*u^2*v+1

-- i=0: (a,t,h)=(u,v,w); i=1: (u,w,v); i=2: (w,u,v).
private def pairA (i : Fin 3) (u v w : ℕ) : ℕ := if i = 2 then w else u
private def pairT (i : Fin 3) (u v w : ℕ) : ℕ := if i = 0 then v else if i = 1 then w else u

private theorem ordered_pair (a t h : ℕ) :
    ∃ i : Fin 3, ∃ u v w : ℕ,
      pairA i u v w = a ∧ pairT i u v w = t ∧
      u*v*w = a*t*h ∧ u ≤ w ∧ v ≤ w ∧
      (∀ s, GoodTriple s a t h → s ∣ pairPoly i u v) ∧
      (u = a ∨ u = t) := by
  by_cases hh : a ≤ h ∧ t ≤ h
  · refine ⟨0,a,t,h,by simp [pairA],by simp [pairT],rfl,hh.1,hh.2,?_,Or.inl rfl⟩
    intro s hg
    simpa [pairPoly] using hg.2.2.2.1
  · by_cases ht : a ≤ t ∧ h ≤ t
    · refine ⟨1,a,h,t,by simp [pairA],by simp [pairT],by ring,ht.1,ht.2,?_,Or.inl rfl⟩
      intro s hg
      simpa [pairPoly] using hg.2.2.2.2.1
    · refine ⟨2,t,h,a,by simp [pairA],by simp [pairT],by ring,?_,?_,?_,Or.inr rfl⟩
      · omega
      · omega
      · intro s hg
        simpa [pairPoly] using hg.2.2.2.2.2

private theorem pair_cube (u v w B : ℕ) (hu : u ≤ w) (hv : v ≤ w)
    (hp : u*v*w ≤ B) : (u*v)^3 ≤ B^2 := by
  calc
    (u*v)^3 = (u*v)^2*(u*v) := by ring
    _ ≤ (u*v)^2*(w*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hv)
    _ = (u*v*w)^2 := by ring
    _ ≤ B^2 := Nat.pow_le_pow_left hp _

private def pairSet (B K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 B).product (Finset.Icc 1 B)).filter (fun uv => uv.1*uv.2 ≤ K)

private def residueOf (q : ℕ) (i : Fin 3) (uv : ℕ × ℕ) (s : ℕ) : ℕ :=
  let w := (q*s+1)/(4*uv.1*uv.2)
  ((-(pairA i uv.1 uv.2 w : ZMod q)) * (pairT i uv.1 uv.2 w : ZMod q)⁻¹).val

private def pairDivs (q : ℕ) (i : Fin 3) (uv : ℕ × ℕ) : Finset ℕ :=
  (pairPoly i uv.1 uv.2).divisors.filter (fun s => (4*uv.1*uv.2) ∣ q*s+1)

private def pairCover (B K q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ : Finset (Fin 3)).biUnion (fun i =>
    (pairSet B K).biUnion (fun uv => (pairDivs q i uv).image (residueOf q i uv)))

private theorem compatible_subset_pairCover (B K y q : ℕ) (hq : Nat.Prime q)
    (hK : ∀ n : ℕ, n^3 ≤ B^2 → n ≤ K) :
    compatibleClasses B y q ⊆ pairCover B K q := by
  classical
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  intro b hb
  obtain ⟨_,s,p,k,hs,hsy,hqs,hpk,hw,hmod⟩ := Finset.mem_filter.mp hb
  -- Extract the original witness, so that the same a,t are used throughout.
  obtain ⟨hR,a,t,ha,ht,hat,hpt⟩ := hw
  obtain ⟨h,hh⟩ := hat
  have hfour : 4*(a*t*h) = q*s+1 := by omega
  have hprod : 4*a*t*h = q*s+1 := by rw [← hfour]; ring
  have hh0 : 0 < h := by
    by_contra hn
    have hz : h = 0 := by omega
    simp [hz] at hprod
  have hg : GoodTriple s a t h := by
    have hd : s ∣ p*t+a := dvd_trans (dvd_mul_left s q) hpt
    have hterm : s ∣ s*(k*t) := dvd_mul_right s (k*t)
    have he : p*t+a = a+t+s*(k*t) := by rw [hpk]; ring
    have hadd : s ∣ a+t := by
      have := Nat.dvd_sub hd hterm
      rwa [show p*t+a-s*(k*t)=a+t by omega] at this
    have hA : s ∣ 4*a^2*h+1 := by
      have hd' : s ∣ (4*a*h)*(a+t) := dvd_trans hadd (dvd_mul_left _ _)
      have he' : (4*a*h)*(a+t) = 4*a^2*h+1+q*s := by nlinarith [hprod]
      have := Nat.dvd_sub hd' (dvd_mul_left s q)
      rwa [show (4*a*h)*(a+t)-q*s=4*a^2*h+1 by omega] at this
    have hT : s ∣ 4*t^2*h+1 := by
      have hd' : s ∣ (4*t*h)*(a+t) := dvd_trans hadd (dvd_mul_left _ _)
      have he' : (4*t*h)*(a+t) = 4*t^2*h+1+q*s := by nlinarith [hprod]
      have := Nat.dvd_sub hd' (dvd_mul_left s q)
      rwa [show (4*t*h)*(a+t)-q*s=4*t^2*h+1 by omega] at this
    exact ⟨ha,ht,hh0,hadd,hA,hT⟩
  obtain ⟨i,u,v,w,hA,hT,huvw,huw,hvw,hpoly,hu'⟩ := ordered_pair a t h
  have hP : 0 < u*v*w := by rw [huvw]; positivity
  have hu : 0 < u := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hP)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hP)
  have hw0 : 0 < w := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hP)
  have hprod' : 4*u*v*w = q*s+1 := by calc
    _ = 4*(u*v*w) := by ring
    _ = 4*a*t*h := by rw [huvw]; ring
    _ = _ := hprod
  have hPbound : u*v*w ≤ B := by nlinarith [hprod', hqs]
  have huB : u ≤ B := by
    have hle : u*1 ≤ u*(v*w) := Nat.mul_le_mul_left u (Nat.mul_le_mul (show 1 ≤ v by omega) (show 1 ≤ w by omega))
    rw [mul_one, ← Nat.mul_assoc] at hle
    exact hle.trans hPbound
  have hvB : v ≤ B := by
    have hle : v*1 ≤ v*(u*w) := Nat.mul_le_mul_left v (Nat.mul_le_mul (show 1 ≤ u by omega) (show 1 ≤ w by omega))
    rw [mul_one, ← Nat.mul_assoc, Nat.mul_comm v u] at hle
    exact hle.trans hPbound
  have huvK := hK _ (pair_cube u v w B huw hvw hPbound)
  have hdpoly : s ∣ pairPoly i u v := hpoly s hg
  have hpolypos : 0 < pairPoly i u v := by unfold pairPoly; split <;> positivity
  have hdiv : 4*u*v ∣ q*s+1 := ⟨w,hprod'.symm⟩
  have hquot : (q*s+1)/(4*u*v) = w := by
    rw [← hprod', Nat.mul_div_cancel_left _ (by positivity : 0 < 4*u*v)]
  have htq : (t : ZMod q) ≠ 0 := by
    intro hz
    have hqtd : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp hz
    have hqprod : q ∣ 4*a*t*h := by
      obtain ⟨j,hj⟩ := hqtd
      exact ⟨4*a*j*h, by rw [hj]; ring⟩
    rw [hprod] at hqprod
    have hh' := Nat.dvd_sub hqprod (dvd_mul_right q s)
    have hq1 : q ∣ 1 := by simpa using hh'
    exact (not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hq1)
  have hz : (p : ZMod q)*(t : ZMod q)+(a : ZMod q) = 0 := by
    have hh' := (ZMod.natCast_eq_zero_iff (p*t+a) q).mpr (dvd_trans (dvd_mul_right q s) hpt)
    simpa only [Nat.cast_add,Nat.cast_mul] using hh'
  have heq : (p : ZMod q) = -(a : ZMod q)/(t : ZMod q) :=
    (eq_div_iff htq).2 (eq_neg_of_add_eq_zero_left hz)
  unfold pairCover
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨(u,v),?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,huB⟩,Finset.mem_Icc.mpr ⟨by omega,hvB⟩⟩,huvK⟩
  · refine Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdpoly,ne_of_gt hpolypos⟩,hdiv⟩,?_⟩
    unfold residueOf
    dsimp
    rw [hquot,hA,hT,← div_eq_mul_inv,← heq,ZMod.val_natCast,hmod]

-- The arithmetic progression lemma avoids any quadratic-root bound.
private theorem same_residue_of_dvd (m s q r : ℕ) (hm : 0 < m)
    (hq : m ∣ q*s+1) (hr : m ∣ r*s+1) : q % m = r % m := by
  have hcop : m.gcd s = 1 := by
    rw [← Nat.dvd_one]
    have h1 : m.gcd s ∣ q*s+1 := dvd_trans (Nat.gcd_dvd_left m s) hq
    have h2 : m.gcd s ∣ q*s := dvd_trans (Nat.gcd_dvd_right m s) (dvd_mul_left s q)
    simpa using Nat.dvd_sub h1 h2
  have he : (s*q+1) % m = (s*r+1) % m := by
    rw [Nat.mul_comm s q,Nat.mul_comm s r,Nat.mod_eq_zero_of_dvd hq,Nat.mod_eq_zero_of_dvd hr]
  have hm' : s*q+1 ≡ s*r+1 [MOD m] := he
  have hc : s*q ≡ s*r [MOD m] := Nat.ModEq.add_right_cancel' 1 hm'
  exact Nat.ModEq.cancel_left_of_coprime hcop hc

private def harmonicReal (B : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 B, (j:ℝ)⁻¹

private theorem harmonicReal_le (B : ℕ) : harmonicReal B ≤ 1+Real.log B := by
  have he : harmonicReal B = (harmonic B : ℝ) := by
    simp [harmonicReal,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [he]
  exact harmonic_le_one_add_log B

private theorem harmonicReal_nonneg (B : ℕ) : 0 ≤ harmonicReal B := by
  unfold harmonicReal
  positivity

-- For one s and pair, quotient buckets contain at most one q.
private theorem progression_weight (B z m s : ℕ) (hz : 1 ≤ z) (hm : 0 < m) :
    (∑ q ∈ (Finset.Ioc z B).filter (fun q => m ∣ q*s+1), (1:ℝ)/((q:ℝ)-1))
      ≤ 1/(z:ℝ)+2/(m:ℝ)*harmonicReal B := by
  classical
  let P := (Finset.Ioc z B).filter (fun q => m ∣ q*s+1)
  let f : ℕ → ℝ := fun j => if j=0 then 1/(z:ℝ) else 2/((m:ℝ)*(j:ℝ))
  have hinj : Set.InjOn (fun q : ℕ => q/m) ↑P := by
    intro q hq r hr he
    have hq' := (Finset.mem_filter.mp hq).2
    have hr' := (Finset.mem_filter.mp hr).2
    have hmod := same_residue_of_dvd m s q r hm hq' hr'
    have hqeq := Nat.mod_add_div q m
    have hreq := Nat.mod_add_div r m
    change q/m = r/m at he
    rw [he,hmod] at hqeq
    omega
  have hsub : P.image (fun q => q/m) ⊆ Finset.range (B+1) := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self q m).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2))
  have hqbound : ∀ q ∈ P, (1:ℝ)/((q:ℝ)-1) ≤ f (q/m) := by
    intro q hq
    have hqz := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have hzR : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
    have hmR : (0:ℝ) < m := by exact_mod_cast hm
    by_cases hj : q/m=0
    · simp only [f,hj,if_pos]
      apply (div_le_div_iff₀ (by linarith : 0 < (q:ℝ)-1) hzR).2
      have hh : (z:ℝ)+1 ≤ q := by exact_mod_cast (show z+1 ≤ q by omega)
      linarith
    · simp only [f,hj,if_neg]
      have hjR : (0:ℝ) < (q/m:ℕ) := by exact_mod_cast (Nat.pos_of_ne_zero hj)
      have hmul : (m:ℝ)*(q/m:ℕ) ≤ (q:ℝ) := by
        exact_mod_cast (show m*(q/m) ≤ q by rw [Nat.mul_comm]; exact Nat.div_mul_le_self q m)
      apply (div_le_div_iff₀ (by linarith : 0 < (q:ℝ)-1) (mul_pos hmR hjR)).2
      linarith
  have hfn : ∀ j : ℕ, 0 ≤ f j := by intro j; unfold f; split <;> positivity
  have hsum : (∑ j ∈ Finset.range (B+1), f j) = 1/(z:ℝ)+2/(m:ℝ)*harmonicReal B := by
    have hrange : Finset.range (B+1) = insert 0 (Finset.Icc 1 B) := by
      ext j; simp; omega
    rw [hrange,Finset.sum_insert (by simp)]
    simp only [f,if_pos,eq_self]
    congr 1
    unfold harmonicReal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp only [hj0,if_false]
    ring
  change (∑ q ∈ P, _) ≤ _
  calc
    _ ≤ ∑ q ∈ P, f (q/m) := Finset.sum_le_sum hqbound
    _ = ∑ j ∈ P.image (fun q => q/m), f j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (B+1), f j := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hfn j)
    _ = _ := hsum

private theorem pairCover_card_le (B K q : ℕ) :
    (pairCover B K q).card ≤ ∑ i : Fin 3, ∑ uv ∈ pairSet B K, (pairDivs q i uv).card := by
  classical
  unfold pairCover
  exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ =>
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun uv _ => Finset.card_image_le))

private theorem pairDivs_weight (B z : ℕ) (i : Fin 3) (uv : ℕ × ℕ)
    (hz : 1 ≤ z) (hu : 0 < uv.1) (hv : 0 < uv.2) :
    (∑ q ∈ Finset.Ioc z B, ((pairDivs q i uv).card:ℝ)/((q:ℝ)-1)) ≤
    ((pairPoly i uv.1 uv.2).divisors.card:ℝ) *
      (1/(z:ℝ)+2/(4*(uv.1:ℝ)*(uv.2:ℝ))*harmonicReal B) := by
  classical
  let S := (pairPoly i uv.1 uv.2).divisors
  let m := 4*uv.1*uv.2
  have hm : 0 < m := by dsimp [m]; positivity
  have he : ∀ q : ℕ, ((pairDivs q i uv).card:ℝ)/((q:ℝ)-1) =
      ∑ s ∈ S, if m ∣ q*s+1 then (1:ℝ)/((q:ℝ)-1) else 0 := by
    intro q
    rw [← Finset.sum_filter]
    simp [pairDivs,S,m,div_eq_mul_inv]
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s ∈ S, ∑ q ∈ (Finset.Ioc z B).filter (fun q => m ∣ q*s+1),
        (1:ℝ)/((q:ℝ)-1) := by simp_rw [Finset.sum_filter]
    _ ≤ ∑ s ∈ S, (1/(z:ℝ)+2/(m:ℝ)*harmonicReal B) :=
      Finset.sum_le_sum fun s _ => progression_weight B z m s hz hm
    _ = _ := by simp [S,m,Nat.cast_mul,nsmul_eq_mul]; ring

private theorem pair_card_bound (B K : ℕ) :
    ((pairSet B K).card:ℝ) ≤ (K:ℝ)*harmonicReal B := by
  classical
  let P := Finset.Icc 1 B
  let F := fun u : ℕ => (Finset.Icc 1 (K/u)).image (fun v => (u,v))
  have hsub : pairSet B K ⊆ P.biUnion F := by
    intro uv h
    rcases uv with ⟨u,v⟩
    obtain ⟨hp,hprod⟩ := Finset.mem_filter.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    have hu0 : 0 < u := by have := (Finset.mem_Icc.mp hu).1; omega
    have hvle : v ≤ K/u := (Nat.le_div_iff_mul_le hu0).2 (by simpa [Nat.mul_comm] using hprod)
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨v,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1,hvle⟩,rfl⟩⟩
  have hc : (pairSet B K).card ≤ ∑ u ∈ P, K/u := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    apply Finset.sum_le_sum
    intro u hu
    exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
  calc
    _ ≤ ∑ u ∈ P, ((K/u:ℕ):ℝ) := by exact_mod_cast hc
    _ ≤ ∑ u ∈ P, (K:ℝ)*(u:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro u hu
      have hu0 : 0 < u := by have := (Finset.mem_Icc.mp hu).1; omega
      have hur : (0:ℝ) < u := by exact_mod_cast hu0
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hur).2
      exact_mod_cast Nat.div_mul_le_self K u
    _ = _ := by rw [harmonicReal,Finset.mul_sum]

private theorem pair_reciprocal_bound (B K : ℕ) :
    (∑ uv ∈ pairSet B K, (1:ℝ)/((uv.1:ℝ)*(uv.2:ℝ))) ≤ harmonicReal B ^ 2 := by
  classical
  let P := Finset.Icc 1 B
  calc
    _ ≤ ∑ uv ∈ P.product P, (1:ℝ)/((uv.1:ℝ)*(uv.2:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      change (∑ uv ∈ P ×ˢ P, (1:ℝ)/((uv.1:ℝ)*(uv.2:ℝ))) = harmonicReal B ^ 2
      rw [Finset.sum_product,harmonicReal,pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring

/-- Finite quantitative estimate; the only input D is a divisor-count cap.
    No distribution of primes or estimate for roots of quadratics is needed. -/
theorem global_density_finite (B y z K : ℕ) (D : ℝ) (hz : 1 ≤ z)
    (hK : ∀ n : ℕ, n^3 ≤ B^2 → n ≤ K) (hD0 : 0 ≤ D)
    (hD : ∀ n : ℕ, 0 < n → n ≤ 4*B^3+2 → (n.divisors.card:ℝ) ≤ D) :
    (∑ q ∈ (Finset.Ioc z B).filter Nat.Prime, compatibleWeight B y q) ≤
      3*D*((K:ℝ)/z*harmonicReal B+(harmonicReal B)^3/2) := by
  classical
  let P := Finset.Ioc z B
  let A := pairSet B K
  let w := fun q : ℕ => (1:ℝ)/((q:ℝ)-1)
  have hnon : ∀ q ∈ P, 0 ≤ w q := by
    intro q hq
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by have := (Finset.mem_Ioc.mp hq).1; omega)
    exact div_nonneg (by norm_num) (by linarith)
  have h1 : (∑ q ∈ P.filter Nat.Prime, compatibleWeight B y q) ≤
      ∑ q ∈ P, ∑ i : Fin 3, ∑ uv ∈ A, ((pairDivs q i uv).card:ℝ)*w q := by
    calc
      _ ≤ ∑ q ∈ P.filter Nat.Prime, ∑ i : Fin 3, ∑ uv ∈ A, ((pairDivs q i uv).card:ℝ)*w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc := (Finset.card_le_card (compatible_subset_pairCover B K y q (Finset.mem_filter.mp hq).2 hK)).trans (pairCover_card_le B K q)
        have hcR : ((compatibleClasses B y q).card:ℝ) ≤ ∑ i : Fin 3, ∑ uv ∈ A, ((pairDivs q i uv).card:ℝ) := by exact_mod_cast hc
        unfold compatibleWeight
        simpa only [w, div_eq_mul_inv, one_mul, Finset.sum_mul] using
          mul_le_mul_of_nonneg_right hcR (hnon q (Finset.mem_filter.mp hq).1)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q hq _ =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun uv _ => mul_nonneg (by positivity) (hnon q hq))
  have h2 : ∀ i : Fin 3, ∀ uv ∈ A,
      (∑ q ∈ P, ((pairDivs q i uv).card:ℝ)*w q) ≤
      D*(1/(z:ℝ)+harmonicReal B/(2*((uv.1:ℝ)*(uv.2:ℝ)))) := by
    intro i uv huv
    obtain ⟨hmem,_⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hmem
    have hu0 : 0 < uv.1 := by have := (Finset.mem_Icc.mp hu).1; omega
    have hv0 : 0 < uv.2 := by have := (Finset.mem_Icc.mp hv).1; omega
    have huB := (Finset.mem_Icc.mp hu).2
    have hvB := (Finset.mem_Icc.mp hv).2
    have hB : 1 ≤ B := by omega
    have hpoly0 : 0 < pairPoly i uv.1 uv.2 := by unfold pairPoly; split <;> positivity
    have hpolyB : pairPoly i uv.1 uv.2 ≤ 4*B^3+2 := by
      unfold pairPoly
      split
      · have hBB : B ≤ B^3 := by
          calc B = B*1 := by simp
               _ ≤ B*(B*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hB hB)
               _ = _ := by ring
        omega
      · have hb := Nat.mul_le_mul (Nat.pow_le_pow_left huB 2) hvB
        have hb' : uv.1^2*uv.2 ≤ B^3 := by simpa [pow_succ] using hb
        nlinarith
    have hdc := hD _ hpoly0 hpolyB
    have hn : 0 ≤ 1/(z:ℝ)+2/(4*(uv.1:ℝ)*(uv.2:ℝ))*harmonicReal B :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (harmonicReal_nonneg B))
    calc
      _ = ∑ q ∈ P, ((pairDivs q i uv).card:ℝ)/((q:ℝ)-1) := by simp [w,div_eq_mul_inv]
      _ ≤ _ := pairDivs_weight B z i uv hz hu0 hv0
      _ ≤ D*(1/(z:ℝ)+2/(4*(uv.1:ℝ)*(uv.2:ℝ))*harmonicReal B) := mul_le_mul_of_nonneg_right hdc hn
      _ = _ := by ring
  have h3 : (∑ uv ∈ A, D*(1/(z:ℝ)+harmonicReal B/(2*((uv.1:ℝ)*(uv.2:ℝ))))) ≤
      D*((K:ℝ)/z*harmonicReal B+(harmonicReal B)^3/2) := by
    have hc := pair_card_bound B K
    have hr := pair_reciprocal_bound B K
    have hh := harmonicReal_nonneg B
    calc
      _ = D*(((A.card:ℝ)/z)+harmonicReal B/2*
          ∑ uv ∈ A, (1:ℝ)/((uv.1:ℝ)*(uv.2:ℝ))) := by
        calc
          _ = D * (∑ uv ∈ A, (1/(z:ℝ)+harmonicReal B/2*(1/((uv.1:ℝ)*(uv.2:ℝ))))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro uv huv
            ring
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [div_eq_mul_inv,nsmul_eq_mul]
      _ ≤ D*((K:ℝ)/z*harmonicReal B+(harmonicReal B)^3/2) := by
        have hc' := div_le_div_of_nonneg_right hc (show 0 ≤ (z:ℝ) by positivity)
        have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ harmonicReal B/2 by positivity)
        apply mul_le_mul_of_nonneg_left _ hD0
        calc
          _ ≤ (K:ℝ)*harmonicReal B/z + harmonicReal B/2*(harmonicReal B)^2 := add_le_add hc' hr'
          _ = _ := by ring
  calc
    _ ≤ _ := h1
    _ = ∑ i : Fin 3, ∑ uv ∈ A, ∑ q ∈ P, ((pairDivs q i uv).card:ℝ)*w q := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin 3, ∑ uv ∈ A, D*(1/(z:ℝ)+harmonicReal B/(2*((uv.1:ℝ)*(uv.2:ℝ)))) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum (h2 i)
    _ ≤ ∑ _i : Fin 3, D*((K:ℝ)/z*harmonicReal B+(harmonicReal B)^3/2) := Finset.sum_le_sum fun _ _ => h3
    _ = _ := by simp [nsmul_eq_mul]; ring


/-- The stronger, exponent 1/6, version of the global estimate. -/
def StrongGlobalDensityBound : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 < C ∧
    ∀ B y z : ℕ, 1 ≤ y → y ≤ z → z*z > B → B ≤ y*z →
      (∑ q ∈ (Finset.Ioc z B).filter Nat.Prime, compatibleWeight B y q)
        ≤ C*(B:ℝ)^((1:ℝ)/6+eps)

private theorem harmonic_power (B : ℕ) (d : ℝ) (hB : 1 ≤ B) (hd : 0 < d) :
    harmonicReal B ≤ (1+1/d)*(B:ℝ)^d := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0:ℝ) < B := by linarith
  have hbpow : 1 ≤ (B:ℝ)^d := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB1 hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hBp d)
  rw [Real.log_rpow hBp] at hl
  have hlog : Real.log B ≤ (B:ℝ)^d/d := by
    apply (le_div_iff₀ hd).2
    linarith
  calc
    _ ≤ 1+Real.log B := harmonicReal_le B
    _ ≤ (B:ℝ)^d+(B:ℝ)^d/d := add_le_add hbpow hlog
    _ = _ := by ring

/-- A direct proof of the global density bound, with slack in all exponents.
    The only analytic input is the elementary harmonic-number estimate.
    The divisor bound is the previously proved ESCDepthDivisorBounds theorem. -/
theorem strong_global_density_bound : StrongGlobalDensityBound := by
  intro eps heps
  let d : ℝ := eps/8
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨C,hC,hdiv⟩ := ESCDepthDivisorBounds.divisor_pairs_rpow_bound d hd
  let c : ℝ := 1+1/d
  have hc : 0 < c := by dsimp [c]; positivity
  let C' : ℝ := 3*C*(6:ℝ)^d*(2*c+c^3/2)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C',hC',?_⟩
  intro B y z hy hyz hzB hByz
  have hz : 1 ≤ z := hy.trans hyz
  by_cases hB0 : B=0
  · subst B; simp; positivity
  have hB : 1 ≤ B := by omega
  have hb1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hbp : (0:ℝ) < B := by linarith
  have hzp : (0:ℝ) < z := by exact_mod_cast (show 0<z by omega)
  let K := ⌈(B:ℝ)^((2:ℝ)/3)⌉₊
  let D := C*(6:ℝ)^d*(B:ℝ)^(3*d)
  have hK : ∀ n : ℕ, n^3 ≤ B^2 → n ≤ K := by
    intro n hn
    have hnR : (n:ℝ)^3 ≤ (B:ℝ)^2 := by exact_mod_cast hn
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)^3) hnR (by norm_num : 0 ≤ (1:ℝ)/3)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)) 3 (1/3),
        ← Real.rpow_natCast_mul (by positivity : 0 ≤ (B:ℝ)) 2 (1/3)] at hh
    norm_num at hh
    have hnK : (n:ℝ) ≤ (K:ℝ) := hh.trans (Nat.le_ceil _)
    exact_mod_cast hnK
  have hD : ∀ n : ℕ, 0 < n → n ≤ 4*B^3+2 → (n.divisors.card:ℝ) ≤ D := by
    intro n hn hnB
    have hnc : (n.divisors.card:ℝ) ≤ (n.divisors.card:ℝ)^2 := by
      exact_mod_cast (show n.divisors.card ≤ n.divisors.card^2 by
        cases h : n.divisors.card with
        | zero => simp
        | succ k => nlinarith)
    have hnr : (n:ℝ) ≤ 6*(B:ℝ)^3 := by
      have hnr' : (n:ℝ) ≤ 4*(B:ℝ)^3+2 := by exact_mod_cast hnB
      have hb3 : 1 ≤ (B:ℝ)^3 := by
        simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hb1 3
      linarith
    calc
      _ ≤ _ := hnc
      _ ≤ C*(n:ℝ)^d := hdiv n hn
      _ ≤ C*(6*(B:ℝ)^3)^d := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hnr hd.le) (by linarith)
      _ = D := by
        dsimp [D]
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤6) (by positivity), ← Real.rpow_natCast_mul hbp.le 3 d]
        push_cast
        ring
  have hkR : (K:ℝ) ≤ 2*(B:ℝ)^((2:ℝ)/3) := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (B:ℝ)^((2:ℝ)/3))).le
    have hh : 1 ≤ (B:ℝ)^((2:ℝ)/3) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num : 0≤(2:ℝ)/3)
    dsimp [K]; linarith
  have hzR : (B:ℝ)^(1/2:ℝ) ≤ z := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (B:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast (show B ≤ z^2 by simpa [pow_two] using hzB.le)
    have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ B by positivity)
    by_contra hh
    have hlt : (z:ℝ) < Real.sqrt (B:ℝ) := lt_of_not_ge hh
    have hh2 : (z:ℝ)^2 < (Real.sqrt (B:ℝ))^2 := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < Real.sqrt (B:ℝ)+(z:ℝ) by positivity)]
    linarith
  have hkz : (K:ℝ)/z ≤ 2*(B:ℝ)^((1:ℝ)/6) := by
    apply (div_le_iff₀ hzp).2
    calc
      _ ≤ 2*(B:ℝ)^((2:ℝ)/3) := hkR
      _ = (2*(B:ℝ)^((1:ℝ)/6))*(B:ℝ)^(1/2:ℝ) := by
        rw [mul_assoc,← Real.rpow_add hbp]; congr 2; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hzR (by positivity)
  have hh := harmonic_power B d hB hd
  change harmonicReal B ≤ c*(B:ℝ)^d at hh
  have hh0 := harmonicReal_nonneg B
  have hterm : (K:ℝ)/z*harmonicReal B ≤ 2*c*(B:ℝ)^((1:ℝ)/6+d) := by
    calc
      _ ≤ (2*(B:ℝ)^((1:ℝ)/6))*(c*(B:ℝ)^d) := mul_le_mul hkz hh hh0 (by positivity)
      _ = _ := by rw [Real.rpow_add hbp]; ring
  have hcube : harmonicReal B ^ 3 / 2 ≤ c^3/2*(B:ℝ)^(3*d) := by
    calc
      _ ≤ (c*(B:ℝ)^d)^3/2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hh0 hh 3) (by norm_num)
      _ = _ := by
        rw [mul_pow]
        have he : ((B:ℝ)^d)^3 = (B:ℝ)^(3*d) := by
          rw [← Real.rpow_natCast ((B:ℝ)^d) 3, ← Real.rpow_mul hbp.le]
          congr 1
          push_cast
          ring
        rw [he]
        ring
  have hterm' : (K:ℝ)/z*harmonicReal B+harmonicReal B^3/2 ≤
      (2*c+c^3/2)*(B:ℝ)^((1:ℝ)/6+eps-3*d) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hb1 (show (1:ℝ)/6+d ≤ 1/6+eps-3*d by dsimp [d]; linarith)
    have h2 := Real.rpow_le_rpow_of_exponent_le hb1 (show 3*d ≤ (1:ℝ)/6+eps-3*d by dsimp [d]; linarith)
    calc
      _ ≤ 2*c*(B:ℝ)^((1:ℝ)/6+d)+c^3/2*(B:ℝ)^(3*d) := add_le_add hterm hcube
      _ ≤ 2*c*(B:ℝ)^((1:ℝ)/6+eps-3*d)+c^3/2*(B:ℝ)^((1:ℝ)/6+eps-3*d) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  calc
    _ ≤ 3*D*((K:ℝ)/z*harmonicReal B+harmonicReal B^3/2) := global_density_finite B y z K D hz hK (by dsimp [D]; positivity) hD
    _ ≤ 3*D*((2*c+c^3/2)*(B:ℝ)^((1:ℝ)/6+eps-3*d)) := mul_le_mul_of_nonneg_left hterm' (by dsimp [D]; positivity)
    _ = C'*(B:ℝ)^((1:ℝ)/6+eps) := by
      dsimp [D,C']
      rw [show (1:ℝ)/6+eps = 3*d+(1/6+eps-3*d) by ring, Real.rpow_add hbp]
      ring

/-- The original v2 obligation, with exactly its original proposition. -/
theorem global_density_bound : GlobalDensityBound := by
  intro eps heps
  obtain ⟨C,hC,h⟩ := strong_global_density_bound eps heps
  refine ⟨C,hC,?_⟩
  intro B y z hy hyz hzB hByz
  by_cases h0 : B=0
  · subst B; simp; positivity
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1≤B by omega)
  exact (h B y z hy hyz hzB hByz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith : (1:ℝ)/6+eps ≤ 1/3+eps)) hC.le)

#print axioms global_density_finite
#print axioms strong_global_density_bound
#print axioms global_density_bound
end
end ESCDepthEndpoint



/-!
# Quadratic-character bridge for the endpoint sieve

This section uses the imported BachSorenson
character estimates, not an assumed masked prime distribution theorem.
The parameter `hsep` in the Fourier theorem is a finite CRT separation
condition; it is not a new analytic assumption. `quadratic_separation`
constructs the separators from the indicated coprimality/divisibility data.
- arithmetic: lift quadratic characters to a common modulus D;
- analytic: prime-only Cesaro estimates for every character mod D;
- Fourier: class restriction mod Q and quadratic mask with normalized error.
Endpoint integration uses these estimates in the next section.
-/

namespace ESCDepthEndpoint
namespace QuadraticBridge
open Complex ArithmeticFunction Finset Erdos985 Ankeny
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- Prime-only twisted Cesaro count, with all characters at the same level. -/
def primeTwist {D : ℕ} (χ : DirichletCharacter ℂ D) (x : ℕ) : ℂ :=
  ∑ n ∈ (range x).filter Nat.Prime,
    (Real.log n : ℂ) * χ (n : ZMod D) * (1 - (n : ℂ) / x)

def twistMain {D : ℕ} (χ : DirichletCharacter ℂ D) (x : ℕ) : ℂ :=
  if χ = 1 then (x : ℂ) / 2 else 0

private theorem principal_real {D : ℕ} (n : ℕ) :
    ((1 : DirichletCharacter ℂ D) (n : ZMod D)).im = 0 := by
  by_cases hu : IsUnit (n : ZMod D)
  · rw [MulChar.one_apply hu]; simp
  · rw [MulChar.map_nonunit _ hu]; simp

private theorem bach_one_im {D : ℕ} [NeZero D] (x : ℕ) :
    (bachSum (1 : DirichletCharacter ℂ D) x).im = 0 := by
  rw [bachSum, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro n hn
  simp [Complex.mul_im, Complex.mul_re, Complex.div_im, principal_real]

private theorem bach_one_upper (hGRH : DirichletLNonvanishingRightOfHalf)
    {D : ℕ} [NeZero D] (x : ℕ) (hx : 1 ≤ x) :
    (bachSum (1 : DirichletCharacter ℂ D) x).re ≤
      (x : ℝ)/2 + Real.sqrt x/20 + 3 := by
  have h := (abs_le.mp (Analytic.bach_principal_of_GRH hGRH x hx)).2
  apply le_trans _ (show (∑ n ∈ range x, (Λ n : ℝ)*(1-(n:ℝ)/x)) ≤ _ by linarith)
  rw [re_bachSum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hw0, hw1⟩ := weight_mem (mem_range.mp hn)
  have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
  by_cases hc : n.Coprime D
  · have h1 : ((1 : DirichletCharacter ℂ D) n) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n D).2 hc)
    simp [h1]
  · have h0 : ((1 : DirichletCharacter ℂ D) n) = 0 :=
      MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n D).1 h))
    simp only [h0, Complex.zero_re, mul_zero, zero_mul]
    positivity

/-- Removing non-prime prime powers costs at most the upstream ppSum. -/
theorem primeTwist_difference {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) (x : ℕ) :
    ‖bachSum χ x - primeTwist χ x‖ ≤ BachSorenson.ppSum x := by
  classical
  unfold bachSum primeTwist BachSorenson.ppSum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  obtain ⟨hw0, hw1⟩ := weight_mem (mem_range.mp hn)
  have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
  have hwc : (1-(n:ℂ)/x) = ((1-(n:ℝ)/x : ℝ):ℂ) := by push_cast; ring
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime]
  · simp only [hp, if_false, if_true, not_false_eq_true, sub_zero]
    rw [hwc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΛ, abs_of_nonneg hw0]
    have hχ := DirichletCharacter.norm_le_one χ (n : ZMod D)
    calc (Λ n : ℝ) * ‖χ (n : ZMod D)‖ * (1-(n:ℝ)/x) ≤ (Λ n : ℝ)*1*1 := by
          gcongr
      _ = Λ n := by ring

/-- Actual GRH input for *each* twisted prime sum, including the principal
    character. Uniform in D, and independent of the number of mask factors. -/
theorem primeTwist_error (hGRH : DirichletLNonvanishingRightOfHalf)
    {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (x : ℕ) (hx : 144 ≤ x) :
    ‖primeTwist χ x - twistMain χ x‖ ≤
      200 * Real.sqrt x * (Real.log ((x:ℝ)*(D:ℝ)))^2 := by
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  have hpp := (primeTwist_difference χ x).trans (BachSorenson.ppSum_le x (by omega))
  have hB := BachSorenson.charBound_nonneg D x (by omega) (by omega)
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hprincipal : ‖bachSum χ x - twistMain χ x‖ ≤
      Real.sqrt x/20+3+(D.primeFactors.card:ℝ)*Real.log x+BachSorenson.charBound D x := by
    by_cases hχ : χ = 1
    · subst χ
      have h0 := BachSorenson.re_bachSum_one_ge hGRH (q := D) x (by omega)
      have h1 := bach_one_upper hGRH (D := D) x (by omega)
      have him := bach_one_im (D := D) x
      rw [show twistMain (1 : DirichletCharacter ℂ D) x = (x:ℂ)/2 by simp [twistMain]]
      have hre : bachSum (1 : DirichletCharacter ℂ D) x - (x:ℂ)/2 =
          (((bachSum (1 : DirichletCharacter ℂ D) x).re - (x:ℝ)/2 : ℝ):ℂ) := by
        apply Complex.ext <;> simp [him, Complex.div_re, Complex.div_im] <;> ring
      rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hlogCard := mul_nonneg (show 0 ≤ (D.primeFactors.card:ℝ) by positivity) hl
      constructor <;> linarith
    · rw [twistMain, if_neg hχ, sub_zero]
      exact (BachSorenson.norm_bachSum_le_charBound hGRH χ hχ x hx).trans (by
        linarith [Real.sqrt_nonneg (x:ℝ), mul_nonneg (show 0 ≤ (D.primeFactors.card:ℝ) by positivity) hl])
  calc
    ‖primeTwist χ x - twistMain χ x‖ ≤
        ‖primeTwist χ x - bachSum χ x‖ + ‖bachSum χ x - twistMain χ x‖ := by
      rw [← show primeTwist χ x - bachSum χ x + (bachSum χ x - twistMain χ x) =
        primeTwist χ x - twistMain χ x by ring]
      exact norm_add_le _ _
    _ ≤ ESCAnalyticBridge.explicitError D x := by
      rw [norm_sub_rev (primeTwist χ x) (bachSum χ x)]
      unfold ESCAnalyticBridge.explicitError
      linarith
    _ ≤ _ := ESCAnalyticBridge.explicitError_le D x hD hx

/-- Lift the ordinary quadratic character at a prime to the common level. -/
def liftQuadratic {D q : ℕ} (hq : Nat.Prime q) (hd : q ∣ D) :
    DirichletCharacter ℂ D := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  exact DirichletCharacter.changeLevel hd
    ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ))

private theorem lift_nat {Q D : ℕ} (hd : Q ∣ D)
    (χ : DirichletCharacter ℂ Q) (n : ℕ) (hn : Nat.Coprime n D) :
    (DirichletCharacter.changeLevel hd χ) (n : ZMod D) = χ (n : ZMod Q) := by
  have hi : IsCoprime (n:ℤ) (D:ℤ) := Nat.isCoprime_iff_coprime.mpr hn
  simpa using χ.changeLevel_eq_cast_of_dvd' hd hi

theorem liftQuadratic_apply {D q : ℕ} (hq : Nat.Prime q) (hd : q ∣ D)
    (n : ℕ) (hn : Nat.Coprime n D) :
    liftQuadratic hq hd (n : ZMod D) = (jacobiSym (n:ℤ) q : ℂ) := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  unfold liftQuadratic
  rw [lift_nat hd _ n hn, MulChar.ringHomComp_apply]
  rw [← jacobiSym.legendreSym.to_jacobiSym q (n:ℤ)]
  simp [legendreSym]

/-- Finite product evaluation is valid on units; the empty product is
    the principal character, not the constant-one function on all ZMod D. -/
private theorem twist_prod_apply {D : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → DirichletCharacter ℂ D) (n : ZMod D) (hn : IsUnit n) :
    (∏ i ∈ s, ψ i) n = ∏ i ∈ s, ψ i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MulChar.one_apply hn]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, MulChar.mul_apply, ih]

/-- Sum over the powerset = product of the binary factors. -/
private theorem sum_subset_products {ι : Type*} (I : Finset ι) (f : ι → ℂ) :
    (∑ s ∈ I.powerset, ∏ i ∈ s, f i) = ∏ i ∈ I, (1+f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_powerset_insert hi, Finset.prod_insert hi, ← ih, add_mul]
    simp only [one_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.prod_insert (fun his => hi ((Finset.mem_powerset.mp hs) his))]

/-- The separation condition is a finite CRT statement: a unit on which
    exactly one quadratic character is negative, while the Q component is 1. -/
def Separates {D Q : ℕ} (hd : Q ∣ D) (I : Finset ℕ)
    (ψ : ℕ → DirichletCharacter ℂ D) : Prop :=
  ∀ i ∈ I, ∃ n : ℕ, Nat.Coprime n D ∧ (n : ZMod Q) = 1 ∧
    ψ i (n : ZMod D) = -1 ∧
    ∀ j ∈ I, j ≠ i → ψ j (n : ZMod D) = 1

/-- Separators imply there is exactly one principal term in the expansion. -/
theorem principal_iff_empty {D Q : ℕ} [NeZero D] (hd : Q ∣ D)
    (I s : Finset ℕ) (ψ : ℕ → DirichletCharacter ℂ D)
    (hsep : Separates hd I ψ) (hs : s ⊆ I) (χ : DirichletCharacter ℂ Q) :
    DirichletCharacter.changeLevel hd χ * (∏ i ∈ s, ψ i) = 1 ↔
      χ = 1 ∧ s = ∅ := by
  constructor
  · intro h
    have he : s = ∅ := by
      by_contra hne
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨n,hn,hQ,hiχ,hrest⟩ := hsep i (hs hi)
      have hu := (ZMod.isUnit_iff_coprime n D).mpr hn
      have hh := congrArg (fun f : DirichletCharacter ℂ D => f (n : ZMod D)) h
      rw [MulChar.mul_apply, lift_nat hd χ n hn, hQ, map_one,
        twist_prod_apply s ψ _ hu, MulChar.one_apply hu] at hh
      have hsplit : (∏ j ∈ s, ψ j (n : ZMod D)) =
          ψ i (n : ZMod D) * ∏ j ∈ s.erase i, ψ j (n : ZMod D) := by
        conv_lhs => rw [← Finset.insert_erase hi]
        rw [Finset.prod_insert (by simp)]
      rw [hsplit,hiχ] at hh
      have hprod : (∏ j ∈ s.erase i, ψ j (n : ZMod D)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        exact hrest j (hs (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
      rw [hprod] at hh
      norm_num at hh
    subst s
    simp only [Finset.prod_empty, mul_one] at h
    exact ⟨(DirichletCharacter.changeLevel_eq_one_iff hd).mp h,rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Character separation for the actual quadratic family. The hypothesis
    says that i occurs exactly once in D and all other local moduli divide
    D/i. These are verified by the CRT modulus construction in the sieve. -/
theorem quadratic_separation {D Q : ℕ} [NeZero D] (hd : Q ∣ D)
    (I : Finset ℕ) (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hdiv : ∀ i ∈ I, i ∣ D)
    (hco : ∀ i ∈ I, Nat.Coprime (D/i) i)
    (hQ : ∀ i ∈ I, Q ∣ D/i)
    (hother : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → j ∣ D/i)
    (ψ : ℕ → DirichletCharacter ℂ D)
    (hψ : ∀ i (hi : i ∈ I), ψ i = liftQuadratic (hpr i hi).1 (hdiv i hi)) :
    Separates hd I ψ := by
  intro i hi
  obtain ⟨hip,hi2⟩ := hpr i hi
  letI : Fact (Nat.Prime i) := ⟨hip⟩
  letI : NeZero i := ⟨hip.ne_zero⟩
  have hc2 : ringChar (ZMod i) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one hc2
  have hb0 : b ≠ 0 := by intro h; rw [h,quadraticChar_zero] at hb; norm_num at hb
  have hbco : Nat.Coprime b.val i := by
    apply (ZMod.isUnit_iff_coprime b.val i).mp
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hb0
  let m := D/i
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne D)) (hdiv i hi)) hip.pos
  have hmul : m*i = D := Nat.div_mul_cancel (hdiv i hi)
  let w := Nat.chineseRemainder (hco i hi) 1 b.val
  generalize hw : (w : ℕ) = n
  have hw1 := w.property.1
  have hw2 := w.property.2
  change (w : ℕ) % m = 1 % m at hw1
  change (w : ℕ) % i = b.val % i at hw2
  rw [hw] at hw1 hw2
  have hn1 : (n:ℕ) % m = 1 % m := hw1
  have hn2 : (n:ℕ) % i = b.val % i := hw2
  have hnco : Nat.Coprime (n:ℕ) D := by
    rw [← hmul]
    apply Nat.Coprime.mul_right
    · change Nat.gcd (n:ℕ) m = 1
      rw [(show (n:ℕ) ≡ 1 [MOD m] from hn1).gcd_eq]
      simp
    · change Nat.gcd (n:ℕ) i = 1
      rw [(show (n:ℕ) ≡ b.val [MOD i] from hn2).gcd_eq]
      exact hbco
  have hncast : ∀ r : ℕ, r ∣ m → ((n:ℕ):ZMod r) = 1 := by
    intro r hr
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact (show (n:ℕ) ≡ 1 [MOD m] from hn1).of_dvd hr
  refine ⟨n,hnco,hncast Q (hQ i hi),?_,?_⟩
  · rw [hψ i hi, liftQuadratic_apply hip (hdiv i hi) n hnco]
    have hnZ : ((n:ℕ):ZMod i) = b := by
      rw [← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff']
      exact hn2
    rw [← jacobiSym.legendreSym.to_jacobiSym i ((n:ℕ):ℤ)]
    have hL : legendreSym i ((n:ℕ):ℤ) = -1 := by
      simpa [legendreSym, hnZ] using hb
    rw [hL]; norm_num
  · intro j hj hji
    letI : Fact (Nat.Prime j) := ⟨(hpr j hj).1⟩
    letI : NeZero j := ⟨(hpr j hj).1.ne_zero⟩
    rw [hψ j hj, liftQuadratic_apply (hpr j hj).1 (hdiv j hj) n hnco,
      ← jacobiSym.legendreSym.to_jacobiSym j ((n:ℕ):ℤ)]
    simp [legendreSym, hncast j (hother i hi j hj hji)]

/-- Each Fourier term is a genuine Dirichlet character mod D. -/
def mixedChar {D Q : ℕ} (hd : Q ∣ D) (ψ : ℕ → DirichletCharacter ℂ D)
    (χ : DirichletCharacter ℂ Q) (s : Finset ℕ) : DirichletCharacter ℂ D :=
  DirichletCharacter.changeLevel hd χ * ∏ i ∈ s, ψ i

/-- Denominator is the size of the Fourier expansion, not the size of the
    common modulus D. -/
def normalizer (Q : ℕ) (I : Finset ℕ) : ℝ := (Q.totient:ℝ)*2^I.card

def mixedMoment {D Q : ℕ} [NeZero Q] (hd : Q ∣ D) (a : ZMod Q)
    (I : Finset ℕ) (ψ : ℕ → DirichletCharacter ℂ D) (x : ℕ) : ℂ :=
  (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset,
    χ a⁻¹ * primeTwist (mixedChar hd ψ χ s) x) / (normalizer Q I : ℂ)

private theorem normalizer_pos (Q : ℕ) [NeZero Q] (I : Finset ℕ) :
    0 < normalizer Q I := by
  unfold normalizer
  have h : 0 < Q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  positivity

/-- The sum of main terms is exactly x/2: one principal term survives. -/
private theorem mixed_main_sum {D Q : ℕ} [NeZero Q] [NeZero D]
    (hd : Q ∣ D) (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (ψ : ℕ → DirichletCharacter ℂ D) (hsep : Separates hd I ψ) (x : ℕ) :
    (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset,
      χ a⁻¹ * twistMain (mixedChar hd ψ χ s) x) = (x:ℂ)/2 := by
  classical
  have hu : IsUnit a⁻¹ := by
    obtain ⟨u,rfl⟩ := ha
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ Q)]
  · rw [Finset.sum_eq_single (∅ : Finset ℕ)]
    · simp [mixedChar, twistMain, MulChar.one_apply hu]
    · intro s hs hne
      have hn : mixedChar hd ψ 1 s ≠ 1 := fun he => hne
        ((principal_iff_empty hd I s ψ hsep (Finset.mem_powerset.mp hs) 1).mp he).2
      simp [twistMain,hn]
    · simp
  · intro χ hχ hne
    apply Finset.sum_eq_zero
    intro s hs
    have hn : mixedChar hd ψ χ s ≠ 1 := fun he => hne
      ((principal_iff_empty hd I s ψ hsep (Finset.mem_powerset.mp hs) χ).mp he).1
    simp [twistMain,hn]
  · simp

/-- The analytic bridge: no factor 2^|I| in the error, and no additional
    analytic hypothesis beyond the imported Dirichlet GRH statement. -/
theorem mixedMoment_error (hGRH : DirichletLNonvanishingRightOfHalf)
    {D Q : ℕ} [NeZero Q] [NeZero D] (hd : Q ∣ D)
    (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (ψ : ℕ → DirichletCharacter ℂ D) (hsep : Separates hd I ψ)
    (x : ℕ) (hx : 144 ≤ x) :
    ‖mixedMoment hd a I ψ x - (x:ℂ)/(2*(normalizer Q I:ℂ))‖ ≤
      200*Real.sqrt x*(Real.log ((x:ℝ)*(D:ℝ)))^2 := by
  classical
  let E := 200*Real.sqrt x*(Real.log ((x:ℝ)*(D:ℝ)))^2
  have hN := normalizer_pos Q I
  have hNc : (normalizer Q I:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmain := mixed_main_sum hd a ha I ψ hsep x
  unfold mixedMoment
  rw [show (x:ℂ)/(2*(normalizer Q I:ℂ)) = ((x:ℂ)/2)/(normalizer Q I:ℂ) by ring,
    ← hmain, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ Q,
        ‖(∑ s ∈ I.powerset, χ a⁻¹ * primeTwist (mixedChar hd ψ χ s) x) -
          (∑ s ∈ I.powerset, χ a⁻¹ * twistMain (mixedChar hd ψ χ s) x)‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset, E := by
      apply Finset.sum_le_sum
      intro χ hχ
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ a⁻¹)).trans
        (primeTwist_error hGRH (mixedChar hd ψ χ s) x hx)
    _ = E * normalizer Q I := by
      simp only [normalizer, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
      rw [BachSorenson.card_dirichletCharacter]
      push_cast
      ring

/-- Pointwise Fourier identity, including the vanishing at nonunits of D.
    This is what permits D to be larger than X: only its prime factors
    matter when checking coprimality of primes in the tent window. -/
theorem mixed_pointwise {D Q : ℕ} [NeZero Q] [NeZero D]
    (hd : Q ∣ D) (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (ψ : ℕ → DirichletCharacter ℂ D) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset,
       χ a⁻¹ * mixedChar hd ψ χ s (n : ZMod D)) =
    if Nat.Coprime n D ∧ (n : ZMod Q) = a then
      (Q.totient:ℂ) * ∏ i ∈ I, (1+ψ i (n : ZMod D)) else 0 := by
  classical
  by_cases hn : Nat.Coprime n D
  · have hu := (ZMod.isUnit_iff_coprime n D).mpr hn
    have hfac : ∀ χ : DirichletCharacter ℂ Q,
        (∑ s ∈ I.powerset, χ a⁻¹ * mixedChar hd ψ χ s (n : ZMod D)) =
          (χ a⁻¹ * χ (n:ZMod Q)) * ∏ i ∈ I, (1+ψ i (n:ZMod D)) := by
      intro χ
      rw [← sum_subset_products, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      unfold mixedChar
      rw [MulChar.mul_apply, lift_nat hd χ n hn, twist_prod_apply s ψ _ hu]
      ring
    simp_rw [hfac]
    rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod Q)]
    by_cases h : (n : ZMod Q) = a
    · simp [hn,h]
    · have h' : a ≠ (n : ZMod Q) := Ne.symm h
      simp [hn,h,h']
  · have hu : ¬ IsUnit (n : ZMod D) := fun h => hn ((ZMod.isUnit_iff_coprime n D).mp h)
    simp only [hn, false_and, if_false]
    apply Finset.sum_eq_zero
    intro χ hχ
    apply Finset.sum_eq_zero
    intro s hs
    rw [MulChar.map_nonunit _ hu, mul_zero]

/-- Exact identity with a prime sum. The mask is written with denominator
    2^|I| instead of per-factor division to simplify finite algebra. -/
theorem mixedMoment_eq_primeSum {D Q : ℕ} [NeZero Q] [NeZero D]
    (hd : Q ∣ D) (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (ψ : ℕ → DirichletCharacter ℂ D) (x : ℕ) :
    mixedMoment hd a I ψ x =
      ∑ n ∈ (range x).filter Nat.Prime,
        (Real.log n:ℂ)*(1-(n:ℂ)/x)*
        (if Nat.Coprime n D ∧ (n:ZMod Q)=a then
          (∏ i ∈ I, (1+ψ i (n:ZMod D)))/(2:ℂ)^I.card else 0) := by
  classical
  have hphi : (Q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))).ne'
  have htwo : (2:ℂ)^I.card ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold mixedMoment primeTwist
  let P := (range x).filter Nat.Prime
  let F := fun (χ : DirichletCharacter ℂ Q) (s : Finset ℕ) (n : ℕ) =>
    χ a⁻¹ * ((Real.log n:ℂ)*mixedChar hd ψ χ s (n:ZMod D)*(1-(n:ℂ)/x))
  have hswap : (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset,
      χ a⁻¹ * (∑ n ∈ P, (Real.log n:ℂ)*mixedChar hd ψ χ s (n:ZMod D)*(1-(n:ℂ)/x))) =
      ∑ n ∈ P, ∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset, F χ s n := by
    simp only [Finset.mul_sum]
    change (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset, ∑ n ∈ P, F χ s n) = _
    calc
      (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset, ∑ n ∈ P, F χ s n) =
          ∑ χ : DirichletCharacter ℂ Q, ∑ n ∈ P, ∑ s ∈ I.powerset, F χ s n := by
        apply Finset.sum_congr rfl
        intro χ hχ
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hf : (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset, F χ s n) =
      (Real.log n:ℂ)*(1-(n:ℂ)/x)*
      (∑ χ : DirichletCharacter ℂ Q, ∑ s ∈ I.powerset,
        χ a⁻¹ * mixedChar hd ψ χ s (n:ZMod D)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    dsimp [F]
    ring
  rw [hf, mixed_pointwise hd a ha I ψ n]
  by_cases h : Nat.Coprime n D ∧ (n:ZMod Q)=a
  · rw [if_pos h, if_pos h]
    unfold normalizer
    push_cast
    field_simp [hphi,htwo] <;> ring
  · simp [h]

/-- On units, the normalized quadratic product is exactly a Boolean mask. -/
private theorem quadratic_mask {D : ℕ} [NeZero D] (I : Finset ℕ)
    (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i) (hdiv : ∀ i ∈ I, i ∣ D)
    (ψ : ℕ → DirichletCharacter ℂ D)
    (hψ : ∀ i (hi : i ∈ I), ψ i = liftQuadratic (hpr i hi).1 (hdiv i hi))
    (n : ℕ) (hn : Nat.Coprime n D) :
    (∏ i ∈ I, (1+ψ i (n:ZMod D)))/(2:ℂ)^I.card =
      if ∀ i ∈ I, jacobiSym (n:ℤ) i = 1 then 1 else 0 := by
  classical
  have hval : ∀ i ∈ I, ψ i (n:ZMod D) = (jacobiSym (n:ℤ) i : ℂ) := by
    intro i hi
    rw [hψ i hi, liftQuadratic_apply (hpr i hi).1 (hdiv i hi) n hn]
  by_cases h : ∀ i ∈ I, jacobiSym (n:ℤ) i = 1
  · rw [if_pos h]
    have hp : (∏ i ∈ I, (1+ψ i (n:ZMod D))) = ∏ _i ∈ I, (2:ℂ) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hval i hi,h i hi]
      norm_num
    rw [hp,Finset.prod_const]
    exact div_self (pow_ne_zero _ (by norm_num))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hne⟩ := h
    letI : Fact (Nat.Prime i) := ⟨(hpr i hi).1⟩
    letI : NeZero i := ⟨(hpr i hi).1.ne_zero⟩
    have hnc : Nat.Coprime n i := hn.coprime_dvd_right (hdiv i hi)
    have hunit := (ZMod.isUnit_iff_coprime n i).mpr hnc
    have hq := quadraticChar_dichotomy hunit.ne_zero
    have hj : jacobiSym (n:ℤ) i = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym i (n:ℤ)] at hne ⊢
      rcases hq with hq | hq
      · exact (hne (by simpa [legendreSym] using hq)).elim
      · simpa [legendreSym] using hq
    have hzero : (1+ψ i (n:ZMod D)) = 0 := by rw [hval i hi,hj]; norm_num
    have hp : (∏ j ∈ I, (1+ψ j (n:ZMod D))) = 0 := by
      rw [← Finset.insert_erase hi, Finset.prod_insert (by simp), hzero, zero_mul]
    rw [hp,zero_div]

/-- The actual real prime count with the middle-prime quadratic filter. -/
def maskedCesaro (D Q : ℕ) (a : ZMod Q) (I : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ (range x).filter (fun n => n.Prime ∧ Nat.Coprime n D ∧
    (n:ZMod Q)=a ∧ ∀ i ∈ I, jacobiSym (n:ℤ) i = 1),
      Real.log n*(1-(n:ℝ)/x)

/-- The real masked AP estimate needed for the endpoint proof. All extra
    hypotheses are elementary compatibility conditions on the moduli. -/
theorem maskedCesaro_error (hGRH : DirichletLNonvanishingRightOfHalf)
    {D Q : ℕ} [NeZero D] [NeZero Q] (hd : Q ∣ D)
    (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hdiv : ∀ i ∈ I, i ∣ D)
    (hco : ∀ i ∈ I, Nat.Coprime (D/i) i)
    (hQ : ∀ i ∈ I, Q ∣ D/i)
    (hother : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → j ∣ D/i)
    (x : ℕ) (hx : 144 ≤ x) :
    |maskedCesaro D Q a I x - (x:ℝ)/(2*normalizer Q I)| ≤
      200*Real.sqrt x*(Real.log ((x:ℝ)*(D:ℝ)))^2 := by
  classical
  let ψ : ℕ → DirichletCharacter ℂ D := fun i =>
    if hi : i ∈ I then liftQuadratic (hpr i hi).1 (hdiv i hi) else 1
  have hψ : ∀ i (hi : i ∈ I), ψ i = liftQuadratic (hpr i hi).1 (hdiv i hi) := by
    intro i hi; simp [ψ,hi]
  have hsep := quadratic_separation hd I hpr hdiv hco hQ hother ψ hψ
  have h := mixedMoment_error hGRH hd a ha I ψ hsep x hx
  have heq : mixedMoment hd a I ψ x = (maskedCesaro D Q a I x : ℂ) := by
    rw [mixedMoment_eq_primeSum hd a ha I ψ x]
    unfold maskedCesaro
    push_cast
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · by_cases hc : Nat.Coprime n D ∧ (n:ZMod Q)=a
      · rw [if_pos hp,if_pos hc,quadratic_mask I hpr hdiv ψ hψ n hc.1]
        by_cases hm : ∀ i ∈ I, jacobiSym (n:ℤ) i = 1
        · rw [if_pos hm, if_pos (show n.Prime ∧ Nat.Coprime n D ∧ (n:ZMod Q)=a ∧ _ from ⟨hp,hc.1,hc.2,hm⟩)]
          simp
        · have hbad : ¬ (n.Prime ∧ Nat.Coprime n D ∧ (n:ZMod Q)=a ∧
                ∀ i ∈ I, jacobiSym (n:ℤ) i = 1) := fun hh => hm hh.2.2.2
          rw [if_neg hm, if_neg hbad]
          simp
      · have hbad : ¬ (n.Prime ∧ Nat.Coprime n D ∧ (n:ZMod Q)=a ∧
              ∀ i ∈ I, jacobiSym (n:ℤ) i = 1) := fun hh => hc ⟨hh.2.1,hh.2.2.1⟩
        rw [if_pos hp, if_neg hc, if_neg hbad]
        simp
    · simp [hp]
  rw [heq] at h
  have hh : ((maskedCesaro D Q a I x - (x:ℝ)/(2*normalizer Q I) : ℝ):ℂ) =
      (maskedCesaro D Q a I x : ℂ) - (x:ℂ)/(2*(normalizer Q I:ℂ)) := by push_cast; ring
  rw [← hh,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

/-- The same statement under the original GRH definition in the project. -/
theorem maskedCesaro_error_GRH (hGRH : ESCDepthMain.DirichletGRH)
    {D Q : ℕ} [NeZero D] [NeZero Q] (hd : Q ∣ D)
    (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hdiv : ∀ i ∈ I, i ∣ D)
    (hco : ∀ i ∈ I, Nat.Coprime (D/i) i)
    (hQ : ∀ i ∈ I, Q ∣ D/i)
    (hother : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → j ∣ D/i)
    (x : ℕ) (hx : 144 ≤ x) :
    |maskedCesaro D Q a I x - (x:ℝ)/(2*normalizer Q I)| ≤
      200*Real.sqrt x*(Real.log ((x:ℝ)*(D:ℝ)))^2 := by
  have hExt : DirichletLNonvanishingRightOfHalf := by
    intro N _ χ s hs hex hzero
    by_cases h : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hex h hzero
    · have hh := hGRH N χ s (by linarith) (lt_of_not_ge h) hzero
      linarith
  exact maskedCesaro_error hExt hd a ha I hpr hdiv hco hQ hother x hx

/-- Specialize to the actual common modulus Q * ∏ i∈I i. No independent
    hypotheses about the full modulus are needed in this version. -/
theorem maskedCesaro_product_error (hGRH : ESCDepthMain.DirichletGRH)
    (Q : ℕ) [NeZero Q] (a : ZMod Q) (ha : IsUnit a) (I : Finset ℕ)
    (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hcop : ∀ i ∈ I, Nat.Coprime Q i)
    (x : ℕ) (hx : 144 ≤ x) :
    let D := Q * ∏ i ∈ I, i
    |maskedCesaro D Q a I x - (x:ℝ)/(2*normalizer Q I)| ≤
      200*Real.sqrt x*(Real.log ((x:ℝ)*(D:ℝ)))^2 := by
  classical
  let D := Q * ∏ i ∈ I, i
  change |maskedCesaro D Q a I x - (x:ℝ)/(2*normalizer Q I)| ≤ _
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Q))
      (Finset.prod_pos fun i hi => (hpr i hi).1.pos)
  letI : NeZero D := ⟨hD.ne'⟩
  have hd : Q ∣ D := dvd_mul_right _ _
  have hsplit : ∀ i ∈ I, D = (Q * ∏ j ∈ I.erase i, j)*i := by
    intro i hi
    have he : (∏ j ∈ I, j) = i * ∏ j ∈ I.erase i, j := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.prod_insert (by simp)]
    dsimp [D]
    rw [he]
    ring
  have hdiv : ∀ i ∈ I, i ∣ D := by
    intro i hi; rw [hsplit i hi]; exact dvd_mul_left _ _
  have hquot : ∀ i ∈ I, D/i = Q * ∏ j ∈ I.erase i, j := by
    intro i hi
    rw [hsplit i hi, Nat.mul_div_cancel _ (hpr i hi).1.pos]
  refine maskedCesaro_error_GRH hGRH hd a ha I hpr hdiv ?_ ?_ ?_ x hx
  · intro i hi
    rw [hquot i hi]
    apply Nat.Coprime.symm
    apply (hcop i hi).symm.mul_right
    apply Nat.Coprime.prod_right
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    exact (Nat.coprime_primes (hpr i hi).1 (hpr j hj'.2).1).mpr
      (fun h => hj'.1 h.symm)
  · intro i hi; rw [hquot i hi]; exact dvd_mul_right _ _
  · intro i hi j hj hji
    rw [hquot i hi]
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : ℕ => j)
      (Finset.mem_erase.mpr ⟨hji,hj⟩)) (dvd_mul_left _ _)

#print axioms primeTwist_error
#print axioms quadratic_separation
#print axioms mixedMoment_error
#print axioms mixedMoment_eq_primeSum
#print axioms maskedCesaro_error_GRH
#print axioms maskedCesaro_product_error

end
end QuadraticBridge
end ESCDepthEndpoint


/-! ## Endpoint integration, v5.
The base modulus is arbitrary, rather than a factorial. The analytic moment
and finite counting results below do not assume the endpoint theorem.
The concrete growth and final rounding proofs follow the finite bridge. -/
namespace ESCDepthEndpoint
namespace Integration
open ESCDepthMain QuadraticBridge Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

private def crtModulus (M : ℕ) (s : List ℕ) : ℕ := M * s.prod
private def crtClasses (B y M : ℕ) (s : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (crtModulus M s)).filter (fun a =>
    a % M = 1 ∧ ∀ q ∈ s, a % q ∈ compatibleClasses B y q)

private theorem base_dvd_modulus (M : ℕ) (s : List ℕ) : M ∣ crtModulus M s :=
  dvd_mul_right _ _

private theorem prime_dvd_modulus (M : ℕ) (s : List ℕ) (q : ℕ) (hq : q ∈ s) :
    q ∣ crtModulus M s := by
  have h : q ∣ s.prod := by
    induction s with
    | nil => simp at hq
    | cons r s ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp hq with h | h
      · subst r; exact dvd_mul_right _ _
      · exact dvd_trans (ih h) (dvd_mul_left _ _)
  exact dvd_trans h (dvd_mul_left _ _)

private theorem modulus_cons (M q : ℕ) (s : List ℕ) :
    crtModulus M (q :: s) = crtModulus M s * q := by
  simp only [crtModulus, List.prod_cons]
  ring

private theorem modulus_pos (M : ℕ) (hM : 1 < M) (s : List ℕ)
    (h : ∀ q ∈ s, Nat.Prime q) : 0 < crtModulus M s := by
  have hs : 0 < s.prod := by
    induction s with
    | nil => simp
    | cons q s ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (h q (by simp)).pos (ih (fun r hr => h r (by simp [hr])))
  exact Nat.mul_pos (by omega) hs

private theorem coprime_list_product (q : ℕ) (s : List ℕ)
    (h : ∀ r ∈ s, Nat.Coprime q r) : Nat.Coprime q s.prod := by
  induction s with
  | nil => simp
  | cons r s ih =>
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (ih (fun a ha => h a (by simp [ha])))

private theorem compatible_reduced (B y q : ℕ) (hq : Nat.Prime q) (hyq : y < q)
    (a : ℕ) (ha : a ∈ compatibleClasses B y q) : Nat.Coprime a q := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  by_contra h
  have hz : jacobiSym (a:ℤ) q = 0 := by
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    simpa [Nat.Coprime, Int.gcd_natCast_natCast] using h
  rw [compatible_negative B y q a hq hyq ha] at hz
  norm_num at hz
private theorem mem_crtClasses_raw (B y M : ℕ) (s : List ℕ) (a : ℕ) :
    a ∈ crtClasses B y M s ↔ a < crtModulus M s ∧ a % M = 1 ∧
      ∀ q ∈ s, a % q ∈ compatibleClasses B y q := by
  classical
  simp [crtClasses]

private theorem mem_crtClasses_mod (B y M : ℕ) (s : List ℕ) (a : ℕ)
    (hpos : 0 < crtModulus M s) :
    a % crtModulus M s ∈ crtClasses B y M s ↔ a % M = 1 ∧
      ∀ q ∈ s, a % q ∈ compatibleClasses B y q := by
  rw [mem_crtClasses_raw]
  rw [Nat.mod_mod_of_dvd _ (base_dvd_modulus M s)]
  simp only [Nat.mod_lt _ hpos, true_and]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun q hq => ?_⟩
    simpa only [Nat.mod_mod_of_dvd _ (prime_dvd_modulus M s q hq)] using h q hq
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun q hq => ?_⟩
    simpa only [Nat.mod_mod_of_dvd _ (prime_dvd_modulus M s q hq)] using h q hq

private noncomputable def crtPair (m n : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Finset.range (m*n)).filter (fun a => a % m ∈ S ∧ a % n ∈ T)

private theorem crtPair_mem (m n : ℕ) (S T : Finset ℕ) (a : ℕ) :
    a ∈ crtPair m n S T ↔ a < m*n ∧ a % m ∈ S ∧ a % n ∈ T := by
  simp [crtPair]

/-- Restricted two-modulus CRT: the cardinality is the product of the two
    numbers of allowed residues. This is a genuine finite bijection. -/
private theorem crtPair_card (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.Coprime m n) (S T : Finset ℕ)
    (hS : ∀ a ∈ S, a < m) (hT : ∀ b ∈ T, b < n) :
    (crtPair m n S T).card = S.card * T.card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a % m, a % n))
  · intro a ha
    have h := (crtPair_mem m n S T a).mp ha
    exact Finset.mem_product.mpr ⟨h.2.1, h.2.2⟩
  · intro a ha b hb heq
    have h1 : a ≡ b [MOD m] := congrArg Prod.fst heq
    have h2 : a ≡ b [MOD n] := congrArg Prod.snd heq
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩
    exact h.eq_of_lt_of_lt ((crtPair_mem m n S T a).mp ha).1
      ((crtPair_mem m n S T b).mp hb).1
  · rintro ⟨a,b⟩ hab
    have hab' := Finset.mem_product.mp hab
    let c := Nat.chineseRemainder hco a b
    have h1 : (c : ℕ) % m = a := (show (c : ℕ) % m = a % m from c.property.1).trans (Nat.mod_eq_of_lt (hS a hab'.1))
    have h2 : (c : ℕ) % n = b := (show (c : ℕ) % n = b % n from c.property.2).trans (Nat.mod_eq_of_lt (hT b hab'.2))
    have hc : (c : ℕ) < m*n := Nat.chineseRemainder_lt_mul hco a b hm.ne' hn.ne'
    refine ⟨c, (crtPair_mem m n S T c).mpr ⟨hc, ?_, ?_⟩, Prod.ext h1 h2⟩
    · simpa only [h1] using hab'.1
    · simpa only [h2] using hab'.2

private theorem crtClasses_cons (B y M q : ℕ) (s : List ℕ)
    (hm : 0 < crtModulus M s) :
    crtClasses B y M (q :: s) =
      crtPair (crtModulus M s) q (crtClasses B y M s) (compatibleClasses B y q) := by
  classical
  ext a
  rw [mem_crtClasses_raw, crtPair_mem, modulus_cons, mem_crtClasses_mod B y M s a hm]
  simp only [List.mem_cons]
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact ⟨ha, ⟨hb, fun r hr => hc r (Or.inr hr)⟩, hc q (Or.inl rfl)⟩
  · rintro ⟨ha, ⟨hb,hc⟩, hq⟩
    refine ⟨ha, hb, fun r hr => ?_⟩
    rcases hr with hr | hr
    · subst r; exact hq
    · exact hc r hr

private theorem crtClasses_nil (B y M : ℕ) (hM : 1 < M) : crtClasses B y M [] = {1} := by
  classical
  ext a
  rw [mem_crtClasses_raw]
  simp only [crtModulus, List.prod_nil, mul_one, List.not_mem_nil, false_implies,
    implies_true, and_true, Finset.mem_singleton]
  constructor
  · rintro ⟨ha,h⟩
    rwa [Nat.mod_eq_of_lt ha] at h
  · intro h
    subst a
    exact ⟨hM, Nat.mod_eq_of_lt (hM)⟩

/-- The CRT set consists of reduced classes, and its normalized cardinality
    factors into the local weights. No AP estimate is used here. -/
private theorem crtClasses_stats (B y M : ℕ) (hM : 1 < M) (s : List ℕ)
    (hnd : s.Nodup) (hpr : ∀ q ∈ s, Nat.Prime q ∧ y < q ∧ Nat.Coprime q M) :
    (∀ a ∈ crtClasses B y M s, Nat.Coprime a (crtModulus M s)) ∧
    ((crtClasses B y M s).card : ℝ) / (Nat.totient (crtModulus M s) : ℝ) =
      (1 / (Nat.totient (M) : ℝ)) * prodMoment (compatibleWeight B y) s := by
  classical
  induction s with
  | nil =>
    rw [crtClasses_nil B y M hM]
    simp only [crtModulus, List.prod_nil, mul_one, prodMoment, List.map_nil,
      Finset.card_singleton, Nat.cast_one]
    constructor
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      subst a
      exact Nat.coprime_one_left _
    · exact True.intro
  | cons q s ih =>
    obtain ⟨hqnot, hnds⟩ := List.nodup_cons.mp hnd
    have hq := hpr q (by simp)
    have htail : ∀ r ∈ s, Nat.Prime r ∧ y < r ∧ Nat.Coprime r M := fun r hr => hpr r (by simp [hr])
    obtain ⟨hred, hden⟩ := ih hnds htail
    have hm := modulus_pos M hM s (fun r hr => (htail r hr).1)
    have hco : Nat.Coprime (crtModulus M s) q := by
      apply Nat.Coprime.symm
      apply hq.2.2.mul_right
      apply coprime_list_product
      intro r hr
      exact (Nat.coprime_primes hq.1 (htail r hr).1).mpr (fun he => hqnot (he.symm ▸ hr))
    have heq := crtClasses_cons B y M q s hm
    have hcard : (crtClasses B y M (q :: s)).card =
        (crtClasses B y M s).card * (compatibleClasses B y q).card := by
      rw [heq]
      apply crtPair_card _ _ hm hq.1.pos hco
      · intro a ha; exact ((mem_crtClasses_raw B y M s a).mp ha).1
      · intro a ha; exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    constructor
    · intro a ha
      rw [heq] at ha
      obtain ⟨_, haS, haT⟩ := (crtPair_mem _ _ _ _ _).mp ha
      have h1 : a ≡ a % crtModulus M s [MOD crtModulus M s] := by
        simp [Nat.ModEq]
      have h2 : a ≡ a % q [MOD q] := by simp [Nat.ModEq]
      rw [modulus_cons]
      apply Nat.Coprime.mul_right
      · change Nat.gcd a _ = 1
        rw [h1.gcd_eq]
        exact hred _ haS
      · change Nat.gcd a q = 1
        rw [h2.gcd_eq]
        exact compatible_reduced B y q hq.1 hq.2.1 _ haT
    · rw [hcard, modulus_cons, Nat.totient_mul hco, Nat.totient_prime hq.1]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.1.one_lt.le, Nat.cast_one]
      change (((crtClasses B y M s).card : ℝ) * (compatibleClasses B y q).card) /
          ((Nat.totient (crtModulus M s) : ℝ) * ((q : ℝ)-1)) =
        (1 / (Nat.totient (M) : ℝ)) *
          (compatibleWeight B y q * prodMoment (compatibleWeight B y) s)
      rw [← div_mul_div_comm, hden]
      unfold compatibleWeight
      ring


/-- Prime window with the same mask as maskedCesaro. -/
private def maskPred (D Q a : ℕ) (I : Finset ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p.Coprime D ∧ p % Q = a ∧ ∀ i ∈ I, jacobiSym (p:ℤ) i = 1

private def maskedWindow (D Q a : ℕ) (I : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc (X/2) X).filter (maskPred D Q a I)

private def fullMasked (D Q a : ℕ) (I : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter (maskPred D Q a I)

private def weight (X p : ℕ) : ℝ :=
  Real.log p * tentKernel (X:ℝ) (p:ℝ) / X

private theorem half_cast (X : ℕ) (h4 : X % 4 = 0) :
    ((X/2:ℕ):ℝ) = (X:ℝ)/2 := by
  have h : (X/2)*2 = X := by omega
  have hr : ((X/2:ℕ):ℝ)*2 = (X:ℝ) := by exact_mod_cast h
  linarith

private theorem three_quarter_cast (X : ℕ) (h4 : X % 4 = 0) :
    ((3*X/4 : ℕ):ℝ) = 3*(X:ℝ)/4 := by
  have h : (3*X/4)*4 = 3*X := by omega
  have hr : ((3*X/4:ℕ):ℝ)*4 = 3*(X:ℝ) := by exact_mod_cast h
  linarith

private theorem integrated_masked (D Q a : ℕ) (I : Finset ℕ) (X Z : ℕ)
    (hZ : 0 < Z) (hZX : Z ≤ X) (ha : a < Q) :
    integratedCount (fullMasked D Q a I X) (fun p => Real.log p) (Z:ℝ) =
      (Z:ℝ)*maskedCesaro D Q (a:ZMod Q) I Z := by
  classical
  let U := fullMasked D Q a I X
  let V := (Finset.range Z).filter (maskPred D Q a I)
  have hsub : V ⊆ U := by
    intro p hp
    simp only [V,Finset.mem_filter,Finset.mem_range] at hp
    simp only [U,fullMasked,Finset.mem_filter,Finset.mem_range]
    exact ⟨by omega,hp.2⟩
  have hzr : (0:ℝ) < Z := by exact_mod_cast hZ
  unfold integratedCount
  change (∑ p ∈ U, Real.log p * max ((Z:ℝ)-(p:ℝ)) 0) = _
  calc
    _ = ∑ p ∈ V, Real.log p * max ((Z:ℝ)-(p:ℝ)) 0 := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hpV
      have hp' := Finset.mem_filter.mp hp
      have hpZ : Z ≤ p := by
        by_contra hh
        apply hpV
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'.2⟩
      have hpzr : (Z:ℝ) ≤ p := by exact_mod_cast hpZ
      rw [max_eq_right (by linarith),mul_zero]
    _ = _ := by
      unfold maskedCesaro
      have he : V = (Finset.range Z).filter (fun n => n.Prime ∧ Nat.Coprime n D ∧
          (n:ZMod Q)=(a:ZMod Q) ∧ ∀ i ∈ I, jacobiSym (n:ℤ) i = 1) := by
        ext p
        simp only [V,Finset.mem_filter,maskPred]
        rw [ESCDepthMain.residue_iff Q a p ha]
      rw [← he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpZ : p < Z := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hr : (p:ℝ) ≤ Z := by exact_mod_cast hpZ.le
      rw [max_eq_left (by linarith)]
      field_simp [ne_of_gt hzr] <;> ring

private theorem integrated_masked_error (hGRH : DirichletGRH)
    (Q a : ℕ) [NeZero Q] (I : Finset ℕ)
    (ha : a < Q) (hu : IsUnit (a:ZMod Q))
    (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hcop : ∀ i ∈ I, Nat.Coprime Q i)
    (X Z : ℕ) (hZ : 144 ≤ Z) (hZX : Z ≤ X) :
    let D := Q * ∏ i ∈ I,i
    |integratedCount (fullMasked D Q a I X) (fun p => Real.log p) (Z:ℝ) -
      (Z:ℝ)^2/(2*normalizer Q I)| ≤ (X:ℝ)*apError 200 X D := by
  classical
  let D := Q * ∏ i ∈ I,i
  have hD : 0 < D := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Q))
    (Finset.prod_pos fun i hi => (hpr i hi).1.pos)
  have hphi : 0 < normalizer Q I := by
    unfold normalizer
    have h : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    positivity
  have h := maskedCesaro_product_error hGRH Q (a:ZMod Q) hu I hpr hcop Z hZ
  change |maskedCesaro D Q (a:ZMod Q) I Z - (Z:ℝ)/(2*normalizer Q I)| ≤ apError 200 Z D at h
  change |integratedCount (fullMasked D Q a I X) (fun p => Real.log p) (Z:ℝ) - _| ≤ _
  rw [integrated_masked D Q a I X Z (by omega) hZX ha]
  have heq : (Z:ℝ)*maskedCesaro D Q (a:ZMod Q) I Z - (Z:ℝ)^2/(2*normalizer Q I) =
      (Z:ℝ)*(maskedCesaro D Q (a:ZMod Q) I Z - (Z:ℝ)/(2*normalizer Q I)) := by ring
  rw [heq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ Z)]
  exact mul_le_mul (by exact_mod_cast hZX) (h.trans (ESCDepthMain.error_mono 200 (by norm_num) (by omega) hZX hD)) (abs_nonneg _) (by positivity)

private theorem window_identity (D Q a : ℕ) (I : Finset ℕ) (X : ℕ)
    (h4 : X % 4 = 0) :
    (∑ p ∈ maskedWindow D Q a I X, weight X p) =
    (integratedCount (fullMasked D Q a I X) (fun p => Real.log p) (X:ℝ) -
      2*integratedCount (fullMasked D Q a I X) (fun p => Real.log p) (3*(X:ℝ)/4) +
      integratedCount (fullMasked D Q a I X) (fun p => Real.log p) ((X:ℝ)/2))/(X:ℝ) := by
  classical
  let U := fullMasked D Q a I X
  let V := maskedWindow D Q a I X
  have hsub : V ⊆ U := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp h.1).2; omega),h.2⟩
  have heq : (∑ p ∈ V, weight X p) = ∑ p ∈ U, weight X p := by
    apply Finset.sum_subset hsub
    intro p hp hpV
    have h := Finset.mem_filter.mp hp
    have hpl : p ≤ X/2 := by
      by_contra hh
      apply hpV
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by have := Finset.mem_range.mp h.1; omega⟩,h.2⟩
    have hr : (p:ℝ) ≤ (X:ℝ)/2 := by rw [← half_cast X h4]; exact_mod_cast hpl
    simp [weight,tent_piecewise _ _ (by positivity : (0:ℝ) ≤ X),hr]
  change (∑ p ∈ V, weight X p) = _
  rw [heq]
  unfold weight
  rw [← Finset.sum_div,tent_count_identity]

/-- GRH supplies the actual compactly supported masked AP estimate. -/
theorem masked_tent_error (hGRH : DirichletGRH)
    (Q a : ℕ) [NeZero Q] (I : Finset ℕ) (ha : a < Q) (hu : IsUnit (a:ZMod Q))
    (hpr : ∀ i ∈ I, Nat.Prime i ∧ 2 < i) (hcop : ∀ i ∈ I, Nat.Coprime Q i)
    (X : ℕ) (h4 : X % 4 = 0) (hL : 144 ≤ X/2) :
    let D := Q * ∏ i ∈ I,i
    |(∑ p ∈ maskedWindow D Q a I X, weight X p) -
      (X:ℝ)/(16*normalizer Q I)| ≤ 4*apError 200 X D := by
  let D := Q * ∏ i ∈ I,i
  have hXr : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hphi : 0 < normalizer Q I := by
    unfold normalizer
    have h : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    positivity
  have h0 := integrated_masked_error hGRH Q a I ha hu hpr hcop X X (by omega) le_rfl
  have h1 := integrated_masked_error hGRH Q a I ha hu hpr hcop X (3*X/4) (by omega) (by omega)
  have h2 := integrated_masked_error hGRH Q a I ha hu hpr hcop X (X/2) hL (by omega)
  dsimp only at h0 h1 h2 ⊢
  rw [three_quarter_cast X h4] at h1
  rw [half_cast X h4] at h2
  rw [window_identity _ _ _ _ X h4]
  refine (tent_error (X:ℝ) (normalizer Q I) _ _ _ _ hXr hphi h0 h1 h2).trans ?_
  rw [show 4*((X:ℝ)*apError 200 X D)/(X:ℝ) = 4*apError 200 X D by field_simp [hXr.ne'] <;> ring]

private def candidate (M : ℕ) (I : Finset ℕ) (X : ℕ) : Finset ℕ :=
  maskedWindow (M * ∏ i ∈ I,i) M 1 I X

private def bad (B y p q : ℕ) : Bool := by
  classical
  exact decide (p % q ∈ compatibleClasses B y q)

/-- Exact partition of the intersection moment into reduced CRT classes. -/
private theorem moment_partition (X B y M : ℕ) (I : Finset ℕ) (s : List ℕ)
    (hM : 1 < M) (hnd : s.Nodup)
    (hpr : ∀ q ∈ s, Nat.Prime q ∧ y < q ∧ Nat.Coprime q M) :
    (∑ p ∈ candidate M I X, weight X p * prodMoment (indicator (bad B y) p) s) =
    ∑ a ∈ crtClasses B y M s,
      ∑ p ∈ maskedWindow (crtModulus M s * ∏ i ∈ I,i) (crtModulus M s) a I X, weight X p := by
  classical
  let Q := crtModulus M s
  let D := Q * ∏ i ∈ I,i
  let U := (Finset.Ioc (X/2) X).filter (fun (p : ℕ) => p.Prime ∧ p.Coprime D ∧
    ∀ i ∈ I, jacobiSym (p:ℤ) i = 1)
  let S := crtClasses B y M s
  have hQ : 0 < Q := modulus_pos M hM s (fun q hq => (hpr q hq).1)
  have hred := (crtClasses_stats B y M hM s hnd hpr).1
  have hwin : ∀ a, maskedWindow D Q a I X = U.filter (fun p => p % Q = a) := by
    intro a; ext p; simp only [maskedWindow,maskPred,U,Finset.mem_filter]; tauto
  have hright : (∑ a ∈ S, ∑ p ∈ maskedWindow D Q a I X, weight X p) =
      ∑ p ∈ U with p % Q ∈ S, weight X p := by
    simp_rw [hwin]
    exact Finset.sum_fiberwise_eq_sum_filter U S (fun p => p % Q) (weight X)
  let V := Finset.Ioc (X/2) X
  have hleft : candidate M I X ⊆ V := Finset.filter_subset _ _
  have hrsub : U ⊆ V := Finset.filter_subset _ _
  change _ = ∑ a ∈ S, ∑ p ∈ maskedWindow D Q a I X, weight X p
  rw [hright]
  -- Both sides are sums over the same interval; the indicators agree pointwise.
  have hcand : candidate M I X = V.filter (maskPred (M * ∏ i ∈ I,i) M 1 I) := rfl
  have hU : U = V.filter (fun (p : ℕ) => p.Prime ∧ p.Coprime D ∧ ∀ i ∈ I, jacobiSym (p:ℤ) i = 1) := rfl
  rw [hcand,hU,Finset.sum_filter]
  rw [Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [ESCDepthMain.moment_indicator]
  have he : (p % Q ∈ S) ↔ p % M = 1 ∧ ∀ q ∈ s, bad B y p q = true := by
    rw [mem_crtClasses_mod B y M s p hQ]
    simp [bad]
  have hdvd : M * ∏ i ∈ I,i ∣ D := by
    obtain ⟨j,hj⟩ := base_dvd_modulus M s
    refine ⟨j,?_⟩
    dsimp [D,Q] at *
    rw [hj]; ring
  have hcop : p % Q ∈ S → p.Coprime (M * ∏ i ∈ I,i) → p.Coprime D := by
    intro hs hc
    have h1 : p.Coprime Q := by
      have hmod : p ≡ p % Q [MOD Q] := by simp [Nat.ModEq]
      change Nat.gcd p Q = 1
      rw [hmod.gcd_eq]
      exact hred _ hs
    exact h1.mul_right (hc.coprime_dvd_right (dvd_mul_left _ _))
  have he2 : (p.Prime ∧ p.Coprime D ∧ (∀ i ∈ I,jacobiSym (p:ℤ) i = 1) ∧ p % Q ∈ S) ↔
      maskPred (M * ∏ i ∈ I,i) M 1 I p ∧ ∀ q ∈ s,bad B y p q = true := by
    constructor
    · rintro ⟨hp,hc,hi,hs⟩
      exact ⟨⟨hp,hc.coprime_dvd_right hdvd,(he.mp hs).1,hi⟩,(he.mp hs).2⟩
    · rintro ⟨⟨hp,hc,hm,hi⟩,hb⟩
      have hs := he.mpr ⟨hm,hb⟩
      exact ⟨hp,hcop hs hc,hi,hs⟩
  have he3 : ((p.Prime ∧ p.Coprime D ∧ (∀ i ∈ I,jacobiSym (p:ℤ) i = 1)) ∧ p % Q ∈ S) ↔
      maskPred (M * ∏ i ∈ I,i) M 1 I p ∧ ∀ q ∈ s,bad B y p q = true := by
    rw [← he2]
    tauto
  by_cases h1 : maskPred (M * ∏ i ∈ I,i) M 1 I p
  · by_cases h2 : ∀ q ∈ s,bad B y p q = true
    · rw [if_pos h1, if_pos h2, if_pos (he3.mpr ⟨h1,h2⟩), mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (he3.mp h).2), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 (he3.mp h).1)]

private def mainTerm (X M : ℕ) (I : Finset ℕ) : ℝ := (X:ℝ)/(16*normalizer M I)

/-- GRH intersection estimate for the actual compatible bad classes. -/
theorem compatible_moment_GRH (hGRH : DirichletGRH)
    (X B y M : ℕ) (I : Finset ℕ) (s : List ℕ)
    (h4 : X % 4 = 0) (hL : 144 ≤ X/2) (hM : 1 < M) (hnd : s.Nodup)
    (hpr : ∀ q ∈ s, Nat.Prime q ∧ y < q ∧ Nat.Coprime q M)
    (hI : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hIM : ∀ i ∈ I, Nat.Coprime M i)
    (hdis : ∀ i ∈ I, i ∉ s) :
    |(∑ p ∈ candidate M I X, weight X p * prodMoment (indicator (bad B y) p) s) -
      mainTerm X M I * prodMoment (compatibleWeight B y) s| ≤
      ((crtClasses B y M s).card:ℝ) * (4*apError 200 X (crtModulus M s * ∏ i ∈ I,i)) := by
  classical
  let Q := crtModulus M s
  let D := Q * ∏ i ∈ I,i
  let S := crtClasses B y M s
  have hQ : 0 < Q := modulus_pos M hM s (fun q hq => (hpr q hq).1)
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hcop : ∀ i ∈ I, Nat.Coprime Q i := by
    intro i hi
    apply Nat.Coprime.symm
    apply (hIM i hi).symm.mul_right
    apply coprime_list_product
    intro q hq
    exact (Nat.coprime_primes (hI i hi).1 (hpr q hq).1).mpr (fun he => hdis i hi (he.symm ▸ hq))
  obtain ⟨hred,hden⟩ := crtClasses_stats B y M hM s hnd hpr
  rw [moment_partition X B y M I s hM hnd hpr]
  let f : ℕ → ℝ := fun a => ∑ p ∈ maskedWindow D Q a I X, weight X p
  let m : ℝ := (X:ℝ)/(16*normalizer Q I)
  have hmain : mainTerm X M I * prodMoment (compatibleWeight B y) s = (S.card:ℝ)*m := by
    unfold mainTerm
    dsimp [m]
    unfold normalizer
    have hh : (0:ℝ) < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < M by omega)
    have hq : (0:ℝ) < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
    have htwo : (0:ℝ) < 2^I.card := by positivity
    change _ / (16*((M.totient:ℝ)*2^I.card)) * _ = _
    -- factor out X/(16*2^|I|) before using the exact CRT density.
    calc
      _ = ((X:ℝ)/(16*2^I.card)) * ((1/(M.totient:ℝ))*prodMoment (compatibleWeight B y) s) := by field_simp [hh.ne',htwo.ne'] <;> ring
      _ = ((X:ℝ)/(16*2^I.card)) * ((S.card:ℝ)/(Q.totient:ℝ)) := by rw [← hden]
      _ = _ := by field_simp [hq.ne',htwo.ne'] <;> ring
  rw [hmain]
  change |(∑ a ∈ S,f a) - (S.card:ℝ)*m| ≤ (S.card:ℝ)*(4*apError 200 X D)
  calc
    _ = |∑ a ∈ S,(f a-m)| := by rw [Finset.sum_sub_distrib]; simp
    _ ≤ ∑ a ∈ S,|f a-m| := by first | exact Finset.abs_sum_le_sum_abs _ _ | exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S,4*apError 200 X D := by
      apply Finset.sum_le_sum
      intro a ha
      exact masked_tent_error hGRH Q a I ((mem_crtClasses_raw B y M s a).mp ha).1
        ((ZMod.isUnit_iff_coprime a Q).mpr (hred a ha)) hI hcop X h4 hL
    _ = _ := by simp

/-- Finite lower bound from GRH. Only an explicit bound on each intersection
    error is required, not an abstract sieve axiom. -/
theorem finite_GRH_count (hGRH : DirichletGRH)
    (X B y M n : ℕ) (I : Finset ℕ) (qs : List ℕ) (e : ℝ)
    (h4 : X % 4 = 0) (hL : 144 ≤ X/2) (hM : 1 < M) (hnd : qs.Nodup)
    (hpr : ∀ q ∈ qs, Nat.Prime q ∧ y < q ∧ Nat.Coprime q M)
    (hI : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hIM : ∀ i ∈ I, Nat.Coprime M i) (hdis : ∀ i ∈ I, i ∉ qs)
    (herr : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      ((crtClasses B y M s).card:ℝ) * (4*apError 200 X (crtModulus M s * ∏ i ∈ I,i)) ≤ e) :
    mainTerm X M I * trunc (qs.map (compatibleWeight B y)) (2*n+1) - termCount qs (2*n+1)*e ≤
      Real.log (X:ℝ) * (((candidate M I X).filter (fun p => ∀ q ∈ qs,bad B y p q = false)).card:ℝ) := by
  classical
  apply weighted_sieve_card_lower (candidate M I X) qs (bad B y) (compatibleWeight B y)
    (weight X) n (mainTerm X M I) e (Real.log X)
  · intro p hp
    have h := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp h.1
    have hpP := h.2.1
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpP.pos
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpP.one_lt.le
    have hpX : (p:ℝ) ≤ X := by exact_mod_cast hi.2
    have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hl := Real.log_nonneg hp1
    have hlX := Real.log_le_log hp0 hpX
    have ht := tent_nonneg (X:ℝ) (p:ℝ) hX.le
    have htop : tentKernel (X:ℝ) (p:ℝ) ≤ (X:ℝ) := by
      rw [tent_piecewise _ _ hX.le]; split_ifs <;> linarith
    unfold weight
    refine ⟨div_nonneg (mul_nonneg hl ht) hX.le,?_⟩
    apply (div_le_iff₀ hX).2
    exact mul_le_mul hlX htop ht (hl.trans hlX)
  · intro s hs hlen
    have hsub := ESCDepthMain.pick_sublist hs
    exact (compatible_moment_GRH hGRH X B y M I s h4 hL hM (List.Nodup.sublist hsub hnd)
      (fun q hq => hpr q (hsub.subset hq)) hI hIM (fun i hi hs => hdis i hi (hsub.subset hs))).trans
      (herr s hs hlen)

private def survivors (X B y M : ℕ) (I : Finset ℕ) (qs : List ℕ) : Finset ℕ := by
  classical
  exact (candidate M I X).filter (fun p => ∀ q ∈ qs, bad B y p q = false)

private theorem base_residue (p M d : ℕ) (hM : 1 < M) (hd : d ∣ M)
    (hd1 : 1 < d) (hp : p % M = 1) : p % d = 1 := by
  have hm : p ≡ 1 [MOD M] := by
    change p % M = 1 % M
    rw [hp,Nat.mod_eq_of_lt hM]
  have h := hm.of_dvd hd
  change p % d = 1 % d at h
  simpa [Nat.mod_eq_of_lt hd1] using h

/-- Coverage of the genuine Witness predicate, not an assumed endpoint result. -/
theorem survivors_subset (delta : ℝ) (X B y z M : ℕ) (I : Finset ℕ) (qs : List ℕ)
    (hM : 1 < M) (h840 : 840 ∣ M) (hByz : B ≤ y*z)
    (hbase : ∀ s : ℕ, 0 < s → s ≤ y → s ∣ M)
    (hmid : ∀ q : ℕ, Nat.Prime q → y < q → q ≤ z → q ∈ I)
    (hlarge : ∀ q : ℕ, Nat.Prime q → z < q → q ≤ B → q ∈ qs)
    (hdepth : ∀ p ∈ Finset.Ioc (X/2) X, endpointDepth delta p ≤ (B:ℝ)) :
    survivors X B y M I qs ⊆ endpointPrimes delta X := by
  classical
  intro p hp
  obtain ⟨hc,hgood⟩ := Finset.mem_filter.mp hp
  obtain ⟨hwin,hpP,hcop,hmod,hmask⟩ := Finset.mem_filter.mp hc
  have h840p := base_residue p M 840 hM h840 (by decide) hmod
  refine Finset.mem_filter.mpr ⟨hwin,hpP,h840p,?_⟩
  intro R hR
  by_contra hn
  have hRB : R ≤ B := by exact_mod_cast (le_of_not_gt hn).trans (hdepth p hwin)
  have hsmall : ∀ q : ℕ, Nat.Prime q → q ≤ z → jacobiSym (p:ℤ) q = 1 := by
    intro q hq hqz
    by_cases hqy : q ≤ y
    · have hm := base_residue p M q hM (hbase q hq.pos hqy) hq.one_lt hmod
      have hmZ : (p:ℤ) % (q:ℤ) = 1 := by exact_mod_cast hm
      rw [jacobiSym.mod_left (p:ℤ) q,hmZ,jacobiSym.one_left]
    · exact hmask q (hmid q hq (lt_of_not_ge hqy) hqz)
  have hbasep : ∀ s : ℕ, 0 < s → s ≤ y → s ∣ p-1 := by
    intro s hs hsy
    by_cases h1 : s = 1
    · simp [h1]
    · have hsm := base_residue p M s hM (hbase s hs hsy) (by omega) hmod
      refine ⟨p/s,?_⟩
      have h := Nat.mod_add_div p s
      rw [hsm] at h
      omega
  obtain ⟨q,hq,hqz,hqB,hbad⟩ := compatible_coverage B y z p R hpP.pos hByz hRB hR hsmall hbasep
  have hfalse := hgood q (hlarge q hq hqz hqB)
  have htrue : bad B y p q = true := by simp [bad,hbad]
  exact Bool.noConfusion (htrue.symm.trans hfalse)

/-- This result combines the masked analytic estimate, exact CRT, the finite
Bonferroni sieve, and witness coverage. Its remaining inputs are solely
numerical bounds on the concrete parameters. -/
theorem finite_endpoint_GRH (hGRH : DirichletGRH)
    (delta : ℝ) (X B y z M n : ℕ) (I : Finset ℕ) (qs : List ℕ) (e : ℝ)
    (h4 : X % 4 = 0) (hL : 144 ≤ X/2) (hM : 1 < M) (hnd : qs.Nodup)
    (hpr : ∀ q ∈ qs, Nat.Prime q ∧ y < q ∧ Nat.Coprime q M)
    (hI : ∀ i ∈ I, Nat.Prime i ∧ 2 < i)
    (hIM : ∀ i ∈ I, Nat.Coprime M i) (hdis : ∀ i ∈ I, i ∉ qs)
    (herr : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
      ((crtClasses B y M s).card:ℝ) * (4*apError 200 X (crtModulus M s * ∏ i ∈ I,i)) ≤ e)
    (h840 : 840 ∣ M) (hByz : B ≤ y*z)
    (hbase : ∀ s : ℕ, 0 < s → s ≤ y → s ∣ M)
    (hmid : ∀ q : ℕ, Nat.Prime q → y < q → q ≤ z → q ∈ I)
    (hlarge : ∀ q : ℕ, Nat.Prime q → z < q → q ≤ B → q ∈ qs)
    (hdepth : ∀ p ∈ Finset.Ioc (X/2) X, endpointDepth delta p ≤ (B:ℝ)) :
    mainTerm X M I * trunc (qs.map (compatibleWeight B y)) (2*n+1) - termCount qs (2*n+1)*e ≤
      Real.log (X:ℝ) * ((endpointPrimes delta X).card:ℝ) := by
  have h := finite_GRH_count hGRH X B y M n I qs e h4 hL hM hnd hpr hI hIM hdis herr
  have hsub := survivors_subset delta X B y z M I qs hM h840 hByz hbase hmid hlarge hdepth
  have hcard : ((survivors X B y M I qs).card:ℝ) ≤ (endpointPrimes delta X).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hlog : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact h.trans (mul_le_mul_of_nonneg_left hcard hlog)

/-- Scalar step. The old counting proof works unchanged with any sublinear
budget U, not only a fixed power of log X. -/
theorem scalar_endpoint (T U C V H e : ℝ)
    (hT : 0 < T) (hU : 0 ≤ U) (hUT : U ≤ T/64)
    (h2 : 2 ≤ Real.exp U) (h8 : 8*T ≤ Real.exp U)
    (hC : Real.exp (T-2*U) ≤ C) (hV : Real.exp (-3*U) ≤ V)
    (hH : 0 ≤ H) (he : 0 ≤ e)
    (hHup : H ≤ Real.exp (T/16)) (heup : e ≤ Real.exp (5*T/8)) :
    T*Real.exp (T-6*U) ≤ C*V-H*e := by
  have h := ESCDepthMain.count_scalar_lower T U C V H e hT hU hUT h2 h8 hC hV hH he hHup heup
  have hle : T*Real.exp (T-6*U) ≤ (4*T)*Real.exp (T-6*U) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith
  exact hle.trans h

/-- A budget for endpoint growth, instantiated below by endpoint_budget_growth. -/
structure EndpointBudget (delta : ℝ) (X : ℕ) where
  B : ℕ
  y : ℕ
  z : ℕ
  M : ℕ
  n : ℕ
  I : Finset ℕ
  qs : List ℕ
  e : ℝ
  U : ℝ
  hL : 144 ≤ X/2
  hM : 1 < M
  hnd : qs.Nodup
  hpr : ∀ q ∈ qs, Nat.Prime q ∧ y < q ∧ Nat.Coprime q M
  hI : ∀ i ∈ I, Nat.Prime i ∧ 2 < i
  hIM : ∀ i ∈ I, Nat.Coprime M i
  hdis : ∀ i ∈ I, i ∉ qs
  herr : ∀ s, Pick s qs → s.length ≤ 2*n+1 →
    ((crtClasses B y M s).card:ℝ) * (4*apError 200 X (crtModulus M s * ∏ i ∈ I,i)) ≤ e
  h840 : 840 ∣ M
  hByz : B ≤ y*z
  hbase : ∀ s : ℕ, 0 < s → s ≤ y → s ∣ M
  hmid : ∀ q : ℕ, Nat.Prime q → y < q → q ≤ z → q ∈ I
  hlarge : ∀ q : ℕ, Nat.Prime q → z < q → q ≤ B → q ∈ qs
  hdepth : ∀ p ∈ Finset.Ioc (X/2) X, endpointDepth delta p ≤ (B:ℝ)
  hT : 0 < Real.log (X:ℝ)
  hU : 0 ≤ U
  hUT : U ≤ Real.log (X:ℝ)/64
  h2 : 2 ≤ Real.exp U
  h8 : 8*Real.log (X:ℝ) ≤ Real.exp U
  hC : Real.exp (Real.log (X:ℝ)-2*U) ≤ mainTerm X M I
  hw : ∀ w ∈ qs.map (compatibleWeight B y), 0 ≤ w ∧ w ≤ 1/2
  hn : 4*(qs.map (compatibleWeight B y)).sum ≤ (n:ℝ)
  hmu : (qs.map (compatibleWeight B y)).sum ≤ U
  he : 0 ≤ e
  hHup : termCount qs (2*n+1) ≤ Real.exp (Real.log (X:ℝ)/16)
  heup : e ≤ Real.exp (5*Real.log (X:ℝ)/8)

/-- All finite and analytic steps now feed the same quantitative conclusion. -/
theorem count_of_budget (hGRH : DirichletGRH) (delta : ℝ) (X : ℕ)
    (h4 : X % 4 = 0) (b : EndpointBudget delta X) :
    Real.exp (Real.log (X:ℝ)-6*b.U) ≤ (endpointPrimes delta X).card := by
  have hlow := finite_endpoint_GRH hGRH delta X b.B b.y b.z b.M b.n b.I b.qs b.e
    h4 b.hL b.hM b.hnd b.hpr b.hI b.hIM b.hdis b.herr b.h840 b.hByz b.hbase b.hmid b.hlarge b.hdepth
  have hv := trunc_half_exp _ b.hw b.n b.hn
  have hV : Real.exp (-3*b.U) ≤ trunc (b.qs.map (compatibleWeight b.B b.y)) (2*b.n+1) := by
    have h1 : Real.exp (-2*b.U) ≤ Real.exp (-2*(b.qs.map (compatibleWeight b.B b.y)).sum) :=
      Real.exp_le_exp.mpr (by linarith [b.hmu])
    have h2 : 2*Real.exp (-3*b.U) ≤ Real.exp (-2*b.U) := by
      calc
        _ ≤ Real.exp b.U*Real.exp (-3*b.U) := mul_le_mul_of_nonneg_right b.h2 (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
    linarith
  have hs := scalar_endpoint (Real.log (X:ℝ)) b.U (mainTerm X b.M b.I)
    (trunc (b.qs.map (compatibleWeight b.B b.y)) (2*b.n+1)) (termCount b.qs (2*b.n+1)) b.e
    b.hT b.hU b.hUT b.h2 b.h8 b.hC hV (termCount_nonneg _ _) b.he b.hHup b.heup
  exact (mul_le_mul_iff_right₀ b.hT).mp (hs.trans hlow)

/-- The precise asymptotic construction, proved below; no counting conclusion is included in its definition. -/
def EndpointBudgetGrowth : Prop :=
  ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → X % 4 = 0 →
      ∃ b : EndpointBudget delta X,
        b.U ≤ C * Real.log (X:ℝ) / (Real.log (Real.log (X:ℝ)))^(delta/2)

/-- Assembly at multiples of four; the growth theorem is supplied below. -/
theorem endpoint_counting_four_from_growth (hGRH : DirichletGRH)
    (hg : EndpointBudgetGrowth) (delta : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → X % 4 = 0 →
      (X:ℝ)*Real.exp (-C*Real.log (X:ℝ)/(Real.log (Real.log (X:ℝ)))^(delta/2)) ≤
        (endpointPrimes delta X).card := by
  obtain ⟨C,hC,X₀,hg⟩ := hg delta hd hd1
  refine ⟨6*C,by positivity,max X₀ 4,?_⟩
  intro X hX h4
  obtain ⟨b,hb⟩ := hg X ((le_max_left _ _).trans hX) h4
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := (le_max_right X₀ 4).trans hX; omega)
  have hh : (X:ℝ)*Real.exp (-6*C*Real.log (X:ℝ)/(Real.log (Real.log (X:ℝ)))^(delta/2)) =
      Real.exp (Real.log (X:ℝ)-6*(C*Real.log (X:ℝ)/(Real.log (Real.log (X:ℝ)))^(delta/2))) := by
    calc
      _ = Real.exp (Real.log (X:ℝ))*Real.exp (-6*C*Real.log (X:ℝ)/(Real.log (Real.log (X:ℝ)))^(delta/2)) := by rw [Real.exp_log hp]
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hmul : (X:ℝ)*Real.exp (-6*C*Real.log (X:ℝ)/(Real.log (Real.log (X:ℝ)))^(delta/2)) ≤
      Real.exp (Real.log (X:ℝ)-6*b.U) := by
    rw [hh]
    exact Real.exp_le_exp.mpr (by linarith)
  convert hmul.trans (count_of_budget hGRH delta X h4 b) using 2 <;> ring


/-! ## Concrete parameter construction: use Chebyshev, not factorial growth. -/

def lcmBase (y : ℕ) : ℕ := 840 * Nat.lcmUpto y

private theorem lcmBase_gt_one (y : ℕ) : 1 < lcmBase y := by
  have h := Nat.lcmUpto_pos y
  unfold lcmBase
  omega

private theorem lcmBase_divides (y s : ℕ) (hs : 0 < s) (hsy : s ≤ y) : s ∣ lcmBase y := by
  have hd : s ∣ Nat.lcmUpto y := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,hsy⟩)
  exact dvd_trans hd (dvd_mul_left _ _)

private theorem lcmBase_coprime (y q : ℕ) (hy : 7 ≤ y) (hq : q.Prime) (h : y < q) :
    q.Coprime (lcmBase y) := by
  have hd : lcmBase y ∣ ESCDepthMain.baseMod y := by
    unfold lcmBase ESCDepthMain.baseMod
    exact Nat.mul_dvd_mul_left _ (Nat.lcmUpto_dvd_factorial y)
  exact (ESCDepthMain.coprime_base y q hy hq h).coprime_dvd_right hd

/-- Chebyshev's bound already exists at the pinned Mathlib revision. -/
theorem lcmBase_log_le (y : ℕ) : Real.log (lcmBase y:ℝ) ≤ 839+7*(y:ℝ) := by
  have hp : (0:ℝ) < Nat.lcmUpto y := by exact_mod_cast Nat.lcmUpto_pos y
  have h := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ y by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h840 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<840)
  unfold lcmBase
  rw [Nat.cast_mul,Real.log_mul (by norm_num) hp.ne']
  norm_num at h840 ⊢
  nlinarith only [h, h840, mul_nonneg (show 0 ≤ 3-Real.log 4 by linarith only [h4])
    (show (0:ℝ) ≤ y by positivity)]

private def middlePrimes (y z : ℕ) : Finset ℕ := (Finset.Ioc y z).filter Nat.Prime

private theorem middle_mem {y z q : ℕ} : q ∈ middlePrimes y z ↔ y < q ∧ q ≤ z ∧ q.Prime := by
  simp [middlePrimes, and_assoc]

private theorem middle_log_sum (y z : ℕ) :
    (∑ i ∈ middlePrimes y z, Real.log (i:ℝ)) ≤ 3*(z:ℝ) := by
  have hsub : middlePrimes y z ⊆ (Finset.Ioc 0 z).filter Nat.Prime := by
    intro q hq
    obtain ⟨hqy,hqz,hp⟩ := middle_mem.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,hqz⟩,hp⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
    Real.log_nonneg (show (1:ℝ) ≤ (q:ℝ) by exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt.le))
  have ht := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ z by positivity)
  rw [Chebyshev.theta,Nat.floor_natCast] at ht
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  exact h.trans (ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private theorem middle_card_log (y z : ℕ) :
    ((middlePrimes y z).card:ℝ)*Real.log (y:ℝ) ≤ 3*(z:ℝ) := by
  by_cases hy : y=0
  · simp [hy]
  have hp : (0:ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero hy
  calc
    _ = ∑ _i ∈ middlePrimes y z, Real.log (y:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ middlePrimes y z, Real.log (i:ℝ) := Finset.sum_le_sum fun i hi =>
      Real.log_le_log hp (by exact_mod_cast (middle_mem.mp hi).1.le)
    _ ≤ _ := middle_log_sum y z

private theorem middle_log_product (y z : ℕ) :
    Real.log ((∏ i ∈ middlePrimes y z,i : ℕ):ℝ) ≤ 3*(z:ℝ) := by
  rw [Nat.cast_prod, Real.log_prod (fun i hi => by
    have := (middle_mem.mp hi).2.2.pos
    positivity)]
  exact middle_log_sum y z

private theorem list_modulus_log (M B : ℕ) (hM : 1 < M) (hB : 0 < B)
    (s : List ℕ) (h : ∀ q ∈ s, q.Prime ∧ q ≤ B) :
    Real.log (crtModulus M s:ℝ) ≤ Real.log (M:ℝ)+(s.length:ℝ)*Real.log (B:ℝ) := by
  have hpos := modulus_pos M hM s (fun q hq => (h q hq).1)
  have hprod := ESCDepthMain.growth_list_prod_le s B (fun q hq => (h q hq).2)
  have hnat : crtModulus M s ≤ M*B^s.length := Nat.mul_le_mul_left M hprod
  have hh := Real.log_le_log (show (0:ℝ) < crtModulus M s by exact_mod_cast hpos)
    (show (crtModulus M s:ℝ) ≤ (M:ℝ)*(B:ℝ)^s.length by exact_mod_cast hnat)
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [Real.log_mul hm (pow_ne_zero _ hb),Real.log_pow] at hh
  exact hh

private theorem log_class_error (X B y M : ℕ) (I : Finset ℕ) (s : List ℕ)
    (hX : 1 < X) (hM : 1 < M) (hpr : ∀ q ∈ s, q.Prime)
    (hI : ∀ i ∈ I, i.Prime)
    (hQ : Real.log (crtModulus M s:ℝ) ≤ Real.log (X:ℝ)/64)
    (hD : Real.log ((crtModulus M s * ∏ i ∈ I,i : ℕ):ℝ) ≤ 13*(Real.log (X:ℝ))^2)
    (hT : 1 ≤ Real.log (X:ℝ))
    (hpoly : 200000*(Real.log (X:ℝ))^4 ≤ Real.exp (Real.log (X:ℝ)/16)) :
    ((crtClasses B y M s).card:ℝ)*(4*apError 200 X (crtModulus M s * ∏ i ∈ I,i)) ≤
      Real.exp (5*Real.log (X:ℝ)/8) := by
  let T := Real.log (X:ℝ)
  let Q := crtModulus M s
  let D := Q * ∏ i ∈ I,i
  have hQp : 0 < Q := modulus_pos M hM s hpr
  have hDp : 0 < D := Nat.mul_pos hQp (Finset.prod_pos fun i hi => (hI i hi).pos)
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQp
  have hDr : (0:ℝ) < D := by exact_mod_cast hDp
  have hXp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hQe : (Q:ℝ) ≤ Real.exp (T/64) := by
    have hh : Real.exp (Real.log (Q:ℝ)) ≤ Real.exp (T/64) := Real.exp_le_exp.mpr hQ
    rwa [Real.exp_log hQr] at hh
  have hc : ((crtClasses B y M s).card:ℝ) ≤ Real.exp (T/64) := by
    apply le_trans _ hQe
    exact_mod_cast (show (crtClasses B y M s).card ≤ Q by
      unfold crtClasses Q; simpa using Finset.card_filter_le (s := Finset.range (crtModulus M s)) _)
  have hl : Real.log ((X:ℝ)*(D:ℝ)) ≤ 14*T^2 := by
    rw [Real.log_mul hXp.ne' hDr.ne']
    change T+Real.log (D:ℝ) ≤ 14*T^2
    change Real.log (D:ℝ) ≤ 13*T^2 at hD
    nlinarith [mul_nonneg (show 0 ≤ T by dsimp [T]; linarith) (show 0 ≤ T-1 by dsimp [T]; linarith)]
  have hl0 : 0 ≤ Real.log ((X:ℝ)*(D:ℝ)) := Real.log_nonneg (by
    have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX.le
    have h2 : (1:ℝ) ≤ D := by exact_mod_cast hDp
    exact one_le_mul_of_one_le_of_one_le h1 h2)
  have hsqrt : Real.sqrt (X:ℝ) = Real.exp (T/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXp]
    congr 1 <;> ring
  have he : 4*apError 200 X D ≤ 200000*T^4*Real.exp (T/2) := by
    unfold apError
    rw [hsqrt]
    have h := pow_le_pow_left₀ hl0 hl 2
    calc
      _ ≤ 4*(200*Real.exp (T/2)*(14*T^2)^2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (Real.exp_pos (T/2)).le (show 0 ≤ T^4 by positivity)]
  calc
    _ ≤ Real.exp (T/64)*(200000*T^4*Real.exp (T/2)) :=
      mul_le_mul hc he (by unfold apError; positivity) (by positivity)
    _ ≤ Real.exp (T/64)*(Real.exp (T/16)*Real.exp (T/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (by positivity)) (by positivity)
    _ = Real.exp (37*T/64) := by rw [← Real.exp_add,← Real.exp_add]; congr 1 <;> ring
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [T]; linarith)

private theorem main_budget (X M : ℕ) (I : Finset ℕ) (hX : 0 < X) (hM : 1 < M) (U : ℝ)
    (h : Real.log (M:ℝ)+(I.card:ℝ)*Real.log 2+Real.log 16 ≤ 2*U) :
    Real.exp (Real.log (X:ℝ)-2*U) ≤ mainTerm X M I := by
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hphi : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < M by omega)
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hnorm : (0:ℝ) < 16*normalizer M I := by unfold normalizer; positivity
  have hprod : (16:ℝ)*(M:ℝ)*2^I.card ≤ Real.exp (2*U) := by
    have he : Real.log ((16:ℝ)*(M:ℝ)*2^I.card) ≤ 2*U := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hm.ne',Real.log_pow]
      linarith
    simpa only [Real.exp_log (show (0:ℝ)<16*(M:ℝ)*2^I.card by positivity)] using Real.exp_le_exp.mpr he
  have hnle : 16*normalizer M I ≤ Real.exp (2*U) := by
    apply le_trans _ hprod
    unfold normalizer
    have ht : (M.totient:ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
    calc
      _ ≤ 16*((M:ℝ)*2^I.card) := by gcongr
      _ = _ := by ring
  unfold mainTerm
  apply (le_div_iff₀ hnorm).2
  calc
    _ ≤ Real.exp (Real.log (X:ℝ)-2*U)*Real.exp (2*U) := mul_le_mul_of_nonneg_left hnle (by positivity)
    _ = _ := by rw [← Real.exp_add,show Real.log (X:ℝ)-2*U+2*U=Real.log (X:ℝ) by ring,Real.exp_log hx]

/-- A sublinear logarithmic budget dominates any smaller fixed power. -/
private theorem endpoint_budget_dominates (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in Filter.atTop,
      C*T^((3:ℝ)/4)*(1+Real.log T) ≤ T^((7:ℝ)/8) := by
  filter_upwards [ESCDepthMain.growth_log_power_small (7/8) C 1 (by norm_num) (by norm_num) hC,
    Filter.eventually_ge_atTop (1:ℝ)] with T h hT
  have hTp : 0 < T := by linarith
  have hpow : 0 < T^((1:ℝ)/8) := Real.rpow_pos_of_pos hTp _
  apply (mul_le_mul_iff_left₀ hpow).mp
  calc
    _ = C*T^((7:ℝ)/8)*(1+Real.log T) := by
      rw [show (7:ℝ)/8 = 3/4+1/8 by norm_num,Real.rpow_add hTp]
      ring
    _ ≤ T := by simpa using h
    _ = T^((7:ℝ)/8)*T^((1:ℝ)/8) := by rw [← Real.rpow_add hTp]; norm_num

private theorem log_small_power : ∀ᶠ T : ℝ in Filter.atTop,
    Real.log T ≤ T^((1:ℝ)/8) := by
  filter_upwards [ESCDepthMain.growth_log_power_small (7/8) 1 1 (by norm_num) (by norm_num) (by norm_num),
    Filter.eventually_ge_atTop (1:ℝ)] with T h hT
  have hTp : 0 < T := by linarith
  have hpow : 0 < T^((7:ℝ)/8) := Real.rpow_pos_of_pos hTp _
  apply (mul_le_mul_iff_right₀ hpow).mp
  calc
    _ ≤ T^((7:ℝ)/8)*(1+Real.log T) := mul_le_mul_of_nonneg_left (by linarith) hpow.le
    _ ≤ T := by simpa using h
    _ = T^((7:ℝ)/8)*T^((1:ℝ)/8) := by rw [← Real.rpow_add hTp]; norm_num

/-- Concrete growth construction. This proof uses the six-root estimate at
    exponent 1/4, and only elementary Chebyshev estimates for the small primes. -/
theorem endpoint_budget_growth : EndpointBudgetGrowth := by
  classical
  intro delta hd hd1
  let r : ℝ := delta/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  obtain ⟨C,hC,hglobal⟩ := strong_global_density_bound (1/12) (by norm_num)
  have hdensity : ∀ B y z : ℕ, 1 ≤ y → y ≤ z → z*z > B → B ≤ y*z →
      (∑ q ∈ (Finset.Ioc z B).filter Nat.Prime,compatibleWeight B y q) ≤ C*(B:ℝ)^((1:ℝ)/4) := by
    intro B y z hy hyz hzB hByz
    simpa only [show (1:ℝ)/6+1/12=1/4 by norm_num] using hglobal B y z hy hyz hzB hByz
  have hlargeLog : ∀ᶠ T : ℝ in Filter.atTop, (64000:ℝ) ≤ (Real.log T)^r :=
    ((tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop).eventually_ge_atTop 64000
  let K : ℝ := 200000*120*16^5
  have hlarge : ∀ᶠ T : ℝ in Filter.atTop,
      max (Real.exp 1) (max 1024 K) ≤ T ∧ Real.log T ≤ T^((1:ℝ)/8) ∧
      64000 ≤ (Real.log T)^r ∧ 1000*(C+1)*T^((3:ℝ)/4)*(1+Real.log T) ≤ T^((7:ℝ)/8) ∧
      7 ≤ T^((7:ℝ)/8) := by
    filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 1) (max 1024 K)),log_small_power,
      hlargeLog,endpoint_budget_dominates (1000*(C+1)) (by positivity),
      ESCDepthMain.growth_power_large (7/8) 7 (by norm_num)] with T h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.1 hlarge
  refine ⟨1000,by norm_num,max 288 (Nat.ceil (Real.exp T₀)),?_⟩
  intro X hX₀ h4
  let T := Real.log (X:ℝ)
  let t := Real.log T
  have hX288 : 288 ≤ X := (le_max_left _ _).trans hX₀
  have hXp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hTge : T₀ ≤ T := by
    have he : Real.exp T₀ ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 288 (Nat.ceil (Real.exp T₀))).trans hX₀)
    simpa [T] using Real.log_le_log (Real.exp_pos T₀) he
  obtain ⟨hTbig,htsmall,htr,hdom,h7⟩ := hT₀ T hTge
  have hT1024 : 1024 ≤ T := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hTbig
  have hT1 : 1 ≤ T := by linarith
  have hTp : 0 < T := by linarith
  have ht1 : 1 ≤ t := by
    have hh := Real.log_le_log (Real.exp_pos (1:ℝ)) ((le_max_left _ _).trans hTbig)
    simpa only [Real.log_exp,t] using hh
  have htp : 0 < t := by linarith
  have htT : t ≤ T := by
    exact htsmall.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1:ℝ)/8 ≤ 1))
  let a := T/t^r
  have htrp : 0 < t^r := Real.rpow_pos_of_pos htp _
  have haT : a ≤ T := by
    dsimp [a]
    apply (div_le_iff₀ htrp).2
    nlinarith [mul_nonneg hTp.le (show 0 ≤ t^r-1 by linarith)]
  have ha7 : T^((7:ℝ)/8) ≤ a := by
    dsimp [a]
    apply (le_div_iff₀ htrp).2
    have hrt : t^r ≤ t := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hr1
    calc
      _ ≤ T^((7:ℝ)/8)*T^((1:ℝ)/8) := mul_le_mul_of_nonneg_left (hrt.trans htsmall) (by positivity)
      _ = T := by rw [← Real.rpow_add hTp]; norm_num
  have ha : 7 ≤ a := h7.trans ha7
  have hap : 0 < a := by linarith
  let U := 1000*a
  have hUT : U ≤ T/64 := by
    dsimp [U,a]
    rw [show 1000*(T/t^r) = (1000*T)/t^r by ring]
    apply (div_le_iff₀ htrp).2
    nlinarith only [mul_le_mul_of_nonneg_left htr hTp.le]
  let B : ℕ := Nat.ceil (a^2*t)
  let y : ℕ := Nat.ceil a
  let z : ℕ := Nat.ceil (2*a*t)
  have hBt : 1 ≤ a^2*t := by nlinarith [sq_nonneg (a-1),mul_nonneg (show 0≤a^2-1 by nlinarith) (show 0≤t-1 by linarith)]
  have hzt : 1 ≤ 2*a*t := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤t-1 by linarith)]
  obtain ⟨hBlo,hBhi⟩ := ESCDepthMain.growth_ceil_bounds (a^2*t) hBt
  obtain ⟨hylo,hyhi⟩ := ESCDepthMain.growth_ceil_bounds a (by linarith)
  obtain ⟨hzlo,hzhi⟩ := ESCDepthMain.growth_ceil_bounds (2*a*t) hzt
  change a^2*t ≤ (B:ℝ) at hBlo
  change (B:ℝ) ≤ 2*(a^2*t) at hBhi
  change a ≤ (y:ℝ) at hylo
  change (y:ℝ) ≤ 2*a at hyhi
  change 2*a*t ≤ (z:ℝ) at hzlo
  change (z:ℝ) ≤ 2*(2*a*t) at hzhi
  have hy7 : 7 ≤ y := by exact_mod_cast ha.trans hylo
  have hBpos : 0 < B := by exact_mod_cast (show (0:ℝ) < B by linarith)
  have hB1 : (1:ℝ) ≤ B := hBt.trans hBlo
  have hB3 : (B:ℝ) ≤ 2*T^((3:ℝ)) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ 2*(a^2*t) := hBhi
      _ ≤ 2*(T^2*T) := by gcongr
      _ = _ := by ring
  have hyz : y ≤ z := by
    exact_mod_cast (show (y:ℝ) ≤ z from hyhi.trans ((by nlinarith [mul_nonneg hap.le (show 0≤t-1 by linarith)] : 2*a ≤ 2*a*t).trans hzlo))
  have hByz : B ≤ y*z := by
    exact_mod_cast (show (B:ℝ) ≤ (y:ℝ)*(z:ℝ) from hBhi.trans (by
      calc
        _ = a*(2*a*t) := by ring
        _ ≤ _ := mul_le_mul hylo hzlo (by positivity) (by positivity)))
  have hzB : z*z > B := by
    exact_mod_cast (show (B:ℝ) < (z:ℝ)*(z:ℝ) from hBhi.trans_lt (by
      calc
        _ < (2*a*t)*(2*a*t) := by nlinarith [mul_pos (show 0<a^2*t by positivity) (show 0<2*t-1 by linarith)]
        _ ≤ _ := mul_le_mul hzlo hzlo (by positivity) (by positivity)))
  let M := lcmBase y
  let I := middlePrimes y z
  let qs := largePrimes B z
  let mu := (qs.map (compatibleWeight B y)).sum
  have hM : 1 < M := lcmBase_gt_one y
  have hnd : qs.Nodup := by dsimp [qs,largePrimes]; exact Finset.nodup_toList _
  have hqspec : ∀ q ∈ qs, q.Prime ∧ z < q ∧ q ≤ B := by
    intro q hq
    have hh : q ∈ (Finset.Ioc z B).filter Nat.Prime := by simpa [qs,largePrimes] using hq
    exact ⟨(Finset.mem_filter.mp hh).2,(Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1).1,(Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1).2⟩
  have hpr : ∀ q ∈ qs, q.Prime ∧ y < q ∧ q.Coprime M := by
    intro q hq
    obtain ⟨hp,hqz,hqB⟩ := hqspec q hq
    have hqy := hyz.trans_lt hqz
    exact ⟨hp,hqy,lcmBase_coprime y q hy7 hp hqy⟩
  have hI : ∀ i ∈ I, i.Prime ∧ 2 < i := by
    intro i hi
    obtain ⟨hiy,hiz,hp⟩ := middle_mem.mp hi
    exact ⟨hp,by omega⟩
  have hIM : ∀ i ∈ I, M.Coprime i := by
    intro i hi
    obtain ⟨hiy,hiz,hp⟩ := middle_mem.mp hi
    exact (lcmBase_coprime y i hy7 hp hiy).symm
  have hdis : ∀ i ∈ I,i ∉ qs := by
    intro i hi hq
    exact (not_lt_of_ge (middle_mem.mp hi).2.1) (hqspec i hq).2.1
  have hw : ∀ w ∈ qs.map (compatibleWeight B y),0 ≤ w ∧ w ≤ 1/2 := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    have hh := hpr q hq
    have hqr : (1:ℝ)<q := by exact_mod_cast hh.1.one_lt
    exact ⟨div_nonneg (by positivity) (by linarith),compatibleWeight_half B y q hh.1 hh.2.1⟩
  have hmu0 : 0 ≤ mu := ESCDepthMain.sum_nonneg_of_mem _ (fun w hw' => (hw w hw').1)
  have hmuB : mu ≤ C*(B:ℝ)^((1:ℝ)/4) := by
    dsimp [mu,qs,largePrimes]
    rw [Finset.sum_map_toList]
    exact hdensity B y z (by omega) hyz hzB hByz
  have hrootB : (B:ℝ)^((1:ℝ)/4) ≤ 2*T^((3:ℝ)/4) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (B:ℝ)) hB3 (by norm_num : 0 ≤ (1:ℝ)/4)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),← Real.rpow_mul hTp.le] at h
    have h2 : (2:ℝ)^((1:ℝ)/4) ≤ 2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1:ℝ)/4≤1)
    exact h.trans (by norm_num; gcongr)
  have hmuT : mu ≤ 2*C*T^((3:ℝ)/4) := by nlinarith [mul_le_mul_of_nonneg_left hrootB hC.le]
  let n : ℕ := Nat.ceil (4*mu)
  let k := 2*n+1
  have hn : 4*mu ≤ (n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ) ≤ 4*mu+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*mu)).le
  have hTpow : 1 ≤ T^((3:ℝ)/4) := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (0:ℝ)≤3/4)
  have hkhi : (k:ℝ) ≤ 20*(C+1)*T^((3:ℝ)/4) := by
    dsimp [k]; push_cast
    have hCT : 0 ≤ C*T^((3:ℝ)/4) := mul_nonneg hC.le
      ((by norm_num : (0:ℝ) ≤ 1).trans hTpow)
    nlinarith only [hnhi,hmuT,hTpow,hCT]
  have hlogB : Real.log (1+(B:ℝ)) ≤ 4*(1+t) := by
    have hT3 : 1 ≤ T^((3:ℝ)) := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (0:ℝ)≤3)
    have h := Real.log_le_log (by positivity : 0 < 1+(B:ℝ)) (show 1+(B:ℝ) ≤ 3*T^((3:ℝ)) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hTp] at h
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    change Real.log (1+(B:ℝ)) ≤ 4*(1+Real.log T)
    linarith
  have hkl : (k:ℝ)*Real.log (1+(B:ℝ)) ≤ a := by
    calc
      _ ≤ (20*(C+1)*T^((3:ℝ)/4))*(4*(1+t)) := mul_le_mul hkhi hlogB (Real.log_nonneg (by linarith)) (by positivity)
      _ ≤ 1000*(C+1)*T^((3:ℝ)/4)*(1+t) := by nlinarith [mul_nonneg (show 0≤(C+1)*T^((3:ℝ)/4) by positivity) (show 0≤1+t by linarith)]
      _ ≤ _ := hdom.trans ha7
  have hmu_a : mu ≤ a := by
    apply hmuT.trans
    apply le_trans _ (hdom.trans ha7)
    nlinarith [mul_nonneg (show 0≤(C+1)*T^((3:ℝ)/4) by positivity) (show 0≤t by linarith),mul_nonneg hC.le (show 0≤T^((3:ℝ)/4) by positivity)]
  have hMlog : Real.log (M:ℝ) ≤ 853*a := by
    have hh := lcmBase_log_le y
    change Real.log (M:ℝ) ≤ _ at hh
    linarith
  have hlogy : t/2 ≤ Real.log (y:ℝ) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hTp (7/8)) (ha7.trans hylo)
    rw [Real.log_rpow hTp] at hh
    change Real.log T/2 ≤ _
    linarith
  have hIcard : (I.card:ℝ) ≤ 24*a := by
    have hh := middle_card_log y z
    change (I.card:ℝ)*Real.log (y:ℝ) ≤ 3*(z:ℝ) at hh
    have h1 := mul_le_mul_of_nonneg_left hlogy (show (0:ℝ) ≤ I.card by positivity)
    have h2 : (I.card:ℝ)*(t/2) ≤ (24*a)*(t/2) := by linarith
    exact (mul_le_mul_iff_left₀ (by positivity : 0<t/2)).mp h2
  have hmain : Real.exp (T-2*U) ≤ mainTerm X M I := by
    apply main_budget X M I (by omega) hM U
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hlog16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    have hh : (I.card:ℝ)*Real.log 2 ≤ (I.card:ℝ) := by nlinarith [mul_nonneg (show 0≤(I.card:ℝ) by positivity) (show 0≤1-Real.log 2 by linarith)]
    dsimp [U]; linarith
  have h8 : 8*T ≤ Real.exp U := by
    have hlog8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    have hta : t ≤ a := htsmall.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1:ℝ)/8≤7/8)).trans ha7)
    have hh : Real.log (8*T) ≤ U := by
      rw [Real.log_mul (by norm_num) hTp.ne']; dsimp [U]; linarith
    simpa only [Real.exp_log (by positivity : 0<8*T)] using Real.exp_le_exp.mpr hh
  have hTwo : 2 ≤ Real.exp U := by linarith
  have hH : termCount qs k ≤ Real.exp (T/16) := by
    have hlen : (qs.length:ℝ) ≤ B := by exact_mod_cast ESCDepthMain.growth_length_le B z
    calc
      _ ≤ (1+(qs.length:ℝ))^k := termCount_length_bound qs k
      _ ≤ (1+(B:ℝ))^k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = Real.exp ((k:ℝ)*Real.log (1+(B:ℝ))) := by rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [U] at hUT; linarith)
  have hpoly : 200000*T^4 ≤ Real.exp (T/16) := by
    apply le_trans _ (ESCDepthMain.growth_exp_ge_pow (T/16) (by positivity) 5)
    norm_num [Nat.factorial]
    have hK : K ≤ T := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hTbig
    dsimp [K] at hK
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤T^4 by positivity)]
  have hdepth_eq : a^2*t = T^2*t^(1-delta) := by
    dsimp [a]
    have hh : (t^r)^2*t^(1-delta)=t := by
      rw [← Real.rpow_mul_natCast htp.le, ← Real.rpow_add htp]
      have he : r*(2:ℝ)+(1-delta)=1 := by dsimp [r]; ring
      change t ^ (r*(2:ℝ)+(1-delta)) = t
      rw [he,Real.rpow_one]
    have hquot : t/(t^r)^2 = t^(1-delta) := by
      apply (div_eq_iff (pow_ne_zero _ htrp.ne')).2
      linarith only [hh, mul_comm (t^(1-delta)) ((t^r)^2)]
    calc
      _ = T^2*(t/(t^r)^2) := by field_simp [htrp.ne'] <;> ring
      _ = _ := by rw [hquot]
  let e := Real.exp (5*T/8)
  refine ⟨{
    B := B
    y := y
    z := z
    M := M
    n := n
    I := I
    qs := qs
    e := e
    U := U
    hL := by omega
    hM := hM
    hnd := hnd
    hpr := hpr
    hI := hI
    hIM := hIM
    hdis := hdis
    herr := ?_
    h840 := dvd_mul_right _ _
    hByz := hByz
    hbase := lcmBase_divides y
    hmid := ?_
    hlarge := ?_
    hdepth := ?_
    hT := hTp
    hU := by positivity
    hUT := hUT
    h2 := hTwo
    h8 := h8
    hC := hmain
    hw := hw
    hn := hn
    hmu := by
      dsimp [U]
      linarith
    he := (Real.exp_pos _).le
    hHup := hH
    heup := le_rfl
  }, ?_⟩
  · intro s hs hlen
    have hs' := ESCDepthMain.pick_sublist hs
    have hspec : ∀ q ∈ s, q.Prime ∧ q ≤ B := fun q hq => ⟨(hqspec q (hs'.subset hq)).1,(hqspec q (hs'.subset hq)).2.2⟩
    have hqlog := list_modulus_log M B hM hBpos s hspec
    have hl : (s.length:ℝ)*Real.log (B:ℝ) ≤ a := by
      have hlog := Real.log_le_log (by positivity : 0 < (B:ℝ)) (by linarith : (B:ℝ) ≤ 1+(B:ℝ))
      exact (mul_le_mul (by exact_mod_cast hlen) hlog (Real.log_nonneg hB1) (by positivity)).trans hkl
    have hQlog : Real.log (crtModulus M s:ℝ) ≤ T/64 := by dsimp [U] at hUT; linarith
    have hQp := modulus_pos M hM s (fun q hq => (hspec q hq).1)
    have hprod : (0:ℝ) < (∏ i ∈ I,i : ℕ) := by exact_mod_cast Finset.prod_pos (fun i hi => (hI i hi).1.pos)
    have hDlog : Real.log ((crtModulus M s*∏ i ∈ I,i : ℕ):ℝ) ≤ 13*T^2 := by
      rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hQp.ne') hprod.ne']
      have hm := middle_log_product y z
      change Real.log ((∏ i ∈ I,i : ℕ):ℝ) ≤ 3*(z:ℝ) at hm
      have hzT : (z:ℝ) ≤ 4*T^2 := by
        calc
          _ ≤ 2*(2*a*t) := hzhi
          _ ≤ 2*(2*T*T) := by gcongr
          _ = _ := by ring
      nlinarith [mul_nonneg hTp.le (show 0≤T-1 by linarith)]
    exact log_class_error X B y M I s (by omega) hM (fun q hq => (hspec q hq).1)
      (fun i hi => (hI i hi).1) hQlog hDlog hT1 hpoly
  · intro q hq hqy hqz; exact middle_mem.mpr ⟨hqy,hqz,hq⟩
  · intro q hq hqz hqB; exact ESCDepthMain.largePrimes_mem hq hqz hqB
  · intro p hp
    have hprange := Finset.mem_Ioc.mp hp
    have hp4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    have hp0 : (0:ℝ) < p := by linarith
    have hlog4 : (1:ℝ) ≤ Real.log 4 := by
      have h2 : (1:ℝ)/2 ≤ Real.log 2 := ESCDepthMain.log_two_ge_half
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num; linarith
    have hlogp : 1 ≤ Real.log (p:ℝ) := hlog4.trans (Real.log_le_log (by norm_num) hp4)
    have hlogpT : Real.log (p:ℝ) ≤ T := Real.log_le_log hp0 (by exact_mod_cast hprange.2)
    have hloglogp : 0 ≤ Real.log (Real.log (p:ℝ)) := Real.log_nonneg hlogp
    have hloglogpT : Real.log (Real.log (p:ℝ)) ≤ t := Real.log_le_log (by linarith) hlogpT
    calc
      endpointDepth delta p ≤ T^2*t^(1-delta) := by
        unfold endpointDepth
        exact mul_le_mul (pow_le_pow_left₀ (by linarith) hlogpT 2)
          (Real.rpow_le_rpow hloglogp hloglogpT (by linarith)) (by positivity) (by positivity)
      _ = a^2*t := hdepth_eq.symm
      _ ≤ _ := hBlo
  · dsimp [U,a,t,r]; ring_nf; exact le_rfl

#print axioms endpoint_budget_growth

private theorem endpoint_rounding (delta : ℝ) (X Y : ℕ) (hYX : Y ≤ X) (hgap : X ≤ Y+3) :
    (endpointPrimes delta Y).card ≤ (endpointPrimes delta X).card + 3 := by
  classical
  have hsub : endpointPrimes delta Y ⊆ endpointPrimes delta X ∪ Finset.Ioc (Y/2) (X/2) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp h.1
    apply Finset.mem_union.mpr
    by_cases hh : X/2 < p
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh,hi.2.trans hYX⟩,h.2⟩
    · right
      exact Finset.mem_Ioc.mpr ⟨hi.1,le_of_not_gt hh⟩
  calc
    _ ≤ (endpointPrimes delta X ∪ Finset.Ioc (Y/2) (X/2)).card := Finset.card_le_card hsub
    _ ≤ (endpointPrimes delta X).card + (Finset.Ioc (Y/2) (X/2)).card := Finset.card_union_le _ _
    _ ≤ _ := by rw [Nat.card_Ioc]; omega

/-- A rounding argument valid for the logarithmic budget, not just power budgets. -/
theorem endpoint_counting_from_growth (hGRH : DirichletGRH) (hg : EndpointBudgetGrowth) :
    EndpointCountingBound := by
  intro delta hd hd1
  let r : ℝ := delta/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  obtain ⟨C,hC,X₀,hlarge⟩ := endpoint_counting_four_from_growth hGRH hg delta hd hd1
  let K : ℝ := 2*C+3
  have hK : 0 < K := by dsimp [K]; linarith
  have hlogLarge : ∀ᶠ T : ℝ in Filter.atTop, 2*K ≤ (Real.log T)^r :=
    ((tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop).eventually_ge_atTop (2*K)
  have hEventually : ∀ᶠ T : ℝ in Filter.atTop,
      max (Real.exp 2) 1024 ≤ T ∧ 2*K ≤ (Real.log T)^r := by
    filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 2) 1024),hlogLarge] with T h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.1 hEventually
  refine ⟨K,hK,max (X₀+8) (Nat.ceil (Real.exp T₀)),?_⟩
  intro X hX
  let Y := 4*(X/4)
  have hX8 := (le_max_left (X₀+8) (Nat.ceil (Real.exp T₀))).trans hX
  have hYX : Y ≤ X := by dsimp [Y]; omega
  have hgap : X ≤ Y+3 := by dsimp [Y]; omega
  have hY0 : X₀ ≤ Y := by omega
  have hY4 : Y % 4 = 0 := by dsimp [Y]; omega
  have hpX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hpY : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  let T := Real.log (X:ℝ)
  let t := Real.log T
  let TY := Real.log (Y:ℝ)
  let tY := Real.log TY
  have hTge : T₀ ≤ T := by
    have hh : Real.exp T₀ ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (X₀+8) (Nat.ceil (Real.exp T₀))).trans hX)
    simpa [T] using Real.log_le_log (Real.exp_pos T₀) hh
  obtain ⟨hTbig,hrbig⟩ := hT₀ T hTge
  have hTbig' : 1024 ≤ T := (le_max_right _ _).trans hTbig
  have hTp : 0 < T := by linarith
  have ht2 : 2 ≤ t := by
    have hh := Real.log_le_log (Real.exp_pos (2:ℝ)) ((le_max_left _ _).trans hTbig)
    simpa [t] using hh
  have htp : 0 < t := by linarith
  have hTYle : TY ≤ T := Real.log_le_log hpY (by exact_mod_cast hYX)
  have hTYlo : T-1 ≤ TY := by
    have htwo : (X:ℝ) ≤ 2*(Y:ℝ) := by exact_mod_cast (show X ≤ 2*Y by omega)
    have hh := Real.log_le_log hpX htwo
    rw [Real.log_mul (by norm_num) hpY.ne'] at hh
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change Real.log (X:ℝ)-1 ≤ Real.log (Y:ℝ)
    linarith
  have hTYp : 0 < TY := by linarith
  have htYlo : t/2 ≤ tY := by
    have hh := Real.log_le_log (show 0<T/2 by positivity) (show T/2 ≤ TY by linarith)
    rw [Real.log_div hTp.ne' (by norm_num : (2:ℝ)≠0)] at hh
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change Real.log T/2 ≤ Real.log TY
    linarith
  have htYp : 0 < tY := by linarith
  let U := T/t^r
  let UY := TY/tY^r
  have hU1 : 1 ≤ U := by
    dsimp [U]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos htp _)).2
    rw [one_mul]
    have h1 : t^r ≤ t := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1≤t by linarith) hr1
    exact h1.trans (by have := Real.log_le_sub_one_of_pos hTp; dsimp [t]; linarith)
  have hUY : UY ≤ 2*U := by
    have h1 := Real.rpow_le_rpow (show 0≤t/2 by positivity) htYlo hr.le
    have h2 : t^r/2 ≤ (t/2)^r := by
      rw [Real.div_rpow htp.le (by norm_num : (0:ℝ)≤2)]
      have hpow2 : (2:ℝ)^r ≤ 2 := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hr1
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) hpow2
    calc
      UY ≤ T/tY^r := div_le_div_of_nonneg_right hTYle (by positivity)
      _ ≤ T/(t^r/2) := div_le_div_of_nonneg_left hTp.le (by positivity) (h2.trans h1)
      _ = 2*U := by dsimp [U]; ring
  have hKU : K*U ≤ T/2 := by
    dsimp [U]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    have he : 2*K*(T/t^r) ≤ t^r*(T/t^r) := mul_le_mul_of_nonneg_right hrbig (by positivity)
    have hcancel : t^r*(T/t^r) = T := by field_simp [ne_of_gt (Real.rpow_pos_of_pos htp r)]
    linarith
  have hlargeY := hlarge Y hY0 hY4
  change (Y:ℝ)*Real.exp (-C*TY/tY^r) ≤ (endpointPrimes delta Y).card at hlargeY
  have hYexp : (Y:ℝ)*Real.exp (-C*TY/tY^r) = Real.exp (TY-C*UY) := by
    calc
      _ = Real.exp TY * Real.exp (-C*TY/tY^r) := by dsimp [TY]; rw [Real.exp_log hpY]
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [UY]; ring
  rw [hYexp] at hlargeY
  have hcompare : Real.exp (T-(2*C+1)*U) ≤ Real.exp (TY-C*UY) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hUY hC.le
    linarith
  have hround : ((endpointPrimes delta Y).card:ℝ) ≤ (endpointPrimes delta X).card+3 := by
    exact_mod_cast endpoint_rounding delta X Y hYX hgap
  have htarget3 : 3 ≤ Real.exp (T-K*U) := by linarith [Real.add_one_le_exp (T-K*U)]
  have hdouble : 2*Real.exp (T-K*U) ≤ Real.exp (T-(2*C+1)*U) := by
    calc
      _ ≤ Real.exp (2*U)*Real.exp (T-K*U) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*U)]) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [K]; ring
  have hfinal : Real.exp (T-K*U) ≤ (endpointPrimes delta X).card := by
    linarith [hdouble.trans (hcompare.trans (hlargeY.trans hround))]
  change (X:ℝ)*Real.exp (-K*T/t^r) ≤ _
  calc
    _ = Real.exp T * Real.exp (-K*T/t^r) := by dsimp [T]; rw [Real.exp_log hpX]
    _ = Real.exp (T-K*U) := by rw [← Real.exp_add]; congr 1; dsimp [U]; ring
    _ ≤ _ := hfinal

/-- The endpoint counting theorem under Dirichlet GRH. -/
theorem endpoint_counting_bound (hGRH : DirichletGRH) : EndpointCountingBound :=
  endpoint_counting_from_growth hGRH endpoint_budget_growth

#print axioms lcmBase_log_le
#print axioms endpoint_counting_from_growth
#print axioms endpoint_counting_bound

#print axioms masked_tent_error
#print axioms compatible_moment_GRH
#print axioms finite_endpoint_GRH
#print axioms count_of_budget
end
end Integration
end ESCDepthEndpoint
