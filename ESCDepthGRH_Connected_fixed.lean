import BachSorenson.Orthogonality
import BachSorenson.PrimePowers

/-! An adapter to the actual BachSorenson/Erdos985 API, as retrieved from
    senamakel/bach-sorenson-grh (Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
    The upstream lower bound is used directly; its upper counterpart is
    derived from orthogonality and the principal/nonprincipal bounds.
    This candidate has NOT been compiled. -/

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
      _ ≤ (4*s)*(2/3*(l+5/3)) + l + 2 := by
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

The final theorem assumes only Dirichlet GRH and uses the weighted sieve below.
The separate AP-conditional development is retained for comparison and is not
used to pass from GRH to the final conclusion.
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

/-! The auxiliary AP-conditional route below uses GRHPrimeAP as a hypothesis.
    The final theorem instead uses a smoothed estimate from Dirichlet GRH. -/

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
  simp [projectedBad, forbiddenClasses, ProjectedForbidden, Nat.mod_lt _ hq]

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
  simpa only [pow_two] using
    (Finset.card_product ((R+1)/4).divisors ((R+1)/4).divisors).le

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
    The external smoothed GRH estimates are used in the final section. -/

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
      simp only [V, primeWindow, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by have := Finset.mem_range.mp hp'.1; omega⟩, hp'.2.1, hp'.2.2⟩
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
      have hpos : 0 < Real.log t := by linarith
      apply (inv_le_iff₀ hpos).2
      linarith)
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
  rw [hmem]
  by_cases hb : p % baseMod y = 1 <;>
    by_cases hgood : ∀ q ∈ s, projectedBad B p q = true <;> simp [hb,hgood]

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
    No new analytic input argument is needed. This is an uncompiled candidate. -/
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
    have hl := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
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

end
end ESCDepthMain
