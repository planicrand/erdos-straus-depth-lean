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
