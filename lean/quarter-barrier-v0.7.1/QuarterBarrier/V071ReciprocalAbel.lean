import QuarterBarrier.V06WaveMass

/-! Finite partial-summation bridge, adapted from the old reciprocal AP proof.
No GRH import. New proof terms have not been kernel replayed. -/
open Filter Finset QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveMass.V071Abel
noncomputable section
set_option maxHeartbeats 1500000

def θ (m r x : ℕ) := ∑ p ∈ (range x).filter (fun p =>
  p.Prime ∧ p ≡ r [MOD m]), Real.log p

private def w (n : ℕ) := ((n:ℝ)-1)⁻¹ * (Real.log n)⁻¹
private def ll (x : ℝ) := Real.log (Real.log x)

private theorem log_between {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  rw [Real.log_div hy.ne' hx.ne'] at hu
  rw [sub_div,sub_div,div_self hx.ne', div_self hy.ne']
  constructor <;> linarith only [hl,hu]

private theorem ll_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : ll x ≤ ll y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hxy)

private theorem ll_step {x : ℝ} (hx : 1 < x) :
    (x+1)⁻¹ * (Real.log (x+1))⁻¹ ≤ ll (x+1) - ll x ∧
    ll (x+1) - ll x ≤ x⁻¹ * (Real.log x)⁻¹ := by
  have h₀ := log_between (by linarith : 0 < x) (by linarith : 0 < x+1)
  have h₁ := log_between (Real.log_pos hx) (Real.log_pos (by linarith : 1 < x+1))
  rw [show x+1-x=1 by ring,one_div,one_div] at h₀
  rw [div_eq_mul_inv,div_eq_mul_inv] at h₁
  exact ⟨(mul_le_mul_of_nonneg_right h₀.1 (inv_nonneg.mpr
      (Real.log_pos (by linarith : 1 < x+1)).le)).trans h₁.1,
    h₁.2.trans (mul_le_mul_of_nonneg_right h₀.2 (inv_nonneg.mpr (Real.log_pos hx).le))⟩

private theorem weight_bounds {n : ℕ} (hn : 6 ≤ n) :
    0 ≤ w n ∧ w (n+1) ≤ w n ∧ (n:ℝ)*w n ≤ 2 ∧
    ll ((n:ℝ)+1)-ll n ≤ w n ∧ w n ≤ ll ((n:ℝ)-1)-ll ((n:ℝ)-2) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < (n:ℝ)-1 := by linarith
  have h₁ : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith :
      (0:ℝ) < n)).mpr (by linarith [Real.exp_one_lt_d9])
  have h₂ : 0 < Real.log n := by linarith
  unfold w
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · exact mul_le_mul (inv_anti₀ h₀ (by linarith))
      (inv_anti₀ h₂ (Real.log_le_log (by linarith) (by linarith)))
      (inv_nonneg.mpr (Real.log_pos (by linarith)).le) (by positivity)
  · rw [← mul_assoc,← div_eq_mul_inv (n:ℝ) ((n:ℝ)-1)]
    calc
      _ ≤ (n:ℝ)/((n:ℝ)-1) := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h₁)
      _ ≤ 2 := (div_le_iff₀ h₀).mpr (by linarith)
  · exact (ll_step (by linarith : (1:ℝ)<n)).2.trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ h₀ (by linarith)) (by positivity))
  · have h := (ll_step (by linarith : (1:ℝ)<(n:ℝ)-2)).1
    rw [show (n:ℝ)-2+1=n-1 by ring] at h
    exact le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by linarith))
      (Real.log_le_log h₀ (by linarith))) (by positivity)) h

private theorem weights_sandwich {a b : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) :
    ll b - ll a ≤ ∑ n ∈ Ico a b, w n ∧
    ∑ n ∈ Ico a b, w n ≤ ll ((b:ℝ)-2) - ll ((a:ℝ)-2) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hw := (weight_bounds (ha.trans hn)).2.2.2
    rw [sum_Ico_succ_top hn,Nat.cast_add,Nat.cast_one,
      show (n:ℝ)+1-2=n-1 by ring]
    constructor <;> linarith only [hw.1,hw.2,ih.1,ih.2]

private theorem ll_error {X Y δ : ℝ} (hx : 4 ≤ X) (hy : X ≤ Y) (hy' : Y ≤ X+2)
    (hδ : 0 < δ) (hx' : 2/δ ≤ X) : ll Y - ll X ≤ δ := by
  have h₀ : 0 < X := by linarith
  have h₁ : 1 ≤ Real.log X := (Real.le_log_iff_exp_le h₀).mpr
    (by linarith [Real.exp_one_lt_d9])
  have ht := (log_between (Real.log_pos (by linarith : 1 < X))
    (Real.log_pos (by linarith : 1 < Y))).2
  apply ht.trans
  apply (div_le_self (sub_nonneg.mpr (Real.log_le_log h₀ hy)) h₁).trans
  apply (log_between h₀ (by linarith : 0 < Y)).2.trans
  exact (div_le_iff₀ h₀).mpr (by linarith only [hy',(div_le_iff₀ hδ).mp hx'])

private theorem weights_close {X Y δ : ℝ} (hx : 6 ≤ X) (hy : X ≤ Y)
    (hδ : 0 < δ) (hx' : 2/δ + 2 ≤ X) :
    |(∑ n ∈ Ico ⌈X⌉₊ ⌈Y⌉₊, w n) - (ll Y - ll X)| ≤ δ := by
  have ha := Nat.le_ceil X
  have hb := Nat.le_ceil Y
  have ha' := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
  have hb' := Nat.ceil_lt_add_one (show 0 ≤ Y by linarith)
  have hw := weights_sandwich (by exact_mod_cast hx.trans ha : 6 ≤ ⌈X⌉₊) (Nat.ceil_mono hy)
  have hl := ll_error (by linarith : 4 ≤ X) ha (by linarith) hδ (by linarith)
  have hu := ll_error (by linarith : 4 ≤ (⌈X⌉₊:ℝ)-2)
    (by linarith : (⌈X⌉₊:ℝ)-2 ≤ X) (by linarith) hδ (by linarith)
  have hl' := ll_mono (by linarith : 1 < Y) hb
  have hu' := ll_mono (by linarith : 1 < (⌈Y⌉₊:ℝ)-2)
    (by linarith : (⌈Y⌉₊:ℝ)-2 ≤ Y)
  exact abs_le.mpr ⟨by linarith only [hl,hl',hw.1],by linarith only [hu,hu',hw.2]⟩

#print axioms weights_close

private theorem weighted_abel {a b : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ha : 6 ≤ a)
    (hab : a ≤ b) (E : ℕ → ℝ) (he : ∀ n ≥ a, |E n| ≤ δ*n) :
    |∑ n ∈ Ico a b, w n*(E (n+1)-E n)| ≤ δ*(4+∑ n ∈ Ico a b, w n) := by
  have aux (k : ℕ) (hk : a ≤ k) :
      |(∑ n ∈ Ico a k, w n*(E (n+1)-E n)) - w k*E k| ≤
        δ*(4+(∑ n ∈ Ico a k, w n) - k*w k) := by
    induction k,hk using Nat.le_induction with
    | base =>
      rw [Ico_self,sum_empty,sum_empty,zero_sub,abs_neg,abs_mul,abs_of_nonneg (weight_bounds ha).1]
      apply (mul_le_mul_of_nonneg_left (he a le_rfl) (weight_bounds ha).1).trans
      linarith only [mul_le_mul_of_nonneg_left (weight_bounds ha).2.2.1 hδ]
    | succ k hk ih =>
      have hw := (weight_bounds (ha.trans hk)).2.1
      rw [sum_Ico_succ_top hk,sum_Ico_succ_top hk,
        show (∑ n ∈ Ico a k, w n*(E (n+1)-E n)) + w k*(E (k+1)-E k) - w (k+1)*E (k+1) =
          ((∑ n ∈ Ico a k, w n*(E (n+1)-E n)) - w k*E k) + (w k-w (k+1))*E (k+1) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw)]
      apply (add_le_add ih (mul_le_mul_of_nonneg_left (he (k+1) (by omega))
        (sub_nonneg.mpr hw))).trans
      push_cast; exact le_of_eq (by ring)
  let S := ∑ n ∈ Ico a b, w n*(E (n+1)-E n)
  have h := abs_add_le (S-w b*E b) (w b*E b)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (weight_bounds (ha.trans hab)).1] at h
  apply h.trans
  apply (add_le_add (aux b hab)
    (mul_le_mul_of_nonneg_left (he b hab) (weight_bounds (ha.trans hab)).1)).trans
  exact le_of_eq (by ring)

private theorem θ_step (m r n : ℕ) :
    θ m r (n+1) = θ m r n + if n.Prime ∧ n ≡ r [MOD m] then Real.log n else 0 := by
  simp only [θ,sum_filter,sum_range_succ]

private theorem reciprocal_eq {B m r : ℕ} {l u : ℝ}
    (hB : 2 ≤ B) (hu : u ≤ 1) (hl : 6 ≤ Real.exp (l*logB B)) :
    reciprocalAP B m r l u =
      ∑ n ∈ Ico ⌈Real.exp (l*logB B)⌉₊ ⌈Real.exp (u*logB B)⌉₊, w n*(θ m r (n+1)-θ m r n) := by
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hX : Real.exp (u*logB B) ≤ B := by
    rw [← Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < B by omega))]
    exact mul_le_of_le_one_left hL.le hu
  have he : (Icc 2 B).filter (fun q => q.Prime ∧ logB q/logB B ∈ Set.Ico l u ∧
    q ≡ r [MOD m]) =
    (Ico ⌈Real.exp (l*logB B)⌉₊ ⌈Real.exp (u*logB B)⌉₊).filter
      (fun q => q.Prime ∧ q ≡ r [MOD m]) := by
    ext q
    simp only [mem_filter,mem_Icc,mem_Ico,Set.mem_Ico,Nat.ceil_le,Nat.lt_ceil]
    by_cases hq : q.Prime
    · have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
      have H : (q:ℝ) < Real.exp (u*logB B) → q ≤ B := by
        intro h
        exact_mod_cast (h.trans_le hX).le
      rw [le_div_iff₀ hL,div_lt_iff₀ hL,← Real.le_log_iff_exp_le hq0,
        ← Real.log_lt_iff_lt_exp hq0]
      rw [← Real.log_lt_iff_lt_exp hq0] at H
      unfold logB at *
      have := hq.two_le
      tauto
    · simp [hq]
  unfold reciprocalAP
  rw [he,sum_filter]
  apply sum_congr rfl
  intro n hn
  have hn0 : 6 ≤ n := by exact_mod_cast hl.trans (Nat.ceil_le.mp (mem_Ico.mp hn).1)
  rw [θ_step,add_sub_cancel_left]
  split_ifs
  · have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [w,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,mul_assoc,
      inv_mul_cancel₀ (Real.log_pos hn').ne',mul_one]
  · rw [mul_zero]

/-- Finite Abel transfer. The theta profile is only needed between the
rounded endpoints. The separate rounding tolerance need not equal the
prime-count error. -/
theorem reciprocal_error_of_theta {B m r : ℕ} {l u e δ : ℝ}
    (hB : 2 ≤ B) (hm : 0 < m) (hl : 1/2 ≤ l) (hlu : l < u) (hu : u ≤ 1)
    (he0 : 0 ≤ e) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hX : 6 ≤ Real.exp (l*logB B)) (hX' : 2/δ+2 ≤ Real.exp (l*logB B))
    (hθ : ∀ n : ℕ, ⌈Real.exp (l*logB B)⌉₊ ≤ n →
        n ≤ ⌈Real.exp (u*logB B)⌉₊ →
        |θ m r n - ((n:ℝ)-1)/(m.totient:ℝ)| ≤ e*n) :
    |reciprocalAP B m r l u - Real.log (u/l)*((m.totient:ℝ)⁻¹)| ≤
      6*e + δ*((m.totient:ℝ)⁻¹) := by
  let X := Real.exp (l*logB B)
  let Y := Real.exp (u*logB B)
  let a := ⌈X⌉₊
  let b := ⌈Y⌉₊
  let φ : ℝ := m.totient
  let E (n : ℕ) := if n ≤ b then θ m r n - ((n:ℝ)-1)/φ else 0
  let S := ∑ n ∈ Ico a b, w n
  have hl0 : 0 < l := by linarith
  have hu0 := hl0.trans hlu
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hφ : 0 < φ := by dsimp [φ]; exact_mod_cast Nat.totient_pos.mpr hm
  have hxy : X ≤ Y := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlu.le hL.le)
  have ha : 6 ≤ a := by exact_mod_cast hX.trans (Nat.le_ceil X)
  have hab : a ≤ b := Nat.ceil_mono hxy
  have hw := weights_close hX hxy hδ hX'
  have htarget : ll Y-ll X = Real.log (u/l) := by
    unfold ll Y X
    rw [Real.log_exp,Real.log_exp,Real.log_mul hu0.ne' hL.ne',Real.log_mul hl0.ne' hL.ne',
      Real.log_div hu0.ne' hl0.ne']
    ring
  rw [htarget] at hw
  change |S-Real.log (u/l)| ≤ δ at hw
  have hs₂ : S ≤ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < u/l by positivity)
    have hq : u/l ≤ 2 := (div_le_iff₀ hl0).mpr (by linarith)
    linarith only [hlog,hq,(abs_le.mp hw).2,hδ']
  have he (n : ℕ) (hn : a ≤ n) : |E n| ≤ e*n := by
    by_cases h : n ≤ b
    · simpa only [E,if_pos h] using hθ n hn h
    · simp only [E,if_neg h,abs_zero]; positivity
  have hsum := weighted_abel he0 ha hab E he
  have heq : (∑ n ∈ Ico a b, w n*(E (n+1)-E n)) =
      reciprocalAP B m r l u-S*φ⁻¹ := by
    rw [reciprocal_eq hB hu hX]
    unfold S
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    have hn' := (mem_Ico.mp hn).2
    simp only [E, if_pos (show n+1 ≤ b by omega), if_pos hn'.le, Nat.cast_add, Nat.cast_one]
    ring
  rw [heq] at hsum
  change |reciprocalAP B m r l u-S*φ⁻¹| ≤ e*(4+S) at hsum
  have hround : |S*φ⁻¹-Real.log (u/l)*φ⁻¹| ≤ δ*φ⁻¹ := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hφ.le)]
    exact mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr hφ.le)
  exact (abs_sub_le _ (S*φ⁻¹) _).trans (by
    linarith only [hsum,hround,mul_le_mul_of_nonneg_left hs₂ he0])

#print axioms reciprocal_error_of_theta
end
end QuarterBarrier.PaperV06.WaveMass.V071Abel
