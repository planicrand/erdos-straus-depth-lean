import QuarterBarrier.V06Wave4HarmonicRows
import QuarterBarrier.V06Wave5APKernel
import QuarterBarrier.V06Wave5Numerics

/-! Harmonic congruence rows from one-dimensional progressions.
The interpolation of the trivial bound with the progression discrepancy
retains a square-root divisor weight uniformly, including very large divisors. -/
open QuarterBarrier.Manuscript Filter Set Real
namespace QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
noncomputable section
attribute [local instance] Classical.propDecidable
variable {s u v z B d e : ℕ} {k : Box} {x y : ℝ}

def term (B d : ℕ) (x y : ℝ) (n : ℕ) : ℝ :=
  if d ∣ n ∧ logB n / logB B ∈ Ico x y then (d:ℝ) * (n:ℝ)⁻¹ else 0

def line (B d : ℕ) (x y : ℝ) (r : ZMod s) : ℝ :=
  ∑ n ∈ Finset.Icc 1 B, if (n : ZMod s) = r then term B d x y n else 0

lemma term_nonneg (B d : ℕ) (x y : ℝ) (n : ℕ) : 0 ≤ term B d x y n := by
  unfold term; split <;> positivity

lemma line_nonneg (B d : ℕ) (x y : ℝ) (r : ZMod s) : 0 ≤ line B d x y r := by
  exact Finset.sum_nonneg fun n _ => by split; exact term_nonneg _ _ _ _ _; exact le_rfl

lemma term_sum (B : ℕ) (hd : 0 < d) (x y : ℝ) :
    ∑ n ∈ Finset.Icc 1 B, term B d x y n ≤ 1 + logB B := by
  have he : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => d ∣ n), (d:ℝ) * (n:ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 (B/d), (n:ℝ)⁻¹ := by
    symm
    refine Finset.sum_bij (fun n _ => d*n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn,hn'⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hn,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hn'⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
    · intro n hn
      obtain ⟨hi,h⟩ := Finset.mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
      exact ⟨n/d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ h) hd,
        Nat.div_le_div_right h₂⟩,Nat.mul_div_cancel' h⟩
    · intro n hn
      have := (Finset.mem_Icc.mp hn).1
      rw [Nat.cast_mul]
      field_simp
  rw [Finset.sum_filter] at he
  have h := harmonic_le_one_add_log B
  rw [harmonic_eq_sum_Icc_real] at h
  refine le_trans ?_ (he.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self B d)) (fun i _ _ => by positivity)).trans h))
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hn : d ∣ n
  · simp only [term,hn,true_and,ite_true]; split <;> first | exact le_rfl | positivity
  · simp [term,hn]

lemma line_le (B : ℕ) (hd : 0 < d) (x y : ℝ) (r : ZMod s) :
    line B d x y r ≤ 1 + logB B := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (term_sum B hd x y)
  split; exact le_rfl; exact term_nonneg _ _ _ _ _

lemma total_lines [NeZero s] (B : ℕ) (hd : 0 < d) (x y : ℝ) :
    ∑ r : (ZMod s)ˣ, line B d x y (r : ZMod s) ≤ 1 + logB B := by
  unfold line
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (term_sum B hd x y)
  by_cases hn : n.Coprime s
  · have he (r : (ZMod s)ˣ) : (n:ZMod s) = (r:ZMod s) ↔ ZMod.unitOfCoprime n hn = r := by
      rw [Units.ext_iff, ZMod.coe_unitOfCoprime]
    simp [he]
  · have he (r : (ZMod s)ˣ) : (n:ZMod s) ≠ (r:ZMod s) :=
      fun h => hn ((ZMod.isUnit_iff_coprime n s).mp (h.symm ▸ r.isUnit))
    simpa only [he,ite_false,Finset.sum_const_zero] using term_nonneg B d x y n

lemma factor_lines [NeZero s] (k : Box) (B d e : ℕ) (hz : z.Coprime s) :
    transform (raw k B z s) B ∅ d e =
      (∑ r : (ZMod s)ˣ, line B d k.x₀ k.x₁ (-(z : ZMod s)*(r:ZMod s)) *
        line B e k.w₀ k.w₁ (r : ZMod s)) / 2 := by
  unfold transform line
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v.Coprime s
  · have he (r : (ZMod s)ˣ) : (v:ZMod s) = (r:ZMod s) ↔ ZMod.unitOfCoprime v hv = r := by
      rw [Units.ext_iff, ZMod.coe_unitOfCoprime]
    have hz' : (u:ZMod s) = -(z : ZMod s)*(v:ZMod s) ↔ s ∣ z*v+u := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, neg_mul, eq_neg_iff_add_eq_zero,
        add_comm]
    simp only [he, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ZMod.coe_unitOfCoprime,hz']
    by_cases hcon : s ∣ z*v+u
    · have hu : u.Coprime s := by
        apply (ZMod.isUnit_iff_coprime _ _).mp
        rw [hz'.mpr hcon]
        exact ((ZMod.isUnit_iff_coprime _ _).mpr hz).neg.mul
          ((ZMod.isUnit_iff_coprime _ _).mpr hv)
      simp only [raw,eq_true hu,eq_true hv,hcon,true_and]
      by_cases hu' : d ∣ u <;> by_cases hv' : e ∣ v <;>
        by_cases hx : logB u/logB B ∈ Ico k.x₀ k.x₁ <;>
        by_cases hw : logB v/logB B ∈ Ico k.w₀ k.w₁ <;>
        simp [-Set.mem_Ico,applyAt,term,hu',hv',hx,hw]; ring
    · simp [raw,hcon]
  · have he (r : (ZMod s)ˣ) : (v:ZMod s) ≠ (r:ZMod s) :=
      fun h => hv ((ZMod.isUnit_iff_coprime v s).mp (h.symm ▸ r.isUnit))
    rw [raw,ite_eq_right (fun h => hv h.2.1)]
    simp [he]

#print axioms factor_lines
#print axioms total_lines

lemma line_exact (hB : 2 ≤ B) (hy : y < 1) (hd : 0 < d) (hs : 0 < s)
    (hdc : d.Coprime s) (r : ZMod s) :
    ∃ j : ℕ, j < d*s ∧ line B d x y r =
    d * ∑ n ∈ Finset.Ico (cut B x + 1) (cut B y + 1),
      if n % (d*s) = j then (n:ℝ)⁻¹ else 0 := by
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero (d*s) := ⟨(Nat.mul_pos hd hs).ne'⟩
  let f := ZMod.chineseRemainder hdc
  let a := f.symm (0,r)
  refine ⟨a.val,ZMod.val_lt a,?_⟩
  have he (n : ℕ) : n % (d*s) = a.val ↔ d ∣ n ∧ (n:ZMod s) = r := by
    rw [← ZMod.val_natCast,(ZMod.val_injective _).eq_iff,← f.injective.eq_iff,
      map_natCast,show f a = (0,r) from f.apply_symm_apply (0,r), Prod.ext_iff]
    simp [ZMod.natCast_eq_zero_iff]
  have hw : (Finset.Icc 1 B).filter (fun n => logB n/logB B ∈ Ico x y) =
      Finset.Ico (cut B x + 1) (cut B y + 1) := by
    have hb : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    have hh : cut B y < B := by
      by_contra! hm
      have hh := (cutoff_order hB (show 0 < B by omega) y).mp hm
      rw [div_self hb.ne'] at hh
      exact (not_lt_of_ge hy.le) hh
    ext n
    by_cases hn : 0 < n
    · simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico,Set.mem_Ico,
        Nat.lt_succ_iff,← not_lt,← cutoff_order hB hn]
      omega
    · have h : n = 0 := by omega
      simp [h]
  rw [← hw,Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [he,term]
  by_cases h₁ : d ∣ n <;> by_cases h₂ : (n:ZMod s) = r <;>
    by_cases h₃ : logB n/logB B ∈ Ico x y <;>
      simp only [h₁,h₂,h₃,and_true,and_false,ite_true,ite_false,mul_zero]

private lemma geometric {t D L s A : ℝ} (hs : 0 < s) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hA : s^2 ≤ A) (hu : |t| ≤ D/A) (hv : |t| ≤ 2*L) :
    |t| ≤ 2 * √L * √D / s := by
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have he : |t| * s^2 ≤ D := (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans
    ((le_div_iff₀ ha).mp hu)
  have hm := mul_le_mul he hv (abs_nonneg _) (by positivity)
  rw [le_div_iff₀ hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (2 * √L),mul_pow (2:ℝ),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  nlinarith only [hm,mul_nonneg (by positivity : 0 ≤ D) (by positivity : 0 ≤ L)]

lemma line_bound (hB : 2 ≤ B) (hL : 1 ≤ logB B) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hd : 0 < d) (hs : 0 < s) (hdc : d.Coprime s)
    (hA : (s:ℝ)^2 ≤ ((cut B x + 1 : ℕ):ℝ)) (r : ZMod s) :
    |line B d x y r - (y-x)*logB B/s| ≤ 3 * √(logB B) * √(d:ℝ) / s := by
  let A := cut B x + 1
  let T := Finset.Ico A (cut B y+1)
  let H := ∑ n ∈ T, (n:ℝ)⁻¹
  obtain ⟨j,hj,he⟩ := line_exact (x:=x) hB hy hd hs hdc r
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hw : |H - (y-x)*logB B| ≤ 1 := harmonic_window hB hx hxy
  have hu : |line B d x y r - H / s| ≤ (d:ℝ)/A := by
    rw [he,show H / s = d * (H/((d*s:ℕ):ℝ)) by rw [Nat.cast_mul]; field_simp,
      ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
    refine (mul_le_mul_of_nonneg_left (ap_bound (H := cut B y + 1) (Nat.mul_pos hd hs) hj
      (show 0 < A by omega)) (Nat.cast_nonneg d)).trans_eq ?_
    ring
  have hv : |line B d x y r - H / s| ≤ 2*logB B := by
    have hn : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
    have hl := line_nonneg B d x y r
    have hl' := line_le B hd x y r
    have hh : H / s ≤ 2*logB B := (div_le_self hn hs').trans (by
      nlinarith [(abs_le.mp hw).2])
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ H / s by positivity]
  have hz : |H / s - (y-x)*logB B/s| ≤ 1 / (s:ℝ) := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (s:ℝ))]
    exact div_le_div_of_nonneg_right hw (by positivity)
  refine (abs_sub_le _ (H/s) _).trans ((add_le_add
    (geometric (by positivity : 0 < (s:ℝ)) hL hd' hA hu hv) hz).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by
    nlinarith [one_le_mul_of_one_le_of_one_le (Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ logB B by simpa using hL))
      (Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ d by simpa using hd'))]) (by positivity)
#print axioms line_bound

lemma window_size (hB : 2 ≤ B) (h : s ∈ window k B) (hx : 2 * k.v₁ ≤ x) :
    (s:ℝ)^2 ≤ ((cut B x + 1:ℕ):ℝ) := by
  obtain ⟨hi,hh⟩ := Finset.mem_filter.mp h
  have hs := (Finset.mem_Icc.mp hi).1
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlog : logB (s^2) < x*logB B := by
    have h' := (div_lt_iff₀ hL).mp hh.2
    rw [logB,Nat.cast_pow,Real.log_pow]
    change ((2:ℕ):ℝ)*logB s < _
    push_cast
    linarith [mul_le_mul_of_nonneg_right hx hL.le]
  have hcut : s^2 ≤ cut B x := (cutoff_order hB (by positivity) x).mpr
    ((div_lt_iff₀ hL).mpr hlog)
  exact_mod_cast (hcut.trans (Nat.le_succ _))

theorem progression_estimate (hk : k.valid) (hB : 2 ≤ B) (hL : 1 ≤ logB B)
    (hs : s ∈ window k B) (hz : z.Coprime s)
    (hd : 0 < d) (he : 0 < e) (hdc : d.Coprime s) (hec : e.Coprime s) :
    |transform (raw k B z s) B ∅ d e - rawMain k B s| ≤
      3*√(logB B)*logB B*(√(d:ℝ)+√(e:ℝ))/s := by
  obtain ⟨_,h₁,h₂,hx,hx',hw,hw',_,_,h₃,h₄,_⟩ := hk
  have hs' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
  let : NeZero s := ⟨Nat.ne_of_gt hs'⟩
  let U (r : (ZMod s)ˣ) := line B d k.x₀ k.x₁ (-(z:ZMod s)*(r:ZMod s))
  let V (r : (ZMod s)ˣ) := line B e k.w₀ k.w₁ (r:ZMod s)
  let X := (k.x₁-k.x₀)*logB B/s
  let Y := (k.w₁-k.w₀)*logB B/s
  have hu : 0 ≤ X := by unfold X; have := sub_pos.mpr hx'; positivity
  have hu' : X ≤ logB B/s := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by linarith))
      (by positivity)
  have hc : (Fintype.card (ZMod s)ˣ : ℝ) ≤ s := by
    rw [ZMod.card_units_eq_totient]
    exact_mod_cast Nat.totient_le s
  have hm : rawMain k B s = (Fintype.card (ZMod s)ˣ : ℝ)*X*Y/2 := by
    rw [ZMod.card_units_eq_totient]
    unfold rawMain X Y
    ring
  rw [factor_lines _ _ _ _ hz,hm]
  exact product_error U V hL (by positivity) (by positivity) (by positivity) hc hu hu'
    (fun r => line_nonneg _ _ _ _ _) ((total_lines B he _ _).trans (by linarith))
    (fun r => line_bound hB hL hx.le hx'.le (by linarith) hd hs' hdc
      (window_size hB hs (lt_min_iff.mp h₄).1.le) _)
    (fun r => line_bound hB hL hw.le hw'.le (by linarith) he hs' hec
      (window_size hB hs (lt_min_iff.mp h₄).2.le) _)

theorem progression_input : ProgressionInput := by
  intro k hk ε hε
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_scale.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_scale.eventually (eventually_ge_atTop ((3/ε)^2))]
      with B hB hL ht
  intro s hs _ z hz d e hd he hdc hec
  have hb : 3 ≤ ε * √(logB B) :=
    (div_le_iff₀' hε).mp (Real.le_sqrt_of_sq_le ht)
  have hu : 3 * √(logB B) ≤ ε * logB B := by
    simpa only [mul_assoc,Real.mul_self_sqrt (show 0 ≤ logB B by positivity)] using
      mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (logB B))
  refine (progression_estimate hk hB hL hs hz hd he hdc hec).trans ?_
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ logB B))
    (by positivity : 0 ≤ √(d:ℝ) + √(e:ℝ))) (Nat.cast_nonneg s)).trans_eq ?_
  ring

theorem harmonic_input : HarmonicInput := harmonic_of_progressions progression_input

#print axioms progression_estimate
#print axioms progression_input
#print axioms harmonic_input
end
end QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
