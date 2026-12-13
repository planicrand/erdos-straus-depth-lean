import QuarterBarrier.V06WaveMass
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.PSeries

/-! Uniform harmonic averaging of the local factors in the independent box.
The factor at two is rescaled to give the same Euler multiplier as odd primes.
The recurrence below avoids expanding a signed divisor convolution. -/

open Filter Set MeasureTheory Real
open scoped Topology
open QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveMass
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Harmonic

def A (p : ℕ) : ℝ := if p = 2 then 7/4 else 1 + 1 / (p:ℝ)^2
def C (p : ℕ) : ℝ := if p = 2 then 7/4 else 1 / (p:ℝ) + 1 / (p:ℝ)^2
def euler (p : ℕ) : ℝ := 1 - ((p:ℝ)^3)⁻¹
def weight (P : Finset ℕ) (s : ℕ) : ℝ :=
  ∏ p ∈ P, (A p - if p ∣ s then C p else 0)
def mass (P : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 N, weight P s * (s:ℝ)⁻¹
def product (P : Finset ℕ) := ∏ p ∈ P, euler p

variable {P : Finset ℕ} {p : ℕ}

lemma factor_id (hp : p.Prime) : A p - C p * (p:ℝ)⁻¹ = euler p := by
  by_cases h : p = 2
  · subst p; norm_num [A,C,euler]
  have hh : (0:ℝ) < p := by exact_mod_cast hp.pos
  simp only [A,C,euler,ite_eq_right h]
  field_simp
  ring

lemma euler_bounds (hp : p.Prime) : 0 ≤ euler p ∧ euler p ≤ 1 := by
  have hh : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hh)),
    sub_le_self _ (by positivity)⟩

lemma weight_mul (hP : ∀ q ∈ P, Nat.Prime q) (hp : Nat.Prime p) (hn : p ∉ P) (s : ℕ) :
    weight P (p*s) = weight P s := by
  refine Finset.prod_congr rfl fun q hq => ?_
  have hnd : ¬ q ∣ p := fun h => hn (((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp h) ▸ hq)
  simp [(hP q hq).dvd_mul, hnd]

lemma multiple_mass (hP : ∀ q ∈ P, Nat.Prime q) (hp : Nat.Prime p) (hn : p ∉ P) (N : ℕ) :
    (∑ s ∈ (Finset.Icc 1 N).filter (fun s => p ∣ s), weight P s * (s:ℝ)⁻¹) =
      (p:ℝ)⁻¹ * mass P (N/p) := by
  rw [mass, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun s _ => p*s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs,hs'⟩ := Finset.mem_Icc.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hs,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hs'⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro s hs
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hs
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    have he := Nat.mul_div_cancel' hd
    exact ⟨s/p,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hp.pos,
      Nat.div_le_div_right h₂⟩,he⟩
  · intro s _
    rw [weight_mul hP hp hn, Nat.cast_mul, mul_inv]
    ring

/-- Exact one-prime recurrence. The signed remainder is a *positive*
multiple of a short tail, rather than a sum over all squarefree divisors. -/
theorem insert_mass (hP : ∀ q ∈ P, Nat.Prime q) (hp : Nat.Prime p) (hn : p ∉ P) (N : ℕ) :
    mass (insert p P) N = euler p * mass P N +
      C p * (p:ℝ)⁻¹ * (mass P N - mass P (N/p)) := by
  have h : mass (insert p P) N = A p * mass P N - C p *
      (∑ s ∈ (Finset.Icc 1 N).filter (fun s => p ∣ s), weight P s * (s:ℝ)⁻¹) := by
    rw [mass, mass, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold weight
    rw [Finset.prod_insert hn]
    split <;> ring
  rw [h, multiple_mass hP hp hn, ← factor_id hp]
  ring

theorem euler_limit :
    Tendsto (fun B : ℕ => product (Nat.primesBelow B)) atTop (𝓝 zetaThree⁻¹) := by
  have ht := riemannZeta_eulerProduct (s := (3:ℂ)) (by norm_num)
  have ht' := Complex.continuous_re.continuousAt.tendsto.comp ht
  have h : Tendsto (fun B : ℕ => (product (Nat.primesBelow B))⁻¹) atTop (𝓝 zetaThree) := by
    refine ht'.congr fun B => ?_
    change (∏ p ∈ Nat.primesBelow B, (1 - (p:ℂ)^(-(3:ℂ)))⁻¹).re = _
    rw [← Complex.ofReal_re ((product (Nat.primesBelow B))⁻¹)]
    apply congrArg Complex.re
    simp only [product, euler,Complex.ofReal_inv,Complex.ofReal_prod,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast,Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Complex.cpow_neg, show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, Complex.cpow_natCast]
  have hz : 0 < zetaThree := by
    simpa [zetaThree] using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  simpa using h.inv₀ hz.ne'


def majorant (n : ℕ) : ℝ := 1 / (n:ℝ) ^ (3/2 : ℝ)
def total := ∑' n, majorant n
def cap := Real.exp (3*total)

lemma majorant_sum (P : Finset ℕ) : ∑ p ∈ P, majorant p ≤ total := by
  have h : Summable majorant := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  exact h.sum_le_tsum P (fun i _ => by unfold majorant; positivity)

lemma cap_pos : 0 < cap := Real.exp_pos _

lemma pmajor (hp : p.Prime) : 1 / (p:ℝ)^2 ≤ majorant p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  unfold majorant
  apply one_div_le_one_div_of_le (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hp'
    (show (3:ℝ)/2 ≤ (2:ℕ) by norm_num)).trans_eq (Real.rpow_natCast _ _)

lemma weight_bounds (hP : ∀ q ∈ P, Nat.Prime q) (s : ℕ) :
    0 ≤ weight P s ∧ weight P s ≤ cap := by
  have ha (p : ℕ) (hp : p.Prime) : 0 ≤ C p ∧ C p ≤ A p ∧ A p ≤ 1 + 3 / (p:ℝ)^2 := by
    by_cases he : p = 2
    · subst p; norm_num [C,A]
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    simp only [C,A,ite_eq_right he]
    exact ⟨by positivity,add_le_add_left (by rw [one_div]; exact inv_le_one_of_one_le₀ hp') _,
      add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _⟩
  have hn (p : ℕ) (hp : p ∈ P) : 0 ≤ A p - if p ∣ s then C p else 0 := by
    obtain ⟨h₁,h₂,_⟩ := ha p (hP _ hp)
    exact sub_nonneg.mpr (by split <;> linarith)
  refine ⟨Finset.prod_nonneg hn, ?_⟩
  calc
    _ ≤ ∏ p ∈ P, exp (3 * majorant p) := by
      apply Finset.prod_le_prod₀ hn
      intro p hp
      obtain ⟨h₁,_,h₃⟩ := ha p (hP _ hp)
      have hx := Real.add_one_le_exp (3 * majorant p)
      have hy := pmajor (hP p hp)
      rw [show (3:ℝ) / (p:ℝ)^2 = 3 * (1 / (p:ℝ)^2) by ring] at h₃
      split <;> linarith
    _ ≤ cap := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (majorant_sum P) (by norm_num))

lemma tail_bounds (hP : ∀ q ∈ P, Nat.Prime q) (hp : p.Prime) (N : ℕ) :
    0 ≤ mass P N - mass P (N/p) ∧
      mass P N - mass P (N/p) ≤ cap * (1 + log (p:ℝ)) := by
  have hsub : Finset.Icc 1 (N/p) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
  unfold mass
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (weight_bounds hP s).1 (by positivity), ?_⟩
  calc
    _ ≤ ∑ s ∈ Finset.Icc 1 N \ Finset.Icc 1 (N/p), cap * (s:ℝ)⁻¹ :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (weight_bounds hP s).2 (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_sdiff_eq_sub hsub, ← harmonic_eq_sum_Icc_real,
        ← harmonic_eq_sum_Icc_real]
      apply mul_le_mul_of_nonneg_left _ cap_pos.le
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      have hn : (N:ℝ)+1 ≤ (p:ℝ) * (((N/p+1:ℕ):ℝ)) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ N hp.pos)
      have hl := Real.log_le_log (by positivity) hn
      rw [Real.log_mul hp'.ne' (by positivity)] at hl
      have hl' : (harmonic N:ℝ) ≤ 1 + Real.log (N+1 : ℝ) := by
        by_cases hz : N = 0
        · subst N; simp
        exact (harmonic_le_one_add_log N).trans (add_le_add_right
          (Real.log_le_log (by positivity) (by linarith)) _)
      linarith [log_add_one_le_harmonic (N/p)]

lemma c_bound (hp : p.Prime) :
    0 ≤ C p * (p:ℝ)⁻¹ ∧ C p * (p:ℝ)⁻¹ * (1 + log (p:ℝ)) ≤ 12 * majorant p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h₁ : C p * (p:ℝ)⁻¹ ≤ 4 / (p:ℝ)^2 := by
    by_cases he : p = 2
    · subst p; norm_num [C]
    rw [C, ite_eq_right he]
    field_simp
    linarith
  refine ⟨by unfold C; split <;> positivity, ?_⟩
  have h₂ : 1 + log (p:ℝ) ≤ 3 * (p:ℝ)^(1/2:ℝ) := by
    linarith [Real.log_le_rpow_div hp0.le (by norm_num : (0:ℝ) < 1/2),
      Real.one_le_rpow hp' (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul h₁ h₂ (by linarith [Real.log_nonneg hp']) (by positivity)).trans_eq ?_
  unfold majorant
  have he : (p:ℝ)^(1/2:ℝ) * (p:ℝ)^(3/2:ℝ) = (p:ℝ)^2 := by
    rw [← Real.rpow_add hp0, show (1:ℝ)/2+3/2 = (2:ℕ) by norm_num, Real.rpow_natCast]
  field_simp
  nlinarith

theorem uniform_remainder (hP : ∀ q ∈ P, Nat.Prime q) (N : ℕ) :
    |mass P N - product P * (harmonic N:ℝ)| ≤ (12 * cap) * ∑ p ∈ P, majorant p := by
  induction P using Finset.induction_on with
  | empty => simp [mass,weight,product,harmonic_eq_sum_Icc_real]
  | @insert p P hn ih =>
    have hp := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hE := euler_bounds hp
    have ht := tail_bounds hP' hp N
    have hc := c_bound hp
    have he : product (insert p P) = euler p * product P := Finset.prod_insert hn
    rw [insert_mass hP' hp hn, he, mul_assoc (euler p), add_sub_right_comm,
      ← mul_sub, Finset.sum_insert hn, mul_add (12 * cap), add_comm (12 * cap * majorant p)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hE.1,abs_of_nonneg (mul_nonneg hc.1 ht.1)]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hE.2).trans (ih hP')) ?_
    exact (mul_le_mul_of_nonneg_left ht.2 hc.1).trans (by
      linarith only [mul_le_mul_of_nonneg_left hc.2 cap_pos.le])

def cut (B : ℕ) (v : ℝ) := ⌈exp (v * logB B)⌉₊ - 1

lemma cut_iff (B s : ℕ) (v : ℝ) :
    s ≤ cut B v ↔ (s : ℝ) < exp (v*logB B) := by
  have hp := Nat.ceil_pos.mpr (exp_pos (v * logB B))
  rw [cut, ← Nat.lt_ceil]
  omega

lemma cut_harmonic {B : ℕ} {v : ℝ} (hB : 2 ≤ B) (hv : 0 ≤ v) :
    v * logB B ≤ (harmonic (cut B v) : ℝ) ∧
    (harmonic (cut B v) : ℝ) ≤ 1 + v * logB B := by
  let N := cut B v
  have hlo : exp (v*logB B) ≤ ((N+1:ℕ):ℝ) :=
    le_of_not_gt (fun h => (Nat.not_succ_le_self N) ((cut_iff B (N+1) v).mpr h))
  constructor
  · have h := log_le_log (exp_pos _) hlo
    rw [log_exp] at h
    exact h.trans (log_add_one_le_harmonic N)
  · refine (harmonic_le_one_add_log N).trans (add_le_add_right ?_ _)
    by_cases hn : N = 0
    · rw [hn, Nat.cast_zero, log_zero]
      exact mul_nonneg hv (log_nonneg (by exact_mod_cast (by omega : 1 ≤ B)))
    have h := log_lt_log (show 0 < (N : ℝ) by positivity) ((cut_iff B N v).mp le_rfl)
    rw [log_exp] at h
    exact h.le

lemma tendsto_scale : Tendsto logB atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma cutoff_limit {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun B => (harmonic (cut B v):ℝ)/logB B) atTop (𝓝 v) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_scale
  have hh := h.add_const v
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with B hB
    have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    exact (le_div_iff₀ hL).mpr (cut_harmonic hB hv).1
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with B hB
    have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    apply (div_le_iff₀ hL).mpr
    rw [add_mul,div_mul_cancel₀ _ hL.ne']
    exact (cut_harmonic hB hv).2

/-- Uniform over all truncations of the multiplier variable; the only
Euler-product limit required is the elementary absolutely convergent one at 3. -/
theorem mass_limit {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun B => mass (Nat.primesBelow B) (cut B v)/logB B)
      atTop (𝓝 (zetaThree⁻¹ * v)) := by
  have he := euler_limit.mul (cutoff_limit hv)
  have h := (tendsto_const_nhds (x := (12 * cap) * total)).div_atTop tendsto_scale
  have hlo := he.sub h
  have hhi := he.add h
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hs : ∀ᶠ B in atTop, |mass (Nat.primesBelow B) (cut B v)/logB B -
      product (Nat.primesBelow B) * ((harmonic (cut B v):ℝ)/logB B)| ≤
      (12 * cap) * total / logB B := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with B hB
    have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    rw [← mul_div_assoc,← sub_div, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right ((uniform_remainder (P := Nat.primesBelow B)
      (fun _ hp => Nat.prime_of_mem_primesBelow hp) _).trans
      (mul_le_mul_of_nonneg_left (majorant_sum _) (mul_nonneg (by norm_num) cap_pos.le))) hL.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hs] with B hB
    linarith only [(abs_le.mp hB).1]
  · filter_upwards [hs] with B hB
    linarith only [(abs_le.mp hB).2]

def window (k : Box) (B : ℕ) :=
  (Finset.Icc 1 B).filter fun s => logB s/logB B ∈ Ico k.v₀ k.v₁

lemma cutoff_order {B s : ℕ} (hB : 2 ≤ B) (hs : 0 < s) (v : ℝ) :
    s ≤ cut B v ↔ logB s/logB B < v := by
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [cut_iff, div_lt_iff₀ hL]
  exact (Real.log_lt_iff_lt_exp (by positivity : 0 < (s:ℝ))).symm

lemma window_sdiff {k : Box} (hv : k.valid) {B : ℕ} (hB : 2 ≤ B) :
    window k B = Finset.Icc 1 (cut B k.v₁) \ Finset.Icc 1 (cut B k.v₀) := by
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  obtain ⟨hu,hu',_,_,_,_,_,_,_,_,_,hc⟩ := hv
  have hB' : 0 < B := by omega
  have hm : cut B k.v₁ ≤ B := by
    by_contra! h
    have e := (cutoff_order hB hB' k.v₁).mp h.le
    rw [div_self hL.ne'] at e
    linarith
  ext s
  by_cases hs : 1 ≤ s
  · simp only [window, Finset.mem_filter,Finset.mem_Icc,Finset.mem_sdiff,hs,true_and,
      Set.mem_Ico]
    rw [cutoff_order hB hs, cutoff_order hB hs]
    constructor
    · rintro ⟨_,h₀,h₁⟩
      exact ⟨h₁,not_lt.mpr h₀⟩
    · rintro ⟨h₁,h₀⟩
      exact ⟨((cutoff_order hB hs k.v₁).mpr h₁).trans hm,not_lt.mp h₀,h₁⟩
  · simp [window,Finset.mem_Icc,hs]

theorem window_limit {k : Box} (hv : k.valid) :
    Tendsto (fun B => (∑ s ∈ window k B, weight (Nat.primesBelow B) s * (s:ℝ)⁻¹) /
        logB B) atTop (𝓝 (zetaThree⁻¹ * (k.v₁-k.v₀))) := by
  obtain ⟨_,_,_,_,_,_,_,h0,h1,_⟩ := (show k.valid from hv)
  rw [mul_sub]
  refine ((mass_limit (h0.trans h1.le)).sub (mass_limit h0)).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with B hB
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hsub : Finset.Icc 1 (cut B k.v₀) ⊆ Finset.Icc 1 (cut B k.v₁) := by
    apply Finset.Icc_subset_Icc le_rfl
    exact (cut_iff B _ _).mpr (((cut_iff B _ _).mp le_rfl).trans_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1.le hL.le)))
  rw [window_sdiff hv hB, Finset.sum_sdiff_eq_sub hsub, sub_div]
  rfl


def localProduct (B s : ℕ) :=
  ∏ p ∈ (Nat.primesBelow B).erase 2,
    if p ∣ s then 1 - 1/(p:ℝ) else 1 + 1/(p:ℝ)^2

lemma weight_eq {B s : ℕ} (hB : 2 < B) :
    weight (Nat.primesBelow B) s = if Odd s then (7/4:ℝ)*localProduct B s else 0 := by
  have h2 : 2 ∈ Nat.primesBelow B := Nat.mem_primesBelow.mpr ⟨hB,Nat.prime_two⟩
  unfold weight
  rw [← Finset.mul_prod_erase _ _ h2]
  by_cases ho : Odd s
  · rw [ite_eq_left ho, ite_eq_right ho.not_two_dvd_nat]
    simp only [A,ite_true,sub_zero]
    congr 1
    unfold localProduct
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn := (Finset.mem_erase.mp hp).1
    simp only [hn,ite_false,C]
    split <;> ring
  · have hd : 2 ∣ s := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    simp [hd,A,C,ho]

def row (k : Box) (B z s : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 B, ∑ t ∈ Finset.Icc 1 B,
    if a.Coprime t ∧ s ∣ z*t+a ∧ logB a/logB B ∈ Ico k.x₀ k.x₁ ∧
      logB t/logB B ∈ Ico k.w₀ k.w₁ then ((4*a*t).totient : ℝ)⁻¹ else 0

def rowMass (k : Box) (B z s : ℕ) : ℝ :=
  if Odd s then row k B z s / (logB B)^2 else 0

def area (k : Box) := 3 * (k.x₁-k.x₀)*(k.w₁-k.w₀)/14

theorem mass_as_rows (k : Box) (B z : ℕ) :
    harmonicMass k B z = (∑ s ∈ window k B, rowMass k B z s) / logB B := by
  let R := Finset.Icc 1 B
  let f := fun (a t s : ℕ) =>
    if compatible k B z (a,t,s) then harmonicTerm (a,t,s) else 0
  have h : (∑ v ∈ lattice k B z, harmonicTerm v) =
      ∑ s ∈ window k B, if Odd s then row k B z s else 0 := by
    calc
      _ = ∑ a ∈ R, ∑ t ∈ R, ∑ s ∈ R, f a t s := by
        simp only [lattice,witnessBox,Finset.sum_filter,Finset.sum_product, R,f]
      _ = ∑ a ∈ R, ∑ s ∈ R, ∑ t ∈ R, f a t s :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ s ∈ R, ∑ a ∈ R, ∑ t ∈ R, f a t s := Finset.sum_comm
      _ = _ := by
        rw [window,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : logB s/logB B ∈ Ico k.v₀ k.v₁ <;> by_cases ho : Odd s <;>
          simp [-Set.mem_Ico,f,compatible,hs,ho,row,harmonicTerm,R]
  rw [harmonicMass,h, show (logB B)^3 = (logB B)^2 * logB B by ring,
    ← div_div]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by unfold rowMass; split <;> simp

/-- Only two integer variables remain. The progression condition is imposed
for one single odd modulus and one invertible residue at a time. No
summation in s and no zeta evaluation are assumed. -/
def PrimitiveRowInput : Prop :=
  ∀ k : Box, k.valid → ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ s ∈ window k B,
    Odd s → ∀ z : ℕ, z.Coprime s →
      |row k B z s / (logB B)^2 -
        (3 * (k.x₁-k.x₀)*(k.w₁-k.w₀)/8) * localProduct B s * (s:ℝ)⁻¹| ≤
        ε * (s:ℝ)⁻¹

theorem harmonic_of_rows (h : PrimitiveRowInput) : HarmonicInput := by
  intro k hv ε hε
  have hlim := (window_limit hv).const_mul (area k)
  rw [show area k * (zetaThree⁻¹ * (k.v₁-k.v₀)) = coeff k by unfold area coeff; ring] at hlim
  filter_upwards [h k hv (ε/4) (by positivity),
    (Metric.tendsto_nhds.mp hlim) (ε/2) (by positivity),
    tendsto_scale.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (2:ℕ)] with B hrow hclose hL hB
  intro z hz
  let g := fun s => weight (Nat.primesBelow B) s * (s:ℝ)⁻¹
  have hL' : 0 < logB B := zero_lt_one.trans_le hL
  have ha : ∀ s ∈ window k B,
      |rowMass k B z s - area k * g s| ≤ ε/4 * (s:ℝ)⁻¹ := by
    intro s hs
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs₁,hs₂⟩ := Finset.mem_Icc.mp hi
    unfold g rowMass
    rw [weight_eq hB]
    by_cases ho : Odd s
    · rw [ite_eq_left ho,ite_eq_left ho,show area k * (7/4 * localProduct B s * (s:ℝ)⁻¹) =
        3 * (k.x₁-k.x₀)*(k.w₁-k.w₀)/8 * localProduct B s * (s:ℝ)⁻¹ by unfold area; ring]
      exact hrow s hs ho z (hz s hs₁ hs₂ hh.2)
    · simp only [ite_eq_right ho,zero_mul,mul_zero,sub_zero,abs_zero]; positivity
  have hsum : ∑ s ∈ window k B, (s:ℝ)⁻¹ ≤ 2*logB B := by
    have he := harmonic_le_one_add_log B
    rw [harmonic_eq_sum_Icc_real] at he
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (show window k B ⊆ Finset.Icc 1 B from Finset.filter_subset _ _)
      (fun i _ _ => by positivity)).trans (he.trans (by unfold logB at *; linarith))
  rw [Real.dist_eq] at hclose
  refine (abs_sub_le _ (area k * ((∑ s ∈ window k B, g s) / logB B)) _).trans
    ((add_le_add (show |harmonicMass k B z - area k * ((∑ s ∈ window k B, g s) / logB B)| ≤
      ε/2 from ?_) hclose.le).trans (by linarith))
  rw [mass_as_rows, ← mul_div_assoc, Finset.mul_sum, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div,abs_of_pos hL',div_le_iff₀ hL']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum ha).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ε/4)).trans_eq (by ring)


namespace Sieve

/-- Local correction for primitive pairs and the odd-prime totient factor. -/
def a (p : ℕ) : ℝ := if p = 2 then 0 else ((p:ℝ)-1)⁻¹
def b (p : ℕ) := 1 + 2*a p
def α (p : ℕ) := a p / (p:ℝ)
def β (p : ℕ) := b p / (p:ℝ)^2
def gain (p : ℕ) := 1 + 2 * α p - β p
def factor (p u v : ℕ) : ℝ :=
  1 + (if p ∣ u then a p else 0) + (if p ∣ v then a p else 0) -
    (if p ∣ u ∧ p ∣ v then b p else 0)

lemma gain_eq (hp : p.Prime) :
    gain p = if p = 2 then 3/4 else 1 + 1/(p:ℝ)^2 := by
  by_cases he : p = 2
  · subst p; norm_num [gain,α,β,a,b]
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  simp only [gain,α,β,a,b,ite_eq_right he]
  field_simp
  ring

lemma coeff_bound (hp : p.Prime) :
    0 ≤ α p ∧ 0 ≤ β p ∧ 2*α p + β p ≤ 7/(p:ℝ)^2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 0 ≤ a p ∧ a p ≤ 1 ∧ a p * p ≤ 2 := by
    by_cases he : p = 2
    · subst p; norm_num [a]
    have hpos : 0 < (p:ℝ)-1 := by linarith
    simp only [a,ite_eq_right he]
    refine ⟨by positivity,inv_le_one_of_one_le₀ (by linarith),?_⟩
    field_simp
    linarith
  have h₀ : 0 < (p:ℝ) := by linarith
  unfold α β b
  refine ⟨div_nonneg ha.1 h₀.le, div_nonneg (by linarith) (by positivity), ?_⟩
  field_simp
  nlinarith [ha.2.2]

def free (P : Finset ℕ) (d e : ℕ) := ∀ p ∈ P, ¬ p ∣ d ∧ ¬ p ∣ e
def applyAt (P : Finset ℕ) (d e u v : ℕ) :=
  if d ∣ u ∧ e ∣ v then (d:ℝ) * e * ∏ p ∈ P, factor p u v else 0
def transform (W : ℕ → ℕ → ℝ) (B : ℕ) (P : Finset ℕ) (d e : ℕ) :=
  ∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B, W u v * applyAt P d e u v

lemma insert_transform (hp : p.Prime) (hn : p ∉ P) {d e : ℕ} (hd : ¬ p ∣ d) (he : ¬ p ∣ e)
    (W : ℕ → ℕ → ℝ) (B : ℕ) :
    transform W B (insert p P) d e = transform W B P d e +
      α p * transform W B P (p*d) e + α p * transform W B P d (p*e) -
      β p * transform W B P (p*d) (p*e) := by
  have hd' (u : ℕ) : p*d ∣ u ↔ p ∣ u ∧ d ∣ u :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h => (hp.coprime_iff_not_dvd.mpr hd).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have he' (v : ℕ) : p*e ∣ v ↔ p ∣ v ∧ e ∣ v :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h => (hp.coprime_iff_not_dvd.mpr he).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold transform
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [applyAt,Finset.prod_insert hn,hd',he',Nat.cast_mul,α,β]
  by_cases hu : d ∣ u
  · by_cases hv : e ∣ v
    · by_cases h₁ : p ∣ u <;> by_cases h₂ : p ∣ v <;>
        simp [hu,hv,h₁,h₂,factor] <;> field_simp
    · simp [hv]
  · simp [hu]

def loss (r : ℝ) (p : ℕ) := 7 * (1 / (p:ℝ)^(2-r))
def errors (r : ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1 + loss r p)
def size (r : ℝ) (d e : ℕ) := (d:ℝ)^r + (e:ℝ)^r

lemma size_left {r : ℝ} (hr : 0 < r) (hp : p.Prime) (d e : ℕ) :
    size r (p*d) e ≤ (p:ℝ)^r * size r d e := by
  unfold size
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_add]
  exact add_le_add_right (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) hr.le)) _

lemma loss_bound {r : ℝ} (hp : p.Prime) :
    (2 * α p + β p) * (p:ℝ)^r ≤ loss r p := by
  refine (mul_le_mul_of_nonneg_right (coeff_bound hp).2.2 (by positivity : 0 ≤ (p:ℝ)^r)).trans_eq ?_
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [loss,Real.rpow_sub h, Real.rpow_two,div_div_eq_mul_div]
  ring

private lemma triangle {x y z w t k L : ℝ} (hp : p.Prime) (ht : 0 ≤ t)
    (_hk : 0 ≤ k) (h : (2 * α p + β p) * k ≤ L) (hx : |x| ≤ t)
    (hy : |y| ≤ k*t) (hz : |z| ≤ k*t) (hw : |w| ≤ k*t) :
    |x + α p*y + α p*z - β p*w| ≤ (1+L)*t := by
  have ha := (coeff_bound hp).1
  have hb := (coeff_bound hp).2.1
  refine (abs_sub _ _).trans ?_
  have h₁ := abs_add_le x (α p * y)
  have h₂ := abs_add_le (x + α p*y) (α p*z)
  rw [abs_mul,abs_of_nonneg ha] at h₁ h₂
  rw [abs_mul,abs_of_nonneg hb]
  linarith only [h₁,h₂,hx,mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hz ha,
    mul_le_mul_of_nonneg_left hw hb,mul_le_mul_of_nonneg_right h ht]

def ampl (r : ℝ) := Real.exp (∑' n, loss r n)

lemma errors_le {r : ℝ} (hr : r < 1) (P : Finset ℕ) : errors r P ≤ ampl r := by
  have hs : Summable (loss r) :=
    (Real.summable_one_div_nat_rpow.mpr (show 1 < 2-r by linarith)).mul_left 7
  have hn (n : ℕ) : 0 ≤ loss r n := by unfold loss; positivity
  calc
    _ ≤ ∏ p ∈ P, exp (loss r p) := by
      apply Finset.prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hn p))
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ ampl r := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hs.sum_le_tsum P fun p _ => hn p)

lemma stability {r c M : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    {W : ℕ → ℕ → ℝ} {B s : ℕ}
    (h₀ : ∀ d e : ℕ, 0 < d → 0 < e → d.Coprime s → e.Coprime s →
      |transform W B ∅ d e - M| ≤ c * size r d e)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ p ∣ s) :
    ∀ d e : ℕ, 0 < d → 0 < e → d.Coprime s → e.Coprime s → free P d e →
      |transform W B P d e - M * ∏ p ∈ P, gain p| ≤ errors r P * (c * size r d e) := by
  induction P using Finset.induction_on with
  | empty =>
    intro d e hd he hd' he' _
    simpa [errors] using h₀ d e hd he hd' he'
  | @insert p P hn ih =>
    intro d e hd he hd' he' hf
    obtain ⟨hp,hs⟩ := hP p (Finset.mem_insert_self _ _)
    have hps := hp.coprime_iff_not_dvd.mpr hs
    have hP' : ∀ q ∈ P, Nat.Prime q ∧ ¬ q ∣ s := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hpq (q : ℕ) (hq : q ∈ P) : ¬ q ∣ p :=
      fun h => hn (((Nat.prime_dvd_prime_iff_eq (hP' q hq).1 hp).mp h) ▸ hq)
    have hfree : free P d e := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hdq (q : ℕ) (hq : q ∈ P) : ¬ q ∣ p*d := by
      rw [(hP' q hq).1.dvd_mul]
      exact not_or.mpr ⟨hpq q hq,(hfree q hq).1⟩
    have heq (q : ℕ) (hq : q ∈ P) : ¬ q ∣ p*e := by
      rw [(hP' q hq).1.dvd_mul]
      exact not_or.mpr ⟨hpq q hq,(hfree q hq).2⟩
    have hin := hf p (Finset.mem_insert_self _ _)
    have hne : 0 ≤ errors r P := Finset.prod_nonneg fun q _ => by unfold loss; positivity
    have ht : 0 ≤ errors r P * (c * size r d e) := by unfold size; positivity
    have bound (d' e' : ℕ) (h : size r d' e' ≤ (p:ℝ)^r * size r d e) :
        errors r P * (c * size r d' e') ≤ (p:ℝ)^r * (errors r P * (c * size r d e)) := by
      rw [show (p:ℝ)^r * (errors r P * (c * size r d e)) =
        errors r P * (c * ((p:ℝ)^r * size r d e)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hc) hne
    have hy := (ih hP' (p*d) e (Nat.mul_pos hp.pos hd) he (hps.mul_left hd') he'
      (fun q hq => ⟨hdq q hq,(hfree q hq).2⟩)).trans (bound _ _ (size_left hr hp d e))
    have hz := (ih hP' d (p*e) hd (Nat.mul_pos hp.pos he) hd' (hps.mul_left he')
      (fun q hq => ⟨(hfree q hq).1,heq q hq⟩)).trans (bound _ _ (by
        simpa only [size,add_comm] using size_left hr hp e d))
    have hw := (ih hP' (p*d) (p*e) (Nat.mul_pos hp.pos hd) (Nat.mul_pos hp.pos he)
      (hps.mul_left hd') (hps.mul_left he') (fun q hq => ⟨hdq q hq,heq q hq⟩)).trans
        (bound _ _ (by unfold size; simp [Real.mul_rpow,mul_add]))
    have hh := triangle hp ht (by positivity) (loss_bound (r := r) hp)
      (ih hP' d e hd he hd' he' hfree) hy hz hw
    rw [insert_transform hp hn hin.1 hin.2, Finset.prod_insert hn,
      show errors r (insert p P) = (1 + loss r p) * errors r P from Finset.prod_insert hn,
      mul_assoc (1 + loss r p)]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    simp only [gain]
    ring

/-- Uniform signed-convolution estimate independent of the set of primes. -/
theorem stable_sieve {r c M : ℝ} (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ c)
    {W : ℕ → ℕ → ℝ} {B s : ℕ}
    (h₀ : ∀ d e : ℕ, 0 < d → 0 < e → d.Coprime s → e.Coprime s →
      |transform W B ∅ d e - M| ≤ c * ((d:ℝ)^r + (e:ℝ)^r))
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ p ∣ s) :
    |transform W B P 1 1 - M * ∏ p ∈ P, gain p| ≤ 2 * ampl r * c := by
  have h := stability hr hc h₀ hP 1 1 one_pos one_pos (Nat.coprime_one_left _)
    (Nat.coprime_one_left _) (fun p hp => ⟨(hP p hp).1.not_dvd_one,(hP p hp).1.not_dvd_one⟩)
  simp only [size,Nat.cast_one,Real.one_rpow] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right (errors_le hr' P) hc]

#print axioms stable_sieve

end Sieve

#print axioms insert_mass
#print axioms euler_limit
#print axioms uniform_remainder
#print axioms window_limit
#print axioms harmonic_of_rows
end Harmonic
end
end QuarterBarrier.PaperV06.WaveMass
