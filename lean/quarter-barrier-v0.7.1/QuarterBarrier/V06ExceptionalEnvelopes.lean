import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Chebyshev
import QuarterBarrier.Manuscript.Sieve
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma kernel_nn (n : ℕ) : 0 ≤ kernel n := by unfold kernel; positivity

private lemma grouped_bound {I : Finset ℕ} (f : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ r ∈ I, 0 ≤ w r) {U : ℝ}
    (hU : ∀ s, (∑ r ∈ I.filter (fun r => f r = s), w r) ≤ U)
    {d : ℕ} (hd : d ≠ 0) :
    (∑ r ∈ I.filter (fun r => f r ∣ d), w r) ≤ (tau d : ℝ)*U := by
  have hmap : ∀ r ∈ I.filter (fun r => f r ∣ d), f r ∈ d.divisors :=
    fun r hr => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr).2, hd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap w]
  calc
    _ ≤ ∑ _s ∈ d.divisors, U := by
      refine Finset.sum_le_sum fun s _ => le_trans ?_ (hU s)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun r hr => by simp_all only [Finset.mem_filter]; tauto
      · exact fun r hr _ => hw r (Finset.mem_filter.mp hr).1
    _ = _ := by simp [tau]

/-- The first envelope in the exceptional moment lemma, without any CRT hypotheses. -/
theorem exceptional_first_envelope (I : Finset ℕ) (M j : ℕ) (f : ℕ → ℕ)
    (w : ℕ → ℝ) (hw : ∀ r ∈ I, 0 ≤ w r) {U : ℝ}
    (hU : ∀ s, (∑ r ∈ I.filter (fun r => f r = s), w r) ≤ U) :
    (∑ d ∈ M.divisors, kernel d * (∑ r ∈ I.filter (fun r => f r ∣ d), w r)^j)
        ≤ kernelMass M j * U^j := by
  unfold kernelMass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [mul_assoc, ← mul_pow]
  have hdz := (Nat.pos_of_mem_divisors hd).ne'
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun r hr => hw r (Finset.mem_filter.mp hr).1)
    (grouped_bound f w hw hU hdz) j) (kernel_nn d)

private lemma twoOmega_tau {n : ℕ} (hn : n ≠ 0) : (2 : ℕ)^omega n ≤ tau n := by
  rw [tau, Nat.card_divisors hn, omega, ← Finset.prod_const]
  apply Finset.prod_le_prod 
  intro p hp
  have h : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  omega

private lemma totient_omega (n : ℕ) : n ≤ 2^omega n * n.totient := by
  have hprod : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  apply le_of_mul_le_mul_right _ hprod
  rw [← Nat.totient_mul_prod_primeFactors, mul_comm (2^omega n), mul_assoc]
  apply Nat.mul_le_mul_left
  rw [omega, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

private lemma fourOmega_tau {n : ℕ} (hn : n ≠ 0) :
    (4 : ℝ)^omega n ≤ (tau n : ℝ)^2 := by
  have h : (2 : ℝ)^omega n ≤ (tau n : ℝ) := by exact_mod_cast twoOmega_tau hn
  rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  gcongr

private lemma aWeight_tau {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2) :
    aWeight c n ≤ (tau n : ℝ)^4 / n := by
  have h₁ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h₂ : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have h₃ : 1 ≤ (tau n : ℝ) := by
    exact_mod_cast (show 1 ≤ tau n from le_trans (Nat.one_le_pow _ _ (by decide)) (twoOmega_tau hn))
  have h₄ : (n : ℝ) ≤ (2:ℝ)^omega n * n.totient := by exact_mod_cast totient_omega n
  rw [aWeight, div_le_div_iff₀ h₂ h₁]
  calc
    _ ≤ (2:ℝ)^omega n * (2^omega n * n.totient) := by gcongr
    _ = (4:ℝ)^omega n * n.totient := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right ((fourOmega_tau hn).trans
        (pow_le_pow_right₀ h₃ (by decide : 2 ≤ 4))) h₂.le

private lemma smooth_dvd {n : ℕ} (hn : n ≠ 0) (y : ℕ) : smoothPart y n ∣ n := by
  have h : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset (fun p => p ≤ y) n.primeFactors)).trans h.dvd

/-- The last inequality of the finite subfamily clause, for every positive moment. -/
theorem exceptional_jterm {B j y : ℕ} (hj : 0 < j) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2)
    (I : Finset ℕ) (V : ℕ → Finset ℕ)
    (hI : I ⊆ Finset.Icc 2 B) (hV : ∀ R ∈ I, V R ⊆ witnessClasses R) :
    (∑ R ∈ I, (4 : ℝ)^omega (smoothPart y R) *
        (tau (smoothPart y R) : ℝ)^(j-1) / (smoothPart y R) *
        aWeight c (roughPart y R) * ((V R).card : ℝ)^j)
      ≤ ∑ R ∈ I, divMomentWeight j R / R := by
  refine Finset.sum_le_sum fun R hR => ?_
  have hn : R ≠ 0 := by have := (Finset.mem_Icc.mp (hI hR)).1; omega
  let s := smoothPart y R
  let r := roughPart y R
  have hs : s ∣ R := smooth_dvd hn y
  have hr : r ∣ R := Nat.div_dvd_of_dvd hs
  have hs0 : s ≠ 0 := ne_zero_of_dvd_ne_zero hn hs
  have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hn hr
  have heq : (s : ℝ)*r = (R : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hs
  have hτs : (tau s : ℝ) ≤ tau R := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn hs)
  have hτr : (tau r : ℝ) ≤ tau R := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn hr)
  have hW := Finset.card_le_card (hV R hR)
  calc
    _ ≤ ((tau R : ℝ)^2 * (tau R : ℝ)^(j-1) / s) *
         ((tau R : ℝ)^4 / r) * ((witnessClasses R).card : ℝ)^j := by
      have h1 := (fourOmega_tau hs0).trans (pow_le_pow_left₀ (by positivity) hτs 2)
      have h2 := (aWeight_tau hr0 hc hc').trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hτr 4) (by positivity))
      have ha : 0 ≤ aWeight c (roughPart y R) := by unfold aWeight; positivity
      gcongr
    _ = _ := by
      rw [div_mul_div_comm, heq, div_mul_eq_mul_div, ← pow_add, ← pow_add,
        show 2 + (j-1) + 4 = j+5 by omega]
      rfl

private lemma tau_extend {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : n.primeFactors ⊆ S) :
    tau n = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [tau, Nat.card_divisors hn]
  apply Finset.prod_subset hS
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
  simp [hp]

private lemma tau_submul {s h : ℕ} (hs : s ≠ 0) (hh : h ≠ 0) :
    tau (s*h) ≤ tau s * tau h := by
  rw [tau, Nat.card_divisors (mul_ne_zero hs hh), Nat.primeFactors_mul hs hh,
      tau_extend hs _ (Finset.subset_union_left (s₂ := h.primeFactors)),
      tau_extend hh (s.primeFactors ∪ h.primeFactors) Finset.subset_union_right,
      ← Finset.prod_mul_distrib, Nat.factorization_mul hs hh]
  apply Finset.prod_le_prod
  intro p _
  simp only [Finsupp.add_apply]
  nlinarith

private lemma kernel_submul {s h : ℕ} (hs : s ≠ 0) (hh : h ≠ 0) :
    kernel (s*h) ≤ kernel h * ((4 : ℝ)^omega s / s) := by
  have hω : omega (s*h) ≤ omega s + omega h := by
    unfold omega
    rw [Nat.primeFactors_mul hs hh]
    exact Finset.card_union_le _ _
  have hφ : (s.totient : ℝ)*h.totient ≤ (s*h).totient :=
    by exact_mod_cast Nat.totient_super_multiplicative s h
  have hsφ : 0 < (s.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs)
  have hhφ : 0 < (h.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh)
  have hφ' : (s : ℝ) ≤ (2:ℝ)^omega s * s.totient := by exact_mod_cast totient_omega s
  unfold kernel
  calc
    _ ≤ (840*(2:ℝ)^(omega s + omega h)) / (s.totient * (h.totient:ℝ)) := by
      gcongr
      norm_num
    _ = 840*2^omega h/h.totient * ((2 : ℝ)^omega s / s.totient) := by rw [pow_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ hsφ (by positivity)]
      convert mul_le_mul_of_nonneg_left hφ' (by positivity : (0:ℝ) ≤ 2^omega s) using 1
      rw [← mul_assoc, ← mul_pow]; norm_num

private lemma kernel_tail (M k s : ℕ) :
    (∑ d ∈ M.divisors.filter (fun d => s ∣ d), kernel d * (tau d : ℝ)^k)
      ≤ kernelMass M k * ((4 : ℝ)^omega s * (tau s : ℝ)^k / s) := by
  let T := M.divisors.filter (fun d => s ∣ d)
  have hf : ∀ d ∈ T, s * (d / s) = d :=
    fun d hd => Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
  have hinj : Set.InjOn (fun d => d / s) ↑T := by
    intro a ha b hb e
    exact (hf a ha).symm.trans ((congrArg (s * ·) e).trans (hf b hb))
  have hsub : T.image (fun d => d / s) ⊆ M.divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd', hsd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdM, hn⟩ := Nat.mem_divisors.mp hd'
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hsd).trans hdM, hn⟩
  let C := (4 : ℝ)^omega s * (tau s : ℝ)^k / s
  calc
    _ ≤ (∑ h ∈ T.image (fun d => d / s), kernel h * (tau h : ℝ)^k) * C := by
      rw [Finset.sum_image hinj, Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
      have hsd := (Finset.mem_filter.mp hd).2
      have hs := ne_zero_of_dvd_ne_zero hd0 hsd
      have hh := ne_zero_of_dvd_ne_zero hd0 (Nat.div_dvd_of_dvd hsd)
      have h1 := kernel_submul hs hh
      have h2 : (tau (s * (d/s)) : ℝ) ≤ (tau s:ℝ)*tau (d/s) := by exact_mod_cast tau_submul hs hh
      rw [hf d hd] at h1 h2
      have h3 := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 k)
        (by positivity) (by have := kernel_nn (d/s); positivity)
      refine h3.trans_eq ?_
      unfold C
      rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by unfold C; positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ => mul_nonneg (kernel_nn d) (by positivity))

private lemma weighted_pow_le (I : Finset ℕ) (w v : ℕ → ℝ) {j : ℕ}
    (hj : 0 < j) (hw : ∀ r ∈ I, 0 ≤ w r) (hv : ∀ r ∈ I, 0 ≤ v r)
    {D : ℝ} (hD : ∑ r ∈ I, w r ≤ D) :
    (∑ r ∈ I, w r * v r)^j ≤ D^(j-1) * ∑ r ∈ I, w r * (v r)^j := by
  let A := ∑ r ∈ I, w r
  have ha : 0 ≤ A := Finset.sum_nonneg hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hD (j-1))
    (Finset.sum_nonneg fun r hr => mul_nonneg (hw r hr) (pow_nonneg (hv r hr) j)))
  rcases ha.eq_or_lt with hz | hp
  · have hw' := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hz.symm
    rw [Finset.sum_eq_zero (fun r hr => by rw [hw' r hr, zero_mul]), zero_pow hj.ne']
    exact mul_nonneg (pow_nonneg ha _) (Finset.sum_nonneg fun r hr =>
      mul_nonneg (hw r hr) (pow_nonneg (hv r hr) j))
  have hm : (∑ i ∈ I, A⁻¹ * w i) = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  have h := (convexOn_pow (𝕜 := ℝ) j).map_sum_le (p := v)
    (fun i hi => mul_nonneg (inv_nonneg.mpr ha) (hw i hi)) hm hv
  simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_pow, inv_pow] at h
  rw [inv_mul_eq_div, inv_mul_eq_div] at h
  rw [div_le_div_iff₀ (pow_pos hp _) hp] at h
  apply le_of_mul_le_mul_right _ hp
  refine h.trans_eq ?_
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hj, mul_comm]

/-- The second (Jensen) envelope of the exceptional moment lemma. -/
theorem exceptional_second_envelope (I : Finset ℕ) (M : ℕ) {j : ℕ} (hj : 0 < j)
    (f : ℕ → ℕ) (w v : ℕ → ℝ)
    (hw : ∀ r ∈ I, 0 ≤ w r) (hv : ∀ r ∈ I, 0 ≤ v r)
    {V : ℝ} (hV : 0 ≤ V) (hbase : ∀ s, (∑ r ∈ I.filter (fun r => f r = s), w r) ≤ V) :
    (∑ d ∈ M.divisors, kernel d * (∑ r ∈ I.filter (fun r => f r ∣ d), w r * v r)^j)
      ≤ kernelMass M (j-1) * V^(j-1) *
        ∑ r ∈ I, (4 : ℝ)^omega (f r) * (tau (f r) : ℝ)^(j-1) / (f r) * w r * (v r)^j := by
  let k := j-1
  let D := fun d => kernel d * (tau d : ℝ)^k
  let A := fun r => w r * (v r)^j
  calc
    _ ≤ ∑ d ∈ M.divisors, ∑ r ∈ I.filter (fun r => f r ∣ d), D d * V^k * A r := by
      refine Finset.sum_le_sum fun d hd => ?_
      have h := weighted_pow_le _ w v hj
        (fun r hr => hw r (Finset.mem_filter.mp hr).1)
        (fun r hr => hv r (Finset.mem_filter.mp hr).1)
        (grouped_bound f w hw hbase (Nat.pos_of_mem_divisors hd).ne')
      refine (mul_le_mul_of_nonneg_left h (kernel_nn d)).trans_eq ?_
      rw [← Finset.mul_sum, mul_pow]
      unfold D A k
      ring
    _ = ∑ r ∈ I, (∑ d ∈ M.divisors.filter (fun d => f r ∣ d), D d) * V^k * A r := by
      simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hA : 0 ≤ A r := mul_nonneg (hw r hr) (pow_nonneg (hv r hr) j)
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (kernel_tail M k (f r)) (pow_nonneg hV k)) hA).trans_eq ?_
      unfold A k
      ring

/-- The unrestricted affine estimate alone suffices to control the harmonic weight,
by Abel's comparison inequality. -/
theorem rough_harmonic (h : RoughAffineMean) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H →
    (∑ n ∈ Finset.Icc 1 H, aWeight 2 n) ≤ C * (1 + logB H)^2 := by
  obtain ⟨C, K, hC, _, hmain⟩ := h
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C * 4 * (1 + Real.log 4), by positivity, ?_⟩
  intro H hH
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hlH : 0 ≤ logB H := Real.log_nonneg hH'
  let W := C * 4 * (1 + Real.log 4) * (1 + logB H)
  let w := fun i => roughWeight 2 (i+1)
  have hprefix : ∀ k ≤ H, ∑ i ∈ Finset.range k, w i ≤ ∑ _i ∈ Finset.range k, W := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hu : 4 ≤ 4*k := by omega
    have hvalid : ∀ v < 4*k, 1 ≤ affineValue 1 1 v ∧
        affineValue 1 1 v ≤ ((4*k : ℕ):ℤ)^6 := by
      intro v hv
      have hp := pow_le_pow_right₀
        (show (1:ℤ) ≤ ((4*k : ℕ):ℤ) by omega) (by decide : 1 ≤ 6)
      rw [pow_one] at hp
      simp only [affineValue, Nat.cast_one, one_mul]
      omega
    have hmean := (hmain 2 1 (4*k) 1 (by norm_num) le_rfl (by decide) hu
      ⟨1, 0, by simp⟩ hvalid).1
    have hw : (∑ i ∈ Finset.range (4*k), w i) ≤ C * ((4*(k:ℝ)) * (1 + logB (4*k))) := by
      simpa [w, affineValue, show (2:ℝ)-1=1 by norm_num] using hmean
    have hl : 1 + logB (4*k) ≤ (1 + Real.log 4)*(1 + logB H) := by
      have hk' := Real.log_le_log (by positivity : (0:ℝ) < k) (show (k:ℝ) ≤ H by exact_mod_cast hk)
      unfold logB at *
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      nlinarith
    calc
      _ ≤ ∑ i ∈ Finset.range (4*k), w i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro i _ _
        unfold w roughWeight aWeight
        positivity
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        refine hw.trans ?_
        have hh := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ C*4*k)
        unfold W
        linarith
  let g := fun (i : ℕ) => ((i + 1 : ℕ) : ℝ)⁻¹
  have hg : 0 ≤ g := by intro i; unfold g; change (0:ℝ) ≤ _; positivity
  have hanti : AntitoneOn g (Set.Iio H) := by
    intro a ha b hb hab
    unfold g
    gcongr
  have hcmp := Finset.sum_mul_le_sum_mul_of_sum_range_le hprefix hg hanti
  have hh : ∑ i ∈ Finset.range H, g i ≤ 1 + logB H := by
    simpa [harmonic, g, logB] using harmonic_le_one_add_log H
  calc
    _ = ∑ i ∈ Finset.range H, w i * g i := by
      rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.sum_Ico_add' (fun i => aWeight 2 i) 0 H (c := 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w roughWeight g
      rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ _ := by
      rw [← Finset.mul_sum] at hcmp
      refine hcmp.trans ((mul_le_mul_of_nonneg_left hh (by unfold W; positivity)).trans_eq ?_)
      unfold W
      ring

private lemma aWeight_prime_mul {n q y : ℕ} (hn : n ≠ 0)
    (hq : q = 1 ∨ (q.Prime ∧ y < q)) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2) :
    aWeight c (q*n) ≤ (4*(q:ℝ)⁻¹) * aWeight 2 n := by
  have hq0 : q ≠ 0 := hq.elim (fun e => by omega) (fun h => h.1.ne_zero)
  have homega : omega q ≤ 1 := by
    rcases hq with rfl|⟨hp,_⟩
    · simp [omega]
    · simp [omega,hp.primeFactors]
  have ho : omega (q*n) ≤ 1 + omega n := by
    refine le_trans ?_ (Nat.add_le_add_right homega (omega n))
    unfold omega
    rw [Nat.primeFactors_mul hq0 hn]
    exact Finset.card_union_le _ _
  have hφ : (q.totient : ℝ)*n.totient ≤ (q*n).totient :=
    by exact_mod_cast Nat.totient_super_multiplicative q n
  have hqφ : 0 < (q.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hnφ : 0 < (n.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hφ' : (q : ℝ) ≤ 2 * q.totient := by
    have h : q ≤ 2^1 * q.totient :=
      (totient_omega q).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) homega))
    rw [pow_one] at h
    exact_mod_cast h
  unfold aWeight
  calc
    _ ≤ 2^(1+omega n) / (q.totient * (n.totient : ℝ)) := by
      gcongr
      exact (pow_le_pow_left₀ (by positivity) hc' _).trans (pow_le_pow_right₀ (by norm_num) ho)
    _ = (2 / (q.totient:ℝ)) * ((2:ℝ)^omega n / n.totient) := by
      rw [pow_add,pow_one, div_mul_div_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← div_eq_mul_inv, div_le_div_iff₀ hqφ (by positivity)]
      linarith

/-- The fixed-smooth-part base envelope in the exceptional moment lemma, with exponent 2. -/
theorem exceptional_base_envelope (h : RoughAffineMean) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H q s y : ℕ) (c : ℝ), 2 ≤ H →
      (q = 1 ∨ (q.Prime ∧ y < q)) → 1 ≤ c → c ≤ 2 →
      (∑ R ∈ (Finset.Icc 2 H).filter (fun R => smoothPart y R = s ∧ q ∣ roughPart y R),
        aWeight c (roughPart y R)) ≤ C*(q : ℝ)⁻¹*(1+logB H)^2 := by
  obtain ⟨C,hC,hH⟩ := rough_harmonic h
  refine ⟨4*C,by positivity,?_⟩
  intro H q s y c hH0 hq hc hc'
  let I := (Finset.Icc 2 H).filter (fun R => smoothPart y R = s ∧ q ∣ roughPart y R)
  let f := fun R => roughPart y R / q
  have hR : ∀ R ∈ I, R ≠ 0 := by
    intro R hr
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    omega
  have hf : ∀ R ∈ I, q * f R = roughPart y R :=
    fun R hr => Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2.2
  have hfac : ∀ R ∈ I, s * (q * f R) = R := by
    intro R hr
    rw [hf R hr, ← (Finset.mem_filter.mp hr).2.1]
    exact Nat.mul_div_cancel' (smooth_dvd (hR R hr) y)
  have hd : ∀ R ∈ I, f R ∣ R := by
    intro R hr
    exact (dvd_mul_left (f R) q).trans ((dvd_mul_left _ s).trans (hfac R hr).dvd)
  have hinj : Set.InjOn f ↑I := by
    intro a ha b hb e
    exact (hfac a ha).symm.trans ((congrArg (fun x => s * (q * x)) e).trans (hfac b hb))
  have hsub : I.image f ⊆ Finset.Icc 1 H := by
    intro x hx
    obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp hx
    have hp := Nat.pos_of_ne_zero (hR R hr)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (hR R hr) (hd R hr)),
      (Nat.le_of_dvd hp (hd R hr)).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩
  calc
    _ ≤ 4*(q:ℝ)⁻¹ * ∑ n ∈ I.image f, aWeight 2 n := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_le_sum fun R hr => ?_
      rw [← hf R hr]
      exact aWeight_prime_mul (ne_zero_of_dvd_ne_zero (hR R hr) (hd R hr)) hq hc hc'
    _ ≤ 4*(q:ℝ)⁻¹ * (C * (1+logB H)^2) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hH H hH0)) (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by unfold aWeight; positivity)
    _ = _ := by ring

/-- Exactly the four remaining bounds after removing the two envelope implications,
the comparison with divMomentWeight and the fixed-smooth-part base envelope. -/
def ExceptionalMomentResidual : Prop :=
  ∀ j : ℕ, j = 1 ∨ j = 6 →
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧
  ∀ (B y : ℕ) (c : ℝ), 3 ≤ y → y ≤ B → 1 ≤ c → c ≤ 2 →
    let M := smoothPart y (witnessLevel B)
    840 ∣ M →
    kernelMass M j ≤ C*(1+logB y)^K ∧
    (∀ (I : Finset ℕ) (V : ℕ → Finset ℕ),
      I ⊆ Finset.Icc 2 B → (∀ R ∈ I, V R ⊆ witnessClasses R) →
      let g := fun R => aWeight c (roughPart y R)
      let X := fun R z => g R * ((V R).filter (fun w => w ≡ z [MOD smoothPart y R])).card
      let rhs := ∑ d ∈ M.divisors, kernel d *
        (∑ R ∈ I.filter (fun R => smoothPart y R ∣ d), g R * (V R).card)^j
      finiteAvg (fixedSquareClasses M y) (fun z => (∑ R ∈ I, X R z)^j) ≤ rhs) ∧
    (∀ H₀ ℓ : ℕ, 2 ≤ H₀ → H₀ ≤ B → (ℓ = 1 ∨ ℓ = 2) →
      (∑ R ∈ Finset.Icc 2 H₀, (divMomentWeight j R)^ℓ / R) ≤ C*(1+logB H₀)^K) ∧
    (∀ (S θ : ℝ), 1 ≤ S → 0 < θ → θ ≤ 1/2 → θ*logB y ≤ 1 →
      (∑ R ∈ (Finset.Icc 1 B).filter (fun R => S < smoothPart y R), (R : ℝ)⁻¹) ≤
        C*logB B*S^(-θ)*(1+logB y)^12)

private lemma logB_nn_of_pos {n : ℕ} (hn : 0 < n) : 0 ≤ logB n :=
  Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)

/-- Restore the full exceptional moment lemma from the four residual estimates. -/
theorem exceptional_moment_of_residual (h : RoughAffineMean) (hr : ExceptionalMomentResidual) :
    ExceptionalMoment := by
  obtain ⟨D,hD,hbase⟩ := exceptional_base_envelope h
  intro j hj
  have hj0 : 0 < j := by omega
  obtain ⟨C,K,hC,hrest⟩ := hr j hj
  refine ⟨C+D,K+2,by positivity,?_⟩
  intro B y c hy hyB hc hc' M hM
  obtain ⟨hker,havg,hdiv,htail⟩ := hrest B y c hy hyB hc hc' hM
  have hy0 := logB_nn_of_pos (show 0 < y by omega)
  have hB0 := logB_nn_of_pos (show 0 < B by omega)
  have hC' : C ≤ C+D := by linarith
  have hbnd : ∀ n : ℕ, 0 < n → C*(1+logB n)^K ≤ (C+D)*(1+logB n)^(K+2) := by
    intro n hn
    have h1 := logB_nn_of_pos hn
    exact mul_le_mul hC' (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
  refine ⟨hker.trans (hbnd y (by omega)),?_,?_,?_,?_⟩
  · intro H q s hH _ hq
    have hl := logB_nn_of_pos (show 0 < H by omega)
    refine (hbase H q s y c hH hq hc hc').trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
  · intro I V hI hV
    let g := fun R => aWeight c (roughPart y R)
    have hg : ∀ R ∈ I, 0 ≤ g R := by intro R _; unfold g aWeight; positivity
    refine ⟨havg I V hI hV,?_,?_,exceptional_jterm (y := y) hj0 hc hc' I V hI hV⟩
    · intro U _ hU
      exact exceptional_first_envelope I M j (smoothPart y) (fun R => g R * ((V R).card:ℝ))
        (fun r hr => mul_nonneg (hg r hr) (by positivity)) hU
    · intro V₀ hV₀ hv
      exact exceptional_second_envelope I M hj0 (smoothPart y) g (fun R => ((V R).card:ℝ))
        hg (fun r _ => by positivity) hV₀ hv
  · intro H ℓ hH hHB hℓ
    exact (hdiv H ℓ hH hHB hℓ).trans (hbnd H (by omega))
  · intro S θ hS hθ hθ' hθy
    refine (htail S θ hS hθ hθ' hθy).trans ?_
    gcongr

/-- No extra hypothesis is hidden in the four residual bounds: each is a direct
projection of the original statement, without changing its constants. -/
theorem exceptional_residual_of_moment (h : ExceptionalMoment) : ExceptionalMomentResidual := by
  intro j hj
  obtain ⟨C,K,hC,hrest⟩ := h j hj
  refine ⟨C,K,hC,?_⟩
  intro B y c hy hyB hc hc' M hM
  obtain ⟨hker,_,hfamily,hdiv,htail⟩ := hrest B y c hy hyB hc hc' hM
  exact ⟨hker, fun I V hI hV => (hfamily I V hI hV).1, hdiv, htail⟩

theorem exceptional_moment_iff_residual (h : RoughAffineMean) :
    ExceptionalMoment ↔ ExceptionalMomentResidual :=
  ⟨exceptional_residual_of_moment, exceptional_moment_of_residual h⟩
end
end QuarterBarrier.Manuscript

#print axioms QuarterBarrier.Manuscript.exceptional_first_envelope
#print axioms QuarterBarrier.Manuscript.exceptional_second_envelope
#print axioms QuarterBarrier.Manuscript.exceptional_jterm
#print axioms QuarterBarrier.Manuscript.exceptional_base_envelope
#print axioms QuarterBarrier.Manuscript.exceptional_moment_of_residual
#print axioms QuarterBarrier.Manuscript.exceptional_moment_iff_residual
