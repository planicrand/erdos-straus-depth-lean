import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Factorization
import QuarterBarrier.V06ExceptionalEnvelopes

/-! Divisor moments from finite convolution; no Euler product estimate is required. -/
open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable
private lemma wave_tau_extend {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : n.primeFactors ⊆ S) :
    tau n = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [tau, Nat.card_divisors hn]
  apply Finset.prod_subset hS
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
  simp [hp]

private lemma wave_tau_submul {s h : ℕ} (hs : s ≠ 0) (hh : h ≠ 0) :
    tau (s*h) ≤ tau s * tau h := by
  rw [tau, Nat.card_divisors (mul_ne_zero hs hh), Nat.primeFactors_mul hs hh,
      wave_tau_extend hs _ (Finset.subset_union_left (s₂ := h.primeFactors)),
      wave_tau_extend hh (s.primeFactors ∪ h.primeFactors) Finset.subset_union_right,
      ← Finset.prod_mul_distrib, Nat.factorization_mul hs hh]
  apply Finset.prod_le_prod
  intro p _
  simp only [Finsupp.add_apply]
  nlinarith


/-- Each Type II witness class is determined by its first two divisors of R+1. -/
theorem wave_witness_card (R : ℕ) : (witnessClasses R).card ≤ tau (R+1)^2 := by
  let D := (R+1).divisors
  let f := fun p : ℕ × ℕ => ((-(4 * (p.1:ℤ) * p.2 * p.1)) % R).toNat
  have hsub : witnessClasses R ⊆ (D ×ˢ D).image f := by
    intro x hx
    obtain ⟨hx, a, b, t, _, _, _, heq, hd⟩ := Finset.mem_filter.mp hx
    have ha : a ∈ D := Nat.mem_divisors.mpr ⟨by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _, Nat.succ_ne_zero _⟩
    have hb : b ∈ D := Nat.mem_divisors.mpr ⟨by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _, Nat.succ_ne_zero _⟩
    refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
    have heq' : (R:ℤ) + 1 = 4*(a:ℤ)*b*t := by exact_mod_cast heq
    have hm : -(4*(a:ℤ)*b*a) ≡ x [ZMOD R] := by
      apply Int.modEq_iff_dvd.mpr
      convert dvd_sub (dvd_mul_of_dvd_left hd (4*(a:ℤ)*b)) (dvd_mul_right (R:ℤ) (x:ℤ)) using 1
      linear_combination -(x:ℤ) * heq'.symm
    change ((-(4*(a:ℤ)*b*a)) % R).toNat = x
    have hx' := Finset.mem_range.mp hx
    rw [show -(4*(a:ℤ)*b*a) % R = (x:ℤ) % R from hm,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq
      (by rw [Finset.card_product, sq]; rfl))

/-- A divisor-closed box supports an exact convolution bound, including the boxes
`Icc 1 H` and `M.divisors`. -/
theorem wave_divisor_moments (I : Finset ℕ) (hI : ∀ n ∈ I, n ≠ 0)
    (hd : ∀ n ∈ I, n.divisors ⊆ I) (k : ℕ) :
    (∑ n ∈ I, (tau n : ℝ)^k / n) ≤ (∑ n ∈ I, (n : ℝ)⁻¹)^(2^k : ℕ) := by
  induction k with
  | zero => simp [one_div]
  | succ k ih =>
    let F := fun n => (tau n : ℝ)^k / n
    have hF : ∀ n, 0 ≤ F n := fun n => by unfold F; positivity
    have hpt : ∀ n ∈ I, (tau n : ℝ)^(k+1)/n ≤ ∑ d ∈ n.divisors, F d * F (n/d) := by
      intro n hn
      calc
        _ = ∑ _d ∈ n.divisors, F n := by
          rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
          unfold F tau
          rw [mul_div_assoc]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun d hdn => ?_
          have hdv := Nat.dvd_of_mem_divisors hdn
          have hd0 := ne_zero_of_dvd_ne_zero (hI n hn) hdv
          have hn0 := ne_zero_of_dvd_ne_zero (hI n hn) (Nat.div_dvd_of_dvd hdv)
          have hτ := wave_tau_submul hd0 hn0
          rw [Nat.mul_div_cancel' hdv] at hτ
          unfold F
          rw [div_mul_div_comm, ← mul_pow, ← Nat.cast_mul d (n/d), Nat.mul_div_cancel' hdv]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast hτ) _) (by positivity)
    have hsum (d : ℕ) :
        (∑ n ∈ I.filter (fun n => d ∈ n.divisors), F (n/d)) ≤ ∑ n ∈ I, F n := by
      let T := I.filter (fun n => d ∈ n.divisors)
      have heq : ∀ n ∈ T, d*(n/d) = n :=
        fun n hn => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).2)
      have hinj : Set.InjOn (fun n => n / d) ↑T := by
        intro a ha b hb e
        exact (heq a ha).symm.trans ((congrArg (d * ·) e).trans (heq b hb))
      have hsub : T.image (fun n => n / d) ⊆ I := by
        intro z hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hn',hdiv⟩ := Finset.mem_filter.mp hn
        exact hd n hn' (Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hdiv), hI n hn'⟩)
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hF n)
    calc
      _ ≤ ∑ n ∈ I, ∑ d ∈ n.divisors, F d * F (n/d) := Finset.sum_le_sum hpt
      _ = ∑ d ∈ I, F d * ∑ n ∈ I.filter (fun n => d ∈ n.divisors), F (n/d) := by
        simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
        rw [Finset.sum_comm (s := I) (t := I)]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hd n hn)]
      _ ≤ (∑ n ∈ I, F n)^2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hsum d) (hF d)
      _ ≤ _ := by
        rw [pow_succ (2:ℕ), pow_mul]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hF n) ih _

private lemma wave_harmonic (H : ℕ) : ∑ n ∈ Finset.Icc 1 H, (n:ℝ)⁻¹ ≤ 1+logB H := by
  simpa [harmonic_eq_sum_Icc, logB] using harmonic_le_one_add_log H

private lemma wave_tau_pos {n : ℕ} (hn : n ≠ 0) : (1:ℝ) ≤ tau n := by
  exact_mod_cast (show 1 ≤ tau n from Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn⟩)

private lemma wave_product_sq (a b : ℝ) (k : ℕ) : a^k * b^k ≤ a^(2*k) + b^(2*k) := by
  rw [mul_comm 2 k, pow_mul, pow_mul]
  nlinarith [sq_nonneg (a^k-b^k)]

set_option maxHeartbeats 280000 in
/-- The exceptional shifted divisor estimate for every j and both ℓ, with no hypothesis. -/
theorem wave_divMoment (j : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ H ℓ : ℕ, 2 ≤ H → (ℓ = 1 ∨ ℓ = 2) →
      (∑ R ∈ Finset.Icc 2 H, (divMomentWeight j R)^ℓ / R) ≤ C*(1+logB H)^K := by
  let k := 4*(j+5)
  let K := 2^(2*k)
  refine ⟨3*2^K,K,by positivity,?_⟩
  intro H ℓ hH hℓ
  let J := Finset.Icc 1 (H+1)
  let I := Finset.Icc 2 H
  let f := fun n => (tau n : ℝ)^(2*k) / n
  have hf : ∀ n, 0 ≤ f n := fun n => by unfold f; positivity
  have hJ : ∀ n ∈ J, n ≠ 0 := by
    intro n hn
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hdiv : ∀ n ∈ J, n.divisors ⊆ J := by
    intro n hn m hm
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hJ n hn)) (Nat.dvd_of_mem_divisors hm)).trans
        (Finset.mem_Icc.mp hn).2⟩
  have hlog : 1+logB (H+1) ≤ 2*(1+logB H) := by
    have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega) : (1:ℝ) ≤ H)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h := Real.log_le_log (by positivity : (0:ℝ) < ((H+1:ℕ):ℝ))
      (show ((H+1:ℕ):ℝ) ≤ 2*H by exact_mod_cast (show H+1 ≤ 2*H by omega))
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    unfold logB
    linarith
  have htotal : (∑ n ∈ J, f n) ≤ 2^K * (1+logB H)^K := by
    rw [← mul_pow]
    exact (wave_divisor_moments J hJ hdiv (2*k)).trans
      (pow_le_pow_left₀ (by positivity) ((wave_harmonic _).trans hlog) _)
  have hI : I ⊆ J := by
    intro R hR
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hR
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hshift : I.image Nat.succ ⊆ J := by
    intro n hn
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hn
    have := (Finset.mem_Icc.mp hR).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpt : ∀ R ∈ I, (divMomentWeight j R)^ℓ / R ≤ f R + 2*f (R+1) := by
    intro R hR
    have hR0 := hJ R (hI hR)
    have hR' := (Finset.mem_Icc.mp hR).1
    have ha : (tau R : ℝ)^((j+5)*ℓ) ≤ (tau R : ℝ)^k :=
      pow_le_pow_right₀ (wave_tau_pos hR0) (by unfold k; rcases hℓ with rfl|rfl <;> omega)
    have hb : ((witnessClasses R).card : ℝ)^(j*ℓ) ≤ (tau (R+1) : ℝ)^k := by
      refine (pow_le_pow_left₀ (by positivity)
        (show ((witnessClasses R).card : ℝ) ≤ (tau (R+1):ℝ)^2 by
          exact_mod_cast wave_witness_card R) (j*ℓ)).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (wave_tau_pos (Nat.succ_ne_zero _))
        (by unfold k; rcases hℓ with rfl|rfl <;> omega)
    have hp : (divMomentWeight j R)^ℓ ≤ (tau R:ℝ)^(2*k) + (tau (R+1):ℝ)^(2*k) := by
      rw [divMomentWeight, mul_pow, ← pow_mul, ← pow_mul]
      refine (mul_le_mul ha hb (by positivity) (by positivity)).trans ?_
      exact wave_product_sq _ _ k
    refine (div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ R)).trans ?_
    rw [add_div]
    apply add_le_add le_rfl
    unfold f
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc (2:ℝ), mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show R+1 ≤ 2*R by omega)) (by positivity)
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsum1 := (Finset.sum_le_sum_of_subset_of_nonneg hI (fun n _ _ => hf n)).trans htotal
  have hsum2 := (Finset.sum_le_sum_of_subset_of_nonneg hshift (fun n _ _ => hf n)).trans htotal
  rw [Finset.sum_image (fun a _ b _ hab => Nat.succ.inj hab)] at hsum2
  refine hsum.trans ?_
  convert add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0:ℝ) ≤ 2)) using 1
  ring

#print axioms wave_divMoment

private lemma wave_prime_log {y : ℕ} (hy : 3 ≤ y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ y) :
    (∑ p ∈ P, Real.log p / p) ≤ 2*logB y := by
  have hy0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hsub : P ⊆ y.factorial.primeFactors := by
    intro p hp
    have h := hP p hp
    exact Nat.mem_primeFactors.mpr ⟨h.1, Nat.dvd_factorial h.1.pos h.2, y.factorial_ne_zero⟩
  apply le_of_mul_le_mul_left _ hy0
  calc
    _ ≤ 2 * ∑ p ∈ P, (y.factorial.factorization p:ℝ) * Real.log p := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp',hpy⟩ := hP p hp
      have hd : y/p ≤ y.factorial.factorization p := by
        rw [Nat.factorization_factorial hp' (show Nat.log p y < Nat.log p y + 2 by omega)]
        simpa using (Finset.single_le_sum (f := fun i => y/p^i)
          (s := Finset.Ico 1 (Nat.log p y + 2)) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Finset.Ico 1 (Nat.log p y + 2) by simp))
      have ht : y ≤ 2 * y.factorial.factorization p * p := by
        have h1 : 1 ≤ y/p := (Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa)
        have h2 := Nat.mod_lt y hp'.pos
        have h3 := Nat.mod_add_div y p
        nlinarith
      have hdiv : (y:ℝ) / p ≤ 2 * y.factorial.factorization p :=
        (div_le_iff₀ (by exact_mod_cast hp'.pos)).mpr (by exact_mod_cast ht)
      have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.pos)
      convert mul_le_mul_of_nonneg_right hdiv hl using 1 <;> ring
    _ ≤ 2 * Real.log y.factorial := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))
    _ ≤ _ := by
      have h := Real.log_le_log
        (show (0:ℝ) < y.factorial by exact_mod_cast Nat.factorial_pos y)
        (show (y.factorial:ℝ) ≤ (y:ℝ)^y by exact_mod_cast Nat.factorial_le_pow y)
      rw [Real.log_pow] at h
      unfold logB
      linarith

private lemma wave_smooth_support (y N : ℕ) :
    ∀ p ∈ (smoothPart y N).primeFactors, p.Prime ∧ p ≤ y := by
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  refine ⟨h, ?_⟩
  obtain ⟨q,hq,hd⟩ := (h.prime.dvd_finsetProd_iff (fun q => q^N.factorization q)).mp
    (Nat.dvd_of_mem_primeFactors hp)
  have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have heq := (Nat.prime_dvd_prime_iff_eq h hq').mp (h.dvd_of_dvd_pow hd)
  exact heq.symm ▸ (Finset.mem_filter.mp hq).2

/-- Valuation peeling: the tilted expected exponent of p admits a geometric bound. -/
private lemma wave_peel {M p : ℕ} (hp : p.Prime) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hmul : ∀ a b, w (a*b) = w a * w b)
    (h₁ : w p ≤ 3/4) (h₂ : w p ≤ 3/p) :
    (∑ n ∈ M.divisors, (n.factorization p:ℝ) * w n)
      ≤ (12/p) * ∑ n ∈ M.divisors, w n := by
  let J := M.divisors.filter (fun n => p ∣ n)
  let A := ∑ n ∈ M.divisors, (n.factorization p:ℝ) * w n
  let S := ∑ n ∈ M.divisors, w n
  have hs : 0 ≤ S := Finset.sum_nonneg fun n _ => hw n
  have ha : 0 ≤ A := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hw n)
  have heq : ∀ n ∈ J, p*(n/p) = n :=
    fun n hn => Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n => n/p) ↑J := by
    intro a ha b hb e
    exact (heq a ha).symm.trans ((congrArg (p * ·) e).trans (heq b hb))
  have hsub : J.image (fun n => n/p) ⊆ M.divisors := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hn',hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnM,hM⟩ := Nat.mem_divisors.mp hn'
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hdiv).trans hnM, hM⟩
  let F := fun n => (n.factorization p : ℝ) * w n + w n
  have hstep : A ≤ w p * (A + S) := by
    calc
      _ = ∑ n ∈ J, (n.factorization p:ℝ) * w n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hnot
        have hd : ¬ p ∣ n := fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hd]
      _ = w p * ∑ k ∈ J.image (fun n => n/p), F k := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hn).1).ne'
        have hn' := ne_zero_of_dvd_ne_zero hn0
          (Nat.div_dvd_of_dvd (Finset.mem_filter.mp hn).2)
        have hh := Nat.factorization_mul hp.ne_zero hn'
        have hw' := hmul p (n/p)
        rw [heq n hn] at hh hw'
        unfold F
        rw [hh, Finsupp.add_apply, hp.factorization_self, Nat.cast_add, Nat.cast_one,hw']
        ring
      _ ≤ _ := by
        unfold A S
        rw [← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => add_nonneg (mul_nonneg (by positivity) (hw n)) (hw n))) (hw p)
  change A ≤ 12/(p:ℝ) * S
  rw [show (12:ℝ)/p = 4*(3/p) by ring]
  linarith [mul_le_mul_of_nonneg_right h₁ ha, mul_le_mul_of_nonneg_right h₂ hs]

private def wave_w (θ : ℝ) (n : ℕ) := (n:ℝ)^θ / n

private lemma wave_w_small {y p : ℕ} (hp : p.Prime) (hpy : p ≤ y)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (hy : θ * logB y ≤ 1) :
    wave_w θ p ≤ 3/4 ∧ wave_w θ p ≤ 3/p := by
  have hpp : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hpp' : 0 < (p:ℝ) := by linarith
  unfold wave_w
  constructor
  · rw [div_le_iff₀ hpp']
    have hsq : ((p:ℝ)^θ)^2 ≤ p := by
      rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat]
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p)
        (show θ*2 ≤ 1 by linarith)
    nlinarith
  · apply div_le_div_of_nonneg_right _ hpp'.le
    rw [Real.rpow_def_of_pos hpp']
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hpp' (by exact_mod_cast hpy)) hθ).trans hy

private lemma wave_w_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ wave_w θ n := by
  unfold wave_w; positivity

private lemma wave_log_moment {y M : ℕ} (hy : 3 ≤ y)
    (hP : ∀ p ∈ M.primeFactors, p.Prime ∧ p ≤ y)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (hθy : θ * logB y ≤ 1) :
    (∑ n ∈ M.divisors, Real.log n * wave_w θ n)
      ≤ 24 * logB y * ∑ n ∈ M.divisors, wave_w θ n := by
  let w := wave_w θ
  let S := ∑ n ∈ M.divisors, w n
  have hs : 0 ≤ S := Finset.sum_nonneg fun n _ => wave_w_nonneg θ n
  have hmul (a b : ℕ) : w (a*b) = w a * w b := by
    unfold w wave_w
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]
  have hlog (n : ℕ) (hn : n ∈ M.divisors) :
      Real.log n = ∑ p ∈ M.primeFactors, (n.factorization p:ℝ)*Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    obtain ⟨hd,hM⟩ := Nat.mem_divisors.mp hn
    apply Finset.sum_subset (Nat.primeFactors_mono hd hM)
    intro p _ hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    simp [hp]
  calc
    _ = ∑ p ∈ M.primeFactors, Real.log p *
        ∑ n ∈ M.divisors, (n.factorization p:ℝ) * w n := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hlog n hn, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p _ => by unfold w; ring)
    _ ≤ ∑ p ∈ M.primeFactors, Real.log p * (12/p * S) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpp,hpy⟩ := hP p hp
      obtain ⟨h₁,h₂⟩ := wave_w_small hpp hpy hθ hθ' hθy
      exact mul_le_mul_of_nonneg_left (wave_peel hpp (wave_w θ) (wave_w_nonneg θ)
        hmul h₁ h₂) (Real.log_nonneg (by exact_mod_cast hpp.pos))
    _ = 12 * S * ∑ p ∈ M.primeFactors, Real.log p / p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left (wave_prime_log hy _ hP)
        (by positivity : 0 ≤ 12 * S) using 1
      unfold S w; ring

/-- A uniform, tilted Mertens bound by log moment and harmonic truncation. -/
theorem wave_smooth_harmonic {y M : ℕ} (hy : 3 ≤ y)
    (hP : ∀ p ∈ M.primeFactors, p.Prime ∧ p ≤ y)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (hθy : θ * logB y ≤ 1) :
    (∑ n ∈ M.divisors, (n:ℝ)^θ / n) ≤ 96 * Real.exp 48 * (1 + logB y) := by
  let I := M.divisors.filter (fun n => n ≤ y^48)
  have hy1 : (1:ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hl : 0 < logB y := Real.log_pos hy1
  have he (n : ℕ) (hn : n ∈ I) : wave_w θ n ≤ Real.exp 48 * (n:ℝ)⁻¹ := by
    obtain ⟨hn',hle⟩ := Finset.mem_filter.mp hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_mem_divisors hn'
    have h := Real.log_le_log hn0 (by exact_mod_cast hle : (n:ℝ) ≤ (y:ℝ)^48)
    rw [Real.log_pow] at h
    unfold wave_w
    rw [div_eq_mul_inv, Real.rpow_def_of_pos hn0]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right h hθ
    unfold logB at hθy
    norm_num at hm
    linarith
  have hi : ∑ n ∈ I, wave_w θ n ≤ 48 * Real.exp 48 * (1 + logB y) := by
    have hsub : I ⊆ Finset.Icc 1 (y^48) := fun n hn =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hn).1,
        (Finset.mem_filter.mp hn).2⟩
    have hu := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => by positivity : ∀ n ∈ Finset.Icc 1 (y^48), n ∉ I → 0 ≤ (n:ℝ)⁻¹)).trans
        (wave_harmonic _)
    have hlog : logB (y^48) = 48 * logB y := by
      unfold logB; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hh := Finset.sum_le_sum he
    rw [← Finset.mul_sum] at hh
    rw [hlog] at hu
    refine hh.trans ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_)
    linarith [Real.exp_pos 48]
  let S := ∑ n ∈ M.divisors, wave_w θ n
  have htail : 48 * logB y * S ≤
      48 * logB y * (∑ n ∈ I, wave_w θ n) + 24 * logB y * S := by
    refine le_trans ?_ (add_le_add le_rfl (wave_log_moment hy hP hθ hθ' hθy))
    unfold S I
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 := Nat.pos_of_mem_divisors hn
    split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg (by exact_mod_cast hn0))
        (wave_w_nonneg θ n))
    rw [zero_add]
    have hle : (y:ℝ)^48 ≤ n := by exact_mod_cast (le_of_not_ge h)
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog
    norm_num at hlog
    exact mul_le_mul_of_nonneg_right hlog (wave_w_nonneg θ n)
  change S ≤ _
  apply le_of_mul_le_mul_left _ hl
  linarith [mul_le_mul_of_nonneg_left hi hl.le]
private lemma wave_twoOmega_tau {n : ℕ} (hn : n ≠ 0) : (2 : ℕ)^omega n ≤ tau n := by
  rw [tau, Nat.card_divisors hn, omega, ← Finset.prod_const]
  apply Finset.prod_le_prod 
  intro p hp
  have h : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  omega

private lemma wave_totient_omega (n : ℕ) : n ≤ 2^omega n * n.totient := by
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


private lemma wave_kernel_le {d : ℕ} (hd : d ≠ 0) :
    kernel d ≤ 840 * (tau d:ℝ)^2/d := by
  have ht : (2:ℝ)^omega d ≤ tau d := by exact_mod_cast wave_twoOmega_tau hd
  have hφ : (d:ℝ) ≤ (2:ℝ)^omega d * d.totient := by exact_mod_cast wave_totient_omega d
  have hφ' : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)
  rw [kernel, div_le_div_iff₀ hφ' (by positivity)]
  refine (mul_le_mul_of_nonneg_left hφ (by positivity : (0:ℝ) ≤ 840*2^omega d)).trans ?_
  rw [← mul_assoc, mul_assoc (840:ℝ), ← sq]
  gcongr

/-- The divisor-kernel mass hypothesis with uniform constants, unconditionally. -/
theorem wave_kernel_mass (j : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (y N : ℕ), 3 ≤ y →
      kernelMass (smoothPart y N) j ≤ C*(1+logB y)^K := by
  let K := 2^(2+j)
  refine ⟨840 * (96 * Real.exp 48)^K,K,by positivity,?_⟩
  intro y N hy
  let M := smoothPart y N
  have hs : (∑ n ∈ M.divisors, (n:ℝ)⁻¹) ≤ 96 * Real.exp 48 * (1+logB y) := by
    simpa [one_div, M] using wave_smooth_harmonic hy (wave_smooth_support y N)
      (le_refl (0:ℝ)) (by norm_num) (by norm_num)
  have hdiv := wave_divisor_moments M.divisors
    (fun _ hn => (Nat.pos_of_mem_divisors hn).ne')
    (fun _ hn => Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hn).2
      (Nat.dvd_of_mem_divisors hn)) (2+j)
  calc
    _ ≤ 840 * (∑ n ∈ M.divisors, (tau n:ℝ)^(2+j)/n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      refine (mul_le_mul_of_nonneg_right (wave_kernel_le
        (Nat.pos_of_mem_divisors hd).ne') (by positivity : 0 ≤ (tau d:ℝ)^j)).trans_eq ?_
      rw [pow_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (840:ℝ), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (hdiv.trans (pow_le_pow_left₀ (by positivity) hs K)) (by norm_num)

#print axioms wave_kernel_mass

private lemma wave_smooth_div {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hd : n ∣ m) (y : ℕ) :
    smoothPart y n ∣ smoothPart y m := by
  have hmono := (Nat.factorization_le_iff_dvd hn hm).mpr hd
  unfold smoothPart
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset_filter (fun p => p ≤ y) (Nat.primeFactors_mono hd hm)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p (hmono p)

private lemma wave_smooth_self {n : ℕ} (hn : n ≠ 0) (y : ℕ) : smoothPart y n ∣ n := by
  have h : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset (fun p => p ≤ y) n.primeFactors)).trans h.dvd

/-- Uniform exceptional Rankin bound with a single logarithm of y. -/
theorem wave_rankin {B y : ℕ} (hy : 3 ≤ y) (hB : y ≤ B)
    {S θ : ℝ} (hS : 1 ≤ S) (hθ : 0 < θ)
    (hθ' : θ ≤ 1/2) (hθy : θ * logB y ≤ 1) :
    (∑ R ∈ (Finset.Icc 1 B).filter (fun R => S < smoothPart y R), (R : ℝ)⁻¹) ≤
        (192 * Real.exp 48) * logB B * S^(-θ) * (1+logB y) := by
  let I := (Finset.Icc 1 B).filter (fun R => S < smoothPart y R)
  let M := smoothPart y (witnessLevel B)
  have hM : M ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne (witnessLevel B))
    (wave_smooth_self (NeZero.ne (witnessLevel B)) y)
  have hR (R : ℕ) (hr : R ∈ I) : R ≠ 0 := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    omega
  have hmap : ∀ R ∈ I, smoothPart y R ∈ M.divisors := by
    intro R hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact Nat.mem_divisors.mpr ⟨wave_smooth_div (hR R hr) (NeZero.ne _)
      (witness_dvd_level h₁ h₂) y,hM⟩
  have hlog : 1 ≤ logB B := by
    unfold logB
    rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (show 0 < B by omega) : (0 : ℝ) < B)]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ B by omega))
  have hfiber : ∀ s ∈ M.divisors,
      (∑ R ∈ I.filter (fun R => smoothPart y R = s), (R : ℝ)⁻¹)
        ≤ 2 * logB B * S^(-θ) * ((s:ℝ)^θ / s) := by
    intro s hs
    let J := I.filter (fun R => smoothPart y R = s)
    have heq : ∀ R ∈ J, s*(R/s) = R := by
      intro R hr
      obtain ⟨hr',he⟩ := Finset.mem_filter.mp hr
      exact Nat.mul_div_cancel' (he ▸ wave_smooth_self (hR R hr') y)
    have hinj : Set.InjOn (fun R => R/s) ↑J := by
      intro a ha b hb e
      exact (heq a ha).symm.trans ((congrArg (s * ·) e).trans (heq b hb))
    have hsub : J.image (fun R => R/s) ⊆ Finset.Icc 1 B := by
      intro x hx
      obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp hx
      have hn := hR R (Finset.mem_filter.mp hr).1
      have hd : R/s ∣ R := (dvd_mul_left _ s).trans (heq R hr).dvd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hd),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).2⟩
    have hnn : 0 < logB B := by linarith
    calc
      _ ≤ (S^(-θ) * ((s:ℝ)^θ / s)) *
          ∑ n ∈ J.image (fun R => R/s), (n:ℝ)⁻¹ := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_le_sum fun R hr => ?_
        obtain ⟨hr',he⟩ := Finset.mem_filter.mp hr
        have hlt := (Finset.mem_filter.mp hr').2
        rw [he] at hlt
        have hp : 1 ≤ S^(-θ) * (s:ℝ)^θ := by
          rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hlt.le hθ.le
        rw [← mul_div_assoc, div_eq_mul_inv, mul_assoc, ← mul_inv, ← Nat.cast_mul, heq R hr]
        exact le_mul_of_one_le_left (by positivity) hp
      _ ≤ (S^(-θ) * ((s:ℝ)^θ / s)) * (2 * logB B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans
          ((wave_harmonic B).trans (by linarith))
      _ = _ := by ring
  have hsm := wave_smooth_harmonic hy (wave_smooth_support y (witnessLevel B))
    hθ.le hθ' hθy
  change (∑ R ∈ I, (R:ℝ)⁻¹) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun n => (n:ℝ)⁻¹)]
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [← Finset.mul_sum]
  have hb : 0 < logB B := by linarith
  exact (mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ 2 * logB B * S^(-θ))).trans_eq
    (by ring)

#print axioms wave_rankin
#print axioms wave_witness_card
#print axioms wave_divisor_moments
#print axioms wave_smooth_harmonic

/-- The only remaining estimate in the exceptional moment lemma after the affine input. -/
def ExceptionalCRTKernel : Prop :=
  ∀ j : ℕ, j = 1 ∨ j = 6 →
  ∀ (B y : ℕ) (c : ℝ), 3 ≤ y → y ≤ B → 1 ≤ c → c ≤ 2 →
    let M := smoothPart y (witnessLevel B)
    840 ∣ M →
    (∀ (I : Finset ℕ) (V : ℕ → Finset ℕ),
      I ⊆ Finset.Icc 2 B → (∀ R ∈ I, V R ⊆ witnessClasses R) →
      let g := fun R => aWeight c (roughPart y R)
      let X := fun R z => g R * ((V R).filter (fun w => w ≡ z [MOD smoothPart y R])).card
      let rhs := ∑ d ∈ M.divisors, kernel d *
        (∑ R ∈ I.filter (fun R => smoothPart y R ∣ d), g R * (V R).card)^j
      finiteAvg (fixedSquareClasses M y) (fun z => (∑ R ∈ I, X R z)^j) ≤ rhs)

theorem exceptional_residual_iff_CRT :
    ExceptionalMomentResidual ↔ ExceptionalCRTKernel := by
  constructor
  · intro h j hj
    obtain ⟨_,_,_,hrest⟩ := h j hj
    intro B y c hy hyB hc hc' M hM
    exact (hrest B y c hy hyB hc hc' hM).2.1
  intro h j hj
  obtain ⟨C,K,hC,hk⟩ := wave_kernel_mass j
  obtain ⟨D,L,hD,hd⟩ := wave_divMoment j
  let A := C + D + 192 * Real.exp 48
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,K+L,ha,?_⟩
  intro B y c hy hyB hc hc' M hM
  have hy0 : 0 ≤ logB y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hB0 : 0 ≤ logB B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  refine ⟨(hk y (witnessLevel B) hy).trans ?_,h j hj B y c hy hyB hc hc' hM,?_,?_⟩
  · exact mul_le_mul (by unfold A; linarith [Real.exp_pos 48])
      (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) ha.le
  · intro H ℓ hH _ hℓ
    have hl : 0 ≤ logB H := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
    exact (hd H ℓ hH hℓ).trans (mul_le_mul (by unfold A; linarith [Real.exp_pos 48])
      (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) ha.le)
  · intro S θ hS hθ hθ' hθy
    have h1 : 192 * Real.exp 48 ≤ A := by unfold A; linarith
    have h2 : 1+logB y ≤ (1+logB y)^12 := le_self_pow₀ (by linarith) (by decide)
    refine (wave_rankin hy hyB hS hθ hθ' hθy).trans ?_
    gcongr

theorem wave_exceptional_iff_CRT (h : RoughAffineMean) :
    ExceptionalMoment ↔ ExceptionalCRTKernel :=
  (exceptional_moment_iff_residual h).trans exceptional_residual_iff_CRT

#print axioms exceptional_residual_iff_CRT
#print axioms wave_exceptional_iff_CRT
end
end QuarterBarrier.Manuscript
