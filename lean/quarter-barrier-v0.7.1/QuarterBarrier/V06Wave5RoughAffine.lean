import QuarterBarrier.V06Wave5Extract

/-! An elementary finite sieve with an error controlled by a fractional power
of the interval length. We stop the inclusion-exclusion tree when d*y ≥ U. -/
open Finset Real
namespace QuarterBarrier.Manuscript.RoughAffine
noncomputable section
attribute [local instance] Classical.propDecidable

def hit (A D U d : ℕ) (P : Finset ℕ) : ℝ :=
  ((range U).filter fun v => d ∣ A*v+D ∧ ∀ p ∈ P, ¬p ∣ A*v+D).card

def sieve (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-(p:ℝ)⁻¹)

private lemma make_root {d A : ℕ} (hd : 0 < d) (ha : d.Coprime A) (D : ℕ) :
    ∃ b : ℕ, b < d ∧ d ∣ A*b+D := by
  obtain ⟨m,n,e⟩ := ha.isCoprime
  let t := -n * (D:ℤ)
  have hi : 0 < (d:ℤ) := by exact_mod_cast hd
  have hn := Int.emod_nonneg t hi.ne'
  have hl := Int.emod_lt_of_pos t hi
  refine ⟨(t%d).toNat, by omega, ?_⟩
  have hh : (d:ℤ) ∣ A * ((t%d).toNat:ℤ) + D := by
    refine ⟨m*D - A*(t/d), ?_⟩
    rw [Int.toNat_of_nonneg hn, show t % d = t - d * (t/d) by
      linarith [Int.emod_add_mul_ediv t d]]
    unfold t
    linear_combination - (D:ℤ) * e
  exact_mod_cast hh

theorem affine_count {d A : ℕ} (hd : 0 < d) (ha : d.Coprime A) (D U : ℕ) :
    |hit A D U d ∅ - (U:ℝ)/d| ≤ 1 := by
  let S := (range U).filter fun v => d ∣ A*v+D ∧ ∀ p ∈ (∅ : Finset ℕ), ¬p ∣ A*v+D
  obtain ⟨b,hb,hdv⟩ := make_root hd ha D
  have low : U/d ≤ S.card := by
    rw [← card_range (U/d)]
    apply card_le_card_of_injOn (fun j => b+d*j)
    · intro j hj
      have hj' := mem_range.mp hj
      have hu := Nat.mul_div_le U d
      have ht := Nat.mul_le_mul_left d (show j+1 ≤ U/d by omega)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by dsimp; nlinarith), ?_, by simp⟩
      dsimp
      rw [show A*(b+d*j)+D = (A*b+D)+d*(A*j) by ring]
      exact dvd_add hdv (dvd_mul_right _ _)
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have up : S.card ≤ U/d+1 := by
    rw [← card_range (U/d+1)]
    apply card_le_card_of_injOn (fun v => v/d)
    · exact fun v hv => mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hv).1).le))
    intro i hi j hj h
    have h₁ := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2.1
    have h₂ := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2.1
    exact Nat.ext_div_modEq h (Nat.ModEq.cancel_left_of_coprime ha
      (Nat.ModEq.add_right_cancel' D (h₁.trans h₂.symm)))
  change |(S.card:ℝ) - _| ≤ _
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  have ht : (U:ℝ)/d < ↑(U/d)+1 := by
    rw [div_lt_iff₀ hr]
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hd
  have hh := (Nat.cast_div_le (α:=ℝ) (m:=U) (n:=d))
  have h₁ : ((U/d:ℕ):ℝ) ≤ S.card := by exact_mod_cast low
  have h₂ : (S.card:ℝ) ≤ ↑(U/d)+1 := by exact_mod_cast up
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hit_step {d p : ℕ} (h : d.Coprime p) (A D U : ℕ) (P : Finset ℕ) :
    hit A D U d (insert p P) = hit A D U d P - hit A D U (d*p) P := by
  let S := (range U).filter fun v => d ∣ A*v+D ∧ ∀ q ∈ P, ¬q ∣ A*v+D
  have he := card_filter_add_card_filter_not (s:=S) (fun v => p ∣ A*v+D)
  have ht (v : ℕ) : d*p ∣ A*v+D ↔ d ∣ A*v+D ∧ p ∣ A*v+D :=
    ⟨fun h' => ⟨dvd_of_mul_right_dvd h',dvd_of_mul_left_dvd h'⟩,
      fun h' => h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
  rw [eq_sub_iff_add_eq,add_comm]
  unfold hit
  rw [← Nat.cast_add]
  apply congrArg Nat.cast
  unfold S at he
  simpa only [Finset.filter_filter,Finset.forall_mem_insert, ht, and_assoc, and_left_comm,
    and_comm] using he

def loss (y : ℕ) (x : ℝ) := 2*x*exp (1 - log x / log y)
def excess (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1+3/(p:ℝ))

private lemma loss_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℕ) : 0 ≤ loss y x := by
  unfold loss; positivity

private lemma loss_step {y p : ℕ} {x : ℝ} (hx : 0 < x) (hy : 3 ≤ y)
    (hp : p.Prime) (hpy : p ≤ y) :
    loss y (x/p) ≤ loss y x * (3/(p:ℝ)) := by
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl := log_pos (show (1:ℝ) < y by exact_mod_cast (by omega : 1 < y))
  have ht : log p / log y ≤ 1 :=
    (div_le_one hl).mpr (log_le_log h0 (by exact_mod_cast hpy))
  unfold loss
  rw [log_div hx.ne' h0.ne',sub_div,show 1-(log x/log y-log p/log y)=1-log x/log y +log p/log y by ring,exp_add]
  have h := (exp_le_exp.mpr ht).trans (by linarith [exp_one_lt_d9] : exp 1 ≤ 3)
  convert mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 2*(x/p)*exp (1-log x/log y)) using 1 <;> ring

private lemma sieve_range (P : Finset ℕ) (hh : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ sieve P ∧ sieve P ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ P) : 0 ≤ 1-(p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hh p hp).pos))
  exact ⟨prod_nonneg h,prod_le_one₀ h (fun p _ => sub_le_self _ (by positivity))⟩

set_option maxHeartbeats 600000 in
private lemma sieve_error {A D U y d : ℕ} (P : Finset ℕ) (hy : 3 ≤ y)
    (hd : 0 < d) (hu : d ≤ U) (ha : d.Coprime A)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ y ∧ ¬ p ∣ A ∧ ¬ p ∣ d) :
    |hit A D U d P - (U:ℝ)/d * sieve P| ≤ loss y (U/d) * excess P := by
  induction P using Finset.induction_on generalizing d with
  | @insert p P hn ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp p (mem_insert_self ..)
    have hp' := fun q h => hp q (mem_insert_of_mem h)
    have hu0 := hd.trans_le hu
    have hx : (0:ℝ) < (U:ℝ)/d := by positivity
    have hh : 1 ≤ (U:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hu)
    by_cases hb : d*y ≤ U
    · have hq : d*p ≤ U := (Nat.mul_le_mul_left d h₂).trans hb
      have hs (q : ℕ) (hq' : q ∈ P) :
          Nat.Prime q ∧ q ≤ y ∧ ¬ q ∣ A ∧ ¬ q ∣ d*p := by
        obtain ⟨h₅,h₆,h₇,h₈⟩ := hp' q hq'
        refine ⟨h₅,h₆,h₇, ?_⟩
        exact fun h => hn ((Nat.dvd_prime h₁).mp ((h₅.dvd_mul.mp h).resolve_left h₈) |>.resolve_left h₅.ne_one ▸ hq')
      have hI := ih hd hu ha hp'
      have hJ := ih (Nat.mul_pos hd h₁.pos) hq
        (Nat.coprime_mul_iff_left.mpr ⟨ha,h₁.coprime_iff_not_dvd.mpr h₃⟩) hs
      have ht := loss_step hx hy h₁ h₂
      have he : 0 ≤ excess P := prod_nonneg fun i _ => by positivity
      rw [Nat.cast_mul,div_mul_eq_div_div] at hJ
      have hJ' := hJ.trans (mul_le_mul_of_nonneg_right ht he)
      rw [hit_step (h₁.coprime_iff_not_dvd.mpr h₄).symm, sieve, prod_insert hn,
        excess,prod_insert hn]
      convert (abs_sub _ _).trans (add_le_add hI hJ') using 1
      · congr 1; unfold sieve; ring
      · unfold excess; ring
    · have hxy : (U:ℝ)/d ≤ y :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact_mod_cast le_of_not_ge hb)
      have hl := log_pos (show (1:ℝ) < y by exact_mod_cast (by omega : 1 < y))
      have he : 1 ≤ exp (1 - log ((U:ℝ)/d) / log y) := one_le_exp_iff.mpr
        (sub_nonneg.mpr ((div_le_one hl).mpr (log_le_log hx hxy)))
      have ht : 1 ≤ excess (insert p P) := one_le_prod₀
        (by intro q hq; exact le_add_of_nonneg_right (by positivity))
      have hloss : 2*((U:ℝ)/d) ≤ loss y (U/d) * excess (insert p P) :=
        (le_mul_of_one_le_right (by positivity) he).trans
          (le_mul_of_one_le_right (loss_nonneg hx.le y) ht)
      have hb' : hit A D U d (insert p P) ≤ hit A D U d ∅ := by
        unfold hit; apply Nat.cast_le.mpr; apply card_le_card; intro v hv
        obtain ⟨hv,hv1,_⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hv,hv1,by simp⟩
      have hnn : 0 ≤ hit A D U d (insert p P) := Nat.cast_nonneg _
      obtain ⟨hs₁,hs₂⟩ := sieve_range _ (fun q h => (hp q h).1)
      exact abs_le.mpr ⟨by nlinarith,by nlinarith [(abs_le.mp (affine_count hd ha D U)).2]⟩
  | empty =>
    simp only [sieve, excess, prod_empty,mul_one]
    have hh : 1 ≤ (U:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hu)
    have hl := log_pos (show (1:ℝ) < y by exact_mod_cast (by omega : 1 < y))
    have hl' : 1 ≤ log y := by
      rw [← exp_le_exp,exp_log (by positivity)]
      linarith [exp_one_lt_d9,show (3:ℝ) ≤ y by exact_mod_cast hy]
    have hlog := log_nonneg hh
    have hu0 := hd.trans_le hu
    have hx : (0:ℝ) < (U:ℝ)/d := by positivity
    refine (affine_count hd ha D U).trans ?_
    unfold loss
    rw [mul_assoc,← exp_log hx]
    simp only [log_exp,← exp_add]
    have ht := div_le_self hlog hl'
    linarith [one_le_exp_iff.mpr (show 0 ≤ log ((U:ℝ)/d) + (1-log ((U:ℝ)/d)/log y) by linarith)]

open WaveEuler

private lemma ratio_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    excess P ≤ exp (5 * ∑ p ∈ P, (p:ℝ)⁻¹) * sieve P := by
  rw [mul_sum,exp_sum,sieve,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p h
  have hp₁ : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  let x := (p:ℝ)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1/2 := by
    rw [show x = 1/(p:ℝ) from (one_div _).symm]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hp₁
  rw [div_eq_mul_inv]
  change 1+3*x ≤ exp (5*x) * (1-x)
  rw [show 5*x = 3*x + 2*x by ring,exp_add,mul_assoc]
  refine (show 1+3*x ≤ exp (3*x) by linarith [add_one_le_exp (3*x)]).trans ?_
  apply le_mul_of_one_le_right (exp_pos _).le
  have hh : 1 ≤ (2*x+1)*(1-x) := by nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith))

private lemma sieve_budget {y U d : ℕ} (hy : 3 ≤ y) (hd : 0 < d) (hd' : d^2 ≤ U)
    (hsize : 2000*logB y*(1+log (logB y)) ≤ logB U)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ y) :
    loss y (U/d) * excess P ≤ (U:ℝ)/d * sieve P := by
  have hy0 : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hu : 0 < U := (pow_pos hd 2).trans_le hd'
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hu0 : (0:ℝ) < U := by exact_mod_cast hu
  have hy1 : 1 ≤ logB y := by
    rw [logB, ← exp_le_exp,exp_log hy0]
    linarith [exp_one_lt_d9,show (3:ℝ) ≤ y by exact_mod_cast hy]
  have hl : 0 < logB y := by linarith
  have ht := log_nonneg hy1
  have hr : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 146 + log (logB y) := by
    refine (reciprocal_sum_le hy P hp).trans ?_
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity), log_exp]
    have he := log_le_log (show 0 < 1+logB y by positivity)
      (show 1+logB y ≤ 2*logB y by linarith)
    rw [log_mul (by norm_num) hl.ne'] at he
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 96 by norm_num), log_two_lt_d9]
  have hlog : 1000*(1+log (logB y)) ≤ log ((U:ℝ)/d)/log y := by
    apply (le_div_iff₀ hl).mpr
    have hh := log_le_log (show 0 < (d:ℝ)^2 by positivity)
      (show (d:ℝ)^2 ≤ U by exact_mod_cast hd')
    rw [log_pow] at hh
    norm_num at hh
    rw [log_div hu0.ne' hd0.ne']
    unfold logB at *
    nlinarith
  have hq : 2 * exp (1 - log ((U:ℝ)/d) / log y) *
      exp (5 * ∑ p ∈ P, (p:ℝ)⁻¹) ≤ 1 := by
    rw [← exp_log (by norm_num : (0:ℝ)<2),← exp_add,← exp_add,exp_le_one_iff]
    linarith [log_two_lt_d9]
  refine (mul_le_mul_of_nonneg_left (ratio_bound P (fun p h => (hp p h).1))
    (loss_nonneg (by positivity) y)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sieve_range _ (fun p h => (hp p h).1)).1
  unfold loss
  convert mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (U:ℝ)/d) using 1 <;> ring

/-- Uniform upper-bound sieve for an affine progression. -/
theorem rough_count {A D U y d : ℕ} (P : Finset ℕ) (hy : 3 ≤ y)
    (hd : 0 < d) (hd' : d^2 ≤ U) (ha : d.Coprime A)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ y ∧ ¬ p ∣ A ∧ ¬ p ∣ d)
    (hsize : 2000*logB y*(1+log (logB y)) ≤ logB U) :
    hit A D U d P ≤ 2 * ((U:ℝ)/d) * sieve P := by
  have h := sieve_error (D:=D) P hy hd ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hd') ha hp
  have g := sieve_budget hy hd hd' hsize P (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩)
  linarith [(abs_le.mp h).2]

#print axioms rough_count

def pool (U : ℕ) (r : ℝ) :=
  (range (U+1)).filter fun (p:ℕ) => p.Prime ∧ r*log p ≤ 100

def poly (U : ℕ) (c r : ℝ) (n : ℕ) : ℝ :=
  ∑ J ∈ (pool U r).powerset, if (∏ p ∈ J,p)^2 ≤ U ∧ (∏ p ∈ J,p) ∣ n
    then ∏ p ∈ J, delta c r p else 0

private lemma pool_prop {U p : ℕ} {r : ℝ} (h : p ∈ pool U r) :
    p.Prime ∧ p ≤ U ∧ r*log p ≤ 100 :=
  ⟨(mem_filter.mp h).2.1, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1),
    (mem_filter.mp h).2.2⟩

private lemma delta_pos {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r)
    {p : ℕ} (hp : p.Prime) : 0 ≤ delta c r p := by
  have hi : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hd : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hi)
  have hfc : c ≤ factor c p := le_div_self (by linarith) hd (sub_le_self _ (by positivity))
  exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (hc.trans hfc)
    (one_le_exp_iff.mpr (mul_nonneg hr (log_nonneg hi.le))))

private lemma poly_term {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r)
    {U : ℕ} (n : ℕ) (J : Finset ℕ) (hJ : J ∈ (pool U r).powerset) :
    0 ≤ if (∏ p ∈ J,p)^2 ≤ U ∧ (∏ p ∈ J,p) ∣ n
      then ∏ p ∈ J, delta c r p else 0 := by
  split
  · exact prod_nonneg fun _ h => delta_pos hc hr (pool_prop (mem_powerset.mp hJ h)).1
  · exact le_rfl

private lemma poly_bound {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r)
    {U n : ℕ} (S : Finset ℕ) (hs : S ⊆ n.primeFactors) (hsu : (∏ p ∈ S,p)^2 ≤ U)
    (hsp : ∀ p ∈ S, p ≤ U ∧ r*log p ≤ 100) :
    (∏ p ∈ S, (1+delta c r p)) ≤ poly U c r n := by
  have ht : S ⊆ pool U r := fun p h => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hsp p h).1), Nat.prime_of_mem_primeFactors (hs h),
      (hsp p h).2⟩
  have he : S.powerset ⊆ (pool U r).powerset :=
    fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans ht)
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun J h _ => poly_term hc hr n J h))
  apply sum_le_sum
  intro J hJ
  have hJd := prod_dvd_prod_of_subset J S id (mem_powerset.mp hJ)
  have hp : 0 < ∏ p ∈ S,p := prod_pos fun p h => (pool_prop (ht h)).1.pos
  have h₁ := (Nat.pow_le_pow_left (Nat.le_of_dvd hp hJd) 2).trans hsu
  have h₂ : (∏ p ∈ J,p) ∣ n :=
    (prod_dvd_prod_of_subset J n.primeFactors id ((mem_powerset.mp hJ).trans hs)).trans
      (Nat.prod_primeFactors_dvd n)
  rw [ite_eq_left ⟨h₁,h₂⟩]

/-- Short divisor count needed for a finite weighted sieve. -/
def Counts (I : Finset ℕ) (f : ℕ → ℕ) (U : ℕ) (T : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d^2 ≤ U → ((I.filter fun v => d ∣ f v).card:ℝ) ≤ T/d

theorem poly_mean {I : Finset ℕ} {f : ℕ → ℕ} {U : ℕ} {c r T : ℝ}
    (hc : 1 ≤ c) (hr : 0 ≤ r) (ht : 0 ≤ T) (he : Counts I f U T) :
    (∑ v ∈ I, poly U c r (f v)) ≤ T * ∏ p ∈ pool U r, (1+delta c r p/p) := by
  unfold poly
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro J hJ
  have hprime := fun p (h : p ∈ J) => (pool_prop (mem_powerset.mp hJ h)).1
  have hpos := prod_pos fun p h => (hprime p h).pos
  have hnn : 0 ≤ ∏ p ∈ J, delta c r p := prod_nonneg fun p h => delta_pos hc hr (hprime p h)
  rw [prod_div_distrib, ← Nat.cast_prod]
  by_cases h : (∏ p ∈ J,p)^2 ≤ U
  · simp only [h,true_and,← sum_filter,sum_const,nsmul_eq_mul]
    convert mul_le_mul_of_nonneg_right (he _ hpos h) hnn using 1
    ring
  simp only [h,false_and,↓reduceIte,sum_const_zero]
  positivity

private lemma exp_sum_le (n : ℕ) : (∑ i ∈ range n, exp (-(i:ℝ))) ≤ 2 := by
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ)<2)).mpr
      (by linarith [add_one_le_exp 1]) |>.trans (by rw [one_div])
  refine le_trans (b:=∑ i ∈ range n, (1/2:ℝ)^i) (sum_le_sum ?_) ?_
  · intro i _
    rw [show -(i:ℝ) = i * (-1:ℝ) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le h _
  · rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
    linarith [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) n]

/-- Transference from counts for d² ≤ U to the weighted estimate.
The constant is independent of the finite system being counted. -/
theorem weighted_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (f : ℕ → ℕ) (U : ℕ) (c T : ℝ),
    4 ≤ U → 1 ≤ c → c ≤ 2 → 0 ≤ T → (∀ v ∈ I, 0 < f v ∧ f v ≤ U^6) →
    Counts I f U T →
    (∑ v ∈ I, roughWeight c (f v)) ≤ C * T * (1+logB U)^(c-1) := by
  obtain ⟨C,hC,H⟩ := tilted_euler
  refine ⟨2*exp 100*C,by positivity,?_⟩
  intro I f U c T hU hc hc' hT hf he
  let r (i : ℕ) := 100*(i:ℝ)/logB U
  let J := range (10*U+1)
  have hl : 0 ≤ logB U := log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
  have hr (i : ℕ) : 0 ≤ r i := by unfold r; positivity
  let W (i : ℕ) := exp 100 * exp (-(i:ℝ))
  let L := (1+logB U)^(c-1)
  have hL : 0 ≤ L := by unfold L; positivity
  have hw (i : ℕ) : 0 ≤ W i := by unfold W; positivity
  have hsum (v : ℕ) (hv : v ∈ I) :
      roughWeight c (f v) ≤ ∑ i ∈ J, W i * poly U c (r i) (f v) := by
    obtain ⟨i,S,hi,hs,ht,hp,h⟩ := WaveExtract.short_extraction hU (hf v hv).1 (hf v hv).2 hc hc'
    refine (h.trans (mul_le_mul_of_nonneg_left
      (poly_bound hc (hr i) S hs ht hp) (hw i))).trans ?_
    exact single_le_sum (f:=fun j => W j*poly U c (r j) (f v))
      (fun j _ => mul_nonneg (hw j) (sum_nonneg (poly_term hc (hr j) (f v))))
      (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine (sum_le_sum hsum).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ J, W i * (T * (C*L)) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((poly_mean hc (hr i) hT he).trans ?_) (hw i)
      exact mul_le_mul_of_nonneg_left
        (H U c _ _ hU hc hc' (hr i) (fun _ h => pool_prop h)) hT
    _ ≤ _ := by
      rw [← sum_mul]
      unfold W J
      rw [← mul_sum]
      unfold L at *
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_sum_le (10*U+1)) (exp_pos 100).le)
        (mul_nonneg hT (mul_nonneg hC.le hL)) using 1
      ring

#print axioms weighted_count

private theorem sifted_counts {A D U : ℕ} (ha : A.Coprime D)
    (I P : Finset ℕ) (hi : I ⊆ range U) (hp : ∀ p ∈ P, p.Prime)
    (hs : ∀ v ∈ I, ∀ p ∈ P, ¬p ∣ A*v+D)
    (hy : P = ∅ ∨ ∃ y : ℕ, 3 ≤ y ∧ 2000*logB y*(1+log (logB y)) ≤ logB U ∧
       ∀ p ∈ P, p ≤ y ∧ ¬p ∣ A) :
    Counts I (fun v => A*v+D) U (2*U*sieve P) := by
  intro d hd hsqu
  have hn := (sieve_range P hp).1
  by_cases he : ∃ v ∈ I, d ∣ A*v+D
  · obtain ⟨v,hv,hdv⟩ := he
    have had : d.Coprime A := Nat.Coprime.of_dvd_left hdv
      ((Nat.coprime_mul_left_add_right A D v).mpr ha).symm
    have hle : ((I.filter fun v => d ∣ A*v+D).card:ℝ) ≤ hit A D U d P := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro w hw
      obtain ⟨hw,hwd⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hi hw,hwd,hs w hw⟩
    refine hle.trans ?_
    rw [show 2*(U:ℝ)*sieve P/d = 2*((U:ℝ)/d)*sieve P by ring]
    rcases hy with h | ⟨y,hy,hsize,hyp⟩
    · subst P
      have hu := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hsqu
      have hh : 1 ≤ (U:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hu)
      rw [sieve,prod_empty,mul_one]
      linarith [(abs_le.mp (affine_count hd had D U)).2]
    · exact rough_count P hy hd hsqu had (fun p h =>
        ⟨hp p h,(hyp p h).1,(hyp p h).2,fun he => hs v hv p h (he.trans hdv)⟩) hsize
  · have he' : (I.filter fun v => d ∣ A*v+D) = ∅ := by
      ext v
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => he ⟨v,h.1,h.2⟩
    rw [he',card_empty,Nat.cast_zero]
    positivity

/-- The exact two uniform estimates in §4 of v0.6. The proof uses a tilted
squarefree short-divisor envelope and a stopping-time sieve. -/
theorem rough_affine_mean : RoughAffineMean := by
  obtain ⟨C,hC,H⟩ := weighted_count
  refine ⟨2*C,2000,by positivity,by norm_num,?_⟩
  intro c A U D hc hc' _ hU ha hf
  have hd : 0 ≤ D := by
    have h := (hf 0 (by omega)).1
    simp only [affineValue,Nat.cast_zero,mul_zero,zero_add] at h
    omega
  have ha' : A.Coprime D.toNat := Nat.isCoprime_iff_coprime.mp (by rwa [Int.toNat_of_nonneg hd])
  have he (v : ℕ) : (affineValue A D v).toNat = A*v+D.toNat := by
    unfold affineValue
    rw [← Int.natCast_mul,Int.toNat_add (by positivity) hd,Int.toNat_natCast]
  have hz (v : ℕ) (hv : v ∈ range U) :
      0 < A*v+D.toNat ∧ A*v+D.toNat ≤ U^6 := by
    rw [← he v]
    obtain ⟨h₁,h₂⟩ := hf v (mem_range.mp hv)
    have ht : affineValue A D v ≤ ((U^6:ℕ):ℤ) := by simpa using h₂
    omega
  dsimp only
  simp only [he]
  constructor
  · have h := sifted_counts ha' (range U) ∅ (by exact Subset.rfl)
      (by simp) (by simp) (Or.inl rfl)
    rw [sieve,prod_empty,mul_one] at h
    refine (H _ _ _ _ _ hU hc hc' (by positivity) hz h).trans ?_
    exact le_of_eq (by ring)
  intro y hy hsize
  let I := (range U).filter fun v => rough y (A*v+D.toNat)
  let P := (range (y+1)).filter fun p : ℕ => p.Prime ∧ ¬p ∣ A
  have h₁ : I ⊆ range U := filter_subset _ _
  have h₂ : ∀ p ∈ P, p.Prime := fun p h => (mem_filter.mp h).2.1
  have h₃ (p : ℕ) (hp : p ∈ P) : p ≤ y ∧ ¬p ∣ A :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1),(mem_filter.mp hp).2.2⟩
  have hs (v : ℕ) (hv : v ∈ I) (p : ℕ) (hp : p ∈ P) (h : p ∣ A*v+D.toNat) : False :=
    (not_lt_of_ge (h₃ p hp).1) ((mem_filter.mp hv).2 p
      (Nat.mem_primeFactors.mpr ⟨h₂ p hp,h,(hz v (h₁ hv)).1.ne'⟩))
  have h := sifted_counts ha' I P h₁ h₂ hs (Or.inr ⟨y,hy,hsize,h₃⟩)
  have hn := (sieve_range P h₂).1
  refine (H _ _ _ _ _ hU hc hc' (by positivity) (fun v hv => hz v (h₁ hv)) h).trans ?_
  exact le_of_eq (by unfold sieve P; ring)

#print axioms rough_affine_mean

end
end QuarterBarrier.Manuscript.RoughAffine
