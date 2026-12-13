import QuarterBarrier.V06Wave4CRT
import QuarterBarrier.Manuscript.LLLProof
import QuarterBarrier.Manuscript.BudgetClosure

/-! # An unconditional exceptional moment estimate and a finite fiber certificate
The earlier affine-dependent envelope is replaced by an elementary harmonic
divisor estimate. The loss in the exponent is harmless in the moment statement. -/
open scoped BigOperators
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

namespace LowerCRT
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

private lemma basic_harmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H →
    (∑ n ∈ Finset.Icc 1 H, aWeight 2 n) ≤ C * (1 + logB H)^16 := by
  refine ⟨1,by norm_num,?_⟩
  intro H _
  let I := Finset.Icc 1 H
  have hn : ∀ n ∈ I, n ≠ 0 := by
    intro n h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hd : ∀ n ∈ I, n.divisors ⊆ I := by
    intro n h d hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hn n h)) (Nat.dvd_of_mem_divisors hd)).trans
        (Finset.mem_Icc.mp h).2⟩
  have hH : ∑ n ∈ I, (n:ℝ)⁻¹ ≤ 1 + logB H := by
    simpa [I, harmonic_eq_sum_Icc,logB] using harmonic_le_one_add_log H
  rw [one_mul]
  exact (Finset.sum_le_sum (fun n h => aWeight_tau (hn n h) (by norm_num) (le_refl (2:ℝ)))).trans
    ((wave_divisor_moments I hn hd 4).trans (pow_le_pow_left₀ (by positivity) hH 16))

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

/-- The fixed-smooth-part base envelope in the exceptional moment lemma, with exponent 16. -/
theorem elementary_base_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ (H q s y : ℕ) (c : ℝ), 2 ≤ H →
      (q = 1 ∨ (q.Prime ∧ y < q)) → 1 ≤ c → c ≤ 2 →
      (∑ R ∈ (Finset.Icc 2 H).filter (fun R => smoothPart y R = s ∧ q ∣ roughPart y R),
        aWeight c (roughPart y R)) ≤ C*(q : ℝ)⁻¹*(1+logB H)^16 := by
  obtain ⟨C,hC,hH⟩ := basic_harmonic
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
    _ ≤ 4*(q:ℝ)⁻¹ * (C * (1+logB H)^16) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hH H hH0)) (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by unfold aWeight; positivity)
    _ = _ := by ring

private lemma logB_nn_of_pos {n : ℕ} (hn : 0 < n) : 0 ≤ logB n :=
  Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)

/-- Restore the full exceptional moment lemma from the four residual estimates. -/
theorem exceptional_moment_unconditional :
    ExceptionalMoment := by
  obtain ⟨D,hD,hbase⟩ := elementary_base_envelope
  intro j hj
  have hj0 : 0 < j := by omega
  obtain ⟨C,K,hC,hrest⟩ := wave_exceptional_residual j hj
  refine ⟨C+D,K+16,by positivity,?_⟩
  intro B y c hy hyB hc hc' M hM
  obtain ⟨hker,havg,hdiv,htail⟩ := hrest B y c hy hyB hc hc' hM
  have hy0 := logB_nn_of_pos (show 0 < y by omega)
  have hB0 := logB_nn_of_pos (show 0 < B by omega)
  have hC' : C ≤ C+D := by linarith
  have hbnd : ∀ n : ℕ, 0 < n → C*(1+logB n)^K ≤ (C+D)*(1+logB n)^(K+16) := by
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

#print axioms exceptional_moment_unconditional

abbrev WitnessIndex (B : ℕ) := ↥(Finset.Icc 2 B)

def bad (B : ℕ) (i : WitnessIndex B) : Set (G B) :=
  {u | witnessAt i.val u.val.val}

def support (B y : ℕ) (i : WitnessIndex B) : Finset ℕ :=
  (roughPart y i.val).primeFactors

def neighbors (B y : ℕ) (i : WitnessIndex B) : Finset (WitnessIndex B) :=
  Finset.univ.filter fun j => i ≠ j ∧ ∃ p ∈ support B y i, p ∈ support B y j

def load (B y z : ℕ) (c : ℝ) (i : WitnessIndex B) : ℝ :=
  aWeight c (roughPart y i.val) *
    ((witnessClasses i.val).filter (fun w => w ≡ z [MOD smoothPart y i.val])).card

private lemma load_nn {B y z : ℕ} {c : ℝ} (hc : 1 ≤ c) (i : WitnessIndex B) :
    0 ≤ load B y z c i := by unfold load aWeight; positivity

private lemma exp_sub_product {I : Type} (T : Finset I) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2) :
    Real.exp (-2 * ∑ i ∈ T, x i) ≤ ∏ i ∈ T, (1-x i) := by
  rw [Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  obtain ⟨hp,hi⟩ := hx i
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x i))
    (by linarith : 0 ≤ 1-x i)
  nlinarith

private lemma neighbor_sum {B y : ℕ} (x : WitnessIndex B → ℝ)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ}
    (hp : ∀ p, (∑ j ∈ Finset.univ.filter (fun j => p ∈ support B y j), x j) ≤ t)
    (i : WitnessIndex B) :
    (∑ j ∈ neighbors B y i, x j) ≤ (support B y i).card * t := by
  calc
    _ ≤ ∑ j ∈ neighbors B y i, ∑ p ∈ support B y i,
        if p ∈ support B y j then x j else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨p,hp,hpj⟩ := (Finset.mem_filter.mp hj).2.2
      rw [← Finset.sum_filter]
      exact Finset.single_le_sum (f := fun _ => x j) (fun _ _ => hx j)
        (Finset.mem_filter.mpr ⟨hp,hpj⟩)
    _ ≤ ∑ _p ∈ support B y i, t := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) (fun j _ _ => hx j)).trans (hp p)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- The finite LLL step: small prime loads and individual hit estimates imply a
lower bound depending only on the total load. -/
theorem fiber_lll {B y z : ℕ} {c T : ℝ} (hc : 1 ≤ c)
    (ν : G B → ℝ) (hν : probability ν)
    (hi : outsideIndependent ν (bad B) (neighbors B y))
    (hh : ∀ i, eventProb ν (bad B i) ≤
      load B y z c i * (c ^ (support B y i).card)⁻¹)
    (hx : ∀ i, load B y z c i ≤ 1/2)
    (hp : ∀ p, (∑ j ∈ Finset.univ.filter (fun j => p ∈ support B y j), load B y z c j)
      ≤ Real.log c / 2)
    (ht : ∑ i, load B y z c i ≤ T) :
    Real.exp (-2*T) ≤ eventProb ν {u | ∀ i, u ∉ bad B i} := by
  let x := load B y z c
  have hn : ∀ i, 0 ≤ x i := load_nn hc
  have hprod := exp_sub_product (I := WitnessIndex B) Finset.univ x (fun i => ⟨hn i,hx i⟩)
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by norm_num : (-2:ℝ) ≤ 0))).trans
    (hprod.trans ?_)
  apply asymmetric_lll_proved (WitnessIndex B) (G B) ν (bad B) (neighbors B y) x hν
  · intro i; simp [neighbors]
  · intro i j
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h,p,hp,hq⟩; exact ⟨h.symm,p,hq,hp⟩
    · rintro ⟨h,p,hp,hq⟩; exact ⟨h.symm,p,hq,hp⟩
  · exact hi
  · exact fun i => ⟨hn i, lt_of_le_of_lt (hx i) (by norm_num)⟩
  · intro i
    refine (hh i).trans (mul_le_mul_of_nonneg_left ?_ (hn i))
    refine le_trans ?_ (exp_sub_product (neighbors B y i) x (fun k => ⟨hn k,hx k⟩))
    have h := neighbor_sum x hn hp i
    rw [← Real.exp_log (pow_pos (by linarith : 0 < c) (support B y i).card), ← Real.exp_neg,
      Real.log_pow, Real.exp_le_exp]
    linarith

#print axioms fiber_lll

/-- Unnormalized small-prime fiber, its mass and its normalized law. -/
def label (B y : ℕ) (u : G B) : ℕ := u.val.val % smoothPart y (witnessLevel B)
def slice (B y z : ℕ) (u : G B) : ℝ :=
  if label B y u = z then weight u else 0
def sliceMass (B y z : ℕ) : ℝ := ∑ u, slice B y z u
def law (B y z : ℕ) (u : G B) : ℝ := slice B y z u / sliceMass B y z

private lemma slice_nn {B y z : ℕ} (u : G B) : 0 ≤ slice B y z u := by
  unfold slice weight; split <;> positivity
private lemma slice_mass_nn (B y z : ℕ) : 0 ≤ sliceMass B y z :=
  Finset.sum_nonneg fun x _ => slice_nn x
private lemma law_prob {B y z : ℕ} (hm : 0 < sliceMass B y z) : probability (law B y z) := by
  refine ⟨fun x => div_nonneg (slice_nn x) hm.le,?_⟩
  unfold law
  rw [← Finset.sum_div]
  exact div_self hm.ne'

private lemma no_bad {B : ℕ} (u : G B) :
    (∀ i, u ∉ bad B i) ↔ ¬ TypeIIWitness B u.val.val := by
  constructor
  · intro h
    rintro ⟨a,b,t,R,ha,hb,ht,hR,hB,he,hd⟩
    exact h ⟨R,Finset.mem_Icc.mpr ⟨hR,hB⟩⟩ ⟨a,b,t,ha,hb,ht,he,hd⟩
  · intro h i hi
    obtain ⟨a,b,t,ha,hb,ht,he,hd⟩ := hi
    obtain ⟨hR,hB⟩ := Finset.mem_Icc.mp i.property
    exact h ⟨a,b,t,i.val,ha,hb,ht,hR,hB,he,hd⟩

/-- Exact finite conditions on the small-prime choices. Every probability uses
the actual uniform unit group restricted to residue z modulo smoothPart. -/
structure Certificate (B y : ℕ) (c D T : ℝ) (Z : Finset ℕ) : Prop where
  hc : 1 ≤ c
  prog : 840 ∣ smoothPart y (witnessLevel B)
  eligible : Z ⊆ fixedSquareClasses (smoothPart y (witnessLevel B)) y
  density : Real.exp (-D) ≤ ∑ z ∈ Z, sliceMass B y z
  independent : ∀ z ∈ Z, 0 < sliceMass B y z →
    outsideIndependent (law B y z) (bad B) (neighbors B y)
  hit : ∀ z ∈ Z, 0 < sliceMass B y z → ∀ i,
    eventProb (law B y z) (bad B i) ≤
      load B y z c i * (c ^ (support B y i).card)⁻¹
  small : ∀ z ∈ Z, ∀ i, load B y z c i ≤ 1/2
  prime : ∀ z ∈ Z, ∀ p,
    (∑ j ∈ Finset.univ.filter (fun j => p ∈ support B y j), load B y z c j) ≤ Real.log c / 2
  total : ∀ z ∈ Z, ∑ i, load B y z c i ≤ T

private lemma slice_avoidance {B y z : ℕ} {c D T : ℝ} {Z : Finset ℕ}
    (h : Certificate B y c D T Z) (hz : z ∈ Z) :
    sliceMass B y z * Real.exp (-2*T) ≤ ∑ u, slice B y z u * F B true u := by
  rcases (slice_mass_nn B y z).eq_or_lt with he | hm
  · rw [← he, zero_mul]
    refine Finset.sum_nonneg fun u _ => mul_nonneg (slice_nn u) ?_
    unfold F avoidance
    split_ifs <;> norm_num
  have hll := fiber_lll h.hc (law B y z) (law_prob hm)
    (h.independent z hz hm) (h.hit z hz hm) (h.small z hz) (h.prime z hz) (h.total z hz)
  refine (mul_le_mul_of_nonneg_left hll hm.le).trans_eq ?_
  rw [eventProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : label B y u = z
  · have hz8 := (Finset.mem_filter.mp (h.eligible hz)).2.2.1
    have he : u.val.val % 840 = 1 := by
      rw [← hz8, ← hu]
      exact (Nat.ModEq.of_dvd h.prog (Nat.mod_modEq u.val.val _)).symm
    have hF : F B true u = if TypeIIWitness B u.val.val then 0 else 1 := by
      unfold F avoidance
      rw [ite_eq_right (by simp [he])]
    rw [hF]
    simp only [Set.mem_ofPred_eq, no_bad]
    split_ifs <;> simp_all only [law, mul_zero, mul_one, mul_div_cancel₀ _ hm.ne']
  · simp [law,slice,hu]

/-- Both actual CRT masses from one family of disjoint good fibers. -/
theorem finite_lower {B y : ℕ} {c D T : ℝ} {Z : Finset ℕ}
    (h : Certificate B y c D T Z) :
    Real.exp (-D-2*T) ≤ mass B ∧
    ∀ hB : 840 ≤ B, Real.exp (-D-2*T) ≤ condMass B hB := by
  have hbound : Real.exp (-D-2*T) ≤ avg (F B true) := by
    rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
    refine (mul_le_mul_of_nonneg_right h.density (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun z hz => slice_avoidance h hz)).trans ?_
    rw [Finset.sum_comm]
    unfold avg integral
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right
    · unfold slice
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · unfold weight; positivity
    · unfold F avoidance
      split_ifs <;> norm_num
  constructor
  · refine hbound.trans ?_
    unfold mass avg integral
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_
      (by unfold weight; positivity)
    unfold F avoidance
    split_ifs <;> norm_num; tauto
  · intro hB
    rw [progression_mean_scaled hB] at hbound
    have hidx : (1:ℝ) ≤ (H B hB).index := by exact_mod_cast (H B hB).index_pos
    exact (le_mul_of_one_le_right (Real.exp_pos _).le hidx).trans
      ((le_div_iff₀ (by linarith)).mp hbound)

/-- The remaining uniform certificate-selection problem. It involves the actual
normalized fibers, real loads, probability estimates and a single cubic budget;
it does not assume a bound on the avoidance event. -/
def GoodFibers : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
    ∃ (y : ℕ) (c D T : ℝ) (Z : Finset ℕ), 3 ≤ y ∧ y ≤ B ∧
      D + 2*T ≤ C*(logB B)^3 ∧ Certificate B y c D T Z

theorem lower_from_good_fibers (h : GoodFibers) :
    ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
      Real.exp (-C*(logB B)^3) ≤ mass B ∧
      ∀ h : 840 ≤ B, Real.exp (-C*(logB B)^3) ≤ condMass B h := by
  obtain ⟨C,hC,B₀,h₀,h⟩ := h
  refine ⟨C,hC,B₀,h₀,?_⟩
  intro B hB
  obtain ⟨y,c,D,T,Z,_,_,hb,hcert⟩ := h B hB
  have hscale : Real.exp (-C*(logB B)^3) ≤ Real.exp (-D-2*T) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨hscale.trans (finite_lower hcert).1,fun hB' => hscale.trans ((finite_lower hcert).2 hB')⟩

#print axioms finite_lower
#print axioms lower_from_good_fibers

end LowerCRT
end
end QuarterBarrier.Manuscript
