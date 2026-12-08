import GeneralCRTConfig
import V10AsymmetricLLL
import ESCDepthDensity_v5
import ESCDepthCRTCounting
import Mathlib.NumberTheory.Chebyshev

/-!
# Concrete fixed CRT existence, isolated audit target

Extracted from ESCDepthStretched_v5.lean before the Fourier/BR section.
This file and its CRT/LLL dependencies contain no explicit proof holes.
All new proof terms remain UNCHECKED until Lean is run in the pinned project.
-/

namespace V10CRT
open ESCDepthMain GeneralCRTProof
open PrimeCongruenceAvoidanceV8
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 2000000

/-! ## Finite conditional expectation and descent -/

variable {cfg : Config}

def potential (cfg : Config) {ι : Type*} (s : Finset ι) (d : ι → ℕ) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ s, cfg.c^(d i) * u i

/-- One coordinate fixation reduces the relevant part by the factor 1 - 2/c.
    Here v is the average new event probability over the allowed coordinate
    values; the factor 2 comes from restricting to quadratic residues. -/
theorem potential_drop {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hit : ι → Bool) (d : ι → ℕ) (u v : ι → ℝ)
    (hd : ∀ i ∈ s, hit i = true → 1 ≤ d i)
    (hv : ∀ i ∈ s, hit i = true → v i ≤ 2*u i)
    (heq : ∀ i ∈ s, hit i = false → v i = u i) :
    potential cfg s (fun i => if hit i then d i-1 else d i) v ≤
      potential cfg s d u - dropFactor cfg *
        ∑ i ∈ s, if hit i then cfg.c^(d i)*u i else 0 := by
  unfold potential
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  cases h : hit i with
  | false => simp [h,heq i hi h]
  | true =>
    have hc : 0 ≤ cfg.c := by linarith [cfg.hc]
    have hp : cfg.c^(d i) = cfg.c*cfg.c^(d i-1) := by
      calc
        _ = cfg.c^((d i-1)+1) := by congr 1; have := hd i hi h; omega
        _ = _ := by rw [pow_succ]; ring
    simp only [h, if_true]
    rw [hp]
    have hmul := dropFactor_mul cfg
    have he : cfg.c * cfg.c^(d i-1) * u i -
        dropFactor cfg * (cfg.c * cfg.c^(d i-1) * u i) =
        cfg.c^(d i-1) * (2*u i) := by
      calc
        _ = (cfg.c - dropFactor cfg * cfg.c) * cfg.c^(d i-1) * u i := by ring
        _ = _ := by rw [hmul]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (hv i hi h) (pow_nonneg hc _)

/-- Finite termination of the potential-decreasing process. -/
theorem descent_terminates {σ : Type*} (Φ : σ → ℝ) (terminal : σ → Prop)
    (step : σ → σ → Prop) (δ : ℝ) (hδ : 0 < δ)
    (hnonneg : ∀ x, 0 ≤ Φ x)
    (hstep : ∀ x, ¬ terminal x → ∃ y, step x y ∧ Φ y ≤ Φ x-δ)
    (n : ℕ) (x : σ) (hx : Φ x < (n:ℝ)*δ) :
    ∃ y, terminal y ∧ Φ y ≤ Φ x ∧
      Relation.ReflTransGen step x y := by
  classical
  induction n generalizing x with
  | zero => simp at hx; exact False.elim ((not_lt_of_ge (hnonneg x)) hx)
  | succ n ih =>
    by_cases ht : terminal x
    · exact ⟨x, ht, le_rfl, Relation.ReflTransGen.refl⟩
    · obtain ⟨z,hs,hz⟩ := hstep x ht
      have hz' : Φ z < (n:ℝ)*δ := by push_cast at hx; linarith
      obtain ⟨y,hy,hΦ,hpath⟩ := ih z hz'
      exact ⟨y,hy,by linarith, (Relation.ReflTransGen.single hs).trans hpath⟩

/-- Version of termination that also records the number of fixed coordinates. -/
theorem descent_size_bound {σ : Type*} (Φ : σ → ℝ) (size : σ → ℕ)
    (terminal : σ → Prop) (step : σ → σ → Prop) (δ : ℝ) (hδ : 0 < δ)
    (hnonneg : ∀ x, 0 ≤ Φ x)
    (hstep : ∀ x, ¬ terminal x → ∃ y, step x y ∧ Φ y ≤ Φ x-δ)
    (hsize : ∀ x y, step x y → size y ≤ size x+1)
    (n : ℕ) (x : σ) (hx : Φ x < (n:ℝ)*δ) :
    ∃ y, terminal y ∧ Φ y ≤ Φ x ∧ size y ≤ size x+n := by
  classical
  induction n generalizing x with
  | zero => simp at hx; exact False.elim ((not_lt_of_ge (hnonneg x)) hx)
  | succ n ih =>
    by_cases ht : terminal x
    · exact ⟨x,ht,le_rfl,by omega⟩
    · obtain ⟨z,hs,hz⟩ := hstep x ht
      have hz' : Φ z < (n:ℝ)*δ := by push_cast at hx; linarith
      obtain ⟨y,hy,hΦ,hsy⟩ := ih z hz'
      exact ⟨y,hy,by linarith,by have := hsize x z hs; omega⟩

/-- Elementary product bound used to verify the asymmetric LLL conditions. -/
theorem prod_complement_lower {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - (∑ i ∈ s, u i) ≤ ∏ i ∈ s, (1-u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsi := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hui := hu i (Finset.mem_insert_self i s)
    have hs : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg (fun j hj => (hsi j hj).1)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := mul_le_mul_of_nonneg_left (ih hsi) (sub_nonneg.mpr hui.2)
    nlinarith [mul_nonneg hui.1 hs]

/-- Scalar hypotheses required by the asymmetric LLL, verified without invoking it. -/
theorem lll_scalar {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1/2)
    (hs : ∑ i ∈ s, u i ≤ 1/4) (a : ℝ) (ha : 0 ≤ a) :
    a ≤ (2*a) * ∏ i ∈ s, (1-2*u i) := by
  have h := prod_complement_lower s (fun i => 2*u i) (fun i hi => by
    obtain ⟨h0,h1⟩ := hu i hi; constructor <;> linarith)
  rw [← Finset.mul_sum] at h
  have hp : 1/2 ≤ ∏ i ∈ s, (1-2*u i) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*a by linarith)]

/-- The scalar exponential lower bound on the LLL product. -/
theorem lll_product_exp {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1/4) :
    Real.exp (-4*(∑ i ∈ s, u i)) ≤ ∏ i ∈ s, (1-2*u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hui := hu i (Finset.mem_insert_self i s)
    have hsu := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hx : 0 ≤ 1-2*u i := by linarith [hui.2]
    have hprod : 1 ≤ (1-2*u i)*(1+4*u i) := by
      nlinarith [mul_nonneg hui.1 (show 0 ≤ 1-4*u i by linarith [hui.2])]
    have hexp : 1 ≤ (1-2*u i)*Real.exp (4*u i) :=
      hprod.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4*u i)]) hx)
    have hloc : Real.exp (-4*u i) ≤ 1-2*u i := by
      rw [show -4*u i = -(4*u i) by ring, Real.exp_neg, ← one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr hexp
    rw [Finset.sum_insert hi,Finset.prod_insert hi,
      show -4*(u i+∑ j ∈ s,u j) = -4*u i + -4*(∑ j ∈ s,u j) by ring,
      Real.exp_add]
    exact (mul_le_mul_of_nonneg_right hloc (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (ih hsu) hx)

/-! ## Concrete CRT space; heavy-coordinate selection and LLL obligation -/

def residueSpace (B M a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.lcmUpto B)).filter
    (fun r => Nat.Coprime r (Nat.lcmUpto B) ∧ r % M = a)

def survival (cfg : Config) (B M a : ℕ) : ℝ := by
  classical
  exact (((residueSpace B M a).filter (Good cfg B)).card:ℝ) /
    ((residueSpace B M a).card:ℝ)

structure FixedCRT (cfg : Config) (B : ℕ) (H : ℝ) where
  M : ℕ
  a : ℕ
  hM : 0 < M
  hdvd : M ∣ Nat.lcmUpto B
  h840 : 840 ∣ M
  ha : a < M
  hcop : Nat.Coprime a M
  hbase : a % 840 = 1
  hfull : ∀ q ∈ M.primeFactors, q^(Nat.log q B) ∣ M
  hsize : Real.log (M:ℝ) ≤ (64/dropFactor cfg+5) * H * (1+Real.log (B:ℝ))
  hsurv : Real.exp (-4*H) ≤ survival cfg B M a

/-! ## Terminal CRT states and the concrete local lemma

The model-construction theorem at the end of this section constructs CRT fibers
from finite counting. The descent and the finite local lemma are separated from it.
-/
structure CRTState (cfg : Config) (B : ℕ) where
  M : ℕ
  a : ℕ
  hM : 0 < M
  hdvd : M ∣ Nat.lcmUpto B
  h840 : 840 ∣ M
  ha : a < M
  hcop : Nat.Coprime a M
  hbase : a % 840 = 1
  hfull : ∀ q ∈ M.primeFactors, q^(Nat.log q B) ∣ M
  count : ℕ
  hlog : Real.log (M:ℝ) ≤ (count:ℝ)*Real.log (B:ℝ)
  hne : (residueSpace B M a).Nonempty
  hfixed : ∀ r ∈ residueSpace B M a, ∀ q ∈ M.primeFactors,
    q ≠ 2 → jacobiSym (r:ℤ) q = 1

namespace CRTState

def free (s : CRTState cfg B) (R : ℕ) : Finset ℕ := R.primeFactors \ s.M.primeFactors

def dimension (s : CRTState cfg B) (R : ℕ) : ℕ := (s.free R).card

def prob (s : CRTState cfg B) (R : ℕ) : ℝ :=
  ESCDepthFiniteLLL.u (residueSpace B s.M s.a) (fun R r => Bad cfg r R) R

def weight (s : CRTState cfg B) (R : ℕ) : ℝ := cfg.c^(s.dimension R)*s.prob R

def pot (s : CRTState cfg B) : ℝ := potential cfg (witnessModuli B) s.dimension s.prob

def load (s : CRTState cfg B) (q : ℕ) : ℝ :=
  ∑ R ∈ witnessModuli B, if q ∈ s.free R then s.weight R else 0

def threshold (B : ℕ) : ℝ := 1/64

def terminal (s : CRTState cfg B) : Prop := ∀ q : ℕ, s.load q ≤ threshold B

def adjacent (s : CRTState cfg B) (R S : ℕ) : Prop := ∃ q ∈ s.free R, q ∈ s.free S

theorem prob_nonneg (s : CRTState cfg B) (R : ℕ) : 0 ≤ s.prob R :=
  ESCDepthFiniteLLL.mass_nonneg _ _

theorem weight_nonneg (s : CRTState cfg B) (R : ℕ) : 0 ≤ s.weight R := by
  unfold weight
  have hc : 0 ≤ cfg.c := by linarith [cfg.hc]
  exact mul_nonneg (by positivity) (s.prob_nonneg R)

theorem prob_le_weight (s : CRTState cfg B) (R : ℕ) : s.prob R ≤ s.weight R := by
  unfold weight
  have hp : (1:ℝ) ≤ cfg.c^(s.dimension R) := one_le_pow₀ (by linarith [cfg.hc])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (s.prob_nonneg R)

theorem pot_nonneg (s : CRTState cfg B) : 0 ≤ s.pot := by
  unfold pot potential
  exact Finset.sum_nonneg (fun R _ => s.weight_nonneg R)

theorem prob_sum_le_pot (s : CRTState cfg B) : (∑ R ∈ witnessModuli B,s.prob R) ≤ s.pot := by
  unfold pot potential
  exact Finset.sum_le_sum (fun R _ => s.prob_le_weight R)

theorem prob_le_load (s : CRTState cfg B) (R q : ℕ) (hR : R ∈ witnessModuli B)
    (hq : q ∈ s.free R) : s.prob R ≤ s.load q := by
  apply (s.prob_le_weight R).trans
  unfold load
  have h := Finset.single_le_sum (f := fun S => if q ∈ s.free S then s.weight S else 0)
    (fun S _ => by split_ifs; exact s.weight_nonneg S; exact le_rfl) hR
  simpa only [if_pos hq] using h

/-- A modulus supported entirely on fixed square coordinates cannot witness. -/
theorem no_bad_of_free_empty (s : CRTState cfg B) (R r : ℕ)
    (hr : r ∈ residueSpace B s.M s.a) (hfree : s.free R = ∅) : ¬ Bad cfg r R := by
  intro hw
  obtain ⟨q,hq,hd,hj⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one (witness_jacobi cfg r R hw)
  have hR := hw.1
  have hodd := hw.2.1
  have hR0 : R ≠ 0 := by omega
  have hqR : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,hR0⟩
  have hqM : q ∈ s.M.primeFactors := by
    by_contra h
    have : q ∈ s.free R := Finset.mem_sdiff.mpr ⟨hqR,h⟩
    rw [hfree] at this
    exact Finset.notMem_empty _ this
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  rw [s.hfixed r hr q hqM hq2] at hj
  norm_num at hj

theorem prob_zero_of_free_empty (s : CRTState cfg B) (R : ℕ)
    (hfree : s.free R = ∅) : s.prob R = 0 := by
  have hz : ESCDepthFiniteLLL.hit (residueSpace B s.M s.a)
      (fun R r => Bad cfg r R) R ∅ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨ha,hw⟩ := ESCDepthFiniteLLL.mem_hit.mp hr
    exact s.no_bad_of_free_empty R r (ESCDepthFiniteLLL.mem_avoid.mp ha).1 hfree hw
  simp [prob,ESCDepthFiniteLLL.u,ESCDepthFiniteLLL.mass,hz]

private theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem omega_log (R : ℕ) (hR : 0 < R) : (R.primeFactors.card:ℝ) ≤ 2*Real.log R := by
  classical
  have hp : ∀ p ∈ R.primeFactors, (p:ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ R.primeFactors,(p:ℝ)) ≤ (R:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)
  have hs : (R.primeFactors.card:ℝ)*(1/2) ≤ ∑ p ∈ R.primeFactors,Real.log p := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    exact log_two_half.trans (Real.log_le_log (by norm_num) (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
  have hpos : 0 < ∏ p ∈ R.primeFactors,(p:ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod hp] at hs
  linarith [hs.trans (Real.log_le_log hpos hprod)]

theorem free_card_log (s : CRTState cfg B) (R : ℕ) (hR : R ∈ witnessModuli B) :
    ((s.free R).card:ℝ) ≤ 2*Real.log (B:ℝ) := by
  have hr := density_modulus_mem B R hR
  have hcard : ((s.free R).card:ℝ) ≤ (R.primeFactors.card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : s.free R ⊆ R.primeFactors)
  exact hcard.trans ((omega_log R hr.1).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hr.1) (by exact_mod_cast hr.2.1)) (by norm_num)))

theorem threshold_pos (B : ℕ) (_hB : 1 ≤ B) : 0 < threshold B := by norm_num [threshold]

theorem weight_small (s : CRTState cfg B) (ht : s.terminal)
    (R : ℕ) (hR : R ∈ witnessModuli B) : s.weight R ≤ 1/64 := by
  by_cases h : s.free R = ∅
  · simp [weight,s.prob_zero_of_free_empty R h]
  · obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hle : s.weight R ≤ s.load q := by
      unfold load
      have hh := Finset.single_le_sum
        (f := fun S => if q ∈ s.free S then s.weight S else 0)
        (fun S _ => by split_ifs <;> first | exact s.weight_nonneg S | exact le_rfl) hR
      simpa only [if_pos hq] using hh
    exact hle.trans (ht q)

/-- Weighted neighbourhood bound, with no extra factor log B in the threshold. -/
theorem neighbour_weight (s : CRTState cfg B) (ht : s.terminal) (R : ℕ) :
    (∑ S ∈ (witnessModuli B).filter (fun S => S ≠ R ∧ s.adjacent R S),s.weight S) ≤
      ((s.free R).card:ℝ)/64 := by
  classical
  calc
    _ ≤ ∑ q ∈ s.free R,s.load q := by
      rw [Finset.sum_filter]
      calc
        _ ≤ ∑ S ∈ witnessModuli B, ∑ q ∈ s.free R,
            if q ∈ s.free S then s.weight S else 0 := by
          apply Finset.sum_le_sum
          intro S hS
          split_ifs with h
          · obtain ⟨q,hqR,hqS⟩ := h.2
            have hs := Finset.single_le_sum
              (f := fun q => if q ∈ s.free S then s.weight S else 0)
              (fun q _ => by split_ifs <;> first | exact s.weight_nonneg S | exact le_rfl) hqR
            simpa only [if_pos hqS] using hs
          · exact Finset.sum_nonneg fun q _ => by split_ifs <;> first | exact s.weight_nonneg S | exact le_rfl
        _ = _ := by rw [Finset.sum_comm] <;> rfl
    _ ≤ ∑ _q ∈ s.free R,threshold B := Finset.sum_le_sum (fun q _ => ht q)
    _ = _ := by simp [threshold,nsmul_eq_mul,div_eq_mul_inv]

/-- The asymmetric LLL condition with weight c^dimension times event probability. -/
theorem asymmetric_condition (s : CRTState cfg B) (ht : s.terminal)
    (R : ℕ) (hR : R ∈ witnessModuli B) :
    s.prob R ≤ s.weight R * ∏ S ∈ (witnessModuli B).filter (fun S => S ≠ R ∧ s.adjacent R S), (1-s.weight S) := by
  classical
  let J := (witnessModuli B).filter (fun S => S ≠ R ∧ s.adjacent R S)
  have hx : ∀ j ∈ J, 0 ≤ s.weight j/2 ∧ s.weight j/2 ≤ 1/4 := by
    intro j hj
    have h := s.weight_small ht j (Finset.mem_filter.mp hj).1
    constructor <;> linarith [s.weight_nonneg j]
  have he := lll_product_exp J (fun j=>s.weight j/2) hx
  have hE : Real.exp (-2*(∑ j ∈ J,s.weight j)) ≤ ∏ j ∈ J,(1-s.weight j) := by
    rw [← Finset.sum_div, show -(4:ℝ)*((∑ j ∈ J,s.weight j)/2) = -2*(∑ j ∈ J,s.weight j) by ring] at he
    simpa only [show ∀ z : ℝ, 2*(z/2)=z by intro z; ring] using he
  have hsum := s.neighbour_weight ht R
  have hprod : ((1:ℝ)/cfg.c)^(s.dimension R) ≤ ∏ j ∈ J,(1-s.weight j) := by
    have hc : 0<cfg.c := by linarith [cfg.hc]
    have hb : (1:ℝ)/cfg.c ≤ Real.exp (-2/64) := by
      have hh : (1:ℝ)/cfg.c ≤ 1/2 := by
        apply (div_le_iff₀ hc).mpr; linarith [cfg.hc]
      linarith [Real.add_one_le_exp (-(2:ℝ)/64)]
    calc
      _ ≤ (Real.exp (-2/64))^(s.dimension R) := pow_le_pow_left₀ (by positivity) hb _
      _ = Real.exp (-2*((s.free R).card:ℝ)/64) := by
        rw [← Real.exp_nat_mul]; congr 1; unfold dimension; ring
      _ ≤ Real.exp (-2*(∑ j ∈ J,s.weight j)) := Real.exp_le_exp.mpr (by dsimp [J] at *; linarith)
      _ ≤ _ := hE
  calc
    s.prob R = s.weight R * ((1:ℝ)/cfg.c)^(s.dimension R) := by
      unfold weight; have hc : cfg.c ≠ 0 := by linarith [cfg.hc]
      rw [div_pow,one_pow]; field_simp [hc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (s.weight_nonneg R)

/-- The exact finite probability on the residue space equals `survival`. -/
theorem avoidance_eq_survival (s : CRTState cfg B) :
    ESCDepthFiniteLLL.A (residueSpace B s.M s.a) (fun R r => Bad cfg r R)
      (witnessModuli B) = survival cfg B s.M s.a := by
  classical
  have he : ESCDepthFiniteLLL.avoid (residueSpace B s.M s.a) (fun R r => Bad cfg r R)
      (witnessModuli B) = (residueSpace B s.M s.a).filter (Good cfg B) := by
    ext r
    rw [ESCDepthFiniteLLL.mem_avoid,Finset.mem_filter]
    constructor
    · rintro ⟨hr,h⟩
      refine ⟨hr,?_⟩
      intro R hR hw
      apply h R _ hw
      simp [witnessModuli,hw.1,hw.2.1,show R < B+1 by omega]
    · rintro ⟨hr,h⟩
      refine ⟨hr,?_⟩
      intro R hR
      exact h R (density_modulus_mem B R hR).2.1
  unfold ESCDepthFiniteLLL.A ESCDepthFiniteLLL.mass survival
  rw [he]

end CRTState

/-! Exact CRT factor separation for the concrete witness events. -/
namespace CRTState
open ESCDepthCRTCounting

def unitsRange (D : ℕ) : Finset ℕ := (Finset.range D).filter (fun r => Nat.Coprime r D)

def baseRange (N M a : ℕ) : Finset ℕ := (unitsRange N).filter (fun r => r%M=a)

theorem mod_coprime (r m : ℕ) : Nat.Coprime (r%m) m ↔ Nat.Coprime r m := by
  have h : r ≡ r%m [MOD m] := by simp [Nat.ModEq]
  change Nat.gcd (r%m) m = 1 ↔ Nat.gcd r m = 1
  rw [h.gcd_eq]

private theorem residue_rectangle (s : CRTState cfg B) (D N : ℕ)
    (hDN : D*N = Nat.lcmUpto B) (hMN : s.M ∣ N) :
    residueSpace B s.M s.a = pair D N (unitsRange D) (baseRange N s.M s.a) := by
  classical
  have hD : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := Nat.lcmUpto_pos B
    rw [← hDN,he,zero_mul] at h
    exact (lt_irrefl 0) h
  have hN : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := Nat.lcmUpto_pos B
    rw [← hDN,he,mul_zero] at h
    exact (lt_irrefl 0) h
  ext r
  rw [mem_pair]
  simp only [residueSpace,Finset.mem_filter,Finset.mem_range,unitsRange,baseRange]
  rw [← hDN]
  rw [Nat.mod_mod_of_dvd _ hMN,mod_coprime,mod_coprime]
  constructor
  · rintro ⟨hr,hco,ha⟩
    refine ⟨hr,⟨Nat.mod_lt _ hD,?_⟩,⟨⟨Nat.mod_lt _ hN,?_⟩,ha⟩⟩
    · exact Nat.Coprime.coprime_dvd_right (dvd_mul_right D N) hco
    · exact Nat.Coprime.coprime_dvd_right (dvd_mul_left N D) hco
  · rintro ⟨hr,⟨_,hcD⟩,⟨⟨_,hcN⟩,ha⟩⟩
    exact ⟨hr,hcD.mul_right hcN,ha⟩

theorem witness_congr (R x y : ℕ) (h : x ≡ y [MOD R]) :
    Bad cfg x R ↔ Bad cfg y R := by
  calc
    Bad cfg x R ↔ Bad cfg (x%R) R := (witness_mod cfg x R).symm
    _ ↔ Bad cfg (y%R) R := by rw [show x%R=y%R from h]
    _ ↔ Bad cfg y R := witness_mod cfg y R

theorem modulus_dvd_lcm (B R : ℕ) (hR : R ∈ witnessModuli B) : R ∣ Nat.lcmUpto B := by
  have hr := density_modulus_mem B R hR
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,hr.2.1⟩)

theorem primeFactors_subset_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.primeFactors ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpr,hd.trans h,hn⟩

/-- Free prime factors of R are assigned their complete prime-power blocks.
    The complementary block contains the base modulus and every non-neighbour. -/
theorem split_for_event (s : CRTState cfg B) (R : ℕ) (hR : R ∈ witnessModuli B) :
    ∃ D N : ℕ, 0 < D ∧ 0 < N ∧ D*N = Nat.lcmUpto B ∧ Nat.Coprime D N ∧
      s.M ∣ N ∧ R ∣ s.M*D ∧ D.primeFactors = s.free R ∧
      (∀ S ∈ witnessModuli B, ¬s.adjacent R S → S ∣ N) := by
  classical
  let L := Nat.lcmUpto B
  have hL : L ≠ 0 := Nat.lcmUpto_ne_zero B
  let F := s.free R
  let G := L.primeFactors \ F
  have hF : F ⊆ L.primeFactors := by
    intro q hq
    exact primeFactors_subset_of_dvd hL (modulus_dvd_lcm B R hR) (Finset.mem_sdiff.mp hq).1
  have hG : G ⊆ L.primeFactors := Finset.sdiff_subset
  let D := block L F
  let N := block L G
  have hD : 0 < D := block_pos L F hF
  have hN : 0 < N := block_pos L G hG
  have hDN : D*N = L := block_split L hL F hF
  have hco : Nat.Coprime D N := block_coprime L F hF
  have hMsub : s.M.primeFactors ⊆ G := by
    intro q hq
    refine Finset.mem_sdiff.mpr ⟨primeFactors_subset_of_dvd hL s.hdvd hq,?_⟩
    intro hqF
    exact (Finset.mem_sdiff.mp hqF).2 hq
  have hMN : s.M ∣ N := dvd_block L s.M hL s.hM.ne' s.hdvd G hG hMsub
  have hRR : R ∣ s.M*D := by
    have hR0 := (density_modulus_mem B R hR).1.ne'
    apply (Nat.factorization_le_iff_dvd hR0 (mul_ne_zero s.hM.ne' hD.ne')).mp
    have hRL := (Nat.factorization_le_iff_dvd hR0 hL).mpr (modulus_dvd_lcm B R hR)
    intro q
    rw [Nat.factorization_mul s.hM.ne' hD.ne',Finsupp.add_apply]
    by_cases hq : q ∈ R.primeFactors
    · by_cases hqM : q ∈ s.M.primeFactors
      · have hpr := Nat.prime_of_mem_primeFactors hq
        have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hpr.ne_zero) s.hM.ne').mpr (s.hfull q hqM) q
        rw [Nat.factorization_pow_self hpr] at hf
        have hlog : L.factorization q = Nat.log q B := Nat.factorization_lcmUpto B hpr
        have h := hRL q
        rw [hlog] at h
        omega
      · have hqF : q ∈ F := Finset.mem_sdiff.mpr ⟨hq,hqM⟩
        change R.factorization q ≤ s.M.factorization q+(block L F).factorization q
        rw [block_factor L F hF,if_pos hqF]
        have h := hRL q
        omega
    · have hz : R.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rwa [Nat.support_factorization]
      rw [hz]
      exact Nat.zero_le _
  refine ⟨D,N,hD,hN,hDN,hco,hMN,hRR,block_primeFactors L F hF,?_⟩
  intro S hS hnon
  apply dvd_block L S hL (density_modulus_mem B S hS).1.ne' (modulus_dvd_lcm B S hS) G hG
  intro q hq
  refine Finset.mem_sdiff.mpr ⟨primeFactors_subset_of_dvd hL (modulus_dvd_lcm B S hS) hq,?_⟩
  intro hqF
  exact hnon ⟨q,hqF,Finset.mem_sdiff.mpr ⟨hq,(Finset.mem_sdiff.mp hqF).2⟩⟩

/-- Concrete joint independence: no probabilistic hypothesis is used.
    Bad cfg R depends only on its free block after the fixed congruence,
    whereas the joint avoidance of all non-neighbours depends on the other block. -/
theorem independent (s : CRTState cfg B) (R : ℕ) (hR : R ∈ witnessModuli B)
    (J : Finset ℕ) (hJ : J ⊆ witnessModuli B) (_ : R ∉ J)
    (hnon : ∀ S ∈ J, ¬ s.adjacent R S) :
    ESCDepthFiniteLLL.mass (residueSpace B s.M s.a)
      (ESCDepthFiniteLLL.hit (residueSpace B s.M s.a) (fun R r => Bad cfg r R) R J) =
      s.prob R * ESCDepthFiniteLLL.A (residueSpace B s.M s.a) (fun R r => Bad cfg r R) J := by
  classical
  obtain ⟨D,N,hD,hN,hDN,hco,hMN,hRR,hDF,hother⟩ := s.split_for_event R hR
  let U := residueSpace B s.M s.a
  let S := unitsRange D
  let T := baseRange N s.M s.a
  have hrect : U = pair D N S T := s.residue_rectangle D N hDN hMN
  have hS : ∀ d ∈ S, d < D := fun d hd => Finset.mem_range.mp (Finset.mem_filter.mp hd).1
  have hT : ∀ n ∈ T, n < N := fun n hn => Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  obtain ⟨r,hr⟩ := s.hne
  have hr' := (mem_pair D N S T r).mp (hrect ▸ hr)
  have hSn : S.Nonempty := ⟨r%D,hr'.2.1⟩
  have hTn : T.Nonempty := ⟨r%N,hr'.2.2⟩
  let S' := S.filter (fun d => ∃ x ∈ U, x%D=d ∧ Bad cfg x R)
  let T' := T.filter (fun n => ∀ K ∈ J, ¬ Bad cfg n K)
  have hSS : S' ⊆ S := Finset.filter_subset _ _
  have hTT : T' ⊆ T := Finset.filter_subset _ _
  have hbad (x : ℕ) (hx : x ∈ U) : x%D ∈ S' ↔ Bad cfg x R := by
    constructor
    · intro hd
      obtain ⟨_,y,hy,hmod,hw⟩ := Finset.mem_filter.mp hd
      have hxM := (Finset.mem_filter.mp hx).2.2
      have hyM := (Finset.mem_filter.mp hy).2.2
      have hM : x ≡ y [MOD s.M] := hxM.trans hyM.symm
      have hD' : x ≡ y [MOD D] := hmod.symm
      have hMD : Nat.Coprime s.M D := (Nat.Coprime.coprime_dvd_right hMN hco).symm
      exact (witness_congr (cfg := cfg) R x y (((Nat.modEq_and_modEq_iff_modEq_mul hMD).mp ⟨hM,hD'⟩).of_dvd hRR)).mpr hw
    · intro hw
      have h := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact Finset.mem_filter.mpr ⟨h.2.1,x,hx,rfl,hw⟩
  have hav (x : ℕ) (hx : x ∈ U) : x%N ∈ T' ↔ ∀ K ∈ J, ¬ Bad cfg x K := by
    have he (K : ℕ) (hK : K ∈ J) : Bad cfg (x%N) K ↔ Bad cfg x K := by
      have hn : K ∣ N := hother K (hJ hK) (hnon K hK)
      have h : x%N ≡ x [MOD N] := by simp [Nat.ModEq]
      exact witness_congr (cfg := cfg) K (x%N) x (h.of_dvd hn)
    constructor
    · intro h K hK hw
      exact (Finset.mem_filter.mp h).2 K hK ((he K hK).mpr hw)
    · intro h
      have hh := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact Finset.mem_filter.mpr ⟨hh.2.2,fun K hK hw => h K hK ((he K hK).mp hw)⟩
  have hhit : ESCDepthFiniteLLL.hit U (fun R r => Bad cfg r R) R J = pair D N S' T' := by
    ext x
    rw [ESCDepthFiniteLLL.mem_hit,ESCDepthFiniteLLL.mem_avoid,mem_pair]
    constructor
    · rintro ⟨⟨hx,hJ'⟩,hw⟩
      have hh := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact ⟨hh.1,(hbad x hx).mpr hw,(hav x hx).mpr hJ'⟩
    · rintro ⟨hx,hxs,hxt⟩
      have hxU : x ∈ U := by rw [hrect]; exact (mem_pair D N S T x).mpr ⟨hx,hSS hxs,hTT hxt⟩
      exact ⟨⟨hxU,(hav x hxU).mp hxt⟩,(hbad x hxU).mp hxs⟩
  have hhit0 : ESCDepthFiniteLLL.hit U (fun R r => Bad cfg r R) R ∅ = pair D N S' T := by
    ext x
    rw [ESCDepthFiniteLLL.mem_hit,ESCDepthFiniteLLL.mem_avoid,mem_pair]
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
    constructor
    · rintro ⟨hx,hw⟩
      have hh := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact ⟨hh.1,(hbad x hx).mpr hw,hh.2.2⟩
    · rintro ⟨hx,hxs,hxt⟩
      have hxU : x ∈ U := by rw [hrect]; exact (mem_pair D N S T x).mpr ⟨hx,hSS hxs,hxt⟩
      exact ⟨hxU,(hbad x hxU).mp hxs⟩
  have havset : ESCDepthFiniteLLL.avoid U (fun R r => Bad cfg r R) J = pair D N S T' := by
    ext x
    rw [ESCDepthFiniteLLL.mem_avoid,mem_pair]
    constructor
    · rintro ⟨hx,hJ'⟩
      have hh := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact ⟨hh.1,hh.2.1,(hav x hx).mpr hJ'⟩
    · rintro ⟨hx,hxs,hxt⟩
      have hxU : x ∈ U := by rw [hrect]; exact (mem_pair D N S T x).mpr ⟨hx,hxs,hTT hxt⟩
      exact ⟨hxU,(hav x hxU).mp hxt⟩
  change ESCDepthFiniteLLL.mass U (ESCDepthFiniteLLL.hit U (fun R r => Bad cfg r R) R J) =
    ESCDepthFiniteLLL.mass U (ESCDepthFiniteLLL.hit U (fun R r => Bad cfg r R) R ∅) *
      ESCDepthFiniteLLL.mass U (ESCDepthFiniteLLL.avoid U (fun R r => Bad cfg r R) J)
  rw [hhit,hhit0,havset,hrect]
  exact pair_mass_mul D N hD hN hco S T S' T' hS hT hSS hTT hSn hTn

#print axioms split_for_event
#print axioms independent
end CRTState


/-- CRT facts still needed for the actual residue space. No survival or
    final existence conclusion occurs in these fields. `refinements` is the
    exact fiber-average statement for fixing one free prime to a square.
    Joint independence is proved above, rather than assumed in the model. -/
structure CRTFiberModel (cfg : Config) (B : ℕ) (H : ℝ) where
  initial : ∃ s : CRTState cfg B, s.count ≤ 4 ∧ s.pot ≤ H
  refinements : ∀ s : CRTState cfg B, ∀ q : ℕ, CRTState.threshold B < s.load q →
    ∃ (V : Finset ℕ) (next : ℕ → CRTState cfg B), V.Nonempty ∧
      (∀ t ∈ V, (next t).count ≤ s.count+1 ∧ ∀ R ∈ witnessModuli B,
        (next t).dimension R = if q ∈ s.free R then s.dimension R-1 else s.dimension R) ∧
      (∀ R ∈ witnessModuli B, q ∈ s.free R →
        (∑ t ∈ V,(next t).prob R)/(V.card:ℝ) ≤ 2*s.prob R) ∧
      (∀ R ∈ witnessModuli B, q ∉ s.free R →
        (∑ t ∈ V,(next t).prob R)/(V.card:ℝ) = s.prob R)
/-- Choose one heavy-coordinate refinement via the average potential. -/
theorem crt_refinement_step (model : CRTFiberModel cfg B H) (s : CRTState cfg B)
    (q : ℕ) (hq : CRTState.threshold B < s.load q) :
    ∃ t : CRTState cfg B, t.count ≤ s.count+1 ∧ t.pot ≤ s.pot-dropFactor cfg*s.load q := by
  classical
  obtain ⟨V,next,hV,hVdim,hVhit,hVmiss⟩ := model.refinements s q hq
  let v (R : ℕ) : ℝ := (∑ t ∈ V,(next t).prob R)/(V.card:ℝ)
  let hit (R : ℕ) : Bool := decide (q ∈ s.free R)
  let d' (R : ℕ) := if hit R then s.dimension R-1 else s.dimension R
  have hdim : ∀ t ∈ V, ∀ R ∈ witnessModuli B, (next t).dimension R = d' R := by
    intro t ht R hR
    simpa [d',hit] using (hVdim t ht).2 R hR
  have hdrop := potential_drop (cfg := cfg) (witnessModuli B) hit s.dimension s.prob v
    (fun R _ h => by
      have hm : q ∈ s.free R := by simpa [hit] using h
      exact Finset.card_pos.mpr ⟨q,hm⟩)
    (fun R hR h => hVhit R hR (by simpa [hit] using h))
    (fun R hR h => hVmiss R hR (by simpa [hit] using h))
  have hdrop' : potential cfg (witnessModuli B) d' v ≤ s.pot-dropFactor cfg*s.load q := by
    simpa [d',hit,CRTState.pot,CRTState.load,CRTState.weight] using hdrop
  have havg : (∑ t ∈ V,(next t).pot)/(V.card:ℝ) = potential cfg (witnessModuli B) d' v := by
    unfold CRTState.pot potential
    rw [Finset.sum_div]
    calc
      _ = ∑ t ∈ V,∑ R ∈ witnessModuli B,
          cfg.c^(d' R)*(next t).prob R/(V.card:ℝ) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro R hR
        rw [hdim t ht R hR]
      _ = ∑ R ∈ witnessModuli B,∑ t ∈ V,
          cfg.c^(d' R)*(next t).prob R/(V.card:ℝ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro R _
        dsimp [v]
        rw [← Finset.sum_div,← Finset.mul_sum]
        ring
  have hmean := havg.le.trans hdrop'
  have hcard : 0 < (V.card:ℝ) := by exact_mod_cast hV.card_pos
  let bound := s.pot-dropFactor cfg*s.load q
  have hex : ∃ t ∈ V, (next t).pot ≤ bound := by
    by_contra hn
    push_neg at hn
    have hlt : (∑ _t ∈ V,bound) < ∑ t ∈ V,(next t).pot := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact hV
      · intro t ht
        exact hn t ht
    have hle : (∑ t ∈ V,(next t).pot) ≤ bound*(V.card:ℝ) := (div_le_iff₀ hcard).mp hmean
    simp only [Finset.sum_const,nsmul_eq_mul] at hlt
    linarith
  obtain ⟨t,ht,hbound⟩ := hex
  exact ⟨next t,(hVdim t ht).1,hbound⟩

/-- The descent, its logarithmic cost bound, and the local lemma now imply
    the original FixedCRT conclusion from the concrete fiber facts. -/
theorem fixed_crt_from_fibers (B : ℕ) (hB : 840 ≤ B) (H : ℝ) (hH : 1 ≤ H)
    (model : CRTFiberModel cfg B H) : Nonempty (FixedCRT cfg B H) := by
  classical
  have hlog : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ B by omega))
  let L : ℝ := 1+Real.log (B:ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  let δ := CRTState.threshold B * dropFactor cfg
  have hd : 0 < dropFactor cfg := dropFactor_pos cfg
  have hδ : 0 < δ := mul_pos (CRTState.threshold_pos B (by omega)) hd
  obtain ⟨s,hs0,hsH⟩ := model.initial
  let n := ⌊H/δ⌋₊+1
  have hn : H < (n:ℝ)*δ := by
    apply (div_lt_iff₀ hδ).mp
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one _
  have hnUpper : (n:ℝ) ≤ (64/dropFactor cfg)*H+1 := by
    have hf := Nat.floor_le (div_nonneg (show 0 ≤ H by linarith) hδ.le)
    have he : H/δ = (64/dropFactor cfg)*H := by
      dsimp [δ,CRTState.threshold,L]
      field_simp [hd.ne']
      <;> ring
    dsimp [n]
    push_cast
    rw [he]
    rw [he] at hf
    linarith only [hf]
  let step (x y : CRTState cfg B) : Prop := y.count ≤ x.count+1
  have hsstep : ∀ x : CRTState cfg B, ¬ x.terminal →
      ∃ y, step x y ∧ y.pot ≤ x.pot-δ := by
    intro x hx
    unfold CRTState.terminal at hx
    push_neg at hx
    obtain ⟨q,hq⟩ := hx
    obtain ⟨y,hy,hy'⟩ := crt_refinement_step model x q hq
    refine ⟨y,hy,?_⟩
    dsimp [δ]
    have hh := mul_le_mul_of_nonneg_left hq.le hd.le
    nlinarith only [hy',hh]
  obtain ⟨t,htt,htpot,htcount⟩ := descent_size_bound CRTState.pot CRTState.count
    CRTState.terminal step δ hδ CRTState.pot_nonneg hsstep
    (fun _ _ h => h) n s (hsH.trans_lt hn)
  have htH : t.pot ≤ H := htpot.trans hsH
  let C : ℝ := 64/dropFactor cfg+5
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcnt : (t.count:ℝ) ≤ C*H := by
    have hh : (t.count:ℝ) ≤ (s.count:ℝ)+(n:ℝ) := by exact_mod_cast htcount
    have h4 : (s.count:ℝ) ≤ 4 := by exact_mod_cast hs0
    have hHL : 1 ≤ H := hH
    dsimp [C]
    nlinarith only [hh,h4,hnUpper,hHL]
  have hsize : Real.log (t.M:ℝ) ≤ C*H*L := by
    calc
      _ ≤ (t.count:ℝ)*Real.log (B:ℝ) := t.hlog
      _ ≤ (C*H)*Real.log (B:ℝ) := mul_le_mul_of_nonneg_right hcnt hlog
      _ ≤ (C*H)*L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
      _ = _ := by ring
  have hx : ∀ R ∈ witnessModuli B, 0 ≤ t.weight R ∧ t.weight R ≤ 1 := by
    intro R hR; exact ⟨t.weight_nonneg R,(t.weight_small htt R hR).trans (by norm_num)⟩
  have hl := V10AsymmetricLLL.finite_asymmetric (residueSpace B t.M t.a) t.hne
    (witnessModuli B) (fun R r => Bad cfg r R) t.adjacent t.weight hx
    (t.asymmetric_condition htt) (t.independent)
  have he := lll_product_exp (witnessModuli B) (fun R=>t.weight R/2) (fun R hR=>by
    have h := t.weight_small htt R hR; constructor <;> linarith [t.weight_nonneg R])
  have he' : Real.exp (-2*t.pot) ≤ ∏ R ∈ witnessModuli B,(1-t.weight R) := by
    have heq : (∑ R ∈ witnessModuli B,t.weight R)=t.pot := rfl
    rw [← Finset.sum_div,heq,show -(4:ℝ)*(t.pot/2)= -2*t.pot by ring] at he
    simpa only [show ∀ z : ℝ, 2*(z/2)=z by intro z; ring] using he
  have hsurv : Real.exp (-4*H) ≤ survival cfg B t.M t.a := by
    rw [← t.avoidance_eq_survival]
    exact (Real.exp_le_exp.mpr (by linarith [htH])).trans (he'.trans hl)
  exact ⟨⟨t.M,t.a,t.hM,t.hdvd,t.h840,t.ha,t.hcop,t.hbase,t.hfull,hsize,hsurv⟩⟩

/-! Concrete construction of the CRT fibers. -/
namespace CRTState
open ESCDepthCRTCounting

private theorem mem_reduced (n r : ℕ) : r ∈ reducedRange n ↔ r < n ∧ Nat.Coprime r n := by
  simp [reducedRange]

private theorem fiber_card_real (B M a : ℕ) (hM : 0 < M)
    (hd : M ∣ Nat.lcmUpto B) (ha : a ∈ reducedRange M) :
    ((residueSpace B M a).card : ℝ) = ((Nat.lcmUpto B).totient:ℝ)/(M.totient:ℝ) := by
  have he : residueSpace B M a = (reducedRange (Nat.lcmUpto B)).filter (fun r => r%M=a) := by
    ext r; simp [residueSpace,reducedRange,and_assoc]
  have hh := reduced_fiber_ratio (Nat.lcmUpto B) M a (Nat.lcmUpto_pos B) hM hd ha
  rw [← he] at hh
  have hL : 0 < ((Nat.lcmUpto B).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hφ : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  apply (eq_div_iff hφ.ne').mpr
  rw [inv_eq_one_div] at hh
  have h := (div_eq_div_iff hL.ne' hφ.ne').mp hh
  simpa using h

private theorem fiber_nonempty (B M a : ℕ) (hM : 0 < M)
    (hd : M ∣ Nat.lcmUpto B) (ha : a ∈ reducedRange M) : (residueSpace B M a).Nonempty := by
  apply Finset.card_pos.mp
  have h := fiber_card_real B M a hM hd ha
  have hL : 0 < ((Nat.lcmUpto B).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hφ : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hp : 0 < ((residueSpace B M a).card:ℝ) := by rw [h]; positivity
  exact_mod_cast hp

private theorem jacobi_congr_nat (q r a : ℕ) (h : r ≡ a [MOD q]) :
    jacobiSym (r:ℤ) q = jacobiSym (a:ℤ) q := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show r%q=a%q from h)

/-- A saturated block and a square residue determine a genuine state. -/
private def make (B M a c : ℕ) (hM : 0 < M) (hd : M ∣ Nat.lcmUpto B)
    (h840 : 840 ∣ M) (ha : a ∈ reducedRange M) (hbase : a%840=1)
    (hf : ∀ q ∈ M.primeFactors, q^(Nat.log q B) ∣ M)
    (hlog : Real.log (M:ℝ) ≤ (c:ℝ)*Real.log (B:ℝ))
    (hsq : ∀ q ∈ M.primeFactors, q ≠ 2 → jacobiSym (a:ℤ) q = 1) : CRTState cfg B where
  M := M
  a := a
  hM := hM
  hdvd := hd
  h840 := h840
  ha := ((mem_reduced M a).mp ha).1
  hcop := ((mem_reduced M a).mp ha).2
  hbase := hbase
  hfull := hf
  count := c
  hlog := hlog
  hne := fiber_nonempty B M a hM hd ha
  hfixed := by
    intro r hr q hq hq2
    have h : r ≡ a [MOD M] := (Finset.mem_filter.mp hr).2.2.trans (Nat.mod_eq_of_lt ((mem_reduced M a).mp ha).1).symm
    rw [jacobi_congr_nat q r a (h.of_dvd (Nat.dvd_of_mem_primeFactors hq))]
    exact hsq q hq hq2

private theorem prob_eq (s : CRTState cfg B) (R : ℕ) :
    s.prob R = (((residueSpace B s.M s.a).filter (fun r => Bad cfg r R)).card:ℝ)/
      ((residueSpace B s.M s.a).card:ℝ) := by
  simp [prob,ESCDepthFiniteLLL.u,ESCDepthFiniteLLL.mass,ESCDepthFiniteLLL.hit,ESCDepthFiniteLLL.avoid]

/-- A union of equal nonempty fibers: averaging their probabilities is exactly
    the uniform probability on the union. No probability-measure axioms. -/
private theorem fiber_average (B M : ℕ) (hM : 0 < M) (hd : M ∣ Nat.lcmUpto B)
    (A : Finset ℕ) (hA : A ⊆ reducedRange M) (hn : A.Nonempty) (P : ℕ → Prop) :
    let U := (reducedRange (Nat.lcmUpto B)).filter (fun r => r%M ∈ A)
    (∑ a ∈ A, (((residueSpace B M a).filter P).card:ℝ)/((residueSpace B M a).card:ℝ))/(A.card:ℝ) =
      ((U.filter P).card:ℝ)/(U.card:ℝ) := by
  classical
  dsimp only
  let L := Nat.lcmUpto B
  let U := (reducedRange L).filter (fun r => r%M ∈ A)
  let c : ℝ := (L.totient:ℝ)/(M.totient:ℝ)
  have hc : 0 < c := by
    dsimp [c,L]
    exact div_pos (by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B))
      (by exact_mod_cast Nat.totient_pos.mpr hM)
  have ha0 : 0 < (A.card:ℝ) := by exact_mod_cast hn.card_pos
  have hcard (P : ℕ → Prop) :
      (∑ a ∈ A, ((residueSpace B M a).filter P).card) = (U.filter P).card := by
    let T := (reducedRange L).filter P
    have hh := Finset.sum_card_fiberwise_eq_card_filter T A (fun r => r%M)
    have he (a : ℕ) : (residueSpace B M a).filter P = T.filter (fun r => r%M=a) := by
      ext r; simp [residueSpace,T,reducedRange,L]; tauto
    have hu : U.filter P = T.filter (fun r => r%M ∈ A) := by
      ext r; simp [U,T]; tauto
    simpa only [he,hu] using hh
  have htotal : (U.card:ℝ) = (A.card:ℝ)*c := by
    have h := hcard (fun _ => True)
    simp only [Finset.filter_true] at h
    have hh : (∑ a ∈ A, ((residueSpace B M a).card:ℝ)) = (U.card:ℝ) := by exact_mod_cast h
    rw [Finset.sum_congr rfl (fun a ha => fiber_card_real B M a hM hd (hA ha))] at hh
    simpa [c,L,nsmul_eq_mul] using hh.symm
  rw [Finset.sum_congr rfl (fun a ha => by rw [fiber_card_real B M a hM hd (hA ha)])]
  rw [← Finset.sum_div]
  have hs : (∑ a ∈ A, (((residueSpace B M a).filter P).card:ℝ)) = ((U.filter P).card:ℝ) := by exact_mod_cast hcard P
  rw [hs,htotal]
  change ((U.filter P).card:ℝ) / c / (A.card:ℝ) = ((U.filter P).card:ℝ) / ((A.card:ℝ)*c)
  rw [div_div,mul_comm c]

/-- At least half the reduced classes modulo D have Jacobi sign +1 at a
    divisor q. Multiplication by a negative-sign unit injects the complement. -/
private theorem square_half (D q : ℕ) (hD : 0 < D) (hq : q.Prime) (hqd : q ∣ D) :
    (reducedRange D).card ≤ 2*((reducedRange D).filter (fun (r : ℕ) => jacobiSym (r:ℤ) q=1)).card := by
  classical
  let A := reducedRange D
  let S := A.filter (fun (r : ℕ) => jacobiSym (r:ℤ) q=1)
  let T := A.filter (fun (r : ℕ) => jacobiSym (r:ℤ) q≠1)
  have hsum : S.card+T.card=A.card := Finset.card_filter_add_card_filter_not (s := A) (fun (r : ℕ) => jacobiSym (r:ℤ) q=1)
  have hneg (r : ℕ) (hr : r ∈ T) : jacobiSym (r:ℤ) q = -1 := by
    have hco := Nat.Coprime.coprime_dvd_right hqd ((mem_reduced D r).mp (Finset.mem_filter.mp hr).1).2
    have hg : (r:ℤ).gcd (q:ℤ)=1 := by simpa [Nat.Coprime,Int.gcd_natCast_natCast] using hco
    exact (jacobiSym.eq_one_or_neg_one hg).resolve_left (Finset.mem_filter.mp hr).2
  have hTS : T.card ≤ S.card := by
    by_cases hn : T.Nonempty
    · obtain ⟨c,hc⟩ := hn
      have hcc := ((mem_reduced D c).mp (Finset.mem_filter.mp hc).1).2
      apply Finset.card_le_card_of_injOn (fun r => (c*r)%D)
      · intro r hr
        have hrc := ((mem_reduced D r).mp (Finset.mem_filter.mp hr).1).2
        apply Finset.mem_filter.mpr
        refine ⟨(mem_reduced D _).mpr ⟨Nat.mod_lt _ hD,(mod_coprime _ _).mpr ((hcc.symm.mul_right hrc.symm).symm)⟩,?_⟩
        have hm : (c*r)%D ≡ c*r [MOD D] := by simp [Nat.ModEq]
        rw [jacobi_congr_nat q _ _ (hm.of_dvd hqd),Nat.cast_mul,jacobiSym.mul_left,hneg c hc,hneg r hr]
        norm_num
      · intro r hr v hv he
        have hm : c*r ≡ c*v [MOD D] := he
        have h := Nat.ModEq.cancel_left_of_coprime (show D.gcd c=1 from hcc.symm) hm
        exact h.eq_of_lt_of_lt ((mem_reduced D r).mp (Finset.mem_filter.mp hr).1).1
          ((mem_reduced D v).mp (Finset.mem_filter.mp hv).1).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp
  change A.card ≤ 2*S.card
  omega

private theorem block_full (B : ℕ) (F : Finset ℕ) (hF : F ⊆ (Nat.lcmUpto B).primeFactors) :
    ∀ q ∈ (block (Nat.lcmUpto B) F).primeFactors, q^(Nat.log q B) ∣ block (Nat.lcmUpto B) F := by
  intro q hq
  rw [block_primeFactors _ _ hF] at hq
  have hp := Nat.prime_of_mem_primeFactors (hF hq)
  rw [← Nat.factorization_lcmUpto B hp]
  exact Finset.dvd_prod_of_mem (fun p => p^((Nat.lcmUpto B).factorization p)) hq

private theorem block_log (B : ℕ) (F : Finset ℕ) (hF : F ⊆ (Nat.lcmUpto B).primeFactors) :
    Real.log (block (Nat.lcmUpto B) F:ℝ) ≤ (F.card:ℝ)*Real.log (B:ℝ) := by
  unfold block
  rw [Nat.cast_prod,Real.log_prod]
  · rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors (hF hq)
    rw [Nat.factorization_lcmUpto B hp]
    have hB0 : B ≠ 0 := by
      intro h
      have hh := hF hq
      subst B
      simpa [Nat.lcmUpto] using hh
    exact Real.log_le_log (by exact_mod_cast (pow_pos hp.pos (Nat.log q B))) (by exact_mod_cast Nat.pow_log_le_self q hB0)
  · intro q hq
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hF hq)).ne_zero

/-- Initial conditioning costs at most phi(840), and not the size of the
    full prime-power block. -/
private theorem initial_prob_bound (B : ℕ) (hB : 840 ≤ B) (R : ℕ) (hR : R ∈ witnessModuli B) :
    (((residueSpace B 840 1).filter (fun r => Bad cfg r R)).card:ℝ)/((residueSpace B 840 1).card:ℝ)
      ≤ 840*((cfg.W R).card:ℝ)/(R.totient:ℝ) := by
  classical
  let L := Nat.lcmUpto B
  have h840 : 840 ∣ L := by
    unfold L Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by decide,hB⟩)
  have h1 : 1 ∈ reducedRange 840 := (mem_reduced 840 1).mpr ⟨by decide,by decide⟩
  have hf := fiber_card_real B 840 1 (by decide) h840 h1
  have hp := reduced_uniform_projection L R (Nat.lcmUpto_pos B) (density_modulus_mem B R hR).1
    (modulus_dvd_lcm B R hR) (fun r => Bad cfg r R)
  have he : ((reducedRange L).filter (fun r => Bad cfg (r%R) R)) = (reducedRange L).filter (fun r => Bad cfg r R) := by
    ext r; simp [witness_mod]
  rw [he] at hp
  have hsub : ((residueSpace B 840 1).filter (fun r => Bad cfg r R)) ⊆ (reducedRange L).filter (fun r => Bad cfg r R) := by
    intro r hr
    obtain ⟨h0,hw⟩ := Finset.mem_filter.mp hr
    obtain ⟨hlt,hc⟩ := Finset.mem_filter.mp h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlt,hc.1⟩,hw⟩
  have hR0 : 0 < R := (density_modulus_mem B R hR).1
  letI : NeZero R := ⟨hR0.ne'⟩
  have hw : ((reducedRange R).filter (fun r => Bad cfg r R)).card ≤ (cfg.W R).card := by
    apply Finset.card_le_card_of_injOn (fun r : ℕ => (r : ZMod R))
    · intro r hr
      exact (Finset.mem_filter.mp hr).2.2.2
    · intro r hr t ht he
      have hrlt := (mem_reduced R r).mp (Finset.mem_filter.mp hr).1
      have htlt := (mem_reduced R t).mp (Finset.mem_filter.mp ht).1
      have hv := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt hrlt.1, ZMod.val_natCast_of_lt htlt.1] at hv
  have hφ : 0 < (L.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)
  have hRφ : 0 < (R.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (density_modulus_mem B R hR).1
  rw [hf]
  calc
    _ ≤ (((reducedRange L).filter (fun r => Bad cfg r R)).card:ℝ)/((L.totient:ℝ)/(840:ℕ).totient) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ = (840:ℕ).totient * ((((reducedRange L).filter (fun r => Bad cfg r R)).card:ℝ)/(L.totient:ℝ)) := by
      field_simp [hφ.ne'] <;> ring
    _ = (840:ℕ).totient * ((((reducedRange R).filter (fun r => Bad cfg r R)).card:ℝ)/(R.totient:ℝ)) := by rw [hp]
    _ ≤ _ := by
      have h := (show ((840:ℕ).totient:ℝ) ≤ 840 by exact_mod_cast Nat.totient_le 840)
      have hw' : (((reducedRange R).filter (fun r => Bad cfg r R)).card:ℝ) ≤ (cfg.W R).card := by exact_mod_cast hw
      simp only [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul h hw' (by positivity) (by norm_num)) hRφ.le

/-- Construct the initial saturated CRT state by averaging over the lifts of
    the single class 1 modulo 840. -/
private theorem initial_state (B : ℕ) (hB : 840 ≤ B) (H : ℝ) (hD : weightedDensity cfg B ≤ H) :
    ∃ s : CRTState cfg B, s.count ≤ 4 ∧ s.pot ≤ H := by
  classical
  let L := Nat.lcmUpto B
  have hL := Nat.lcmUpto_ne_zero B
  have h840L : 840 ∣ L := by
    unfold L Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by decide,hB⟩)
  let F := (840:ℕ).primeFactors
  have hF : F ⊆ L.primeFactors := primeFactors_subset_of_dvd hL h840L
  let M := block L F
  have hM : 0 < M := block_pos L F hF
  have hML : M ∣ L := ⟨block L (L.primeFactors \ F), (block_split L hL F hF).symm⟩
  have h840M : 840 ∣ M := dvd_block L 840 hL (by decide) h840L F hF (fun _ h => h)
  have hMF : M.primeFactors = F := block_primeFactors L F hF
  have hFc : F.card = 4 := by
    have h2 : Nat.Prime 2 := by norm_num
    have h3 : Nat.Prime 3 := by norm_num
    have h5 : Nat.Prime 5 := by norm_num
    have h7 : Nat.Prime 7 := by norm_num
    change (Nat.primeFactors (((2:ℕ)^3*3)*5*7)).card = 4
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), h2.primeFactors,h3.primeFactors,h5.primeFactors,h7.primeFactors]
    decide
  let A := (reducedRange M).filter (fun a => a%840=1)
  have hA : A ⊆ reducedRange M := Finset.filter_subset _ _
  have hn : A.Nonempty := by
    refine ⟨1,Finset.mem_filter.mpr ⟨(mem_reduced M 1).mpr ⟨?_,(by simp : Nat.Coprime 1 M)⟩,by decide⟩⟩
    have h := Nat.le_of_dvd hM h840M
    omega
  have hsquare (a : ℕ) (ha : a ∈ A) (q : ℕ) (hq : q ∈ M.primeFactors) (_ : q ≠ 2) :
      jacobiSym (a:ℤ) q = 1 := by
    have hq' : q ∈ (840:ℕ).primeFactors := by rw [hMF] at hq; exact hq
    have hmod : a ≡ 1 [MOD 840] := (Finset.mem_filter.mp ha).2
    rw [jacobi_congr_nat q a 1 (hmod.of_dvd (Nat.dvd_of_mem_primeFactors hq')),Nat.cast_one,jacobiSym.one_left]
  let g (a : ℕ) (ha : a ∈ A) : CRTState cfg B :=
    make B M a 4 hM hML h840M (hA ha) (Finset.mem_filter.mp ha).2 (block_full B F hF)
      (by simpa [hFc] using block_log B F hF) (hsquare a ha)
  let s0 := g (Classical.choose hn) (Classical.choose_spec hn)
  let next (a : ℕ) : CRTState cfg B := if ha : a ∈ A then g a ha else s0
  have hnext (a : ℕ) (ha : a ∈ A) : next a = g a ha := dif_pos ha
  have hdata (a : ℕ) (ha : a ∈ A) : (next a).M=M ∧ (next a).a=a ∧ (next a).count=4 := by
    rw [hnext a ha]; exact ⟨rfl,rfl,rfl⟩
  have hU : (reducedRange L).filter (fun r => r%M ∈ A) = residueSpace B 840 1 := by
    ext r
    simp only [Finset.mem_filter,A,mem_reduced,residueSpace,Finset.mem_range]
    rw [Nat.mod_mod_of_dvd _ h840M,mod_coprime]
    constructor
    · rintro ⟨⟨hr,hco⟩,⟨_,_⟩,ha⟩; exact ⟨hr,hco,ha⟩
    · rintro ⟨hr,hco,ha⟩
      exact ⟨⟨hr,hco⟩,⟨Nat.mod_lt _ hM,Nat.Coprime.coprime_dvd_right hML hco⟩,ha⟩
  have hmean (R : ℕ) (hR : R ∈ witnessModuli B) :
      (∑ a ∈ A,(next a).prob R)/(A.card:ℝ) ≤ 840*((cfg.W R).card:ℝ)/(R.totient:ℝ) := by
    have hv := fiber_average B M hM hML A hA hn (fun r => Bad cfg r R)
    dsimp only at hv
    rw [hU] at hv
    rw [Finset.sum_congr rfl (fun a ha => by rw [prob_eq,(hdata a ha).1,(hdata a ha).2.1]),hv]
    exact initial_prob_bound (cfg := cfg) B hB R hR
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast hn.card_pos
  have hcWeight : 0 ≤ cfg.c := by linarith [cfg.hc]
  have hpot : (∑ a ∈ A,(next a).pot)/(A.card:ℝ) ≤ weightedDensity cfg B := by
    unfold pot potential weightedDensity
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ a ∈ A, (∑ R ∈ witnessModuli B, cfg.c^R.primeFactors.card*(next a).prob R)/(A.card:ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        apply div_le_div_of_nonneg_right _ hc.le
        apply Finset.sum_le_sum
        intro R hR
        apply mul_le_mul_of_nonneg_right _ ((next a).prob_nonneg R)
        exact pow_le_pow_right₀ (by linarith [cfg.hc]) (Finset.card_le_card (Finset.sdiff_subset : (next a).free R ⊆ R.primeFactors))
      _ = ∑ R ∈ witnessModuli B,cfg.c^R.primeFactors.card*((∑ a ∈ A,(next a).prob R)/(A.card:ℝ)) := by
        simp only [Finset.sum_div]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro R _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro R hR
        calc
          _ ≤ cfg.c^R.primeFactors.card*(840*((cfg.W R).card:ℝ)/(R.totient:ℝ)) :=
            mul_le_mul_of_nonneg_left (hmean R hR) (by positivity)
          _ = _ := by ring
  have hex : ∃ a ∈ A, (next a).pot ≤ H := by
    by_contra hh
    push_neg at hh
    have hlt : (∑ _a ∈ A,H) < ∑ a ∈ A,(next a).pot :=
      Finset.sum_lt_sum_of_nonempty hn (fun a ha => hh a ha)
    have hle := (div_le_iff₀ hc).mp (hpot.trans hD)
    simp only [Finset.sum_const,nsmul_eq_mul] at hlt
    linarith
  obtain ⟨a,ha,hpa⟩ := hex
  exact ⟨next a,by rw [(hdata a ha).2.2],hpa⟩

/-- If a new state fixes only coordinates outside the free support of R,
    the probability of R is unchanged. This is an exact CRT rectangle count. -/
private theorem prob_same_on_complement (s t : CRTState cfg B) (R : ℕ) (hR : R ∈ witnessModuli B)
    (hMt : s.M ∣ t.M) (ha : t.a % s.M = s.a)
    (hdis : ∀ q ∈ s.free R, q ∉ t.M.primeFactors) : t.prob R=s.prob R := by
  classical
  obtain ⟨D,N,hD,hN,hDN,hco,hMN,hRR,hDF,hother⟩ := s.split_for_event R hR
  have hNt : t.M ∣ N := by
    have hL : Nat.lcmUpto B ≠ 0 := Nat.lcmUpto_ne_zero B
    have htf := (Nat.factorization_le_iff_dvd t.hM.ne' hL).mpr t.hdvd
    apply (Nat.factorization_le_iff_dvd t.hM.ne' hN.ne').mp
    intro q
    by_cases hq : q ∈ t.M.primeFactors
    · have hqD : q ∉ D.primeFactors := by
        rw [hDF]
        exact fun h => hdis q h hq
      have hz : D.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rwa [Nat.support_factorization]
      have hfactor := congrArg (fun n : ℕ => n.factorization q) hDN
      rw [Nat.factorization_mul hD.ne' hN.ne',Finsupp.add_apply,hz,zero_add] at hfactor
      rw [hfactor]
      exact htf q
    · have hz : t.M.factorization q=0 := by
        apply Finsupp.notMem_support_iff.mp
        rwa [Nat.support_factorization]
      rw [hz]; exact Nat.zero_le _
  let U := residueSpace B s.M s.a
  let V := residueSpace B t.M t.a
  have hVU : V ⊆ U := by
    intro r hr
    have hh := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨hh.1,hh.2.1,?_⟩
    rw [← Nat.mod_mod_of_dvd r hMt,hh.2.2,ha]
  let S := unitsRange D
  let T := baseRange N s.M s.a
  let T' := baseRange N t.M t.a
  let S' := S.filter (fun d => ∃ x ∈ U, x%D=d ∧ Bad cfg x R)
  have hrect : U = pair D N S T := s.residue_rectangle D N hDN hMN
  have hrect' : V = pair D N S T' := t.residue_rectangle D N hDN hNt
  have hS : ∀ d ∈ S, d < D := fun d hd => Finset.mem_range.mp (Finset.mem_filter.mp hd).1
  have hS' : ∀ d ∈ S', d < D := fun d hd => hS d (Finset.mem_filter.mp hd).1
  have hT : ∀ n ∈ T, n < N := fun n hn => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hT' : ∀ n ∈ T', n < N := fun n hn => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hbad (x : ℕ) (hx : x ∈ U) : x%D ∈ S' ↔ Bad cfg x R := by
    constructor
    · intro hd
      obtain ⟨_,y,hy,hmod,hw⟩ := Finset.mem_filter.mp hd
      have hxM := (Finset.mem_filter.mp hx).2.2
      have hyM := (Finset.mem_filter.mp hy).2.2
      have hM : x ≡ y [MOD s.M] := hxM.trans hyM.symm
      have hD' : x ≡ y [MOD D] := hmod.symm
      have hMD : Nat.Coprime s.M D := (Nat.Coprime.coprime_dvd_right hMN hco).symm
      exact (witness_congr (cfg := cfg) R x y (((Nat.modEq_and_modEq_iff_modEq_mul hMD).mp ⟨hM,hD'⟩).of_dvd hRR)).mpr hw
    · intro hw
      have h := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact Finset.mem_filter.mpr ⟨h.2.1,x,hx,rfl,hw⟩
  have hhit : U.filter (fun x => Bad cfg x R) = pair D N S' T := by
    ext x
    rw [Finset.mem_filter,mem_pair]
    constructor
    · rintro ⟨hx,hw⟩
      have hh := (mem_pair D N S T x).mp (hrect ▸ hx)
      exact ⟨hh.1,(hbad x hx).mpr hw,hh.2.2⟩
    · rintro ⟨hx,hxs,hxt⟩
      have hxU : x ∈ U := by rw [hrect]; exact (mem_pair D N S T x).mpr ⟨hx,(Finset.mem_filter.mp hxs).1,hxt⟩
      exact ⟨hxU,(hbad x hxU).mp hxs⟩
  have hhit' : V.filter (fun x => Bad cfg x R) = pair D N S' T' := by
    ext x
    rw [Finset.mem_filter,mem_pair]
    constructor
    · rintro ⟨hx,hw⟩
      have hh := (mem_pair D N S T' x).mp (hrect' ▸ hx)
      exact ⟨hh.1,(hbad x (hVU hx)).mpr hw,hh.2.2⟩
    · rintro ⟨hx,hxs,hxt⟩
      have hxV : x ∈ V := by rw [hrect']; exact (mem_pair D N S T' x).mpr ⟨hx,(Finset.mem_filter.mp hxs).1,hxt⟩
      exact ⟨hxV,(hbad x (hVU hxV)).mp hxs⟩
  have hcardU : U.card=S.card*T.card := by rw [hrect,pair_card D N hD hN hco S T hS hT]
  have hcardV : V.card=S.card*T'.card := by rw [hrect',pair_card D N hD hN hco S T' hS hT']
  have hUc : 0 < U.card := s.hne.card_pos
  have hVc : 0 < V.card := t.hne.card_pos
  rw [hcardU] at hUc; rw [hcardV] at hVc
  have hSn : (S.card:ℝ) ≠ 0 := by
    intro h
    have h' : S.card=0 := by exact_mod_cast h
    rw [h',zero_mul] at hUc
    omega
  have hTn : (T.card:ℝ) ≠ 0 := by
    intro h
    have h' : T.card=0 := by exact_mod_cast h
    rw [h',mul_zero] at hUc
    omega
  have hTn' : (T'.card:ℝ) ≠ 0 := by
    intro h
    have h' : T'.card=0 := by exact_mod_cast h
    rw [h',mul_zero] at hVc
    omega
  rw [prob_eq,prob_eq]
  change ((V.filter (fun x => Bad cfg x R)).card:ℝ)/(V.card:ℝ) =
    ((U.filter (fun x => Bad cfg x R)).card:ℝ)/(U.card:ℝ)
  rw [hhit',hhit,hcardV,hcardU,pair_card D N hD hN hco S' T' hS' hT',pair_card D N hD hN hco S' T hS' hT]
  push_cast
  field_simp [hSn,hTn,hTn'] <;> ring

/-- A heavy coordinate is a free prime, and its complete prime-power
    block can be adjoined to the current saturated modulus. -/
private theorem refinement_states (s : CRTState cfg B) (q : ℕ) (hq : threshold B < s.load q) :
    ∃ (A : Finset ℕ) (next : ℕ → CRTState cfg B), A.Nonempty ∧
      (∀ a ∈ A, (next a).count ≤ s.count+1 ∧ ∀ R ∈ witnessModuli B,
        (next a).dimension R = if q ∈ s.free R then s.dimension R-1 else s.dimension R) ∧
      (∀ R ∈ witnessModuli B, q ∈ s.free R →
        (∑ a ∈ A,(next a).prob R)/(A.card:ℝ) ≤ 2*s.prob R) ∧
      (∀ R ∈ witnessModuli B, q ∉ s.free R →
        (∑ a ∈ A,(next a).prob R)/(A.card:ℝ) = s.prob R) := by
  classical
  have hB : 1 ≤ B := by
    by_contra hn
    have hzero : B=0 := by omega
    subst B
    have hm := Nat.le_of_dvd (Nat.lcmUpto_pos 0) s.hdvd
    have h840 := Nat.le_of_dvd s.hM s.h840
    have hl : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
    omega
  have hfree : ∃ R ∈ witnessModuli B, q ∈ s.free R := by
    by_contra hn
    push_neg at hn
    have hz : s.load q = 0 := by
      unfold load
      exact Finset.sum_eq_zero (fun R hR => if_neg (hn R hR))
    rw [hz] at hq
    exact (not_lt_of_ge (threshold_pos B hB).le) hq
  obtain ⟨R,hR,hqR⟩ := hfree
  have hqP := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqR).1
  have hqM := (Finset.mem_sdiff.mp hqR).2
  let L := Nat.lcmUpto B
  have hL := Nat.lcmUpto_ne_zero B
  have hqL : q ∈ L.primeFactors := primeFactors_subset_of_dvd hL (modulus_dvd_lcm B R hR) (Finset.mem_sdiff.mp hqR).1
  let D := block L {q}
  have hsub : ({q}:Finset ℕ) ⊆ L.primeFactors := by simpa using hqL
  have hD := block_pos L {q} hsub
  have hDF : D.primeFactors={q} := block_primeFactors L {q} hsub
  have hDL : D ∣ L := ⟨block L (L.primeFactors \ {q}), (block_split L hL {q} hsub).symm⟩
  have hqD : q ∣ D := Nat.dvd_of_mem_primeFactors (by rw [hDF]; simp)
  have hco : Nat.Coprime s.M D := by
    by_contra hn
    obtain ⟨p,hp,hpm,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpD : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hD.ne'⟩
    rw [hDF,Finset.mem_singleton] at hpD
    subst p
    exact hqM (Nat.mem_primeFactors.mpr ⟨hqP,hpm,s.hM.ne'⟩)
  let M := s.M*D
  have hM : 0 < M := Nat.mul_pos s.hM hD
  have hMt : s.M ∣ M := dvd_mul_right _ _
  have hDt : D ∣ M := dvd_mul_left _ _
  have hML : M ∣ L := by
    change s.M*D ∣ L
    rw [← hco.lcm_eq_mul]
    exact Nat.lcm_dvd s.hdvd hDL
  have hMF : M.primeFactors=insert q s.M.primeFactors := by
    ext p
    rw [Finset.mem_insert]
    constructor
    · intro h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
      rcases hp.dvd_mul.mp (show p ∣ s.M * D from hd) with hm | hd
      · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp,hm,s.hM.ne'⟩)
      · have hh : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hD.ne'⟩
        rw [hDF,Finset.mem_singleton] at hh
        exact Or.inl hh
    · rintro (h | h)
      · subst p
        exact Nat.mem_primeFactors.mpr ⟨hqP,hqD.trans hDt,hM.ne'⟩
      · obtain ⟨hp,hm,_⟩ := Nat.mem_primeFactors.mp h
        exact Nat.mem_primeFactors.mpr ⟨hp,hm.trans hMt,hM.ne'⟩
  have hf : ∀ p ∈ M.primeFactors, p^(Nat.log p B) ∣ M := by
    intro p hp
    rw [hMF,Finset.mem_insert] at hp
    rcases hp with hp | hp
    · subst p
      exact (block_full B {q} hsub q (by rw [hDF]; simp)).trans hDt
    · exact (s.hfull p hp).trans hMt
  have hlog : Real.log (M:ℝ) ≤ ((s.count+1:ℕ):ℝ)*Real.log (B:ℝ) := by
    have hd := block_log B {q} hsub
    simp at hd
    dsimp [M]
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast s.hM.ne') (by exact_mod_cast hD.ne')]
    push_cast
    linarith [s.hlog]
  let A0 := (reducedRange M).filter (fun a => a%s.M=s.a)
  let A := A0.filter (fun (a : ℕ) => jacobiSym (a:ℤ) q=1)
  have hA0 : A0 ⊆ reducedRange M := Finset.filter_subset _ _
  have hA : A ⊆ reducedRange M := (show A ⊆ A0 from Finset.filter_subset _ _).trans hA0
  have hA' : A ⊆ A0 := Finset.filter_subset _ _
  have hA0rect : A0 = pair s.M D {s.a} (reducedRange D) := by
    ext a
    rw [mem_pair]
    simp only [A0,Finset.mem_filter,mem_reduced,Finset.mem_singleton,mod_coprime]
    change (a < s.M*D ∧ Nat.Coprime a (s.M*D)) ∧ a%s.M=s.a ↔ _
    constructor
    · rintro ⟨⟨ha,hc⟩,hm⟩
      exact ⟨ha,hm,Nat.mod_lt _ hD,Nat.Coprime.coprime_dvd_right hDt hc⟩
    · rintro ⟨ha,hm,_,hd⟩
      have hc : Nat.Coprime a s.M := (mod_coprime a s.M).mp (by rw [hm]; exact s.hcop)
      exact ⟨⟨ha,hc.mul_right hd⟩,hm⟩
  let S := (reducedRange D).filter (fun (a : ℕ) => jacobiSym (a:ℤ) q=1)
  have hArect : A = pair s.M D {s.a} S := by
    ext a
    rw [mem_pair]
    have hj : jacobiSym ((a%D:ℕ):ℤ) q=jacobiSym (a:ℤ) q :=
      jacobi_congr_nat q _ _ ((show a%D ≡ a [MOD D] by simp [Nat.ModEq]).of_dvd hqD)
    simp only [A,Finset.mem_filter,hA0rect,mem_pair,S,hj]
    tauto
  have hcard0 : A0.card=(reducedRange D).card := by
    rw [hA0rect,pair_singleton_card s.M D s.hM hD hco s.a s.ha _ (fun a ha => ((mem_reduced D a).mp ha).1)]
  have hcardA : A.card=S.card := by
    rw [hArect,pair_singleton_card s.M D s.hM hD hco s.a s.ha _ (fun a ha => ((mem_reduced D a).mp (Finset.mem_filter.mp ha).1).1)]
  have hhalf : A0.card ≤ 2*A.card := by rw [hcard0,hcardA]; exact square_half D q hD hqP hqD
  have hA0n : A0.Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard0,reducedRange_card]
    exact Nat.totient_pos.mpr hD
  have hn : A.Nonempty := by
    apply Finset.card_pos.mp
    have := hA0n.card_pos
    omega
  have hsq (a : ℕ) (ha : a ∈ A) (p : ℕ) (hp : p ∈ M.primeFactors) (hp2 : p ≠ 2) : jacobiSym (a:ℤ) p=1 := by
    rw [hMF,Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact (Finset.mem_filter.mp ha).2
    · obtain ⟨r,hr⟩ := s.hne
      have ham := (Finset.mem_filter.mp (hA' ha)).2
      have hrm := (Finset.mem_filter.mp hr).2.2
      have he : a ≡ r [MOD s.M] := ham.trans hrm.symm
      rw [jacobi_congr_nat p a r (he.of_dvd (Nat.dvd_of_mem_primeFactors hp))]
      exact s.hfixed r hr p hp hp2
  have hbase (a : ℕ) (ha : a ∈ A) : a%840=1 := by
    rw [← Nat.mod_mod_of_dvd a s.h840,(Finset.mem_filter.mp (hA' ha)).2,s.hbase]
  let next (a : ℕ) : CRTState cfg B := if ha : a ∈ A then
    make B M a (s.count+1) hM hML (s.h840.trans hMt) (hA ha) (hbase a ha) hf hlog (hsq a ha) else s
  have hdata (a : ℕ) (ha : a ∈ A) : (next a).M=M ∧ (next a).a=a ∧ (next a).count=s.count+1 := by
    simp only [next,dif_pos ha]; exact ⟨rfl,rfl,rfl⟩
  have hdim (a : ℕ) (ha : a ∈ A) (R : ℕ) :
      (next a).dimension R=if q ∈ s.free R then s.dimension R-1 else s.dimension R := by
    have he : (next a).free R = (s.free R).erase q := by
      ext p
      simp [free,(hdata a ha).1,hMF,and_left_comm,and_assoc,ne_comm]
    unfold dimension
    rw [he]
    by_cases h : q ∈ s.free R
    · rw [if_pos h,Finset.card_erase_of_mem h]
    · rw [if_neg h,Finset.erase_eq_of_notMem h]
  have hU : (reducedRange L).filter (fun r => r%M ∈ A0) = residueSpace B s.M s.a := by
    ext r
    simp only [Finset.mem_filter,A0,mem_reduced,residueSpace,Finset.mem_range]
    rw [Nat.mod_mod_of_dvd _ hMt,mod_coprime]
    constructor
    · rintro ⟨⟨hr,hco'⟩,⟨_,_⟩,ha⟩; exact ⟨hr,hco',ha⟩
    · rintro ⟨hr,hco',ha⟩
      exact ⟨⟨hr,hco'⟩,⟨Nat.mod_lt _ hM,Nat.Coprime.coprime_dvd_right hML hco'⟩,ha⟩
  have havg (R : ℕ) : (∑ a ∈ A,(next a).prob R)/(A.card:ℝ) ≤ 2*s.prob R := by
    let c : ℝ := (L.totient:ℝ)/(M.totient:ℝ)
    have hc : 0 < c := by dsimp [c,L]; exact div_pos (by exact_mod_cast Nat.totient_pos.mpr (Nat.lcmUpto_pos B)) (by exact_mod_cast Nat.totient_pos.mpr hM)
    have hca : 0 < (A.card:ℝ) := by exact_mod_cast hn.card_pos
    have hc0 : 0 < (A0.card:ℝ) := by exact_mod_cast hA0n.card_pos
    let f (a : ℕ) : ℝ := (((residueSpace B M a).filter (fun r => Bad cfg r R)).card:ℝ)/((residueSpace B M a).card:ℝ)
    have hsum : (∑ a ∈ A,(next a).prob R) ≤ ∑ a ∈ A0,f a := by
      have he (a : ℕ) (ha : a ∈ A) : (next a).prob R = f a := by
        simp only [prob_eq,(hdata a ha).1,(hdata a ha).2,f]
      rw [Finset.sum_congr rfl he]
      exact Finset.sum_le_sum_of_subset_of_nonneg hA' (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hav := fiber_average B M hM hML A0 hA0 hA0n (fun r => Bad cfg r R)
    dsimp only at hav
    rw [hU] at hav
    have he : (∑ a ∈ A0,f a)/(A0.card:ℝ)=s.prob R := by rw [prob_eq]; exact hav
    have hnum : (∑ a ∈ A0,f a)=s.prob R*(A0.card:ℝ) := (div_eq_iff hc0.ne').mp he
    have hhalf' : (A0.card:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast hhalf
    apply (div_le_iff₀ hca).mpr
    calc
      _ ≤ ∑ a ∈ A0,f a := hsum
      _ = s.prob R*(A0.card:ℝ) := hnum
      _ ≤ s.prob R*(2*(A.card:ℝ)) := mul_le_mul_of_nonneg_left hhalf' (s.prob_nonneg R)
      _ = _ := by ring
  refine ⟨A,next,hn,?_,?_,?_⟩
  · intro a ha
    exact ⟨by rw [(hdata a ha).2.2],fun R _ => hdim a ha R⟩
  · intro R _ _; exact havg R
  · intro R hR hqR
    have he (a : ℕ) (ha : a ∈ A) : (next a).prob R=s.prob R := by
      apply prob_same_on_complement s (next a) R hR
      · rw [(hdata a ha).1]; exact hMt
      · rw [(hdata a ha).2.1]; exact (Finset.mem_filter.mp (hA' ha)).2
      · intro p hp
        rw [(hdata a ha).1,hMF,Finset.mem_insert]
        rintro (rfl|hm)
        · exact hqR hp
        · exact (Finset.mem_sdiff.mp hp).2 hm
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have hcard : (A.card:ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
    field_simp [hcard]

#print axioms initial_state
#print axioms refinement_states
#print axioms prob_same_on_complement
#print axioms fiber_average
#print axioms square_half
end CRTState

/-- All CRT fiber obligations are now constructed from finite counting. -/
theorem crt_fiber_model (B : ℕ) (hB : 840 ≤ B) (H : ℝ) (hH : 1 ≤ H)
    (hD : weightedDensity cfg B ≤ H) : Nonempty (CRTFiberModel cfg B H) := by
  exact ⟨⟨CRTState.initial_state (cfg := cfg) B hB H hD,CRTState.refinement_states⟩⟩

#print axioms crt_fiber_model

theorem fixed_crt_exists (B : ℕ) (hB : 840 ≤ B) (H : ℝ)
    (hH : 1 ≤ H) (hD : weightedDensity cfg B ≤ H) : Nonempty (FixedCRT cfg B H) := by
  obtain ⟨model⟩ := crt_fiber_model (cfg := cfg) B hB H hH hD
  exact fixed_crt_from_fibers B hB H hH model

#print axioms crt_refinement_step
#print axioms fixed_crt_from_fibers
#print axioms fixed_crt_exists



end
end V10CRT
