import ESCMomentAP
import ESCDepthCRTCounting
import WeightedCRT.DirichletSpectrum

open scoped BigOperators
noncomputable section
namespace V10AP
open ESCMoment
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Partition the original prime window, without rounding or discarding terms. -/
theorem partition (X M a : ℕ) (d : J → ℕ) [NeZero M] [NeZero (modulus M d)]
    [∀ i, NeZero (d i)] (ha : a < M)
    (hfree : ∀ p ∈ primeClass X M a, ∀ i, p.Coprime (d i)) (hc : ∀ i, M.Coprime (d i))
    (hpairs : Pairwise (fun i j => (d i).Coprime (d j)))
    (w : ℕ → ℝ) (f : UnitsTuple d → ℝ) :
    (∑ p ∈ primeClass X M a, w p * f (fun i => unitAt (d i) p)) =
      ∑ r : UnitsTuple d, (∑ p ∈ primeClass X (modulus M d) (residue M d hc hpairs a r), w p)*f r := by
  classical
  let Q := modulus M d
  let ρ := residue M d hc hpairs a
  let rOf (p : ℕ) : UnitsTuple d := fun i => unitAt (d i) p
  have hinj : Function.Injective ρ := residue_inj M d hc hpairs a
  have hclass (p : ℕ) (hp : p ∈ primeClass X M a) : p % Q = ρ (rOf p) := by
    have hcop := hfree p hp
    simp only [primeClass, Finset.mem_filter, Finset.mem_Ioc] at hp
    apply (residue_spec M d hc hpairs a (rOf p) p).mpr
    refine ⟨(zmod_eq_iff ha).mpr hp.2.2, fun i => ?_⟩
    exact (unitAt_val _ _ (hcop i)).symm
  have hfilter (r : UnitsTuple d) :
      (primeClass X M a).filter (fun p => p%Q = ρ r) = primeClass X Q (ρ r) := by
    ext p
    simp only [primeClass, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp,hpr,_⟩,hr⟩
      exact ⟨hp,hpr,hr⟩
    · rintro ⟨hp,hpr,hr⟩
      have hra := ((residue_spec M d hc hpairs a r p).mp hr).1
      exact ⟨⟨hp,hpr,(zmod_eq_iff ha).mp hra⟩,hr⟩
  calc
    _ = ∑ p ∈ primeClass X M a, ∑ r : UnitsTuple d,
        if p%Q = ρ r then w p*f r else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_eq_single (rOf p)]
      · simp [hclass p hp, rOf]
      · intro r _ hr
        exact if_neg (fun hh => hr (hinj (hh.symm.trans (hclass p hp))))
      · simp
    _ = ∑ r : UnitsTuple d, ∑ p ∈ primeClass X M a,
        if p%Q = ρ r then w p*f r else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_filter, Finset.sum_mul, hfilter]

/-- Original-window bound from the unrounded, unmasked AP theorem. The
AP hypothesis is supplied by the endpoint wrapper, not by encoding. -/
theorem ap_moment (X M a : ℕ) (U : ℝ) (d : J → ℕ) [NeZero M] [NeZero (modulus M d)]
    [∀ i, NeZero (d i)] (ha : a < M) (hac : a.Coprime M)
    (hX : 576 ≤ X) (hQU : (modulus M d:ℝ) ≤ U)
    (hfree : ∀ p ∈ primeClass X M a, ∀ i, p.Coprime (d i)) (hc : ∀ i, M.Coprime (d i))
    (hpairs : Pairwise (fun i j => (d i).Coprime (d j)))
    (tent : ℝ → ℝ → ℝ) (f : UnitsTuple d → ℝ) (hf : ∀ r, |f r| ≤ 1)
    (h0 : ∀ p : ℕ, 0 ≤ tent (4*(X/4):ℕ) p)
    (h1 : ∀ p : ℕ, tent (4*(X/4):ℕ) p ≤ (4*(X/4):ℕ))
    (hsupp : ∀ p : ℕ, 4*(X/4) < p → tent (4*(X/4):ℕ) p = 0)
    (hAP : ∀ x < modulus M d, x.Coprime (modulus M d) →
      |tentSum tent (4*(X/4)) (4*(X/4)) (modulus M d) x -
        ((4*(X/4):ℕ):ℝ)/(16*((modulus M d).totient:ℝ))| ≤
      800*Real.sqrt ((4*(X/4):ℕ):ℝ)* (Real.log (((4*(X/4):ℕ):ℝ)*(modulus M d:ℝ)))^2) :
    |(16*(M.totient:ℝ)/((4*(X/4):ℕ):ℝ)) *
      (∑ p ∈ primeClass X M a, (Real.log (p:ℝ)*tent (4*(X/4):ℕ) p/((4*(X/4):ℕ):ℝ)) *
        f (fun i => unitAt (d i) p)) -
      (∏ i, ((d i).totient:ℝ)⁻¹) * ∑ r : UnitsTuple d, f r| ≤
      100000*U/Real.sqrt (X:ℝ)*(1+Real.log (2*(X:ℝ)*U))^2 := by
  classical
  let Y : ℕ := 4*(X/4)
  let Q := modulus M d
  let K : ℝ := 16*(M.totient:ℝ)/(Y:ℝ)
  let v : ℝ := (Y:ℝ)/(16*(Q.totient:ℝ))
  let err := 800*Real.sqrt (Y:ℝ)*(Real.log ((Y:ℝ)*(Q:ℝ)))^2 + Real.log (X:ℝ)
  let ρ := residue M d hc hpairs a
  have hY1 : 1 ≤ Y := by dsimp [Y]; omega
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast (NeZero.pos Q)
  have hYlo : (X:ℝ)/2 ≤ Y := by
    have hn : X ≤ 2*Y := by dsimp [Y]; omega
    have hnr : (X:ℝ) ≤ 2*(Y:ℝ) := by exact_mod_cast hn
    linarith
  have hYhi : (Y:ℝ) ≤ X := by exact_mod_cast (show Y ≤ X by dsimp [Y]; omega)
  have hMφ : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hQφ : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  have htot : (Q.totient:ℝ) = (M.totient:ℝ)*∏ i, ((d i).totient:ℝ) := by
    exact_mod_cast totient_modulus M d hc hpairs
  have hcard : (Fintype.card (UnitsTuple d):ℝ) = ∏ i, ((d i).totient:ℝ) := by
    simp only [UnitsTuple, Fintype.card_pi, ZMod.card_units_eq_totient, Nat.cast_prod]
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have he0 : 0 ≤ err := by dsimp [err]; exact add_nonneg (by positivity) (Real.log_nonneg hX1)
  have ha' (r : UnitsTuple d) : |tentSum tent X Y Q (ρ r) - v| ≤ err := by
    have hr := tent_rounding tent X Q (ρ r) hX h0 h1 hsupp
    have h := hAP (ρ r) (residue_lt M d hc hpairs a r) (residue_coprime M d hc hpairs a hac r)
    dsimp only [v,err]
    calc
      _ = |(tentSum tent X Y Q (ρ r)-tentSum tent Y Y Q (ρ r))+
          (tentSum tent Y Y Q (ρ r)-(Y:ℝ)/(16*(Q.totient:ℝ)))| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by linarith)
  have hm : K*v = ∏ i, ((d i).totient:ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    dsimp [K,v]
    rw [htot]
    have hprod : 0 < ∏ i, ((d i).totient:ℝ) := by
      exact Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (d i))
    field_simp [hY0.ne',hMφ.ne',hprod.ne']
  have hpart := partition X M a d ha hfree hc hpairs
    (fun p => Real.log (p:ℝ)*tent (Y:ℝ) p/(Y:ℝ)) f
  change |K*(∑ p ∈ primeClass X M a,
      (Real.log (p:ℝ)*tent (Y:ℝ) p/(Y:ℝ))*f (fun i => unitAt (d i) p)) -
      (∏ i, ((d i).totient:ℝ)⁻¹)*∑ r, f r| ≤ _
  rw [hpart, ← hm, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hK0]
  change K * |(∑ r : UnitsTuple d, tentSum tent X Y Q (ρ r)*f r)-v*∑ r, f r| ≤ _
  refine (mul_le_mul_of_nonneg_left (weighted_error f _ v err hf ha' he0) hK0).trans ?_
  have hKU' : (Q:ℝ) ≤ U := hQU
  have hQt : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  calc
    _ = (16*(Q.totient:ℝ)/(Y:ℝ))*err := by
      rw [hcard, htot]
      dsimp [K]
      ring
    _ ≤ (16*(Q:ℝ)/(Y:ℝ))*err := by gcongr
    _ ≤ _ := by
      dsimp [err]
      simpa only [mul_assoc] using numerical_error (X:ℝ) (Y:ℝ) (Q:ℝ) U
        hX1 hYlo hYhi (by exact_mod_cast hY1) hQ1 hKU' 


end V10AP
