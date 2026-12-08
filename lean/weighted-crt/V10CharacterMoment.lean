import V10AP
import ESCDepthStretched_v7
import ESCBudgetGrowth

/-! Transfer at the conductor, not at the full lcm. No GRH estimate at the
ambient CRT modulus is used. -/
namespace V10CharacterMoment
open scoped BigOperators
open ESCMoment ESCDepthMain ESCDepthStretched WeightedCRT
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def mean {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℝ) : ℝ :=
  (∑ x, f x)/(N.totient:ℝ)

def primeMean {N : ℕ} (X M a : ℕ) (f : (ZMod N)ˣ → ℝ) : ℝ :=
  (16*(M.totient:ℝ)/(ESCBudgetGrowth.rounded X:ℝ))*
    ∑ p ∈ primeClass X M a, primeWeight X p*f (unitAt N p)

def error (X U : ℝ) : ℝ := 100000*U/Real.sqrt X*(1+Real.log (2*X*U))^2

/-- Extend uniform pushforward for sets to arbitrary real functions. -/
theorem mean_map {N m : ℕ} [NeZero N] [NeZero m] (hd : m ∣ N)
    (f : (ZMod m)ˣ → ℝ) : mean (fun x => f (ZMod.unitsMap hd x)) = mean f := by
  classical
  let g := ZMod.unitsMap hd
  have h (y : (ZMod m)ˣ) :
      (((Finset.univ : Finset (ZMod N)ˣ).filter (fun x => g x=y)).card:ℝ)/(N.totient:ℝ) =
        1/(m.totient:ℝ) := by
    have hh := ESCDepthCRTCounting.units_uniform_preimage hd ({y}:Finset (ZMod m)ˣ)
    simpa [g,ZMod.card_units_eq_totient] using hh
  unfold mean
  calc
    _ = (∑ x : (ZMod N)ˣ, ∑ y : (ZMod m)ˣ, if g x=y then f y else 0)/(N.totient:ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (g x)]
      · simp [g]
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    _ = ∑ y : (ZMod m)ˣ, (∑ x : (ZMod N)ˣ, if g x=y then f y else 0)/(N.totient:ℝ) := by
      rw [Finset.sum_comm,Finset.sum_div]
    _ = (∑ y : (ZMod m)ˣ,f y)/(m.totient:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
      calc
        _ = ((((Finset.univ : Finset (ZMod N)ˣ).filter (fun x => g x=y)).card:ℝ)/(N.totient:ℝ))*f y := by ring
        _ = _ := by rw [h]; ring

 theorem unitAt_map {N m p : ℕ} (hd : m ∣ N) (hp : p.Coprime N) :
    ZMod.unitsMap hd (unitAt N p) = unitAt m p := by
  apply Units.ext
  rw [ZMod.unitsMap_val, unitAt_val _ _ hp,
    unitAt_val _ _ (hp.coprime_dvd_right hd)]
  exact map_natCast (ZMod.castHom hd (ZMod m)) p

/-- Generic bounded test at a divisor, using the one-coordinate version of
 the finite AP partition. The divisor can be much larger than B. -/
theorem bounded_test (hGRH : DirichletGRH) {N m : ℕ} [NeZero N] [NeZero m]
    (hd : m ∣ N) (X M a : ℕ) (hX : 576 ≤ X) (hM : 0<M)
    (ha : a<M) (hca : a.Coprime M) (hco : M.Coprime N)
    (hfree : ∀ p ∈ primeClass X M a, p.Coprime N)
    (U : ℝ) (hU : (M:ℝ)*(m:ℝ)≤U) (f : (ZMod m)ˣ → ℝ) (hf : ∀ x, |f x|≤1) :
    |primeMean X M a (fun x => f (ZMod.unitsMap hd x))-mean (fun x => f (ZMod.unitsMap hd x))| ≤ error X U := by
  classical
  let d : Fin 1 → ℕ := fun _=>m
  have hdM : ∀ i, M.Coprime (d i) := fun _=>hco.coprime_dvd_right hd
  have hpair : Pairwise (fun i j => (d i).Coprime (d j)) := by
    intro i j h; exact (h (Subsingleton.elim i j)).elim
  letI : NeZero M := ⟨hM.ne'⟩
  letI : ∀ i, NeZero (d i) := fun _=>⟨NeZero.ne m⟩
  letI : NeZero (modulus M d) := ⟨(modulus_pos M d hM (fun _=>NeZero.pos m)).ne'⟩
  let F : UnitsTuple d → ℝ := fun r=>f (r 0)
  let Y := 4*(X/4)
  have hY0 : (0:ℝ)≤Y := by positivity
  have ht0 (p : ℕ) : 0≤tentKernel (Y:ℝ) p := tent_nonneg _ _ hY0
  have ht1 (p : ℕ) : tentKernel (Y:ℝ) p≤(Y:ℝ) := by
    rw [tent_piecewise _ _ hY0]; split_ifs <;> linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hts (p : ℕ) (hp : Y<p) : tentKernel (Y:ℝ) p=0 := by
    have hp' : (Y:ℝ)<p := by exact_mod_cast hp
    rw [tent_piecewise _ _ hY0]; split_ifs <;> first | rfl | linarith
  have hAP (r : ℕ) (hr : r < modulus M d) (hcr : r.Coprime (modulus M d)) :
      |tentSum tentKernel Y Y (modulus M d) r - (Y:ℝ)/(16*((modulus M d).totient:ℝ))| ≤
      800*Real.sqrt (Y:ℝ)*(Real.log ((Y:ℝ)*(modulus M d:ℝ)))^2 := by
    exact ESCDepthEndpoint.Integration.tent_ap_unmasked hGRH (modulus M d) r Y hr hcr
      (by dsimp [Y]; omega) (by dsimp [Y]; omega)
  have hQ : (modulus M d:ℝ)≤U := by simpa [modulus,d,Nat.cast_mul] using hU
  have h := V10AP.ap_moment X M a U d ha hca hX hQ
    (fun p hp _=> (hfree p hp).coprime_dvd_right hd) hdM hpair tentKernel F
    (fun r=>hf (r 0)) ht0 ht1 hts hAP
  have hsum : (∑ r : UnitsTuple d,F r) = ∑ x : (ZMod m)ˣ, f x := by
    let e : UnitsTuple d ≃ (ZMod m)ˣ :=
      { toFun := fun r=>r 0
        invFun := fun x _=>x
        left_inv := by intro r; funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
        right_inv := fun _=>rfl }
    exact Fintype.sum_equiv e _ _ (fun _=>rfl)
  rw [hsum] at h
  rw [mean_map hd f]
  unfold primeMean mean
  have hchange : ∀ p ∈ primeClass X M a, f (ZMod.unitsMap hd (unitAt N p)) = f (unitAt m p) :=
    fun p hp=>congrArg f (unitAt_map hd (hfree p hp))
  have hchangeSum : (∑ p ∈ primeClass X M a, primeWeight X p*f (ZMod.unitsMap hd (unitAt N p))) =
      ∑ p ∈ primeClass X M a, primeWeight X p*f (unitAt m p) :=
    Finset.sum_congr rfl (fun p hp=>congrArg (fun z=>primeWeight X p*z) (hchange p hp))
  rw [hchangeSum]
  simpa [Y,d,F,primeWeight,roundedX,ESCBudgetGrowth.rounded,error,div_eq_mul_inv,mul_comm] using h

/-- A character factors through its primitive conductor. Its evaluation on
units is exactly the evaluation of the lower-level character. -/
theorem char_factors {N m : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hd : m ∣ N) (ψ : DirichletCharacter ℂ m) (hχ : χ = DirichletCharacter.changeLevel hd ψ)
    (x : (ZMod N)ˣ) : unitCharacter χ x = unitCharacter ψ (ZMod.unitsMap hd x) := by
  subst χ
  unfold unitCharacter
  rw [DirichletCharacter.changeLevel_toUnitHom]
  rfl

/-- Apply a bounded real test to Re(c χ), dividing by |c| only when nonzero. -/
theorem weighted_character (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (c : ℂ) (X M a : ℕ)
    (hX : 576≤X) (hM : 0<M) (ha : a<M) (hca : a.Coprime M) (hco : M.Coprime N)
    (hfree : ∀ p ∈ primeClass X M a,p.Coprime N)
    (U : ℝ) (hU : (M:ℝ)*(χ.conductor:ℝ)≤U) :
    |primeMean X M a (fun x=>(c*unitCharacter χ x).re)-mean (fun x=>(c*unitCharacter χ x).re)|≤‖c‖*error X U := by
  classical
  by_cases hc : c=0
  · simp [hc,primeMean,mean]
  let m := χ.conductor
  letI : NeZero m := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hχ := (χ.changeLevel_primitiveCharacter).symm
  have hn : 0<‖c‖ := norm_pos_iff.mpr hc
  let f (x : (ZMod m)ˣ) : ℝ := (c*unitCharacter ψ x).re/‖c‖
  have hf (x : (ZMod m)ˣ) : |f x|≤1 := by
    dsimp [f]
    rw [abs_div,abs_of_nonneg hn.le]
    apply (div_le_iff₀ hn).mpr
    rw [one_mul]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,unitCharacter_norm,mul_one])
  have h := bounded_test hGRH χ.conductor_dvd_level X M a hX hM ha hca hco hfree U hU f hf
  have he (x : (ZMod N)ˣ) : (c*unitCharacter χ x).re = ‖c‖*f (ZMod.unitsMap χ.conductor_dvd_level x) := by
    rw [char_factors χ χ.conductor_dvd_level ψ hχ]
    dsimp [f]; field_simp [hn.ne']
  simp_rw [he]
  have hp : primeMean X M a (fun x=>(‖c‖*f (ZMod.unitsMap χ.conductor_dvd_level x))) =
      ‖c‖*primeMean X M a (fun x=>f (ZMod.unitsMap χ.conductor_dvd_level x)) := by
    unfold primeMean; simp_rw [mul_left_comm (primeWeight X _) ‖c‖]; rw [← Finset.mul_sum]; ring
  have hm : mean (fun x=>(‖c‖*f (ZMod.unitsMap χ.conductor_dvd_level x))) =
      ‖c‖*mean (fun x=>f (ZMod.unitsMap χ.conductor_dvd_level x)) := by
    unfold mean; rw [← Finset.mul_sum]; ring
  rw [hp,hm,← mul_sub,abs_mul,abs_of_nonneg hn.le]
  exact mul_le_mul_of_nonneg_left h hn.le

 theorem sparse_transfer (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (I : Finset (DirichletCharacter ℂ N)) (c : DirichletCharacter ℂ N → ℂ)
    (P : (ZMod N)ˣ → ℝ) (hex : ∀ x, (∑ χ∈I,c χ*unitCharacter χ x)=(P x:ℂ))
    (X M a : ℕ) (hX : 576≤X) (hM : 0<M) (ha : a<M) (hca : a.Coprime M) (hco : M.Coprime N)
    (hfree : ∀ p ∈ primeClass X M a,p.Coprime N)
    (U : ℝ) (hU : ∀ χ∈I,(M:ℝ)*(χ.conductor:ℝ)≤U) :
    |primeMean X M a P-mean P|≤(∑ χ∈I,‖c χ‖)*error X U := by
  classical
  have hP (x : (ZMod N)ˣ) : P x=∑ χ∈I,(c χ*unitCharacter χ x).re := by
    have h := congrArg Complex.re (hex x)
    simpa using h.symm
  have hp : primeMean X M a P = ∑ χ∈I,primeMean X M a (fun x=>(c χ*unitCharacter χ x).re) := by
    unfold primeMean
    simp_rw [hP,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hm : mean P = ∑ χ∈I,mean (fun x=>(c χ*unitCharacter χ x).re) := by
    unfold mean
    simp_rw [hP]
    rw [Finset.sum_comm,Finset.sum_div]
  rw [hp,hm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun χ hχ=>weighted_character hGRH χ (c χ) X M a hX hM ha hca hco hfree U (hU χ hχ)

end
end V10CharacterMoment
