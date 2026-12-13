import QuarterBarrier.V06MetricUniformBridge
import QuarterBarrier.V06WaveEndpoint
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Finite Fourier packets on projected twist groups. -/
open scoped BigOperators Topology ENNReal
open Filter Finset MeasureTheory ArithmeticFunction
namespace QuarterBarrier.Manuscript.MetricUniform
open QuarterBarrier.PaperV06.RemainingDraft
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

private theorem ext_char {B : ℕ} (K : Subgroup (G B)) (ρ : K →* ℂˣ) :
    ∃ χ : GChar B, ∀ x : K, χ x.val.val = (ρ x : ℂ) := by
  obtain ⟨η,hη⟩ := MonoidHom.domRestrict_surjective ℂ K ρ
  refine ⟨MulChar.ofUnitHom η,fun x => ?_⟩
  rw [MulChar.ofUnitHom_coe,← hη]
  rfl

private theorem char_delta {B : ℕ} (K : Subgroup (G B))
    [Fintype K] [Fintype (K →* ℂˣ)] (z : K) :
    (∑ ρ : K →* ℂˣ, (ρ z : ℂ)) = if z = 1 then (Fintype.card K : ℂ) else 0 := by
  by_cases hz : z = 1
  · have he : Fintype.card (K →* ℂˣ) = Fintype.card K := by
      simpa only [Nat.card_eq_fintype_card] using
        CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity K ℂ
    simp [hz,he]
  rw [ite_eq_right hz]
  obtain ⟨η,hη⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ hz
  have hη' : (η z : ℂ) ≠ 1 := fun h => hη (Units.ext h)
  apply eq_zero_of_mul_eq_self_left hη'
  rw [Finset.mul_sum]
  exact (Equiv.sum_comp (Equiv.mulLeft η) (fun ρ : K →* ℂˣ => (ρ z : ℂ)))

theorem image_packet {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : U → ProfiniteUnits) (prog : Bool) (j B : ℕ)
    (hμ : UniformCylinderLaw (fun n u => (f u).val n) μ)
    (hmeas : ∀ a : G B, MeasurableSet {u | (f u).val (depthLevel B) = a})
    (K : Subgroup (G B)) (hK : ∀ x : G B, x ∈ levels f B ↔ x ∈ K)
    (hlift : ∀ p ∈ primes prog j, ∃ x : K, x.val.val = (p : RingResidue B))
    (hcancel : ∀ χ : GChar B, (∃ x : K, χ x.val.val ≠ 1) →
      ‖∑ p ∈ primes prog j, χ p‖ ≤ Real.exp (33/40*t j)) :
    Nonempty (PrimePacket μ f prog j B) := by
  let X := ↥(levels f B)
  let e : X ≃ K := ⟨fun x => ⟨x.val,(hK x.val).mp x.property⟩,
    fun x => ⟨x.val,(hK x.val).mpr x.property⟩, fun _ => rfl,fun _ => rfl⟩
  let : Nonempty X := ⟨e.symm 1⟩
  let : Fintype K := Fintype.ofFinite _
  let J := K →* ℂˣ
  let : Fintype J := Fintype.ofFinite _
  let d := Fintype.card J
  let r : Fin d ≃ J := (Fintype.equivFin _).symm
  choose χ hχ using fun i => ext_char K (r i)
  let z := fun p => if h : p ∈ primes prog j then (hlift p h).choose else (1:K)
  have hz (p : ℕ) (hp : p ∈ primes prog j) : (z p).val.val = (p : RingResidue B) := by
    simpa only [z,dite_eq_left hp] using (hlift p hp).choose_spec
  let σ := fun p => e.trans ((Equiv.mulRight (z p)).trans e.symm)
  have hσ (p : ℕ) (x : X) : e (σ p x) = e x * z p := e.apply_symm_apply _
  let phase := fun i (x : X) => χ i (e x).val.val
  have hphase (i : Fin d) (x : X) : star (phase i x) = (r i ((e x)⁻¹) : ℂ) := by
    rw [← hχ]
    exact (unit_char_inverse_conj (χ i) (e x).val).symm
  refine ⟨⟨inferInstance,d,phase,σ,fun i p => χ i p,?_,?_,?_,?_,?_⟩⟩
  · intro x y
    have he (i : Fin d) : phase i x * star (phase i y) = (r i (e x*(e y)⁻¹) : ℂ) := by
      rw [hphase,map_mul,Units.val_mul]
      unfold phase
      rw [hχ]
    simp_rw [he]
    rw [Equiv.sum_comp r (fun ρ : J => (ρ (e x*(e y)⁻¹) : ℂ)),char_delta]
    have hcard : Fintype.card K = Fintype.card X := (Fintype.card_congr e).symm
    simp only [mul_inv_eq_one,e.injective.eq_iff,hcard]
    by_cases hxy : x = y <;> simp [hxy,X]
  · intro p hp x
    change (e (σ p x)).val.val = (e x).val.val * (p : RingResidue B)
    rw [hσ,Subgroup.coe_mul,Units.val_mul,hz p hp]
  · let q := fun u : U => (f u).val (depthLevel B)
    let q' : U → X := fun u => ⟨q u,Set.mem_toFinset.mpr ⟨u,rfl⟩⟩
    have he (x : X) : {u | q' u = x} = {u | q u = x.val} := by
      ext u; exact Subtype.ext_iff
    have hm (x : X) : MeasurableSet {u | q' u = x} := by rw [he]; exact hmeas x.val
    have hf (x : X) : μ {u | q' u = x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
      rw [he]
      have h := hμ.2 (depthLevel B) x.val
      change μ {u | q u = x.val} = (if x.val ∈ Set.range q then
        ((levels f B).card : ℝ≥0∞)⁻¹ else 0) at h
      have hx : x.val ∈ Set.range q := Set.mem_toFinset.mp x.property
      simpa only [ite_eq_left hx,X,Fintype.card_coe] using h
    exact (density_via_projection μ f B q' Subtype.val (fun _ => rfl) hm hf).symm
  · intro i p hp x
    change star (phase i x) = χ i (p : RingResidue B) * star (phase i (σ p x))
    rw [hphase,hphase,hσ,← hz p hp,hχ,← Units.val_mul,← map_mul]
    simp
  · intro i
    by_cases hh : ∃ x : K, χ i x.val.val ≠ 1
    · exact Or.inr (hcancel _ hh)
    push Not at hh
    exact Or.inl (fun x => hh (e x))

#print axioms image_packet

private theorem metric_ep_log {X : ℝ} (hx : 144 ≤ X) :
    1 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).mpr
      (by linarith [Real.exp_one_lt_d9])

private theorem metric_ep_bach {m y : ℕ} [NeZero m] {X : ℝ} (hx : 144 ≤ X)
    {L : ℝ} (hlx₀ : Real.log X ≤ L) (hm : Real.log m ≤ L/32) (hy : 144 ≤ y) (hy' : (y:ℝ) ≤ 3*X) :
    epBach m y ≤ 20*Real.sqrt X*L ∧ Real.log y ≤ 2*L := by
  have hx0 : 0 < X := by linarith
  have hy₀ : (144:ℝ) ≤ y := by exact_mod_cast hy
  have hy₁ : (0:ℝ) < y := by positivity
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hl := metric_ep_log hx
  have hL : 1 ≤ L := hl.trans hlx₀
  have hu : Real.log y ≤ 2 * L := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hlx₀ (by norm_num : (0:ℝ) ≤ 2))
    have h := Real.log_le_log hy₁ (show (y:ℝ) ≤ X^2 by nlinarith)
    simpa using (by rw [Real.log_pow] at h; norm_num at h; exact h :
      Real.log (y:ℝ) ≤ 2 * Real.log X)
  have hr : Real.sqrt y ≤ 2*Real.sqrt X := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt hx0.le]
    linarith
  have hfrac : 3/(y:ℝ) ≤ 1 := (div_le_one hy₁).mpr (by linarith)
  have ht : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos m)
  have ha : Real.sqrt y + 2 + 3/(y:ℝ) ≤ 5 * Real.sqrt X := by linarith
  have hb : (2/3:ℝ)*(Real.log m+5/3) ≤ 2*L := by linarith
  have hp := mul_le_mul ha hb (by positivity) (by positivity)
  have hq := mul_le_mul_of_nonneg_right hs (show 0 ≤ L by linarith)
  refine ⟨?_,hu⟩
  unfold epBach
  linarith only [hp,hq,hu,hL]

theorem metric_ep_prefix_mangoldt (hu : EndpointUnsmoothed)
    {m x : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1)
    {X : ℝ} (hx : 144 ≤ X) {L : ℝ} (hlx₀ : Real.log X ≤ L) (hm : Real.log m ≤ L/32)
    (hy : 144 ≤ x) (hy' : (x:ℝ) ≤ 2*X) :
    ‖∑ n ∈ range x, (Λ n : ℂ) * χ n‖ ≤ 210*X^(3/4:ℝ)*L := by
  let P := X^(3/4:ℝ)
  let h := ⌊P⌋₊
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hL := metric_ep_log hx
  have hL0 : 0 ≤ L := by linarith
  have hs : Real.sqrt X ≤ P := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hP : 2 ≤ P := (Real.le_sqrt_of_sq_le (by linarith : (2:ℝ)^2 ≤ X)).trans hs
  have hP0 : 0 < P := by linarith
  have hPu : P ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (3/4:ℝ) ≤ 1 by norm_num)
  have hh : (h:ℝ) ≤ P := Nat.floor_le hP0.le
  have hhl : P < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hh0 : (0:ℝ) < h := by linarith
  have hxhu : ((x+h:ℕ):ℝ) ≤ 3*X := by push_cast; linarith
  have h1 := metric_ep_bach hx hlx₀ hm hy (by linarith)
  have h2 := metric_ep_bach hx hlx₀ hm (by omega : 144 ≤ x+h) hxhu
  have h3 : P^2 = X*Real.sqrt X := by
    unfold P
    rw [← Real.rpow_mul_natCast hx0.le, Real.sqrt_eq_rpow,
      show (3/4:ℝ)*(↑(2:ℕ)) = 1 + 1/2 by norm_num,Real.rpow_add hx0,Real.rpow_one]
  apply (hu (x:=x) (h:=h) χ hne hy (by exact_mod_cast hh0)).trans
  have hb : ((x:ℝ)*epBach m x + (x+h:ℕ)*epBach m (x+h))/(h:ℝ) ≤
      200*P*L := by
    rw [div_le_iff₀ hh0]
    have hc : 0 ≤ 20*Real.sqrt X*L := by positivity
    have ha := (mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hy' hc)
    have hb := (mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (x+h))).trans
      (mul_le_mul_of_nonneg_right hxhu hc)
    have hd := mul_le_mul_of_nonneg_left (show P ≤ 2*(h:ℝ) by linarith)
      (show 0 ≤ P*L by positivity)
    have he := congrArg (fun y => y * L) h3
    linarith only [ha,hb,hd,he]
  have hd := (mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg h)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  change _ ≤ 210*P*L
  linarith only [hb,hd,mul_nonneg hP0.le hL0]

#print axioms metric_ep_prefix_mangoldt

/-- Prime powers cost only the classical Chebyshev remainder. -/
private theorem metric_ep_prefix_theta (hu : EndpointUnsmoothed)
    {m x : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1)
    {X : ℝ} (hx : 144 ≤ X) {L : ℝ} (hlx₀ : Real.log X ≤ L) (hm : Real.log m ≤ L/32)
    (hy : 144 ≤ x) (hy' : (x:ℝ) ≤ 2*X) :
    ‖∑ n ∈ range x, if n.Prime then (Real.log n : ℂ) * χ n else 0‖ ≤
      220*X^(3/4:ℝ)*L := by
  let F (n : ℕ) := (Λ n : ℂ) * χ n
  have he : (∑ n ∈ range x, if n.Prime then (Real.log n : ℂ) * χ n else 0) =
      ∑ n ∈ (range x).filter Nat.Prime, F n := by
    rw [← sum_filter]
    apply sum_congr rfl
    intro n hn
    unfold F
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  have hpr : ‖∑ n ∈ (range x).filter (fun n => ¬n.Prime), F n‖ ≤
      2*Real.sqrt x*Real.log x := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ n ∈ (range x).filter (fun n => ¬n.Prime), (Λ n : ℝ) := by
        apply sum_le_sum
        intro n _
        unfold F
        rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ Chebyshev.psi (x:ℝ) - Chebyshev.theta (x:ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
        have he' : (∑ n ∈ (range x).filter (fun n => ¬n.Prime), (Λ n : ℝ)) =
          ∑ n ∈ ((range x).filter (fun n => ¬n.Prime)).erase 0, (Λ n : ℝ) := by
          by_cases h : 0 ∈ (range x).filter (fun n => ¬n.Prime)
          · rw [← sum_erase_add _ _ h, ArithmeticFunction.map_zero, add_zero]
          · rw [erase_eq_of_notMem h]
        rw [he']
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        intro q hq
        obtain ⟨h0,hq⟩ := mem_erase.mp hq
        obtain ⟨hqx,hp⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(mem_range.mp hqx).le⟩,hp⟩
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ x by omega))
  rw [he,eq_sub_of_add_eq (sum_filter_add_sum_filter_not (range x) Nat.Prime F)]
  apply (norm_sub_le _ _).trans
  have hx0 : 0 < X := by linarith
  have hs : Real.sqrt x ≤ 2*Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx0.le]
    linarith
  have hb : Real.sqrt X ≤ X^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog := (metric_ep_bach hx hlx₀ hm hy (by linarith)).2
  have hlx : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hlX : 0 ≤ L := (Real.log_nonneg (by linarith : 1 ≤ X)).trans hlx₀
  have hp : 2*Real.sqrt x*Real.log x ≤ 2*(2*X^(3/4:ℝ))*(2*L) := by
    have ht := hs.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    gcongr
  apply (add_le_add (metric_ep_prefix_mangoldt hu χ hne hx hlx₀ hm hy hy') (hpr.trans hp)).trans
  linarith only [show 0 ≤ X^(3/4:ℝ)*L by positivity]

/-- Abel summation with a decreasing nonnegative weight, using absolute
prefixes. The summation never divides by a character sum. -/
private theorem metric_ep_abel (f : ℕ → ℂ) (b : ℕ → ℝ) {l r : ℕ} {K : ℝ}
    (hlr : l ≤ r) (_hk : 0 ≤ K)
    (hb : ∀ n ≥ l, 0 ≤ b n ∧ b (n+1) ≤ b n)
    (hs : ∀ n, l ≤ n → n ≤ r → ‖∑ j ∈ range n, f j‖ ≤ K) :
    ‖∑ j ∈ Ico l r, (b j:ℂ) * f j‖ ≤ 2*b l*K := by
  let A (n : ℕ) := ∑ j ∈ range n, f j
  have he (n : ℕ) (hn : l ≤ n) (hn' : n ≤ r) :
      ‖(∑ j ∈ Ico l n, (b j:ℂ)*f j) - (b n:ℂ)*A n‖ ≤ (2*b l-b n)*K := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Ico_self,sum_empty,zero_sub,norm_neg,norm_mul,Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hb l le_rfl).1]
      rw [show 2*b l-b l = b l by ring]
      exact mul_le_mul_of_nonneg_left (hs _ le_rfl hn') (hb _ le_rfl).1
    | succ n hn ih =>
      have hs' : A (n+1) = A n + f n := sum_range_succ _ _
      rw [sum_Ico_succ_top hn,show (∑ j ∈ Ico l n, (b j:ℂ)*f j) + (b n:ℂ)*f n -
          (b (n+1):ℂ)*A (n+1) =
        ((∑ j ∈ Ico l n, (b j:ℂ)*f j) - (b n:ℂ)*A n) +
          ((b n-b (n+1):ℝ):ℂ)*A (n+1) by rw [hs']; push_cast; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hb n hn).2)]
      apply (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_left (show ‖A (n+1)‖ ≤ K from hs _ (by omega) hn')
          (sub_nonneg.mpr (hb n hn).2))).trans
      exact le_of_eq (by ring)
  let S := ∑ j ∈ Ico l r, (b j:ℂ)*f j
  have h := norm_sub_le (S-(b r:ℂ)*A r) (-((b r:ℂ)*A r))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_mul,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hb r hlr).1] at h
  exact h.trans ((add_le_add (he r hlr le_rfl) (mul_le_mul_of_nonneg_left
    (show ‖A r‖ ≤ K from hs r hlr le_rfl) (hb r hlr).1)).trans_eq (by ring))


/-- The modulus need only have log m ≪ X^(1/20), not m ≤ X^(1/32).
The differencing length is still X^(3/4). -/
theorem wide_character (hu : EndpointUnsmoothed) {X L : ℝ} (hx : 300 ≤ X)
    (hlx₀ : Real.log X ≤ L) (hsm : L ≤ (1/440:ℝ)*X^(1/20:ℝ))
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hne : χ ≠ 1)
    (hm : Real.log m ≤ L/32) :
    ‖∑ p ∈ intervalPrimes X false, χ p‖ ≤ X^(4/5:ℝ) := by
  have hx0 : 0 < X := by linarith
  have hL := metric_ep_log (show 144 ≤ X by linarith)
  have hL0 : 0 < L := by linarith
  let l := ⌊X/2⌋₊ + 1
  let r := ⌊X⌋₊ + 1
  have hlr : l ≤ r := Nat.succ_le_succ (Nat.floor_mono (by linarith : X/2 ≤ X))
  have hl : X/2 < (l:ℝ) := by unfold l; push_cast; exact Nat.lt_floor_add_one _
  have hr : (r:ℝ) ≤ 2*X := by unfold r; push_cast; linarith [Nat.floor_le hx0.le]
  have hn (n : ℕ) (hn : l ≤ n) : 144 ≤ n := by
    have hn' : (l:ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (show (144:ℝ) ≤ n by linarith)
  have hln (n : ℕ) (h : l ≤ n) : 1 ≤ Real.log n :=
    metric_ep_log (by exact_mod_cast hn n h)
  let f (n : ℕ) := if n.Prime then (Real.log n : ℂ)*χ n else 0
  let b (n : ℕ) := (Real.log n)⁻¹
  let K := 220*X^(3/4:ℝ)*L
  have hk : 0 ≤ K := by unfold K; positivity
  have hb (n : ℕ) (h : l ≤ n) : 0 ≤ b n ∧ b (n+1) ≤ b n := by
    have ht := hln n h
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hn n h; omega)
    unfold b
    exact ⟨inv_nonneg.mpr (by linarith),inv_anti₀ (by linarith)
      (Real.log_le_log hn0 (by push_cast; linarith))⟩
  have hs (n : ℕ) (h₁ : l ≤ n) (h₂ : n ≤ r) : ‖∑ j ∈ range n, f j‖ ≤ K :=
    metric_ep_prefix_theta hu χ hne (by linarith : 144 ≤ X) hlx₀ hm (hn n h₁)
      ((show (n:ℝ) ≤ r by exact_mod_cast h₂).trans hr)
  have he : intervalPrimes X false = (Ico l r).filter Nat.Prime := by
    ext p
    simp only [intervalPrimes,mem_filter,mem_range,mem_Ico,l,r,
      Bool.false_eq_true, IsEmpty.forall_iff,and_true]
    rw [← Nat.floor_lt (by linarith : 0 ≤ X/2)]
    rw [Nat.succ_le_iff]
    tauto
  have hf : (∑ p ∈ intervalPrimes X false, χ p) = ∑ j ∈ Ico l r, (b j:ℂ) * f j := by
    rw [he,sum_filter]
    apply sum_congr rfl
    intro p hp
    have ht := hln p (mem_Ico.mp hp).1
    have hu' : Real.log p ≠ 0 := by linarith
    unfold f b
    split_ifs
    · rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hu', Complex.ofReal_one,one_mul]
    · rw [mul_zero]
  rw [hf]
  apply (metric_ep_abel f b hlr hk hb hs).trans
  have hbl : b l ≤ 1 := inv_le_one_of_one_le₀ (hln l le_rfl)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl
    (by norm_num : (0:ℝ) ≤ 2)) hk).trans
  rw [show X^(4/5:ℝ) = X^(3/4:ℝ)*X^(1/20:ℝ) by
    rw [← Real.rpow_add hx0]; norm_num]
  unfold K
  linarith only [mul_le_mul_of_nonneg_left hsm (show 0 ≤ X^(3/4:ℝ) by positivity)]


#print axioms wide_character

private theorem level_dvd {B D : ℕ} (h : B ≤ D) : witnessLevel B ∣ witnessLevel D := by
  apply Finset.lcm_dvd
  intro n hn
  exact witness_dvd_level (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans h)

private theorem lift_nat {m D p : ℕ} (hd : m ∣ witnessLevel D)
    (hp : p.Coprime (witnessLevel D)) (χ : DirichletCharacter ℂ m) :
    DirichletCharacter.changeLevel hd χ (p : RingResidue D) = χ p := by
  let v := ZMod.unitOfCoprime p hp
  have hv : v.val = (p : RingResidue D) := ZMod.coe_unitOfCoprime _ _
  rw [← hv,DirichletCharacter.changeLevel_eq_cast_of_dvd,← ZMod.unitsMap_val hd]
  change χ (ZMod.castHom hd (ZMod m) v.val) = _
  rw [hv,map_natCast]

/-- Restrict the sum to 1 mod 840 without a loss in the bound. Characters
nontrivial on the projected subgroup stay nonprincipal after any twist. -/
theorem restricted_sum {B D : ℕ} {X R : ℝ}
    (hb : B ≤ D) (hD : 840 ≤ D) (hx : (D:ℝ) ≤ X/2) (χ : GChar B)
    (hne : ∃ u : ProgressionUnits, χ (u.val.val (depthLevel B)).val ≠ 1)
    (h : ∀ η : GChar D, η ≠ 1 → ‖∑ p ∈ intervalPrimes X false, η p‖ ≤ R) :
    ‖∑ p ∈ intervalPrimes X true, χ p‖ ≤ R := by
  obtain ⟨u,hu⟩ := hne
  let hd := level_dvd hb
  let he := witness_dvd_level (by decide : 1 ≤ 840) hD
  let η := fun ξ : DirichletCharacter ℂ 840 =>
    DirichletCharacter.changeLevel hd χ * DirichletCharacter.changeLevel he ξ
  have hne' (ξ : DirichletCharacter ℂ 840) : η ξ ≠ 1 := by
    intro ha
    let v : G D := u.val.val (depthLevel D)
    have hv : ZMod.unitsMap hd v = u.val.val (depthLevel B) :=
      u.val.property (depthLevel B) (depthLevel D) hd
    have hv' : ZMod.unitsMap he v = 1 :=
      (u.val.property level840 (depthLevel D) he).trans u.property
    have hh := congrArg (fun z : GChar D => z v.val) ha
    change (η ξ) v.val = (1 : GChar D) v.val at hh
    unfold η at hh
    rw [MulChar.mul_apply,DirichletCharacter.changeLevel_eq_cast_of_dvd,
      DirichletCharacter.changeLevel_eq_cast_of_dvd,← ZMod.unitsMap_val hd,
      ← ZMod.unitsMap_val he,hv,hv',Units.val_one,map_one,mul_one,MulChar.one_apply_coe] at hh
    exact hu hh
  have heq : intervalPrimes X true = (intervalPrimes X false).filter
      (fun p : ℕ => (p : ZMod 840) = 1) := by
    ext p
    have heq' : (p : ZMod 840) = 1 ↔ p % 840 = 1 := by
      simpa using ZMod.natCast_eq_natCast_iff' p 1 840
    simp [intervalPrimes,heq',and_assoc]
  have hid : ((840:ℕ).totient:ℂ)*(∑ p ∈ intervalPrimes X true, χ p) =
      ∑ ξ : DirichletCharacter ℂ 840, ∑ p ∈ intervalPrimes X false, η ξ p := by
    rw [heq,Finset.sum_filter,Finset.mul_sum,Finset.sum_comm]
    apply sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpc := prime_coprime_level hpp.1 (show D < p by exact_mod_cast hx.trans_lt hpp.2.1)
    have hz (ξ : DirichletCharacter ℂ 840) : η ξ p = χ p * ξ p := by
      unfold η
      rw [MulChar.mul_apply,lift_nat hd hpc,lift_nat he hpc]
    simp_rw [hz,← Finset.mul_sum,DirichletCharacter.sum_characters_eq]
    split_ifs <;> ring
  have hc : Fintype.card (DirichletCharacter ℂ 840) = (840:ℕ).totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (840:ℕ).totient by
    exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 840))
  calc
    _ = ‖((840:ℕ).totient:ℂ)*(∑ p ∈ intervalPrimes X true, χ p)‖ := by
      rw [norm_mul,Complex.norm_natCast]
    _ ≤ _ := by
      rw [hid]
      apply (norm_sum_le _ _).trans
      exact (sum_le_sum (fun ξ _ => h (η ξ) (hne' ξ))).trans_eq
        (by rw [sum_const,card_univ,hc,nsmul_eq_mul])

#print axioms restricted_sum

theorem log_level_le_sq {D : ℕ} (hD : 0 < D) :
    Real.log (witnessLevel D) ≤ (D:ℝ)^2 := by
  have hdiv : witnessLevel D ∣ D.factorial := by
    apply Finset.lcm_dvd
    intro d hd
    exact Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hle := (Nat.le_of_dvd (Nat.factorial_pos D) hdiv).trans (Nat.factorial_le_pow D)
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have h := Real.log_le_log (show 0 < (witnessLevel D:ℝ) by exact_mod_cast NeZero.pos _)
    (show (witnessLevel D:ℝ) ≤ (D:ℝ)^D by exact_mod_cast hle)
  rw [Real.log_pow] at h
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd) hd.le]

/-- Both levels, including the lifted level at max(B,840), lie in the
expanded conductor range. -/
theorem wide_window (hu : EndpointUnsmoothed) (κ : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ B ∈ cutoffs κ j, (max B 840:ℕ) < ((2:ℝ)^j)/2 ∧
      ∀ D : ℕ, 0 < D → D ≤ max B 840 → ∀ χ : GChar D, χ ≠ 1 →
        ‖∑ p ∈ intervalPrimes ((2:ℝ)^j) false, χ p‖ ≤ Real.exp (33/40*t j) := by
  have hR : Tendsto (fun j => (t j)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp t_atTop
  have hx : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/20)).bound
    (by norm_num : (0:ℝ)<1/440)
  filter_upwards [hR.eventually_ge_atTop (100*κ),t_atTop.eventually_gt_atTop 0,
    t_atTop.eventually_ge_atTop (100*Real.log 840),
    t_atTop.eventually_ge_atTop (100*Real.log (440*32)),
    t_atTop.eventually_gt_atTop (100*Real.log 2),
    hx.eventually_ge_atTop 300,hx.eventually hlog] with j hj ht h840 hc ht' hX hL B hb
  let X := (2:ℝ)^j
  have hX0 : 0 < X := by unfold X; positivity
  have he : Real.log X = t j := Real.log_pow 2 j
  have hbc : (max B 840:ℕ) ≤ Real.exp (t j/100) := by
    rw [Nat.cast_max]
    apply max_le
    · have h₁ := (mem_Icc.mp hb).2
      apply (Nat.cast_le.mpr h₁).trans
      apply (Nat.floor_le (show 0 ≤ window κ j from (Real.exp_pos _).le)).trans
      apply Real.exp_le_exp.mpr
      have hr := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg ht.le (1/3:ℝ))
      rw [← Real.rpow_add ht,show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one] at hr
      linarith
    · norm_num
      exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<840)).mp (by linarith)
  constructor
  · apply hbc.trans_lt
    change Real.exp (t j/100) < X/2
    rw [← Real.lt_log_iff_exp_lt (by positivity),Real.log_div hX0.ne' (by norm_num),he]
    linarith
  intro D hd hd' χ hne
  let L := 1/440 * X^(1/20:ℝ)
  have hl : Real.log X ≤ L := by
    change ‖Real.log X‖ ≤ 1/440 * ‖X^(1/20:ℝ)‖ at hL
    rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (he.symm ▸ ht : 0 < Real.log X),
      abs_of_pos (by positivity)] at hL
    exact hL
  have hm : Real.log (witnessLevel D) ≤ L/32 := by
    have hd₁ : (D:ℝ) ≤ Real.exp (t j/100) := (Nat.cast_le.mpr hd').trans hbc
    apply (log_level_le_sq hd).trans
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hd₁ 2).trans
    unfold L
    rw [sq,← Real.exp_add,Real.rpow_def_of_pos hX0,he]
    have hv : Real.exp (Real.log (440*32) + (t j/100+t j/100)) ≤
        Real.exp (t j*(1/20)) := by
      have inner (x y : ℝ) (hx : 0 < x) (hy : 100*y ≤ x) : y + (x/100+x/100) ≤ x*(1/20) := by linarith
      exact Real.exp_le_exp.mpr (inner _ _ ht hc)
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<440*32)] at hv
    linarith
  apply (wide_character hu hX hl le_rfl χ hne hm).trans
  change X^(4/5:ℝ) ≤ _
  rw [Real.rpow_def_of_pos hX0,he]
  exact Real.exp_le_exp.mpr (by linarith)

#print axioms wide_window

theorem full_packets (hu : EndpointUnsmoothed) (μ : Measure ProfiniteUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val n) μ) :
    HasPrimePackets μ id false := by
  intro κ _
  filter_upwards [wide_window hu κ] with j hj B hb
  obtain ⟨hx,hwide⟩ := hj B hb
  refine image_packet μ id false j B hμ ?_ ⊤ ?_ ?_ ?_
  · intro x
    exact ((continuous_apply (depthLevel B)).comp continuous_subtype_val).measurable
      (measurableSet_singleton _)
  · intro x
    exact iff_of_true (Set.mem_toFinset.mpr (evaluation_surjective (depthLevel B) x)) trivial
  · intro p hp
    have h := (mem_filter.mp hp).2
    have hbp : B < p := (le_max_left B 840).trans_lt (by exact_mod_cast hx.trans h.2.1)
    exact ⟨⟨ZMod.unitOfCoprime p (prime_coprime_level h.1 hbp),trivial⟩,ZMod.coe_unitOfCoprime p (prime_coprime_level h.1 hbp)⟩
  · rintro χ ⟨x,hn⟩
    have hp := (mem_Icc.mp hb).1
    apply hwide B (by omega) (le_max_left _ _) χ
    rintro rfl
    exact hn (MulChar.one_apply_coe _)

theorem progression_packets (hu : EndpointUnsmoothed) (μ : Measure ProgressionUnits)
    (hμ : UniformCylinderLaw (fun n u => u.val.val n) μ) :
    HasPrimePackets μ Subtype.val true := by
  intro κ _
  filter_upwards [wide_window hu κ] with j hj B hb
  obtain ⟨hx,hwide⟩ := hj B hb
  let K : Subgroup (G B) := (progProjection (depthLevel B)).range
  let D := max B 840
  have hD : 840 ≤ D := le_max_right _ _
  refine image_packet μ Subtype.val true j B hμ ?_ K ?_ ?_ ?_
  · intro x
    exact (((continuous_apply (depthLevel B)).comp continuous_subtype_val).comp
      continuous_subtype_val).measurable (measurableSet_singleton _)
  · intro x
    exact Set.mem_toFinset
  · intro p hp
    have h := (mem_filter.mp hp).2
    have hdp : D < p := by exact_mod_cast hx.trans h.2.1
    let v : G D := ZMod.unitOfCoprime p (prime_coprime_level h.1 hdp)
    have hv : v.val = (p : RingResidue D) := ZMod.coe_unitOfCoprime _ _
    obtain ⟨u,he⟩ := evaluation_surjective (depthLevel D) v
    have hu' : u.val level840 = 1 := by
      have hd := witness_dvd_level (by decide : 1 ≤ 840) hD
      rw [← u.property level840 (depthLevel D) hd,he]
      apply Units.ext
      change ZMod.castHom hd (ZMod 840) v.val = 1
      rw [hv,map_natCast]
      exact (ZMod.natCast_eq_natCast_iff' p 1 840).mpr (by simpa using h.2.2 rfl)
    let w : ProgressionUnits := ⟨u,hu'⟩
    refine ⟨⟨u.val (depthLevel B),⟨w,rfl⟩⟩,?_⟩
    have hd := level_dvd (show B ≤ D from le_max_left _ _)
    change (u.val (depthLevel B)).val = (p : RingResidue B)
    rw [← reduce_unit u (depthLevel B) (depthLevel D) hd,he,hv]
    exact map_natCast (ZMod.castHom hd (RingResidue B)) p
  · rintro χ ⟨x,hx'⟩
    obtain ⟨u,hux⟩ := x.property
    refine restricted_sum (show B ≤ D from le_max_left _ _) hD hx.le χ ⟨u,?_⟩
      (hwide D (by omega) le_rfl)
    change χ (((progProjection (depthLevel B)) u).val) ≠ 1
    rw [hux]
    exact hx'

#print axioms full_packets
#print axioms progression_packets

private theorem ramp840 (hs : SmoothedPrimeAPInput) :
    ∀ᶠ x : ℕ in atTop,
    |apRamp 840 1 x - ((x:ℝ)^2)/(2*((840:ℕ).totient:ℝ))| ≤
      (x:ℝ)^2/(100*((840:ℕ).totient:ℝ)) := by
  obtain ⟨C,hC,h⟩ := hs
  have hsmall : Tendsto (fun B : ℝ => Real.log B ^ (2:ℕ) / B^(1/2:ℝ)) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    simpa only [show (2:ℝ) = (2:ℕ) from by norm_num, Real.rpow_natCast] using h'
  let φ : ℝ := (840:ℕ).totient
  have hφ : 0 < φ := by unfold φ; exact_mod_cast Nat.totient_pos.mpr (show 0 < 840 by decide)
  filter_upwards [eventually_ge_atTop (840:ℕ),
    (hsmall.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const
      (by positivity : (0:ℝ) < (400*φ*C)⁻¹)] with x hx hs'
  have hx' : (840:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  apply (h 840 1 x (by decide) (by simp) (by omega)).trans
  change Real.log (x:ℝ)^2 / (x:ℝ)^(1/2:ℝ) ≤ (400*φ*C)⁻¹ at hs'
  rw [← Real.sqrt_eq_rpow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)] at hs'
  have ht := mul_le_mul_of_nonneg_right hs' (show 0 ≤ (x:ℝ)*Real.sqrt x by positivity)
  have hlog : Real.log ((x:ℝ)*((840:ℕ):ℝ)) ^ 2 ≤ (2*Real.log x)^2 := by
    have h840 : (0:ℝ) ≤ Real.log 840 := Real.log_nonneg (by norm_num)
    have hcmp := Real.log_le_log (by norm_num : (0:ℝ)<840) hx'
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul hx0.ne' (by norm_num)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ C*x*Real.sqrt x)).trans
  change _ ≤ (x:ℝ)^2 / (100*φ)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht,congrArg (fun y => (x:ℝ)*y) (Real.sq_sqrt hx0.le)]

/-- A positive fraction of the log mass from the three-ramp bound survives
the endpoint rounding in the fixed progression, uniformly for both models. -/
theorem metric_prime_lower (hs : SmoothedPrimeAPInput) (prog : Bool) : PrimeLower prog := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ramp840 hs)
  have hx : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun j : ℕ => ⌊(2:ℝ)^j/4⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hx.atTop_div_const (by norm_num : (0:ℝ)<4))
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).bound
    (by norm_num : (0:ℝ) < 1/100000)
  filter_upwards [ht.eventually_ge_atTop N,ht.eventually_ge_atTop 1,hx.eventually hsmall,
    hx.eventually_ge_atTop 16,t_atTop.eventually_gt_atTop 0] with j hn hp hsm hX hj
  let X := (2:ℝ)^j
  have hx0 : 0 < X := by unfold X; positivity
  have he : Real.log X = t j := Real.log_pow 2 j
  have hlog : 0 < Real.log X := he.symm ▸ hj
  let h := ⌊X/4⌋₊
  let S := (Ico (2*h) (4*h)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD 840])
  have hlow : (h:ℝ)/1680 ≤ ∑ q ∈ S, Real.log (q:ℝ) := by
    have hh := ap_log_mass_from_three_ramps (m:=840) (r:=1) (h:=h) (by decide) hp (by
      intro k hk
      have hk' : 1 ≤ k := by simp at hk; omega
      exact hN _ (hn.trans (Nat.le_mul_of_pos_left h hk')))
    have hφ : 0 < ((840:ℕ).totient:ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < 840 by decide)
    have hφ' : ((840:ℕ).totient:ℝ) ≤ 840 := by exact_mod_cast Nat.totient_le 840
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)).trans hh
  have hlt : X/4 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : (h:ℝ) ≤ X/4 := Nat.floor_le (by linarith)
  have hlq (q : ℕ) (hq : q ∈ S) : (q:ℝ) ≤ X := by
    have hq' : (q:ℝ) < 4*(h:ℝ) := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).2
    linarith
  have hsub : S ⊆ intervalPrimes X prog ∪ Ico (2*h) (2*h+2) := by
    intro q hq
    have hq' := mem_Ico.mp (mem_filter.mp hq).1
    by_cases hh : q < 2*h+2
    · exact mem_union_right _ (mem_Ico.mpr ⟨hq'.1,hh⟩)
    have hqr : 2*(h:ℝ)+2 ≤ q := by exact_mod_cast le_of_not_gt hh
    have hmod : q % 840 = 1 % 840 := (mem_filter.mp hq).2.2
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (hlq q hq))), (mem_filter.mp hq).2.1,by linarith,fun _ => by simpa using hmod⟩)
  have hcard : (S.card:ℝ) ≤ (intervalPrimes X prog).card + (2:ℝ) := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hh
    exact_mod_cast hh
  have hsum : (h:ℝ)/1680 ≤ ((intervalPrimes X prog).card + (2:ℝ))*Real.log X := by
    apply hlow.trans
    calc
      _ ≤ ∑ _q ∈ S, Real.log X := by
        apply sum_le_sum
        intro q hq
        exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hq).2.1.pos) (hlq q hq)
      _ = (S.card:ℝ) * Real.log X := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hlog.le
  change ‖Real.log X‖ ≤ 1/100000 * ‖X^(1/20:ℝ)‖ at hsm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos (by positivity)] at hsm
  have hX1 : 16 ≤ X := hX
  have hu : X^(1/20:ℝ) ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith)
      (show (1/20:ℝ) ≤ 1 by norm_num)
  have heq : Real.exp (19/20*t j) * X^(1/20:ℝ) = X := by
    rw [Real.rpow_def_of_pos hx0,he,← Real.exp_add,
      show (19/20:ℝ)*t j + t j*(1/20) = t j by ring,← he,Real.exp_log hx0]
  change Real.exp (19/20*t j) ≤ ((intervalPrimes X prog).card : ℝ)
  apply le_of_mul_le_mul_right _ hlog
  have hmul := mul_le_mul_of_nonneg_left hsm (Real.exp_pos (19/20*t j)).le
  linarith only [hmul,heq,hsm,hu,hsum,hlt,hX1]

theorem character_input_of_estimates (hs : SmoothedPrimeAPInput) (hu : EndpointUnsmoothed) :
    CharacterInput :=
  ⟨metric_prime_lower hs false,metric_prime_lower hs true,full_packets hu,progression_packets hu⟩

#print axioms metric_prime_lower
#print axioms character_input_of_estimates
end
end QuarterBarrier.Manuscript.MetricUniform
