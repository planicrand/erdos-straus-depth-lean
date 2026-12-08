import PrimeAvoidanceV9Spec

/-! Composition of the three independently supplied finite libraries.
No assumption about prime distribution is used in this file. -/
namespace PrimeAvoidanceV9
open ESCDepthStretched
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

private theorem lift_nonneg {n t : ℕ} (E : ESCMoment.BlockEncoding (Fin n) (Fin t))
    (p : ℕ) (b : Bits (Fin n × Fin t)) : 0 ≤ ESCMoment.liftWeight E p b := by
  unfold ESCMoment.liftWeight
  apply Finset.prod_nonneg
  intro i hi
  split_ifs <;> positivity

/-- The empty character is the normalization of the inverse-fiber lift. -/
theorem lift_normalized {n t : ℕ} (E : ESCMoment.BlockEncoding (Fin n) (Fin t))
    (p : ℕ) (hp : ∀ i, p.Coprime (E.d i)) :
    expect (ESCMoment.liftWeight E p) (fun _ => 1) = 1 := by
  classical
  have hm := ESCMoment.lift_moment E (∅ : Finset (Fin n × Fin t)) p hp
  haveI : IsEmpty {i : Fin n // i ∈ ESCMoment.blocks (∅ : Finset (Fin n × Fin t))} :=
    ⟨fun i => by simpa [ESCMoment.blocks] using i.property⟩
  simpa [ESCMoment.moment, ESCMoment.char, expect] using hm

/-- Outer approximation only implies acceptance <= genuine avoidance.
This is sufficient for a lower bound on the number of good primes. -/
theorem lift_sound {W : Family} {B : ℕ} {s : CRTState B} {β C : ℝ}
    (e : CompressedEncoding W B s β C) (p : ℕ) (hp : p % s.M = s.a)
    (hc : ∀ i, p.Coprime (e.E.d i)) :
    expect (ESCMoment.liftWeight e.E p) (cnfValue e.F) ≤
      (if Avoids W B p then 1 else 0) := by
  classical
  let v : ℝ := if Avoids W B p then 1 else 0
  change expect (ESCMoment.liftWeight e.E p) (cnfValue e.F) ≤ v
  have hnorm := lift_normalized e.E p hc
  have hsum : expect (ESCMoment.liftWeight e.E p) (fun _ => v) = v := by
    unfold expect at hnorm ⊢
    simp only [mul_one] at hnorm
    rw [← Finset.sum_mul, hnorm, one_mul]
  rw [← hsum]
  unfold expect
  apply Finset.sum_le_sum
  intro b hb
  by_cases hz : ESCMoment.liftWeight e.E p b = 0
  · simp [hz]
  · have hm (i : Fin s.n) : e.E.g i (fun j => b (i,j)) = p % e.E.d i := by
      by_contra hn
      apply hz
      unfold ESCMoment.liftWeight
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hn])
    exact mul_le_mul_of_nonneg_left (e.hsound p b hp hm) (lift_nonneg e.E p b)

/-- We only need the weaker exp(-4H) bound already used by the v7 analytic
budget. The factor 1/2 in the model-vs-uniform comparison costs no exponent. -/
theorem model_survival {W : Family} {B : ℕ} {s : CRTState B} {β C : ℝ}
    (e : CompressedEncoding W B s β C) (H : ℝ) (hH : 1 ≤ H)
    (hu : Real.exp (-2*H) ≤ expect uniform (avoidValue (Finset.Icc 2 B) e.bad)) :
    Real.exp (-4*H) ≤ expect (ESCMoment.model e.E) (cnfValue e.F) := by
  have hU : Real.exp (-2*H) ≤ expect uniform (cnfValue e.F) := by
    simpa only [show cnfValue e.F = avoidValue (Finset.Icc 2 B) e.bad from funext e.hcnf] using hu
  have hdom : expect uniform (cnfValue e.F)/2 ≤
      expect (ESCMoment.model e.E) (cnfValue e.F) := by
    unfold expect
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro b hb
    calc
      _ = (uniform b/2)*cnfValue e.F b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (e.hratioLo b) (cnf_bounds _ _).1
  have h2 : (2:ℝ) ≤ Real.exp (2*H) := by linarith [Real.add_one_le_exp (2*H)]
  have hsmall : Real.exp (-4*H) ≤ Real.exp (-2*H)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    calc
      _ ≤ Real.exp (-4*H)*Real.exp (2*H) := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact hsmall.trans ((div_le_div_of_nonneg_right hU (by norm_num)).trans hdom)

/-- Uniform choices of the inflation factor and load threshold. -/
theorem parameters (c η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 1 < c*η) :
    ∃ β ell : ℝ, 1 < β ∧ 0 < ell ∧ ell ≤ 1/4 ∧ β*Real.exp (2*ell) ≤ c := by
  have hc0 : 0 < c := by
    by_contra hn
    have hcneg : c ≤ 0 := le_of_not_gt hn
    have h := mul_nonpos_of_nonpos_of_nonneg hcneg hη.le
    linarith
  have hc1 : 1 < c := lt_of_lt_of_le hc (by simpa using mul_le_mul_of_nonneg_left hη1 hc0.le)
  let β : ℝ := (1+c)/2
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβc : β < c := by dsimp [β]; linarith
  have hβ0 : 0 < β := by linarith
  have hlog : 0 < Real.log (c/β) := Real.log_pos ((lt_div_iff₀ hβ0).mpr (by simpa using hβc))
  let ell : ℝ := min (1/4) (Real.log (c/β)/2)
  have hell : 0 < ell := lt_min (by norm_num) (by linarith)
  have hell4 : ell ≤ 1/4 := min_le_left _ _
  have helllog : ell ≤ Real.log (c/β)/2 := min_le_right _ _
  have he : Real.exp (2*ell) ≤ c/β := by
    calc
      _ ≤ Real.exp (Real.log (c/β)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log (div_pos hc0 hβ0)
  refine ⟨β,ell,hβ,hell,hell4,?_⟩
  calc
    _ ≤ β*(c/β) := mul_le_mul_of_nonneg_left he hβ0.le
    _ = _ := by field_simp

/-- Derive the full finite-scale producer from the three library interfaces.
The constants are independent of B. -/
theorem general_crt_producer (lib : Libraries) : GeneralCRTProducer := by
  intro W S η c K hη hη1 hc hK hSafe hBarrier hDensity
  obtain ⟨β,ell,hβ,hell,hell4,hgap⟩ := parameters c η hη hη1 hc
  obtain ⟨D,hD,hden⟩ := hDensity
  obtain ⟨Cd,hCd,hdesc⟩ := lib.descent W S η c ell hη hη1 hc hell hSafe hBarrier
  obtain ⟨Ce,hCe,henc⟩ := lib.encoding β hβ
  let A : ℝ := 1+(D+1)+Cd*(D+1)+Ce
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ Cd by linarith) (show 0 ≤ D+1 by linarith)]
  have hAD : D+1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ Cd by linarith) (show 0 ≤ D+1 by linarith)]
  have hACd : Cd*(D+1) ≤ A := by dsimp [A]; linarith
  have hACe : Ce ≤ A := by dsimp [A]; nlinarith [mul_nonneg (show 0 ≤ Cd by linarith) (show 0 ≤ D+1 by linarith)]
  refine ⟨A,hA,?_⟩
  intro B hB
  let L := logScale B
  have hL : 1 ≤ L := by
    dsimp [L,logScale]
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega) : (1:ℝ) ≤ B)]
  have hL0 : 0 < L := by linarith
  have hpow1 : 1 ≤ L^K := by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hL hK)
  let H := max 1 (density W c B)
  have hH : 1 ≤ H := le_max_left _ _
  have hHden : density W c B ≤ H := le_max_right _ _
  have hHbound : H ≤ (D+1)*L^K := by
    apply max_le
    · nlinarith [mul_nonneg hD.le (Real.rpow_nonneg hL0.le K)]
    · exact (hden B (by omega)).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL0.le K))
  obtain ⟨d⟩ := hdesc B H hB hH hHden
  let s := d.state
  obtain ⟨e⟩ := henc W B s hB d.hspace
  have hnon (R : ℕ) (_ : R ∈ Finset.Icc 2 B) : 0 ≤ s.prob W R := by
    unfold CRTState.prob
    positivity
  have hu := lib.lll s.n e.t (Finset.Icc 2 B) s.support e.bad (s.prob W) c β ell H
    hβ hell hell4 hgap hnon d.hzero e.hdepends e.hinflate d.hload d.hsum
  let g : GeneralEncoding W B H :=
    { M := s.M, a := s.a, n := s.n, t := e.t, E := e.E, F := e.F, w := e.w
      hwidth := e.hwidth, hM := s.hM, ha := s.ha, hcop := s.hcop, hd := e.hd
      hc := fun i => by rw [e.hblocks i]; exact s.hcopBlock i
      hpairs := fun i j hij => by
        change (e.E.d i).Coprime (e.E.d j)
        rw [e.hblocks i,e.hblocks j]
        exact s.hpair hij
      hratio := e.hratioHi, hsurv := model_survival e H hH hu
      haccept := fun p hp hc' => lift_sound e p hp hc' }
  have hMbound : Real.log (s.M:ℝ) ≤ (Cd*(D+1))*L^(K+1) := by
    calc
      _ ≤ Cd*H*L := d.hlogM
      _ ≤ Cd*((D+1)*L^K)*L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHbound (by linarith)) hL0.le
      _ = _ := by rw [Real.rpow_add hL0,Real.rpow_one]; ring
  exact ⟨H,g,hH,hHbound.trans (mul_le_mul_of_nonneg_right hAD (by positivity)),
    hMbound.trans (mul_le_mul_of_nonneg_right hACd (by positivity)),
    e.hsize.trans (mul_le_mul_of_nonneg_right hACe hL0.le),
    e.hbits.trans (mul_le_mul_of_nonneg_right hACe hL0.le),
    e.hw.trans (mul_le_mul_of_nonneg_right hACe hL0.le)⟩

#print axioms lift_normalized
#print axioms lift_sound
#print axioms model_survival
#print axioms general_crt_producer
end
end PrimeAvoidanceV9
