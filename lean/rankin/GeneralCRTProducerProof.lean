import GeneralCRTEncoding

/-! Adapter to the exact V8 GeneralCRTProducer proposition.
The CRT obligation is constructive, and the chosen class lies in 1 mod 840. -/
open scoped BigOperators
noncomputable section
namespace GeneralCRTProof
open PrimeCongruenceAvoidanceV8
open ESCDepthStretched (Bits CNF cnfValue uniform expect)
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000

variable {cfg : Config} {B : ℕ} {H : ℝ} {c : FixedCRT cfg B H}

/-- Exact identification of the copied v7 block model with the general moment
library. No approximation or analytic theorem is used here. -/
def toBlock (e : Encoding B H c) : ESCMoment.BlockEncoding (Fin e.n) (Fin e.t) where
  d := e.d
  g := e.g
  hpos := fun i => (e.hmod i).1
  hunit := e.hunit
  hsurj := e.hsurj

theorem fiber_eq (e : Encoding B H c) (i : Fin e.n) (r : ℕ) :
    ESCMoment.bitsFiber (toBlock e) i r = e.fiber i r := by
  classical
  ext b
  simp [ESCMoment.bitsFiber, Encoding.fiber, toBlock]
  apply @Finset.mem_filter_univ

theorem model_eq (e : Encoding B H c) :
    ESCMoment.model (toBlock e) = e.modelWeight := by
  funext b
  change (∏ i : Fin e.n, ((e.d i).totient:ℝ)⁻¹ *
      ((ESCMoment.bitsFiber (toBlock e) i (e.g i (fun j => b (i,j)))).card:ℝ)⁻¹) =
    ∏ i : Fin e.n, ((e.d i).totient:ℝ)⁻¹ *
      ((e.fiber i (e.g i (fun j => b (i,j)))).card:ℝ)⁻¹
  simp only [fiber_eq]

theorem lift_eq (e : Encoding B H c) (p : ℕ) :
    ESCMoment.liftWeight (toBlock e) p = e.liftWeight p := by
  funext b
  change (∏ i : Fin e.n, if e.g i (fun j => b (i,j)) = p % e.d i then
      ((ESCMoment.bitsFiber (toBlock e) i (p % e.d i)).card:ℝ)⁻¹ else 0) =
    ∏ i : Fin e.n, if e.g i (fun j => b (i,j)) = p % e.d i then
      ((e.fiber i (p % e.d i)).card:ℝ)⁻¹ else 0
  simp only [fiber_eq]

/-- Acceptance of a prime's inverse fiber is exactly its avoidance indicator.
The result actually holds for all integers coprime to the blocks. -/
theorem accept_expect (e : Encoding B H c) (p : ℕ)
    (hp : p % c.M = c.a) (hc : ∀ i, p.Coprime (e.d i)) :
    expect (ESCMoment.liftWeight (toBlock e) p) (cnfValue e.F) =
      (if Avoids cfg.W B p then 1 else 0) := by
  classical
  rw [lift_eq]
  have hh : ∀ b, e.liftWeight p b * cnfValue e.F b =
      e.liftWeight p b * (if Good cfg B p then 1 else 0) := by
    intro b
    by_cases hz : e.liftWeight p b = 0
    · simp [hz]
    · rw [e.haccept p b hp (EncodingProof.lift_supported e p b hz)]
  have hnorm := EncodingProof.sum_lift e p hc
  unfold expect at hnorm ⊢
  simp only [mul_one] at hnorm
  rw [Finset.sum_congr rfl (fun b _ => hh b), ← Finset.sum_mul, hnorm, one_mul]
  rw [good_iff_avoids cfg B p]

/-- Bound on the number of bits, including the case of no free prime blocks. -/
theorem log_bits_bound (e : Encoding B H c) (hB : 840 ≤ B) :
    Real.log (((e.n*e.t:ℕ):ℝ)+1) ≤ 203*(1+Real.log (B:ℝ)) := by
  let L : ℝ := 1+Real.log (B:ℝ)
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hlog := Real.log_nonneg hB1
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  have ht : (e.t:ℝ) ≤ 200*L := by have hh := e.ht; dsimp [L]; linarith
  have hn : (e.n:ℝ) ≤ B := by exact_mod_cast e.hn
  have hnt : (e.n:ℝ)*(e.t:ℝ) ≤ (B:ℝ)*(200*L) :=
    mul_le_mul hn ht (by positivity) (by linarith)
  have hBL : 1 ≤ (B:ℝ)*L := one_le_mul_of_one_le_of_one_le hB1 hL
  have hN : (((e.n*e.t:ℕ):ℝ)+1) ≤ 201*(B:ℝ)*L := by
    push_cast
    nlinarith only [hnt,hBL]
  calc
    _ ≤ Real.log (201*(B:ℝ)*L) := Real.log_le_log (by positivity) hN
    _ = Real.log 201+Real.log (B:ℝ)+Real.log L := by
      rw [Real.log_mul (by positivity : (201:ℝ)*B ≠ 0) hL0.ne', Real.log_mul (by norm_num) (by linarith : (B:ℝ) ≠ 0)]
    _ ≤ 203*L := by
      have h201 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<201)
      have hl := Real.log_le_sub_one_of_pos hL0
      dsimp [L] at *
      linarith

/-- Construct the producer from a Jacobi barrier and the density estimate.
All finite CRT work is performed by the generic source port. -/
theorem general_crt_producer_mod840 : GeneralCRTProducerOn (fun p => p % 840 = 1) := by
  classical
  intro W cWeight K hc hK hJ hD
  obtain ⟨D,hD0,hDensity⟩ := hD
  let cfg : Config := ⟨W,cWeight,hc,hJ⟩
  let D₀ : ℝ := 840*D+1
  let C : ℝ := 64/dropFactor cfg+5
  let A : ℝ := D₀+C*D₀+600+203
  have hd : 0 < dropFactor cfg := dropFactor_pos cfg
  have hD₀ : 1 ≤ D₀ := by dsimp [D₀]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCD : 0 ≤ C*D₀ := mul_nonneg hC (by linarith)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨A,hA,?_⟩
  intro B hB
  let L : ℝ := 1+Real.log (B:ℝ)
  let H : ℝ := D₀*L^K
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hB1]
  have hL0 : 0 < L := by linarith
  have hLK : 1 ≤ L^K := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hL hK : L^(0:ℝ) ≤ L^K)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hD₀ hLK
  have hbound : weightedDensity cfg B ≤ H := by
    have hh := weightedDensity_le cfg B
    have hD' := hDensity B (by omega)
    have h0 : 0 ≤ L^K := Real.rpow_nonneg hL0.le _
    change weightedDensity cfg B ≤ D₀*L^K
    change weightedDensity cfg B ≤ 840*density W cWeight B at hh
    change density W cWeight B ≤ D*L^K at hD'
    have h' := mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ) ≤ 840)
    dsimp [D₀]
    nlinarith only [hh,h',h0]
  obtain ⟨f⟩ := fixed_crt_exists (cfg := cfg) B hB H hH hbound
  obtain ⟨e,hRatio,hSurv,_hNorm⟩ := encoding_exists (c := f) hB hH
  let g : GeneralEncoding W B H :=
    { M := f.M
      a := f.a
      n := e.n
      t := e.t
      E := toBlock e
      F := e.F
      hwidth := e.hwidth
      hM := f.hM
      ha := f.ha
      hcop := f.hcop
      hd := fun i => (e.hmod i).2.1
      hc := fun i => (e.hmod i).2.2.symm
      hpairs := fun i j hij => e.hpair i j hij
      hratio := fun b => by
        rw [model_eq]
        have he : Real.exp (-10*(1:ℝ)) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
        exact (hRatio b).trans (mul_le_mul_of_nonneg_right (by linarith)
          (by unfold uniform; positivity))
      hsurv := by rw [model_eq]; exact hSurv
      haccept := fun p hp hco => accept_expect e p hp hco }
  refine ⟨H,g,hH,?_,?_,?_,?_,?_⟩
  · change D₀*L^K ≤ A*L^K
    exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (Real.rpow_nonneg hL0.le _)
  · change Real.log (f.M:ℝ) ≤ A*L^(K+2)
    have hsize : Real.log (f.M:ℝ) ≤ C*H*L^2 := f.hsize
    have he : C*H*L^2 = (C*D₀)*L^(K+2) := by
      change C*(D₀*L^K)*L^2 = _
      rw [← mul_assoc C D₀, mul_assoc (C*D₀), ← Real.rpow_natCast,
        ← Real.rpow_add hL0]
      norm_num
    rw [he] at hsize
    exact hsize.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith)
      (Real.rpow_nonneg hL0.le _))
  · change Real.log ((e.F.length:ℝ)+2) ≤ A*L^2
    have hf := e.hclauses
    have hq : 1+1+Real.log (B:ℝ) ≤ 2*L := by dsimp [L]; linarith [Real.log_nonneg hB1]
    calc
      _ ≤ 300*(1+1+Real.log (B:ℝ))*L := hf
      _ ≤ 600*L^2 := by
        have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ 300*L by positivity)
        nlinarith only [hh]
      _ ≤ A*L^2 := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (sq_nonneg L)
  · change Real.log (((e.n*e.t:ℕ):ℝ)+1) ≤ A*L
    exact (log_bits_bound e hB).trans (mul_le_mul_of_nonneg_right
      (by dsimp [A]; linarith) hL0.le)

  · intro p hp
    change p % f.M = f.a at hp
    calc
      p % 840 = (p % f.M) % 840 := (Nat.mod_mod_of_dvd p f.h840).symm
      _ = f.a % 840 := by rw [hp]
      _ = 1 := f.hbase

theorem general_crt_producer : GeneralCRTProducer := by
  intro W c K hc hK hj hd
  obtain ⟨A,hA,hraw⟩ := general_crt_producer_mod840 W c K hc hK hj hd
  refine ⟨A,hA,?_⟩
  intro B hB
  obtain ⟨H,g,hH,hHeight,hM,hF,hN,_⟩ := hraw B hB
  exact ⟨H,g,hH,hHeight,hM,hF,hN⟩

#print axioms general_crt_producer_mod840
#print axioms general_crt_producer
end GeneralCRTProof
