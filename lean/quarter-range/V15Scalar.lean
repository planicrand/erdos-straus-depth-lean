import V15PrimeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar asymptotic selection. All exponents have slack. We use a
single cutoff for the smooth part, and a subexponential short-modulus
cutoff. No prime number theorem, GRH or shifted-mean input is assumed here. -/
namespace PrimeAvoidanceV11
open scoped BigOperators Topology
open Filter Asymptotics
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 10000000

def Y (a x : ℝ) : ℕ := ⌈x^a⌉₊
def T0 (ρ x : ℝ) : ℕ := ⌈Real.exp (x^ρ)⌉₊
def S0 (ρ x : ℝ) : ℝ := Real.exp (x^ρ/10)
def U0 (ρ x : ℝ) : ℝ := x^(-ρ/2)
def Q0 (D x : ℝ) : ℝ := x^(D+2)
def baseLog (T : ℕ) : ℝ := Real.exp 6*(1+Real.log (T:ℝ))

theorem logScale_one {B : ℕ} (hB : 1≤B) : 1≤L B := by
  unfold L
  linarith [Real.log_nonneg (by exact_mod_cast hB : (1:ℝ)≤B)]

theorem rpow_product_bound {x u v a b : ℝ} (hx : 0<x) (hu : 0≤u) (hv : 0≤v)
    (ha : u≤x^a) (hb : v≤x^b) : u*v≤x^(a+b) := by
  rw [Real.rpow_add hx]
  exact mul_le_mul ha hb hv (Real.rpow_nonneg hx.le _)

theorem nat_power_bound {x u a : ℝ} (hx : 0<x) (hu : 0≤u) (h : u≤x^a) (n : ℕ) :
    u^n≤x^(a*(n:ℝ)) := by
  rw [Real.rpow_mul hx.le,Real.rpow_natCast]
  exact pow_le_pow_left₀ hu h n

theorem rpow_quotient_bound {x u v a b : ℝ} (hx : 0<x) (hu : 0≤u)
    (hv : x^b≤v) (ha : u≤x^a) : u/v≤x^(a-b) := by
  have hv0 : 0<v := (Real.rpow_pos_of_pos hx _).trans_le hv
  rw [Real.rpow_sub hx]
  exact (div_le_div_of_nonneg_right ha hv0.le).trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (Real.rpow_pos_of_pos hx _) hv)

/-- Any fixed constant is eventually smaller than a positive power. -/
theorem eventually_const_le_power (A r : ℝ) (hr : 0<r) : ∀ᶠ x : ℝ in atTop, A≤x^r :=
  (tendsto_rpow_atTop hr).eventually_ge_atTop A

/-- Any fixed multiple of log x is eventually smaller than a positive power. -/
theorem eventually_log_mul_le (A r e : ℝ) (hA : 0≤A) (hr : 0<r) (he : 0<e) :
    ∀ᶠ x : ℝ in atTop, A*Real.log x≤e*x^r := by
  have h := (isLittleO_log_rpow_atTop hr).def (show 0<e/(A+1) by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx1),abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) r)] at hx
  have hdiv : Real.log x≤(e*x^r)/(A+1) := by
    convert hx using 1 <;> ring
  have hmul := (le_div_iff₀ (show 0<A+1 by linarith)).mp hdiv
  nlinarith [Real.log_nonneg hx1]

private theorem eventually_affine_log_le (A B r : ℝ) (hB : 0≤B) (hr : 0<r) :
    ∀ᶠ x : ℝ in atTop, A+B*Real.log x≤x^r := by
  have h1 := eventually_const_le_power (2*A) r hr
  have h2 := eventually_log_mul_le B r (1/2) hB hr (by norm_num)
  filter_upwards [h1,h2] with x hx1 hx2
  linarith

private theorem ceil_bounds (z : ℝ) (hz : 1≤z) : z≤(⌈z⌉₊:ℝ) ∧ (⌈z⌉₊:ℝ)≤2*z := by
  refine ⟨Nat.le_ceil _,?_⟩
  have h := Nat.ceil_lt_add_one (show 0≤z by linarith)
  linarith

/-- Uniform cutoff facts, established by elementary log/power comparison. -/
theorem cutoff_eventually (a ρ D : ℝ) (ha : 0<a) (hρ : 0<ρ) (hD : 0≤D) :
    ∀ᶠ x : ℝ in atTop,
      1≤x ∧ 7≤Y a x ∧ 840≤T0 ρ x ∧
      x^a≤(Y a x:ℝ) ∧ (Y a x:ℝ)≤2*x^a ∧
      baseLog (Y a x)≤x^ρ ∧ baseLog (T0 ρ x)≤x^(2*ρ) ∧
      Real.exp 6≤x ∧ 0≤U0 ρ x ∧ U0 ρ x≤1/2 ∧
      U0 ρ x*Real.log (Y a x:ℝ)≤1 ∧ 1≤Q0 D x ∧
      8*(S0 ρ x*Q0 D x)^2≤(T0 ρ x:ℝ) := by
  have ha7 := eventually_const_le_power 7 a ha
  have ht840 := eventually_const_le_power (Real.log 840) ρ hρ
  have hylog := eventually_affine_log_le (Real.exp 6*(1+Real.log 2)) (Real.exp 6*a) ρ (by positivity) hρ
  have htlog := eventually_const_le_power (Real.exp 6*(2+Real.log 2)) ρ hρ
  have hu2 := eventually_const_le_power 2 (ρ/2) (by positivity)
  have hulog := eventually_affine_log_le (Real.log 2) a (ρ/2) ha.le (by positivity)
  have hsize1 := eventually_const_le_power (2*Real.log 8) ρ hρ
  have hsize2 := eventually_log_mul_le (2*(D+2)) ρ (3/10) (by positivity) hρ (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),ha7,ht840,hylog,htlog,eventually_ge_atTop (Real.exp 6),hu2,hulog,hsize1,hsize2] with x hx h7 h840 hyL htL he6 huL huCost hs1 hs2
  have hx0 : 0<x := by linarith
  have hxa : 1≤x^a := Real.one_le_rpow hx ha.le
  have hxr : 1≤x^ρ := Real.one_le_rpow hx hρ.le
  obtain ⟨hylo,hyhi⟩ := ceil_bounds (x^a) hxa
  obtain ⟨htlo,hthi⟩ := ceil_bounds (Real.exp (x^ρ)) (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity))
  have hy7 : 7≤Y a x := by exact_mod_cast (h7.trans hylo : (7:ℝ)≤(Y a x:ℝ))
  have ht840' : 840≤T0 ρ x := by
    have h := Real.exp_le_exp.mpr h840
    rw [Real.exp_log (by norm_num : 0<(840:ℝ))] at h
    exact_mod_cast h.trans htlo
  have hylog' : Real.log (Y a x:ℝ)≤Real.log 2+a*Real.log x := by
    have h := Real.log_le_log (by exact_mod_cast (show 0<Y a x by omega)) hyhi
    rwa [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.rpow_pos_of_pos hx0 _).ne',Real.log_rpow hx0] at h
  have htlog' : Real.log (T0 ρ x:ℝ)≤Real.log 2+x^ρ := by
    have h := Real.log_le_log (by exact_mod_cast (show 0<T0 ρ x by omega)) hthi
    rwa [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp] at h
  have hyB : baseLog (Y a x)≤x^ρ := by
    unfold baseLog
    calc
      _ ≤ Real.exp 6*(1+(Real.log 2+a*Real.log x)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hylog']) (Real.exp_nonneg _)
      _ = Real.exp 6*(1+Real.log 2)+(Real.exp 6*a)*Real.log x := by ring
      _ ≤ _ := hyL
  have htB : baseLog (T0 ρ x)≤x^(2*ρ) := by
    have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have hbase : baseLog (T0 ρ x)≤(Real.exp 6*(2+Real.log 2))*x^ρ := by
      unfold baseLog
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hxr) (show 0≤1+Real.log 2 by linarith)]
    exact hbase.trans (by rw [show 2*ρ=ρ+ρ by ring,Real.rpow_add hx0]; exact mul_le_mul_of_nonneg_right htL (by positivity))
  have hu : U0 ρ x = (x^(ρ/2))⁻¹ := by unfold U0; rw [show -ρ/2= -(ρ/2) by ring,Real.rpow_neg hx0.le]
  have hu0 : 0≤U0 ρ x := by unfold U0; positivity
  have huhalf : U0 ρ x≤1/2 := by
    rw [hu,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) huL
  have hucost : U0 ρ x*Real.log (Y a x:ℝ)≤1 := by
    rw [hu,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr (by simpa using hylog'.trans huCost)
  have hq : 1≤Q0 D x := Real.one_le_rpow hx (by linarith)
  have hsize : 8*(S0 ρ x*Q0 D x)^2≤(T0 ρ x:ℝ) := by
    apply le_trans _ htlo
    have heq : 8*(S0 ρ x*Q0 D x)^2 = Real.exp (Real.log 8+2*(x^ρ/10+(D+2)*Real.log x)) := by
      calc
        _ = Real.exp (Real.log 8)*(Real.exp (x^ρ/10)*Real.exp ((D+2)*Real.log x))^2 := by
          rw [Real.exp_log (by norm_num : 0<(8:ℝ))]
          unfold S0 Q0
          have hv : x^(D+2) = Real.exp ((D+2)*Real.log x) := by
            rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
          rw [hv]
        _ = _ := by
          rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
          congr 1 <;> push_cast <;> ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    linarith
  exact ⟨hx,hy7,ht840',hylo,hyhi,hyB,htB,he6,hu0,huhalf,hucost,hq,hsize⟩

/-- Stronger than any prescribed inverse power, with a single smooth-part
threshold. This is the scalar step in the exceptional Rankin estimate. -/
theorem rankin_decay_eventually (ρ E : ℝ) (hρ : 0<ρ) (hE : 0≤E) :
    ∀ᶠ x : ℝ in atTop, (S0 ρ x)^(-U0 ρ x)≤x^(-E) := by
  have h := eventually_log_mul_le E (ρ/2) (1/10) hE (by positivity) (by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hx0 : 0<x := by linarith
  rw [show x^(-E)=Real.exp (Real.log x*(-E)) from Real.rpow_def_of_pos hx0 _]
  rw [S0,U0,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  apply Real.exp_le_exp.mpr
  have he : x^ρ*x^(-ρ/2)=x^(ρ/2) := by rw [← Real.rpow_add hx0]; congr 1; ring
  linarith [show (x^ρ/10)*(-x^(-ρ/2))= -(x^(ρ/2))/10 by rw [← he]; ring]

/-- Bound all Euler exponents needed for moments 1 and k by one integer. -/
theorem exponent_bound_exists (k : ℕ) : ∃ N : ℕ, k+1≤N ∧
    ∀ m≤10*(k+5), eulerExponent m≤N := by
  let I := Finset.range (10*(k+5)+1)
  refine ⟨k+1+∑ m∈I,eulerExponent m,by omega,?_⟩
  intro m hm
  have h := Finset.single_le_sum (s:=I) (f:=eulerExponent) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : m<10*(k+5)+1))
  omega

private theorem HB_power {N m T : ℕ} {x t : ℝ} (hx : 1≤x) (ht : 0≤t) (hT : 1≤T)
    (hm : eulerExponent m≤N) (hbase : baseLog T≤x^t) : HB m T≤x^(t*(N:ℝ)) := by
  have hb0 : 0≤baseLog T := by unfold baseLog; have := Real.log_nonneg (by exact_mod_cast hT : (1:ℝ)≤T); positivity
  unfold HB
  change baseLog T ^ eulerExponent m≤_
  have h := nat_power_bound (by linarith : 0<x) hb0 hbase (eulerExponent m)
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hx (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) ht))

private theorem GB_power {N k j l T : ℕ} {x t r : ℝ} (hx : 1≤x) (ht : 0≤t) (hr : 0≤r) (hT : 1≤T)
    (hj : j≤k) (hl : l≤2) (hN : ∀ m≤10*(k+5),eulerExponent m≤N)
    (hbase : baseLog T≤x^t) (hconst : 5*(841:ℝ)^(2*k)≤x^r) :
    GB j l T≤x^(t*(N:ℝ)+r) := by
  have hprod : (j+5)*l≤(k+5)*2 := Nat.mul_le_mul (by omega) hl
  have hprod' : j*l≤k*2 := Nat.mul_le_mul hj hl
  have hm1 : 2*((j+5)*l)≤10*(k+5) := by omega
  have hm2 : 4*j*l≤10*(k+5) := by rw [mul_assoc]; omega
  have h1 := HB_power hx ht hT (hN _ hm1) hbase
  have h2 := HB_power hx ht hT (hN _ hm2) hbase
  have hp : (841:ℝ)^(j*l)≤(841:ℝ)^(2*k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : HB (2*((j+5)*l)) T+4*HB (4*j*l) T≤5*x^(t*(N:ℝ)) := by linarith
  unfold GB
  calc
    _ ≤ (841:ℝ)^(2*k)*(5*x^(t*(N:ℝ))) := mul_le_mul hp hs (add_nonneg (HB_nonneg _ _ hT) (mul_nonneg (by norm_num) (HB_nonneg _ _ hT))) (by positivity)
    _ = (5*(841:ℝ)^(2*k))*x^(t*(N:ℝ)) := by ring
    _ ≤ _ := by rw [Real.rpow_add (by linarith : 0<x),mul_comm (x^(t*(N:ℝ)))]; exact mul_le_mul_of_nonneg_right hconst (by positivity)

private theorem kernel_power {N k y j : ℕ} {x ρ : ℝ} (hx : 1≤x) (hρ : 0≤ρ) (hy : 2≤y) (hj : j≤k)
    (hN : ∀ m≤10*(k+5),eulerExponent m≤N) (hybase : baseLog y≤x^ρ) (h840 : (840:ℝ)≤x^ρ) :
    kernelBudget y j≤x^(ρ*((N:ℝ)+1)) := by
  have hb := HB_power hx hρ (by omega : 1≤y) (hN j (by omega)) hybase
  change 840*HB j y≤_
  have h := rpow_product_bound (by linarith : 0<x) (by norm_num : 0≤(840:ℝ)) (HB_nonneg _ _ (by omega)) h840 hb
  convert h using 1 <;> ring

/-- A small power of the logarithmic scale absorbs every finite Euler
exponent. The explicit exponent 10(N+1)^2 is intentionally very generous. -/
theorem coefficient_budgets (B y k N T : ℕ) (c C ρ ε D S u : ℝ)
    (hB : 840≤B) (hy : 7≤y) (hT : 840≤T) (hk : 4≤k) (hN0 : k+1≤N)
    (hN : ∀ m≤10*(k+5),eulerExponent m≤N) (hρ : 0<ρ) (hε : 0<ε) (hε1 : ε≤1)
    (hD : D=10*((N:ℝ)+1)^2) (hρD : ρ*D≤ε/4) (hc : 1<c) (hC : 0<C)
    (hS : 0<S) (hu : 0≤u) (hbaseY : baseLog y≤(L B)^ρ)
    (hbaseT : baseLog T≤(L B)^(2*ρ)) (hbaseB : baseLog B≤(L B)^(2:ℝ))
    (h840 : (840:ℝ)≤(L B)^ρ) (h6 : (6:ℝ)≤(L B)^ρ)
    (hGB : 5*(841:ℝ)^(2*k)≤(L B)^ρ) (hCC : C≤(L B)^ρ)
    (hdecay : S^(-u)≤(L B)^(-(10*D+100))) :
    (∀ j : ℕ, 0<j → j≤k → crudeC y j B≤(L B)^D ∧ crudeC y j T≤(L B)^ρ* (L B)^(ε/4) ∧
      exceptionC B y j S u≤(L B)^(-D) ∧ regularC B y j c C≤(L B)^((j:ℝ)*(c+2)+ε/4)) := by
  let x := L B
  have hx : 1≤x := logScale_one (by omega)
  have hx0 : 0<x := by linarith
  have hNreal : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD1 : 1≤D := by rw [hD]; nlinarith
  have hρ1 : ρ≤1 := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hD1)]
  have hlarge : ∀ j : ℕ, j≤k → (j:ℝ)≤N := fun j hj => by exact_mod_cast (hj.trans (by omega : k≤N))
  have hkr : ∀ j : ℕ, j≤k → kernelBudget y j≤x^(ρ*((N:ℝ)+1)) := fun j hj => kernel_power hx hρ.le (by omega) hj hN hbaseY h840
  have h6B : 6*HB 4 B≤x^(2*(N:ℝ)+ρ) := by
    have h := HB_power hx (by norm_num : (0:ℝ)≤2) (by omega : 1≤B) (hN 4 (by omega)) hbaseB
    have hh := rpow_product_bound hx0 (by norm_num : 0≤(6:ℝ)) (HB_nonneg _ _ (by omega)) h6 h
    convert hh using 1 <;> ring
  have h6T : 6*HB 4 T≤x^(2*ρ*(N:ℝ)+ρ) := by
    have h := HB_power hx (by positivity : 0≤2*ρ) (by omega : 1≤T) (hN 4 (by omega)) hbaseT
    have hh := rpow_product_bound hx0 (by norm_num : 0≤(6:ℝ)) (HB_nonneg _ _ (by omega)) h6 h
    convert hh using 1 <;> ring
  intro j hj hjk
  have hjm : (j-1:ℕ)≤k := by omega
  have hJ : ((j-1:ℕ):ℝ)≤N := hlarge _ hjm
  have hJR : (j:ℝ)≤N := hlarge _ hjk
  have hJ0 : 0≤((j-1:ℕ):ℝ) := by positivity
  have hcoefB := GB_power hx (by norm_num : (0:ℝ)≤2) hρ.le (by omega : 1≤B) hjk (by decide : (1:ℕ)≤2) hN hbaseB hGB
  have hcoefT := GB_power hx (by positivity : 0≤2*ρ) hρ.le (by omega : 1≤T) hjk (by decide : (1:ℕ)≤2) hN hbaseT hGB
  have hcoef2 := GB_power hx (by norm_num : (0:ℝ)≤2) hρ.le (by omega : 1≤B) hjk (by decide : (2:ℕ)≤2) hN hbaseB hGB
  have hF_B : 0 ≤ (6*HB 4 B)^(j-1) :=
    pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) _
  have hF_T : 0 ≤ (6*HB 4 T)^(j-1) :=
    pow_nonneg (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) _
  have hpreB : kernelBudget y (j-1)*(6*HB 4 B)^(j-1)≤x^D := by
    have hp := nat_power_bound hx0 (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) h6B (j-1)
    have h := rpow_product_bound hx0 (kernelBudget_nonneg _ _ (by omega)) hF_B (hkr _ hjm) hp
    refine h.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
    rw [hD]
    nlinarith [mul_le_mul_of_nonneg_left hρ1 (show 0≤(N:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right hρ1 hJ0,mul_le_mul_of_nonneg_left hJ (show 0≤2*(N:ℝ) by positivity)]
  have hb : crudeC y j B≤x^D := by
    have hp := nat_power_bound hx0 (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) h6B (j-1)
    have h := rpow_product_bound hx0 (kernelBudget_nonneg _ _ (by omega)) hF_B (hkr _ hjm) hp
    have hh := rpow_product_bound hx0 (mul_nonneg (kernelBudget_nonneg _ _ (by omega)) hF_B) (GB_nonneg _ _ _ (by omega)) h hcoefB
    unfold crudeC
    refine hh.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
    rw [hD]
    nlinarith [mul_le_mul_of_nonneg_left hρ1 (show 0≤(N:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right hρ1 hJ0,mul_le_mul_of_nonneg_left hJ (show 0≤2*(N:ℝ) by positivity)]
  have ht : crudeC y j T≤x^ρ*x^(ε/4) := by
    have hp := nat_power_bound hx0 (mul_nonneg (by norm_num) (HB_nonneg _ _ (by omega))) h6T (j-1)
    have h := rpow_product_bound hx0 (kernelBudget_nonneg _ _ (by omega)) hF_T (hkr _ hjm) hp
    have hh := rpow_product_bound hx0 (mul_nonneg (kernelBudget_nonneg _ _ (by omega)) hF_T) (GB_nonneg _ _ _ (by omega)) h hcoefT
    unfold crudeC
    rw [← Real.rpow_add hx0]
    refine hh.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
    have hpoly : ((N:ℝ)+1)+(2*(N:ℝ)+1)*((j-1:ℕ):ℝ)+(2*(N:ℝ)+1)≤D := by
      rw [hD]; nlinarith [mul_le_mul_of_nonneg_left hJ (show 0≤2*(N:ℝ)+1 by positivity)]
    have hm := mul_le_mul_of_nonneg_left hpoly hρ.le
    nlinarith only [hm,hρD,hρ]
  have hexc : exceptionC B y j S u≤x^(-D) := by
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    have hylog := Real.log_nonneg hy1
    have hbaseY0 : 0 ≤ baseLog y := by unfold baseLog; positivity
    have hP := nat_power_bound hx0 hbaseY0 hbaseY 12
    have hP' : baseLog y^12≤x^(12*ρ) := by convert hP using 1 <;> norm_num <;> ring
    have h0 := rpow_product_bound hx0 (Real.rpow_nonneg hS.le _) (pow_nonneg hbaseY0 _) hdecay hP'
    have h1 := rpow_product_bound hx0 hx0.le (mul_nonneg (Real.rpow_nonneg hS.le _) (pow_nonneg hbaseY0 _)) (by rw [Real.rpow_one]) h0
    have h2 := rpow_product_bound hx0 (mul_nonneg hx0.le (mul_nonneg (Real.rpow_nonneg hS.le _) (pow_nonneg hbaseY0 _))) (GB_nonneg _ _ _ (by omega)) h1 hcoef2
    have hpow : x*(S^(-u)*(baseLog y)^12)*GB j 2 B≤x^(-4*D) := by
      refine h2.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
      rw [hD]
      nlinarith
    have hs := Real.sqrt_le_sqrt hpow
    rw [show Real.sqrt (x^(-4*D))=x^(-2*D) by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le]; congr 1; ring] at hs
    unfold exceptionC
    have hh := rpow_product_bound hx0 (mul_nonneg (kernelBudget_nonneg _ _ (by omega)) hF_B) (Real.sqrt_nonneg _) hpreB hs
    rw [show D + -2*D = -D by ring] at hh
    exact hh
  have hr : regularC B y j c C≤x^((j:ℝ)*(c+2)+ε/4) := by
    have h1 := rpow_product_bound hx0 hC.le (Real.rpow_nonneg hx0.le _) hCC (le_refl (x^(c+2)))
    have h2 := nat_power_bound hx0 (mul_nonneg hC.le (Real.rpow_nonneg hx0.le _)) h1 j
    have h3 := rpow_product_bound hx0 (kernelBudget_nonneg _ _ (by omega)) (by positivity) (hkr j hjk) h2
    unfold regularC
    refine h3.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)
    have hh : (N:ℝ)+1+(j:ℝ)≤D := by rw [hD]; nlinarith
    have hhm := mul_le_mul_of_nonneg_left hh hρ.le
    nlinarith only [hhm,hρD]
  exact ⟨hb,ht,hexc,hr⟩

end
end PrimeAvoidanceV11
