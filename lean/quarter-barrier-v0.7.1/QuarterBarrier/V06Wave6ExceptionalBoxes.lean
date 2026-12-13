import QuarterBarrier.V06Wave6WitnessBoxes
import QuarterBarrier.V06Wave5DyadicProgression
import QuarterBarrier.V06Wave5FiberLoads

/-! The unrestricted dyadic quotient estimate for small-variable witnesses.
Only the largest variable is split dyadically. The other two sums are harmonic. -/
open Finset
namespace QuarterBarrier.Manuscript.LowerCRT.ExcBoxes
noncomputable section
open FiberLoads Progression
attribute [local instance] Classical.propDecidable

def V (T R : ℕ) := (witnessClasses R).filter fun x : ℕ =>
  ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ R + 1 = 4*a*b*t ∧
    (R : ℤ) ∣ (x:ℤ)*t+a ∧ (a ≤ T ∨ b ≤ T ∨ t ≤ T)

lemma V_subset (T R : ℕ) : V T R ⊆ witnessClasses R := filter_subset _ _

private lemma smooth_dvd {n : ℕ} (hn : n ≠ 0) (y : ℕ) : smoothPart y n ∣ n := by
  have h : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset (fun p => p ≤ y) n.primeFactors)).trans h.dvd
private lemma aWeight_prime_mul {n q y : ℕ} (hn : n ≠ 0)
    (hq : q = 1 ∨ (q.Prime ∧ y < q)) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2) :
    aWeight c (q*n) ≤ (4*(q:ℝ)⁻¹) * aWeight c n := by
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
    have h : q ≤ 2*q.totient := by
      rcases hq with rfl|⟨hp,_⟩
      · simp
      · rw [Nat.totient_prime hp]
        have := hp.two_le
        omega
    exact_mod_cast h
  unfold aWeight
  calc
    _ ≤ c^(1+omega n) / (q.totient * (n.totient : ℝ)) := by
      gcongr
    _ = (c / (q.totient:ℝ)) * (c^omega n / n.totient) := by
      rw [pow_add,pow_one, div_mul_div_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← div_eq_mul_inv, div_le_div_iff₀ hqφ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) q)]

lemma factorization {s y q R : ℕ} (hR : 0 < R) (hs : smoothPart y R = s)
    (hq : q ∣ roughPart y R) : s*q ∣ R ∧ roughPart y R = q*(R/(s*q)) := by
  obtain ⟨n,hn⟩ := hq
  have ht : (s*q)*n = R := by
    rw [mul_assoc,← hn,← hs,roughPart,Nat.mul_div_cancel' (smooth_dvd hR.ne' y)]
  have h0 : 0 < s*q := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at ht; omega)
  have hr : R/(s*q) = n := by rw [← ht,Nat.mul_div_cancel_left _ h0]
  exact ⟨⟨n,ht.symm⟩,hr.symm ▸ hn⟩

theorem aWeight_row {N m s q y : ℕ} {c D : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2)
    (hq : q = 1 ∨ (q.Prime ∧ y < q)) (hN : 64 ≤ N) (hm : 0 < m)
    (hs : 0 < s) (hh : (s*q)^3 ≤ N) (_hD : 0 ≤ D) (I : Finset ℕ)
    (hi : ∀ v ∈ I, N ≤ v ∧ smoothPart y (4*m*v-1) = s ∧ q ∣ roughPart y (4*m*v-1))
    (h : (∑ v ∈ I, roughWeight c (quotient m (s*q) v)) ≤ D * (Progression.length N (s*q) : ℝ)) :
    (∑ v ∈ I, g y c (4*m*v-1)) ≤ 8*D/(q*m) := by
  have hq0 : 0 < q := hq.elim (fun e => by omega) (fun h => h.1.pos)
  have hh0 : 0 < s*q := by positivity
  have hhN := (Nat.le_self_pow (by decide : 3 ≠ 0) (s*q)).trans hh
  let U := Progression.length N (s*q)
  have hu : 0 < U := Nat.succ_pos _
  have hu' : s*q*U ≤ 2*N := by
    unfold U Progression.length
    rw [Nat.mul_add,mul_one]
    have := Nat.mul_div_le N (s*q)
    omega
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < U by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by unfold U; ring))
  rw [sum_mul,sum_mul,mul_sum]
  apply sum_le_sum
  intro v hv
  obtain ⟨h₁,h₂,h₃⟩ := hi v hv
  have hmn : 1 ≤ m*N := Nat.mul_pos hm (by omega)
  have hmn' : m*N ≤ m*v := Nat.mul_le_mul_left _ h₁
  have hR : 0 < 4*m*v-1 := by rw [mul_assoc]; omega
  obtain ⟨hd,hr⟩ := factorization hR h₂ h₃
  let n := quotient m (s*q) v
  have hn : s*q*n = 4*m*v-1 := Nat.mul_div_cancel' hd
  have hnn : n ≠ 0 := by intro h; rw [h,mul_zero] at hn; omega
  have hmn'' : m*U ≤ 2*n := by
    apply le_of_mul_le_mul_left _ hh0
    calc
      _ = m*(s*q*U) := by ring
      _ ≤ m*(2*N) := Nat.mul_le_mul_left _ hu'
      _ = 2*(m*N) := by ring
      _ ≤ 2*(s*q*n) := by rw [hn,mul_assoc]; omega
      _ = _ := by ring
  have hnn' : 0 ≤ aWeight c n := by unfold aWeight; positivity
  change aWeight c (roughPart y (4*m*v-1)) * _ * _ ≤ 8*(aWeight c n * n)
  rw [hr]
  have hm' : (m:ℝ)*U ≤ 2*n := by exact_mod_cast hmn''
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (aWeight_prime_mul hnn hq hc hc') (by positivity)) (by positivity)).trans ?_
  have hq' : (q:ℝ) ≠ 0 := by positivity
  convert mul_le_mul_of_nonneg_left hm' (show 0 ≤ 4*aWeight c n by positivity) using 1
  · field_simp
  · ring

#print axioms aWeight_row

theorem box_sizes {B y s q N m v : ℕ} {d : Cut B y}
    (hd : 32*64^3 ≤ d.H) (hsq : 32*(d.S*d.Q)^9 ≤ d.H)
    (hQ : q ≤ d.Q) (hS : (s:ℝ) ≤ d.S) (hv : v < 2*N) (hm : m ≤ 4*N^2)
    (hR : d.H < 4*m*v-1) : 64 ≤ N ∧ (s*q)^3 ≤ N := by
  have hhi : d.H ≤ 32*N^3 := by
    calc
      _ ≤ 4*m*v := by omega
      _ ≤ 4*(4*N^2)*(2*N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hv.le
      _ = _ := by ring
  have hs : 32*(s*q)^9 ≤ d.H := by
    have ht : (s:ℝ)*q ≤ d.S*d.Q := mul_le_mul hS (by exact_mod_cast hQ) (by positivity)
      (by linarith [d.hS])
    have ht' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 9)
      (show 0 ≤ (32:ℝ) by norm_num)).trans hsq
    exact_mod_cast ht'
  constructor <;> apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  · exact le_of_mul_le_mul_left (hd.trans hhi) (by decide : 0 < (32:ℕ))
  · rw [← pow_mul]
    exact le_of_mul_le_mul_left (hs.trans hhi) (by decide : 0 < (32:ℕ))

theorem log_range (B : ℕ) : 0 ≤ logB B := by
  by_cases h : B = 0
  · simp [h,logB]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

def cost (B : ℕ) (c : ℝ) := (1+logB (2*B))^(c-1)

lemma cost_nonneg (B : ℕ) (c : ℝ) : 0 ≤ cost B c := by
  have h := log_range (2*B)
  unfold cost
  positivity

lemma cost_le {B N h : ℕ} {c : ℝ} (hc : 1 ≤ c) (_hh : 0 < h)
    (hN : N ≤ B) (hB : 1 ≤ B) :
    (1 + logB (Progression.length N h))^(c-1) ≤ cost B c := by
  have ht : Progression.length N h ≤ 2*B := by
    unfold Progression.length
    have := Nat.div_le_self N h
    omega
  have hpos : 0 < Progression.length N h := Nat.succ_pos _
  have hl := log_range (Progression.length N h)
  exact Real.rpow_le_rpow (by positivity)
    (add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast ht)))
    (sub_nonneg.mpr hc)

def band {B y : ℕ} (d : Cut B y) (q s : ℕ) :=
  (middle d q).filter (fun R => smoothPart y R = s)

def row (I : Finset ℕ) (N x z : ℕ) :=
  (Ico N (2*N)).filter fun v => x ≤ v ∧ z ≤ v ∧ (4*(x*z)*v-1) ∈ I

theorem rows :
    ∃ C : ℝ, 0 < C ∧ ∀ (B y : ℕ) (d : Cut B y) (c : ℝ), 1 ≤ c → c ≤ 2 →
      32*64^3 ≤ d.H → 32*(d.S*d.Q)^9 ≤ d.H →
      ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) → q ≤ d.Q → ∀ s N x z : ℕ,
      N ≤ B → 0 < x → 0 < z →
      (∑ v ∈ row (band d q s) N x z, g y c (4*(x*z)*v-1)) ≤
        C * cost B c / (q * ((x*z:ℕ):ℝ)) := by
  obtain ⟨C,K,hC,_,H⟩ := dyadic_mean
  refine ⟨8*C,by positivity,?_⟩
  intro B y d c hc hc' hd hsq q hq hQ s N x z hN hx hz
  let I := row (band d q s) N x z
  let m := x*z
  have hm : 0 < m := Nat.mul_pos hx hz
  have hq0 : 0 < q := hq.elim (fun e => by omega) (fun h => h.1.pos)
  have hl := cost_nonneg B c
  rcases I.eq_empty_or_nonempty with he|⟨v₀,hv₀⟩
  · rw [show row (band d q s) N x z = ∅ from he, sum_empty]
    positivity
  have hI (v : ℕ) (hv : v ∈ I) :
      N ≤ v ∧ v < 2*N ∧ d.H < 4*m*v-1 ∧ (s:ℝ) ≤ d.S ∧
      smoothPart y (4*m*v-1) = s ∧ q ∣ roughPart y (4*m*v-1) := by
    obtain ⟨ht,_,_,he⟩ := mem_filter.mp hv
    obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
    obtain ⟨hr,hs⟩ := mem_filter.mp he
    obtain ⟨hg,hH,hS⟩ := mem_filter.mp hr
    rw [shortH,ite_eq_left hQ] at hH
    rw [hs] at hS
    exact ⟨ht₁,ht₂,hH,hS,hs,(mem_filter.mp hg).2⟩
  obtain ⟨_,hv,hR,hS,hs',hq'⟩ := hI v₀ hv₀
  obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hv₀
  have hm' : m ≤ 4*N^2 := (Nat.mul_le_mul (h₁.trans hv.le)
    (h₂.trans hv.le)).trans_eq (by ring)
  obtain ⟨h64,h3⟩ := box_sizes hd hsq hQ hS hv hm' hR
  have hs : 0 < s := Nat.pos_of_dvd_of_pos
    (hs' ▸ smooth_dvd (show 4*m*v₀-1 ≠ 0 by omega) y) (by omega)
  have hh : 0 < s*q := Nat.mul_pos hs hq0
  have hv' (v : ℕ) (hv : v ∈ I) : N ≤ v ∧ v < 2*N ∧ s*q ∣ 4*m*v-1 := by
    obtain ⟨h₁,h₂,h₃,_,h₄,h₅⟩ := hI v hv
    exact ⟨h₁,h₂,(factorization (by omega) h₄ h₅).1⟩
  have hsum := (H N m (s*q) c h64 hm hm' hh h3 hc hc' I hv').1
  rw [mul_assoc 8]
  refine aWeight_row hc hc' hq h64 hm hs h3 (mul_nonneg hC.le hl) I
    (fun v h => ⟨(hI v h).1,(hI v h).2.2.2.2⟩) ?_
  refine hsum.trans ?_
  rw [mul_right_comm C (cost B c),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cost_le hc hh hN (by omega)) (by positivity)) hC.le

#print axioms rows

lemma dyadic_count {B : ℕ} (hB : 0 < B) :
    ((Nat.log 2 B + 1:ℕ):ℝ) ≤ 2*(1+logB B) := by
  have hh := Real.log_le_log (show (0:ℝ) < 2^(Nat.log 2 B) by positivity)
    (show (2:ℝ)^Nat.log 2 B ≤ B by exact_mod_cast Nat.pow_log_le_self 2 hB.ne')
  rw [Real.log_pow] at hh
  push_cast
  unfold logB
  have ha : 0 ≤ (Nat.log 2 B:ℝ) := by positivity
  nlinarith [Real.log_two_gt_d9]

lemma harmonic (H : ℕ) : ∑ n ∈ Finset.Icc 1 H, (n:ℝ)⁻¹ ≤ 1+logB H := by
  simpa [harmonic_eq_sum_Icc, logB] using harmonic_le_one_add_log H

theorem aggregate :
    ∃ C : ℝ, 0 < C ∧ ∀ (B y T : ℕ) (d : Cut B y) (c : ℝ), 1 ≤ c → c ≤ 2 →
      32*64^3 ≤ d.H → 32*(d.S*d.Q)^9 ≤ d.H →
      ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) → q ≤ d.Q → ∀ s : ℕ,
      6*(∑ k ∈ range (Nat.log 2 B + 1), ∑ x ∈ Icc 1 T, ∑ z ∈ Icc 1 B,
         ∑ v ∈ row (band d q s) (2^k) x z, g y c (4*(x*z)*v-1)) ≤
        C*(1+logB B)^2*(1+logB T)*(1+logB (2*B))^(c-1)/q := by
  obtain ⟨C,hC,H⟩ := rows
  refine ⟨12*C,by positivity,?_⟩
  intro B y T d c hc hc' hd hsq q hq hQ s
  have hB : 0 < B := (show 0 < d.H from lt_of_lt_of_le (by decide) d.hH).trans_le d.hHB
  have hl := cost_nonneg B c
  have hT := log_range T
  have hB' := log_range B
  let W := C * cost B c / q
  have hn : 0 ≤ W := by unfold W; positivity
  calc
    _ ≤ 6*(∑ k ∈ range (Nat.log 2 B + 1), ∑ x ∈ Icc 1 T, ∑ z ∈ Icc 1 B,
          W * (x:ℝ)⁻¹ * (z:ℝ)⁻¹) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => sum_le_sum fun x hx =>
        sum_le_sum fun z hz => ?_) (by norm_num)
      have hk' : 2^k ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.pow_log_le_self _ hB.ne')
      refine (H B y d c hc hc' hd hsq q hq hQ s _ x z hk' (mem_Icc.mp hx).1
        (mem_Icc.mp hz).1).trans_eq ?_
      rw [Nat.cast_mul]
      unfold W
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = 6*(((Nat.log 2 B+1 : ℕ):ℝ) * (W*(∑ x ∈ Icc 1 T,(x:ℝ)⁻¹) *
          (∑ z ∈ Icc 1 B,(z:ℝ)⁻¹))) := by
      simp only [← mul_sum,← sum_mul,sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ 6*(2*(1+logB B)*(W*(1+logB T)*(1+logB B))) := by
      have ht : 0 ≤ ∑ x ∈ Icc 1 T,(x:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
      have hb : 0 ≤ ∑ z ∈ Icc 1 B,(z:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul (dyadic_count hB)
        (mul_le_mul (mul_le_mul_of_nonneg_left (harmonic T) hn) (harmonic B) hb (by positivity))
        (by positivity) (by positivity)) (by norm_num)
    _ = _ := by unfold W cost; ring

#print axioms aggregate

/-- The small-variable envelope, with the actual residue subset rather
than a list weighted by witness multiplicity. -/
theorem exceptional_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (B y T : ℕ) (d : Cut B y) (c : ℝ), d.V = V T →
      1 ≤ c → c ≤ 2 → 32*64^3 ≤ d.H → 32*(d.S*d.Q)^9 ≤ d.H →
      C*(1+logB B)^2*(1+logB T)*(1+logB (2*B))^(c-1) ≤ d.U →
      ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) → q ≤ d.Q → ∀ s : ℕ,
      (∑ R ∈ (middle d q).filter (fun R => smoothPart y R = s),
          g y c R * (d.V R).card) ≤ d.U / q := by
  obtain ⟨C,hC,H⟩ := aggregate
  refine ⟨C,hC,?_⟩
  intro B y T d c hV hc hc' hd hsq hU q hq hQ s
  have hlo (R : ℕ) (hr : R ∈ band d q s) : R ≤ B :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).2
  have hpos (R : ℕ) : 0 ≤ g y c R := by unfold g aWeight; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right hU (by positivity))
  refine le_trans ?_ (H B y T d c hc hc' hd hsq q hq hQ s)
  have ha := WitnessBoxes.exceptional_overcount (T:=T) (band d q s) hlo d.V (g y c)
    hpos (by
      intro R _ w hw
      rw [hV] at hw
      obtain ⟨h₁,a,b,t,h₂,h₃,h₄,h₅,h₆,h₇⟩ := mem_filter.mp hw
      exact ⟨mem_range.mp (mem_filter.mp h₁).1, (a,b,t),⟨h₂,h₃,h₄,h₅,h₆⟩,h₇⟩)
  simpa only [row,band,WitnessBoxes.dyadicBlock,WitnessBoxes.dyadicLo,
    WitnessBoxes.modulus,mul_assoc] using ha

#print axioms exceptional_bound
end
end QuarterBarrier.Manuscript.LowerCRT.ExcBoxes
