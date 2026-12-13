import QuarterBarrier.V06WaveNarrow

/-!
# Narrow witnesses from an averaged reciprocal prime theorem

No exceptional character or uniform prime theorem is needed for this
alternative reduction.  The two multiplicities are controlled by the same
elementary harmonic second moment, uniformly even in the external residue.
-/

open Filter Finset
namespace QuarterBarrier.Manuscript.Averaged
noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev I (B : ℕ) := Icc 1 B
private abbrev H (B : ℕ) : ℝ := harmonic B

theorem harmonic_lcm (B : ℕ) :
    (∑ s ∈ I B, ∑ t ∈ I B, ((s.lcm t:ℕ):ℝ)⁻¹) ≤ (harmonic B:ℝ)^3 := by
  let f := fun (d s : ℕ) => if d ∣ s then (s:ℝ)⁻¹ else 0
  have hf (d s : ℕ) : 0 ≤ f d s := by unfold f; split <;> positivity
  calc
    _ ≤ ∑ s ∈ I B, ∑ t ∈ I B, ∑ d ∈ I B, (d:ℝ)*f d s*f d t := by
      refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
      have hs' := mem_Icc.mp hs
      have ht' := mem_Icc.mp ht
      have hg := Nat.gcd_pos_of_pos_left t hs'.1
      have hdg : s.gcd t ∈ I B := mem_Icc.mpr
        ⟨hg,(Nat.le_of_dvd hs'.1 (Nat.gcd_dvd_left _ _)).trans hs'.2⟩
      apply le_trans _ (single_le_sum
        (f := fun d : ℕ => (d:ℝ)*f d s*f d t)
        (fun d _ => mul_nonneg (mul_nonneg (by positivity) (hf _ _)) (hf _ _)) hdg)
      simp only [f,(Nat.gcd_dvd_left s t),(Nat.gcd_dvd_right s t), ↓reduceIte]
      have hl := Nat.lcm_pos hs'.1 ht'.1
      have he : (s.gcd t:ℝ) * s.lcm t = (s:ℝ)*t := by exact_mod_cast Nat.gcd_mul_lcm s t
      have hs0 : (0:ℝ) < s := by exact_mod_cast hs'.1
      have ht0 : (0:ℝ) < t := by exact_mod_cast ht'.1
      have hl0 : (0:ℝ) < s.lcm t := by exact_mod_cast hl
      apply le_of_eq
      field_simp
      linarith
    _ = ∑ d ∈ I B, (d:ℝ) * (∑ s ∈ I B, f d s)^2 := by
      simp_rw [← Finset.sum_comm (s:=I B) (t:=I B) (f:=fun d t => (d:ℝ)*f d _*f d t)]
      rw [Finset.sum_comm]
      simp_rw [pow_two, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    _ ≤ ∑ d ∈ I B, (d:ℝ)⁻¹ * (H B)^2 := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hdp : (0:ℝ) < d := by exact_mod_cast hd0
      have hm : (∑ s ∈ I B, f d s) ≤ (d:ℝ)⁻¹ * H B := by
        simpa only [sum_filter] using harmonic_multiples_bound B d hd0
      have h0 : 0 ≤ ∑ s ∈ I B, f d s := sum_nonneg fun _ _ => hf _ _
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hm 2) hdp.le).trans_eq
      field_simp
    _ = _ := by rw [← sum_mul, ← harmonic_eq_sum_Icc_real]; unfold H; ring

private theorem harmonic_shift {A : Finset ℕ} {B d x : ℕ} (hA : A ⊆ I B) (hd : 0 < d)
    (hbound : ∀ a ∈ A, d ∣ x+a → d ≤ a) :
    (∑ a ∈ A, if d ∣ x+a then (a:ℝ)⁻¹ else 0) ≤ (d:ℝ)⁻¹*H B := by
  unfold H
  rw [← sum_filter, harmonic_eq_sum_Icc_real, mul_sum]
  refine sum_le_sum_of_injOn (fun a => a/d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb he
    have hm := Nat.ModEq.add_left_cancel' x
      ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hb).2).symm)
    change a%d = b%d at hm
    change a/d = b/d at he
    exact (Nat.mod_add_div a d).symm.trans (by rw [hm,he,Nat.mod_add_div])
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hdvd⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨Nat.div_pos (hbound a ha hdvd) hd,
      (Nat.div_le_self _ _).trans (mem_Icc.mp (hA ha)).2⟩
  · intro a ha
    obtain ⟨ha,hdvd⟩ := mem_filter.mp ha
    have hp := Nat.div_pos (hbound a ha hdvd) hd
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.mul_div_le a d)

def count (S : Finset ℕ) (x : ℕ) : ℝ := ∑ s ∈ S, if s ∣ x then (1:ℝ) else 0

theorem shifted_second {B x : ℕ} {S A : Finset ℕ} (hS : S ⊆ I B) (hA : A ⊆ I B)
    (hbound : ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ A, s.lcm t ∣ x+a → s.lcm t ≤ a) :
    (∑ a ∈ A, count S (x+a)^2 * (a:ℝ)⁻¹) ≤ (harmonic B:ℝ)^4 := by
  have hH : 0 ≤ H B := by unfold H; rw [harmonic_eq_sum_Icc_real]; positivity
  calc
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ a ∈ A, if s.lcm t ∣ x+a then (a:ℝ)⁻¹ else 0 := by
      simp_rw [count, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
      simp [Nat.lcm_dvd_iff, ite_and]; split_ifs <;> simp_all
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((s.lcm t:ℕ):ℝ)⁻¹*H B :=
      sum_le_sum fun s hs => sum_le_sum fun t ht =>
        harmonic_shift hA (Nat.lcm_pos (mem_Icc.mp (hS hs)).1 (mem_Icc.mp (hS ht)).1)
          (hbound s hs t ht)
    _ ≤ (H B)^3 * H B := by
      simp_rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hH
      apply le_trans _ (harmonic_lcm B)
      exact (sum_le_sum (fun s (_ : s ∈ S) => sum_le_sum_of_subset_of_nonneg hS
        (f:=fun t => ((s.lcm t:ℕ):ℝ)⁻¹) (fun _ _ _ => by positivity))).trans
          (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity))
    _ = _ := by rw [←pow_succ]


private theorem count_nn (S : Finset ℕ) (x : ℕ) : 0 ≤ count S x :=
  sum_nonneg fun _ _ => by split <;> norm_num

private theorem young {d e K M : ℝ} (he : 0 ≤ e) (hM : e ≤ M) :
    K*(d*e) ≤ K^2*e + d^2*M := by
  have h : K*d ≤ K^2 + d^2 := by nlinarith [sq_nonneg (K-d),sq_nonneg (K+d)]
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h he).trans
    (by rw [add_mul]; gcongr)

private theorem sum_pairs {B : ℕ} {A : Finset ℕ} {E : ℕ → ℝ}
    (hA : A ⊆ I B) (he : ∀ n, 0 ≤ E n) (hs : ∀ n, B < n → E n = 0) :
    (∑ t ∈ I B, ∑ a ∈ A, E (a*t)) ≤ ∑ n ∈ I B, count (I B) n * E n := by
  have base : ∀ t ∈ I B, ∀ a ∈ A, 0 < a*t := fun t ht a ha =>
    Nat.mul_pos (mem_Icc.mp (hA ha)).1 (mem_Icc.mp ht).1
  simp_rw [count, sum_mul]
  rw [sum_comm (s:=I B) (t:=I B) (f:=fun n t => (if t ∣ n then (1:ℝ) else 0) * E n)]
  apply sum_le_sum
  intro t ht
  rw [← sum_filter_of_ne (p:=fun a => a*t ≤ B) (by
      intro a _ hn
      exact le_of_not_gt fun h => hn (hs _ h))]
  apply sum_le_sum_of_injOn (fun a => a*t)
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right (mem_Icc.mp ht).1 hab
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨base t ht a (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  · intro a _
    simp
  · intro n _ _
    exact mul_nonneg (by split <;> norm_num) (he n)

set_option maxHeartbeats 600000 in
theorem two_multiplicities {B : ℕ} {A S : Finset ℕ} {E : ℕ → ℝ} {T : ℝ}
    (hA : A ⊆ I B) (hS : S ⊆ I B)
    (hsq : ∀ s ∈ S, ∀ r ∈ S, ∀ a ∈ A, s.lcm r ≤ a)
    (he : ∀ n, 0 ≤ E n) (hs : ∀ n, B < n → E n = 0)
    (hcap : ∀ n, E n ≤ T^2*(n:ℝ)⁻¹)
    (hsmall : T^14 * (∑ n ∈ I B, E n) ≤ 1) (hT : 1 ≤ T) (hH : H B ≤ T) (z : ℕ) :
    (∑ t ∈ I B, ∑ a ∈ A, count S (z*t+a) * E (a*t)) ≤ 3*T^2 := by
  have hpos : 0 < T := by linarith
  have hH0 : 0 ≤ H B := by unfold H; rw [harmonic_eq_sum_Icc_real]; positivity
  have h4 := pow_le_pow_left₀ hH0 hH 4
  have hτ : (∑ n ∈ I B, count (I B) n ^2 * (n:ℝ)⁻¹) ≤ T^4 := by
    have h := shifted_second (x:=0) (B:=B) (S:=I B) (A:=I B)
      (fun _ h => h) (fun _ h => h) (fun _ _ _ _ n hn h =>
        Nat.le_of_dvd (mem_Icc.mp hn).1 (by simpa using h))
    exact (by simpa using h : _ ≤ (H B)^4).trans h4
  have hpairs : T^10 * (∑ t ∈ I B, ∑ a ∈ A, E (a*t)) ≤ 2*T^6 := by
    calc
      _ ≤ T^10 * ∑ n ∈ I B, count (I B) n * E n :=
        mul_le_mul_of_nonneg_left (sum_pairs hA he hs) (by positivity)
      _ ≤ (T^10)^2*(∑ n ∈ I B, E n) + T^2*(∑ n ∈ I B, count (I B) n^2 * (n:ℝ)⁻¹) := by
        rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
        exact sum_le_sum fun n _ => (young (K:=T^10) (d:=count (I B) n) (he n)
          (hcap n)).trans_eq (by ring)
      _ ≤ (T^6)*1+T^2*T^4 := by
        rw [show (T^10)^2 = T^6*T^14 by ring,mul_assoc (T^6)]
        exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
          (mul_le_mul_of_nonneg_left hτ (by positivity))
      _ = _ := by ring
  have hrow : (∑ t ∈ I B, ∑ a ∈ A, count S (z*t+a)^2 * ((a*t:ℕ):ℝ)⁻¹) ≤ T^5 := by
    calc
      _ ≤ ∑ t ∈ I B, T^4*(t:ℝ)⁻¹ := by
        apply sum_le_sum
        intro t _
        have hd := (shifted_second (x:=z*t) hS hA
          (fun s hs r hr a ha _ => hsq s hs r hr a ha)).trans h4
        simpa only [sum_mul,Nat.cast_mul,mul_inv,mul_assoc] using
          mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) t))
      _ ≤ T^5 := by
        rw [←mul_sum,←harmonic_eq_sum_Icc_real,pow_succ T 4]
        exact mul_le_mul_of_nonneg_left hH (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hpos 5)
  calc
    _ ≤ T^10 * (∑ t ∈ I B, ∑ a ∈ A, E (a*t)) +
         T^2*(∑ t ∈ I B, ∑ a ∈ A, count S (z*t+a)^2 * ((a*t:ℕ):ℝ)⁻¹) := by
      simp only [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun t _ => sum_le_sum fun a _ =>
        (young (K:=T^5) (d:=count S (z*t+a)) (he (a*t)) (hcap _)).trans_eq (by ring)
    _ ≤ 2*T^6 + T^2*T^5 := add_le_add hpairs (mul_le_mul_of_nonneg_left hrow (by positivity))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hT (show 0 ≤ T^6 by positivity)]


set_option maxHeartbeats 500000 in
theorem lattice_error {B : ℕ} {δ : ℝ} {E : ℕ → ℝ} {T : ℝ}
    (hB : 2 ≤ B) (hδ : 0 < δ)
    (he : ∀ n, 0 ≤ E n) (hs : ∀ n, B < n → E n = 0)
    (hcap : ∀ n, E n ≤ T^2*(n:ℝ)⁻¹)
    (hsmall : T^14 * (∑ n ∈ I B, E n) ≤ 1) (hT : 1 ≤ T) (hH : H B ≤ T) (z : ℕ) :
    (∑ v ∈ narrowLattice δ B z, E (v.1*v.2.1)) ≤ 3*T^2 := by
  let A := (I B).filter fun a : ℕ => (B:ℝ)^(δ/2) ≤ (a:ℝ)
  let S := (I B).filter fun s : ℕ => (s:ℝ) ≤ (B:ℝ)^(δ/10)
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hsq : ∀ s ∈ S, ∀ r ∈ S, ∀ a ∈ A, s.lcm r ≤ a := by
    intro s hs r hr a ha
    have hl : s.lcm r ≤ s*r := Nat.le_of_dvd
      (Nat.mul_pos (mem_Icc.mp (mem_filter.mp hs).1).1 (mem_Icc.mp (mem_filter.mp hr).1).1)
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    apply hl.trans
    have h := mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp hr).2
      (by positivity) (by positivity)
    rw [← Real.rpow_add (by linarith : (0:ℝ) < B)] at h
    exact_mod_cast h.trans ((Real.rpow_le_rpow_of_exponent_le hB' (by linarith : δ/10+δ/10 ≤ δ/2)).trans
      (mem_filter.mp ha).2)
  apply le_trans _ (two_multiplicities (B:=B) (A:=A) (S:=S) (filter_subset _ _)
    (filter_subset _ _) hsq he hs hcap hsmall hT hH z)
  let f := fun (v : ℕ × ℕ × ℕ) =>
    (if v.2.2 ∣ z*v.2.1+v.1 then (1:ℝ) else 0)*E (v.1*v.2.1)
  calc
    _ = ∑ v ∈ narrowLattice δ B z, f v := by
      refine sum_congr rfl fun v hv => ?_
      simp only [f,(mem_filter.mp hv).2.2.2.2.2.2, ↓reduceIte, one_mul]
    _ ≤ ∑ v ∈ A ×ˢ I B ×ˢ S, f v := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro ⟨a,t,s⟩ hv
        obtain ⟨hbox,hs,_,ha,_,_,_⟩ := mem_filter.mp hv
        obtain ⟨ha',ht',hs'⟩ := (show a ∈ I B ∧ t ∈ I B ∧ s ∈ I B by
          simpa only [witnessBox, I, mem_product] using hbox)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨ha',ha.1⟩,mem_product.mpr
          ⟨ht',mem_filter.mpr ⟨hs',hs⟩⟩⟩
      · intro v _ _
        exact mul_nonneg (by split <;> norm_num) (he _)
    _ = _ := by
      rw [sum_comm (s:=I B) (t:=A)]
      simp only [sum_product, f, count, sum_mul]

private theorem totient_crude {m B : ℕ} (hm : 0 < m) (h : m ≤ B) :
    (m.totient:ℝ)⁻¹ ≤ (m:ℝ)⁻¹*(Real.exp 1 * H B) := by
  apply (reciprocal_totient_majorant hm h).trans
  rw [←sum_filter,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (primeSubset_sum_weight_le B)
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS
    exact mem_filter.mpr ⟨(mem_filter.mp hS).1,(Nat.le_of_dvd hm (mem_filter.mp hS).2).trans h⟩
  · intro S hS _
    exact primeSubsetWeight_nonneg S (fun p hp =>
      (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hS).1) hp)).2)

private theorem reciprocal_crude {m B r : ℕ} (hm : 0 < m)
    (h : (m:ℝ) ≤ (B:ℝ)^(3/4:ℝ)) :
    narrowReciprocalAP B m r ≤ 2*((m:ℝ)⁻¹ * H B) := by
  let A := (selected B).filter fun q => q ≡ r [MOD m]
  let x := m-r%m
  have hsub : A ⊆ I B := fun q hq =>
    mem_Icc.mpr ⟨(selected_prime (mem_filter.mp hq).1).pos,selected_le (mem_filter.mp hq).1⟩
  have hx (q : ℕ) (hq : q ∈ A) : m ∣ x+q := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hr : q ≡ r%m [MOD m] := (mem_filter.mp hq).2.trans (Nat.mod_modEq _ _).symm
    apply (hr.add_left x).trans
    rw [show x + r%m = m from Nat.sub_add_cancel (Nat.mod_lt _ hm).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hbd (q : ℕ) (hq : q ∈ A) (_ : m ∣ x+q) : m ≤ q := by
    exact_mod_cast h.trans (mem_filter.mp (mem_filter.mp hq).1).2.2.1
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_shift hsub hm hbd)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  simp only [hx q hq, ↓reduceIte]
  have hq2 := (selected_prime (mem_filter.mp hq).1).two_le
  have hq' : (0:ℝ) < ((q-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q-1)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  field_simp
  exact_mod_cast (by omega : q ≤ (q-1)*2)


/-- Only one primary input, independent of the exterior variable z. It suffices
to bound deviations *outside a fixed interval* around 1/φ(4n), on average over
n. The usual reciprocal Bombieri–Vinogradov estimate is much stronger. -/
def MeanAP (δ η K : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧
    (2*logB B)^14 * (∑ n ∈ Icc 1 B, E n) ≤ 1 ∧
    ∀ n r : ℕ, 0 < n → (n:ℝ) ≤ (B:ℝ)^(2*δ) → r.Coprime (4*n) →
      η*((4*n).totient:ℝ)⁻¹ - E n ≤ narrowReciprocalAP B (4*n) r ∧
      narrowReciprocalAP B (4*n) r ≤ K*((4*n).totient:ℝ)⁻¹ + E n

private theorem cap {B n r : ℕ} {δ η K T e : ℝ}
    (hB : 16 ≤ B) (hδ : δ < 1/100) (hη : 0 < η) (hK : 0 < K)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ (B:ℝ)^(2*δ))
    (hT : 2 ≤ T) (heT : η * Real.exp 1 ≤ T) (hH : H B ≤ T)
    (hl : η*((4*n).totient:ℝ)⁻¹ - e ≤ narrowReciprocalAP B (4*n) r)
    (hu : narrowReciprocalAP B (4*n) r ≤ K*((4*n).totient:ℝ)⁻¹ + e) :
    let f := if n ≤ B then min e (T^2*(n:ℝ)⁻¹) else 0
    η*((4*n).totient:ℝ)⁻¹ - f ≤ narrowReciprocalAP B (4*n) r ∧
    narrowReciprocalAP B (4*n) r ≤ K*((4*n).totient:ℝ)⁻¹ + f := by
  have hB' : (16:ℝ) ≤ B := by exact_mod_cast hB
  have hB1 : (1:ℝ) ≤ B := by linarith
  have hB0 : (0:ℝ) < B := by linarith
  have h4 : (4:ℝ) ≤ (B:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hB0.le).mpr (by linarith)
  have hm : ((4*n:ℕ):ℝ) ≤ (B:ℝ)^(3/4:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply (mul_le_mul h4 hn' (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hB0]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  have hm' : 4*n ≤ B := by
    exact_mod_cast hm.trans (Real.rpow_le_self_of_one_le hB1 (by norm_num))
  have hT0 : 0 ≤ T := by linarith
  have hH0 : 0 ≤ H B := by unfold H; rw [harmonic_eq_sum_Icc_real]; positivity
  have hi : ((4*n:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast (by omega : n ≤ 4*n))
  have hj : η*((4*n).totient:ℝ)⁻¹ ≤ T^2*(n:ℝ)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left (totient_crude (by omega : 0 < 4*n) hm') hη.le).trans
    rw [show η * (((4*n:ℕ):ℝ)⁻¹ * (Real.exp 1 * H B)) =
      (η*Real.exp 1)*H B*((4*n:ℕ):ℝ)⁻¹ by ring, pow_two]
    exact mul_le_mul (mul_le_mul heT hH hH0 hT0) hi (by positivity) (by positivity)
  have hu' : narrowReciprocalAP B (4*n) r ≤ T^2*(n:ℝ)⁻¹ := by
    apply (reciprocal_crude (by omega : 0 < 4*n) hm).trans
    rw [show 2 * (((4*n:ℕ):ℝ)⁻¹ * H B) = (2:ℝ)*H B*((4*n:ℕ):ℝ)⁻¹ by ring,pow_two]
    exact mul_le_mul (mul_le_mul hT hH hH0 hT0) hi (by positivity) (by positivity)
  have h0 : 0 ≤ narrowReciprocalAP B (4*n) r := by unfold narrowReciprocalAP; positivity
  have hK0 : 0 ≤ K*((4*n).totient:ℝ)⁻¹ := by positivity
  simp only [show n ≤ B by omega, ↓reduceIte]
  rcases le_total e (T^2*(n:ℝ)⁻¹) with hc|hc
  · rw [min_eq_left hc]
    exact ⟨hl,hu⟩
  · rw [min_eq_right hc]
    constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem cubic_comparison {δ η K : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hη : 0 < η) (hK : 0 < K) (h : MeanAP δ η K) :
    ∀ᶠ B : ℕ in atTop, ∀ z : ℕ, z.Coprime (outsideLevel B) →
      let w := ∑ v ∈ narrowLattice δ B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹
      let M := ∑ q ∈ selected B, narrowProb δ B q z
      η*w - 12*(logB B)^2 ≤ M ∧ M ≤ K*w + 12*(logB B)^2 := by
  have ht : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_ge_atTop (16:ℕ), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (η*Real.exp 1)] with B hh hB hL he z hz
  obtain ⟨E,hE,hsmall,hap⟩ := hh
  let T := 2*logB B
  have ht' : 2 ≤ T := by dsimp [T]; linarith
  have heT : η*Real.exp 1 ≤ T := by dsimp [T]; linarith
  have hH : H B ≤ T := by
    apply (harmonic_le_one_add_log B).trans
    change 1+logB B ≤ 2*logB B
    linarith
  let F := fun n : ℕ => if n ≤ B then min (E n) (T^2*(n:ℝ)⁻¹) else 0
  have hF (n : ℕ) : 0 ≤ F n := by dsimp [F]; split; exact le_min (hE n) (by positivity); rfl
  have hs (n : ℕ) (hn : B < n) : F n = 0 := by simp [F,hn.not_ge]
  have hc (n : ℕ) : F n ≤ T^2*(n:ℝ)⁻¹ := by dsimp [F]; split; exact min_le_right _ _; positivity
  have hsmall' : T^14 * (∑ n ∈ I B, F n) ≤ 1 := by
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun n _ => by dsimp [F]; split; exact min_le_left _ _; exact hE n
  have hB2 : 2 ≤ B := by omega
  have hbound := (lattice_error hB2 hδ hF hs hc hsmall' (by linarith) hH z).trans_eq
    (show 3*T^2 = 12*(logB B)^2 by dsimp [T]; ring)
  let W := fun v : ℕ × ℕ × ℕ => ((4*v.1*v.2.1).totient:ℝ)⁻¹
  let D := fun v : ℕ × ℕ × ℕ => F (v.1*v.2.1)
  let P := fun v : ↥(narrowLattice δ B z) =>
    narrowReciprocalAP B (4*v.1.1*v.1.2.1)
      (narrowAPResidue (narrow_lattice_reduced hB2 hδ' hz v.2))
  have hpoint (v : ↥(narrowLattice δ B z)) : η*W v - D v ≤ P v ∧ P v ≤ K*W v + D v := by
    obtain ⟨⟨a,t,s⟩,hv⟩ := v
    let r := narrowAPResidue (narrow_lattice_reduced hB2 hδ' hz hv)
    have hr : r.Coprime (4*(a*t)) := by rw [←mul_assoc]; exact narrowAPResidue_coprime _
    obtain ⟨hm,hm'⟩ := narrow_lattice_modulus_le hB2 hv
    rw [mul_assoc] at hm hm'
    have hn : 0 < a*t := by omega
    have hn' : ((a*t:ℕ):ℝ) ≤ (B:ℝ)^(2*δ) := by
      rw [Nat.cast_mul (m:=4),Nat.cast_ofNat] at hm'
      linarith
    obtain ⟨hl,hu⟩ := hap _ _ hn hn' hr
    have hcap := cap hB hδ' hη hK hn hn' ht' heT hH hl hu
    change η*((4*a*t).totient:ℝ)⁻¹ - F (a*t) ≤ narrowReciprocalAP B (4*a*t) r ∧
      narrowReciprocalAP B (4*a*t) r ≤ K*((4*a*t).totient:ℝ)⁻¹ + F (a*t)
    rw [mul_assoc 4 a t]
    exact hcap
  dsimp only
  rw [narrow_mass_eq_lattice_ap hB2 hδ hδ' hz]
  constructor
  · apply le_trans (sub_le_sub_left hbound _)
    rw [mul_sum, ← sum_sub_distrib, ← sum_attach]
    exact sum_le_sum fun v _ => (hpoint v).1
  · apply le_trans _ (add_le_add le_rfl hbound)
    rw [mul_sum, ← sum_add_distrib, ← sum_attach (s:=narrowLattice δ B z)]
    exact sum_le_sum fun v _ => (hpoint v).2


theorem mass_from_mean {δ η K : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hη : 0 < η) (hK : 0 < K) (h : MeanAP δ η K) : UnconditionalIndependentMass := by
  obtain ⟨c,hc,hlo⟩ := exponent_lattice_harmonic_eventually
    (σ:=δ/10) (μ:=δ/2) (ν:=δ) (by positivity) (by linarith) (by linarith) (by linarith)
  obtain ⟨C,hC,hup⟩ := narrow_lattice_totient_upper hδ hδ'
  have ht : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply unconditional_mass_from_cubic_sum
  refine ⟨δ,η*c/2,K*C+12,hδ,hδ',by positivity,by positivity,?_⟩
  apply eventually_atTop.mp
  filter_upwards [cubic_comparison hδ hδ' hη hK h, hlo,hup,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (24/(η*c))] with B hcomp hlow hupp hL hL' z hz
  have hl : c*(logB B)^3 ≤ ∑ v ∈ narrowLattice δ B z, ((4*v.1*v.2.1).totient:ℝ)⁻¹ := hlow z
  constructor
  · apply le_trans _ (hcomp z hz).1
    have hh := (div_le_iff₀ (show 0 < η*c by positivity)).mp hL'
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (logB B)),mul_le_mul_of_nonneg_left hl hη.le]
  · apply (hcomp z hz).2.trans
    nlinarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg (logB B)),mul_le_mul_of_nonneg_left (hupp z hz) hK.le]

theorem five_from_mean {δ η K : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hη : 0 < η) (hK : 0 < K) (h : MeanAP δ η K) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets := by
  have hm := mass_from_mean hδ hδ' hη hK h
  exact ⟨hm,fourier_obstruction_from_narrow_mass hm,
    additive_obstruction_from_narrow_mass hm,relative_obstruction_from_narrow_mass hm,
    fullDimensionalExceptionalSets_of_mass hm⟩

/-- It is enough to know that the exceptional moduli have small *harmonic*
mass.  No pointwise conclusion is imposed at all there, and the exceptional
set need not be given in terms of a character or a conductor. -/
def SparseExceptions (δ : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ D : Finset ℕ,
    (2*logB B)^16 * (∑ n ∈ D, (n:ℝ)⁻¹) ≤ 1 ∧
    ∀ n r : ℕ, 0 < n → (n:ℝ) ≤ (B:ℝ)^(2*δ) → n ∉ D → r.Coprime (4*n) →
      ∀ X : ℕ, (B:ℝ)^(3/4:ℝ) ≤ X → X ≤ 2*B →
        |globalAPTheta X (4*n) r - (X:ℝ)/((4*n).totient:ℝ)| ≤
          (X:ℝ)/(4*((4*n).totient:ℝ))

set_option maxHeartbeats 500000 in
theorem mean_of_sparse {δ : ℝ} (hδ' : δ < 1/100) (h : SparseExceptions δ) :
    MeanAP δ (1/(128*Real.log 2)) (20/Real.log 2) := by
  let η : ℝ := 1/(128*Real.log 2)
  let K : ℝ := 20/Real.log 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have ht : Tendsto (fun B : ℕ => logB B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_ge_atTop (16:ℕ), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (η*Real.exp 1),
    dyadic_indices_card_eventually (μ:=3/4) (ν:=7/8) (by norm_num) (by norm_num)]
    with B hh hB hL he hcard
  obtain ⟨D,hsmall,hgood⟩ := hh
  let T := 2*logB B
  have ht' : 2 ≤ T := by dsimp [T]; linarith
  have heT : η*Real.exp 1 ≤ T := by dsimp [T]; linarith
  have hH : H B ≤ T := by
    apply (harmonic_le_one_add_log B).trans
    change 1+logB B ≤ 2*logB B
    linarith
  let E := fun n : ℕ => if n ∈ D then T^2*(n:ℝ)⁻¹ else 0
  refine ⟨E,fun n => by dsimp [E]; split <;> positivity, ?_, ?_⟩
  · have hsub : (∑ n ∈ I B, E n) ≤ T^2*(∑ n ∈ D, (n:ℝ)⁻¹) := by
      unfold E
      rw [←sum_filter, mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2)
        (fun _ _ _ => by positivity)
    apply (mul_le_mul_of_nonneg_left hsub (show 0 ≤ T^14 by positivity)).trans
    rw [←mul_assoc,←pow_add]
    exact hsmall
  · intro n r hn hn' hr
    by_cases hd : n ∈ D
    · let e := η*((4*n).totient:ℝ)⁻¹ + narrowReciprocalAP B (4*n) r
      have hp : 0 ≤ narrowReciprocalAP B (4*n) r := by unfold narrowReciprocalAP; positivity
      have h1 : 0 ≤ η*((4*n).totient:ℝ)⁻¹ := by positivity
      have h2 : 0 ≤ K*((4*n).totient:ℝ)⁻¹ := by positivity
      have hcap := cap (r:=r) (e:=e) hB hδ' hη hK hn hn' ht' heT hH
        (by dsimp [e]; linarith) (by dsimp [e]; linarith)
      let f := if n ≤ B then min e (T^2*(n:ℝ)⁻¹) else 0
      have hfe : f ≤ E n := by
        simp only [E,hd,↓reduceIte,f]
        split
        · exact min_le_right _ _
        · positivity
      exact ⟨(sub_le_sub_left hfe _).trans hcap.1,hcap.2.trans (add_le_add le_rfl hfe)⟩
    · simp only [E,hd,↓reduceIte, sub_zero,add_zero]
      have hg := hgood n r hn hn' hd hr
      have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
      have hm : 0 < 4*n := by positivity
      constructor
      · rw [←div_eq_mul_inv]
        apply narrow_ap_lower_from_global (by omega) hm hcard
        intro X hl hu
        have hx : X ≤ B := by
          exact_mod_cast hu.trans (Real.rpow_le_self_of_one_le hB1 (by norm_num))
        exact hg X hl (by omega)
      · have hup := narrow_ap_upper_from_global (r:=r) (B:=B) (by omega) hm (K:=5/4)
          (by norm_num) (by
            intro X hl hu
            apply (sub_le_iff_le_add.mp (abs_le.mp (hg X hl hu)).2).trans_eq
            ring)
        rwa [show (16:ℝ)*(5/4) = 20 by norm_num, div_eq_mul_inv (20 / Real.log 2)] at hup

theorem mass_of_sparse {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (h : SparseExceptions δ) : UnconditionalIndependentMass :=
  mass_from_mean hδ hδ' (by positivity) (by positivity) (mean_of_sparse hδ' h)

#print axioms mean_of_sparse
#print axioms mass_of_sparse
/-- A maximal mean theta error bound at small power level. The r- and
X-uniform majorant is summed over **unweighted** moduli, with neither
lattice weights nor the external parameter z appearing. -/
def MeanTheta (δ : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
    16 * (2*logB B)^16 * (∑ n ∈ Icc 1 B, e n) ≤ 1 ∧
    ∀ n r : ℕ, 0 < n → (n:ℝ) ≤ (B:ℝ)^(2*δ) → r.Coprime (4*n) →
      ∀ X : ℕ, (B:ℝ)^(3/4:ℝ) ≤ X → X ≤ 2*B →
        |globalAPTheta X (4*n) r - (X:ℝ)/((4*n).totient:ℝ)| ≤ (X:ℝ)*e n

theorem sparse_of_meanTheta {δ : ℝ} (hδ' : δ < 1/100) (h : MeanTheta δ) :
    SparseExceptions δ := by
  filter_upwards [h, eventually_ge_atTop (2:ℕ)] with B hh hB
  obtain ⟨e,he,hsmall,ht⟩ := hh
  let D := (I B).filter fun n : ℕ => (n:ℝ)⁻¹ ≤ 16*e n
  refine ⟨D,?_,?_⟩
  · have hd : (∑ n ∈ D, (n:ℝ)⁻¹) ≤ 16*(∑ n ∈ I B, e n) := by
      rw [mul_sum]
      exact (sum_le_sum (fun n (hn : n ∈ D) => (mem_filter.mp hn).2)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ =>
          mul_nonneg (by norm_num) (he n)))
    apply (mul_le_mul_of_nonneg_left hd (show 0 ≤ (2*logB B)^16 by positivity)).trans
    rw [←mul_assoc,mul_comm _ (16:ℝ)]
    exact hsmall
  · intro n r hn hn' hd hr X hx hx'
    have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
    have hle : n ≤ B := by
      exact_mod_cast hn'.trans (Real.rpow_le_self_of_one_le hB1 (by linarith))
    have hn16 : 16*e n ≤ (n:ℝ)⁻¹ :=
      (not_le.mp fun h => hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hle⟩,h⟩)).le
    have hm : (0:ℝ) < (4*n).totient :=
      by exact_mod_cast Nat.totient_pos.mpr (by positivity : 0 < 4*n)
    have hφ : ((4*n).totient:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast Nat.totient_le (4*n)
    have ha := inv_anti₀ hm hφ
    have hne : e n ≤ 1/(4*((4*n).totient:ℝ)) := by
      rw [mul_inv] at ha
      rw [one_div,mul_inv]
      linarith
    exact (ht n r hn hn' hr X hx hx').trans ((mul_le_mul_of_nonneg_left hne
      (Nat.cast_nonneg X)).trans_eq (by ring))

theorem five_from_meanTheta {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (h : MeanTheta δ) :
    UnconditionalIndependentMass ∧ FourierObstruction ∧ AdditiveObstruction ∧
      RelativeObstruction ∧ FullDimensionalExceptionalSets :=
  five_from_mean hδ hδ' (by positivity) (by positivity)
    (mean_of_sparse hδ' (sparse_of_meanTheta hδ' h))

#print axioms sparse_of_meanTheta
#print axioms five_from_meanTheta
#print axioms harmonic_lcm
#print axioms shifted_second
#print axioms two_multiplicities
#print axioms lattice_error
#print axioms cubic_comparison
#print axioms mass_from_mean
#print axioms five_from_mean

end
end QuarterBarrier.Manuscript.Averaged
