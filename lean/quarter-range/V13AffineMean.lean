import V13RankinComplete
import ESCRankinPrimeEstimates

/-! A coefficient-uniform shifted mean for determinant-one affine forms.
    The elementary Rankin cover and weak Mertens bound prove the mean;
    no general shifted-correlation theorem is assumed. -/
namespace ESCAffineRankin
open ESCDensityShifted ESCDensityK7 ESCShiftedSieveBridge
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 8000000

theorem affine_uniform_mass : UniformMassInput := by
  apply uniform_mass_from_prime_bounds
  · refine ⟨Real.exp 6,Real.exp_pos _,?_⟩
    intro N hN
    simpa only [mertensProduct,ESCRankinPrimeEstimates.eulerProduct,Real.rpow_neg_one] using
      (ESCRankinPrimeEstimates.eulerProduct_one_le (N:=N) hN)
  · intro N hN
    exact ESCRankinPrimeEstimates.sum_prime_log_div_le hN

theorem pair_cover : PairCoverInput := pair_cover_from_uniform_mass affine_uniform_mass

/-- This stronger intermediate statement needs only the incidence condition,
    pointwise coprimality and the size of the product, not coefficient bounds. -/
theorem pair_mean (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (F G : ℕ → ℕ), 4 ≤ T → SingleClass F G →
      (∀ m ∈ Finset.range T, 0 < F m ∧ 0 < G m ∧ (F m).Coprime (G m) ∧
        ((F m*G m:ℕ):ℝ) ≤ (T:ℝ)^3) →
      (∑ m ∈ Finset.range T, firstWeight c (F m)*secondWeight (G m)) ≤
        C*(T:ℝ)*(1+Real.log (T:ℝ))^(c+1) := by
  obtain ⟨A,hA,hcover⟩ := pair_cover c hc hc3
  refine ⟨4*A,by positivity,?_⟩
  intro T F G hT hclass hvalues
  obtain ⟨N,r,hr,hmass⟩ := hcover T hT
  have hL : 0 ≤ 1+Real.log (T:ℝ) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ T by exact_mod_cast (show 1≤T by omega))]
  have h := mean_of_pair_terms F G hclass
    (fun m => firstWeight c (F m)*secondWeight (G m)) r
    (A*(1+Real.log (T:ℝ))^(c+1)) (by positivity)
    (fun m hm => by
      obtain ⟨hf,hg,hco,hprod⟩ := hvalues m hm
      exact hr (F m) (G m) hf hg hco hprod) hmass
  exact h.trans_eq (by ring)

/-- A common divisor of consecutive integers is one. -/
private theorem coprime_of_dvd_consecutive {a b x y : ℕ}
    (ha : a ∣ x) (hb : b ∣ y) (hxy : x = y+1) : a.Coprime b := by
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpx : p ∣ x := hpa.trans ha
  have hpy : p ∣ y := hpb.trans hb
  have hd : p ∣ x-y := Nat.dvd_sub hpx hpy
  exact hp.not_dvd_one (by simpa [hxy] using hd)

theorem affine_identity (A B C D m : ℕ) (hdet : A*D=C*B+1) :
    A*(C*m+D)=C*(A*m+B)+1 := by
  calc
    _ = C*(A*m)+A*D := by ring
    _ = C*(A*m)+(C*B+1) := by rw [hdet]
    _ = _ := by ring

theorem affine_values_coprime (A B C D m : ℕ) (hdet : A*D=C*B+1) :
    (A*m+B).Coprime (C*m+D) := by
  exact (coprime_of_dvd_consecutive (Nat.dvd_mul_left (C*m+D) A)
    (Nat.dvd_mul_left (A*m+B) C) (affine_identity A B C D m hdet)).symm

/-- All simultaneous divisibility hits lie in one class modulo d*e.
    Invertibility of the slopes modulo the corresponding divisors follows
    from the determinant, even when the slopes are large. -/
theorem affine_singleClass (A B C D : ℕ) (hdet : A*D=C*B+1) :
    SingleClass (fun m => A*m+B) (fun m => C*m+D) := by
  intro d e m n hdm hem hdn hen
  have hid := affine_identity A B C D m hdet
  have hdy : d ∣ C*(A*m+B) := Nat.dvd_mul_left_of_dvd hdm C
  have hex : e ∣ A*(C*m+D) := Nat.dvd_mul_left_of_dvd hem A
  have hde : d.Coprime e := (coprime_of_dvd_consecutive hex hdy hid).symm
  have hdA : d.Coprime A := (coprime_of_dvd_consecutive
    (Nat.dvd_mul_right A (C*m+D)) hdy hid).symm
  have heC : e.Coprime C := coprime_of_dvd_consecutive hex
    (Nat.dvd_mul_right C (A*m+B)) hid
  have hd0 : A*m+B ≡ A*n+B [MOD d] :=
    (Nat.modEq_zero_iff_dvd.mpr hdm).trans (Nat.modEq_zero_iff_dvd.mpr hdn).symm
  have he0 : C*m+D ≡ C*n+D [MOD e] :=
    (Nat.modEq_zero_iff_dvd.mpr hem).trans (Nat.modEq_zero_iff_dvd.mpr hen).symm
  have hd : m ≡ n [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime hdA (Nat.ModEq.add_right_cancel' B hd0)
  have he : m ≡ n [MOD e] :=
    Nat.ModEq.cancel_left_of_coprime heC (Nat.ModEq.add_right_cancel' D he0)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hde).mp ⟨hd,he⟩

/-- The coefficient-uniform mean. C₀ depends on c alone. -/
theorem affine_mean (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A B C D T : ℕ), 4 ≤ T → A*D=C*B+1 →
      (∀ m ∈ Finset.range T, 0 < A*m+B ∧ 0 < C*m+D ∧
        (((A*m+B)*(C*m+D):ℕ):ℝ) ≤ (T:ℝ)^3) →
      (∑ m ∈ Finset.range T, firstWeight c (A*m+B)*secondWeight (C*m+D)) ≤
        C₀*(T:ℝ)*(1+Real.log (T:ℝ))^(c+1) := by
  obtain ⟨K,hK,hm⟩ := pair_mean c hc hc3
  refine ⟨K,hK,?_⟩
  intro A B C D T hT hdet hsize
  apply hm T (fun m => A*m+B) (fun m => C*m+D) hT (affine_singleClass A B C D hdet)
  intro m hm
  obtain ⟨ha,hb,hprod⟩ := hsize m hm
  exact ⟨ha,hb,affine_values_coprime A B C D m hdet,hprod⟩

/-- The precise forms needed for R=h*n, n=4v+j, 4b=h*j+1.
    The condition 4h≤N guarantees the product-size hypothesis. -/
theorem four_h_mean (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h j b N : ℕ), 1 ≤ h → 1 ≤ j → j ≤ 3 →
      4*b=h*j+1 → 4*h ≤ N →
      (∑ v ∈ Finset.range N, firstWeight c (4*v+j)*secondWeight (h*v+b)) ≤
        K*(N:ℝ)*(1+Real.log (N:ℝ))^(c+1) := by
  obtain ⟨K,hK,hm⟩ := affine_mean c hc hc3
  refine ⟨K,hK,?_⟩
  intro h j b N hh hj hj3 hdet hN
  apply hm 4 j h b N (by omega) (by simpa [Nat.mul_comm] using hdet)
  intro v hv
  have hvN := Finset.mem_range.mp hv
  have hb : b ≤ h := by
    have hmul := Nat.mul_le_mul_left h hj3
    omega
  have hb0 : 0 < b := by omega
  have hfirst : 4*v+j ≤ 4*N := by omega
  have hsecond : h*v+b ≤ h*N := by
    calc
      _ ≤ h*v+h := Nat.add_le_add_left hb _
      _ = h*(v+1) := by ring
      _ ≤ h*N := Nat.mul_le_mul_left _ (by omega)
  have hprod : (4*v+j)*(h*v+b) ≤ N^3 := by
    calc
      _ ≤ (4*N)*(h*N) := Nat.mul_le_mul hfirst hsecond
      _ = (4*h)*(N*N) := by ring
      _ ≤ N*(N*N) := Nat.mul_le_mul_right _ hN
      _ = N^3 := by ring
  exact ⟨by omega,by omega,by exact_mod_cast hprod⟩

def dyadicIndices (T h j N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun v => T < h*(4*v+j) ∧ h*(4*v+j) ≤ 2*T)

/-- Harmonic mean on the dyadic R-shell, still uniform in h. -/
theorem four_h_dyadic_harmonic (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T h j b N : ℕ), 0 < T → 1 ≤ h → 1 ≤ j → j ≤ 3 →
      4*b=h*j+1 → 4*h ≤ N →
      (∑ v ∈ dyadicIndices T h j N,
        firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) ≤
        K*((h:ℝ)*(N:ℝ)/(T:ℝ))*(1+Real.log (N:ℝ))^(c+1) := by
  classical
  obtain ⟨K,hK,hm⟩ := four_h_mean c hc hc3
  refine ⟨K,hK,?_⟩
  intro T h j b N hT hh hj hj3 hdet hN
  let f (v : ℕ) := firstWeight c (4*v+j)*secondWeight (h*v+b)
  have hf (v : ℕ) : 0 ≤ f v := mul_nonneg (firstWeight_nonneg c (by linarith) _) (secondWeight_nonneg _)
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hh0 : (0:ℝ) ≤ h := by positivity
  calc
    _ ≤ ∑ v ∈ dyadicIndices T h j N, ((h:ℝ)/(T:ℝ))*f v := by
      apply Finset.sum_le_sum
      intro v hv
      have ha : (0:ℝ) < ((4*v+j:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*v+j by omega)
      have hsize : (T:ℝ) ≤ (h:ℝ)*((4*v+j:ℕ):ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hv).2.1.le
      have hinv : (1:ℝ)/((4*v+j:ℕ):ℝ) ≤ (h:ℝ)/(T:ℝ) := by
        apply (div_le_div_iff₀ ha hT0).mpr
        simpa using hsize
      change f v/((4*v+j:ℕ):ℝ) ≤ _
      simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using mul_le_mul_of_nonneg_left hinv (hf v)
    _ = ((h:ℝ)/(T:ℝ))*(∑ v ∈ dyadicIndices T h j N, f v) := by rw [Finset.mul_sum]
    _ ≤ ((h:ℝ)/(T:ℝ))*(∑ v ∈ Finset.range N, f v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun v _ _ => hf v)) (div_nonneg hh0 hT0.le)
    _ ≤ ((h:ℝ)/(T:ℝ))*(K*(N:ℝ)*(1+Real.log (N:ℝ))^(c+1)) :=
      mul_le_mul_of_nonneg_left (hm h j b N hh hj hj3 hdet hN) (div_nonneg hh0 hT0.le)
    _ = _ := by ring

/-- Removing a prime q from the large part preserves the q^{-1} factor. -/
theorem firstWeight_div (c : ℝ) (n : ℕ) (hn : 0 < n) :
    firstWeight c n/(n:ℝ) = c^n.primeFactors.card/(n.totient:ℝ) := by
  change (c^n.primeFactors.card*(n:ℝ)/(n.totient:ℝ))/(n:ℝ) = _
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hφ0 : (n.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  field_simp [hn0,hφ0] <;> ring

theorem remove_prime_weight (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (q n : ℕ) (hq : q.Prime) (hn : 0 < n) :
    c^(q*n).primeFactors.card/((q*n).totient:ℝ) ≤
      (c/((q:ℝ)-1))*(firstWeight c n/(n:ℝ)) := by
  rw [← firstWeight_div c (q*n) (Nat.mul_pos hq.pos hn)]
  have h := firstWeight_submul c hc hc3 q n hq.ne_zero hn.ne'
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq1 : (q:ℝ)-1 ≠ 0 := by
    have : (1:ℝ) < q := by exact_mod_cast hq.one_lt
    linarith
  have hqp : firstWeight c q = c*(q:ℝ)/((q:ℝ)-1) := by
    simpa using firstWeight_local c q hq 0
  calc
    _ ≤ (firstWeight c q*firstWeight c n)/((q*n:ℕ):ℝ) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [hqp,Nat.cast_mul]
      field_simp [hq0.ne',hn0.ne',hq1] <;> ring

/-- Choose a finite prefix containing every n=4v+j in T<hn≤2T.
    A generous condition 4h²≤T is sufficient for the regular region. -/
theorem dyadic_prefix_bounds (T h j : ℕ) (hh : 0 < h) (hsize : 4*h*h ≤ T) :
    let N := 2*T/h+1
    4*h ≤ N ∧ h*N ≤ 3*T ∧ N ≤ 3*T ∧
      (∀ v : ℕ, h*(4*v+j) ≤ 2*T → v < N) := by
  dsimp
  have hTh : h ≤ T := by
    calc
      h ≤ h*h := Nat.le_mul_of_pos_right _ hh
      _ ≤ 4*(h*h) := by omega
      _ = 4*h*h := by ring
      _ ≤ T := hsize
  have hd : 4*h ≤ 2*T/h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have hprod : h*(2*T/h+1) ≤ 3*T := by
    calc
      _ = (2*T/h)*h+h := by ring
      _ ≤ 2*T+h := Nat.add_le_add_right (Nat.div_mul_le_self (2*T) h) _
      _ ≤ 3*T := by omega
  refine ⟨by omega,hprod,(Nat.le_mul_of_pos_left _ hh).trans hprod,?_⟩
  intro v hv
  have hv' : v*h ≤ 2*T := by
    calc
      v*h = h*v := by ring
      _ ≤ h*(4*v+j) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2*T := hv
  have hdv : v ≤ 2*T/h := (Nat.le_div_iff_mul_le hh).mpr hv'
  omega

/-- The full dyadic estimate with the explicit q^{-1} factor.
    The integer b satisfies 4b=hj+1; h is allowed to vary with T. -/
theorem four_h_prime_dyadic_bound (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T h j b q : ℕ), 0 < h → 1 ≤ j → j ≤ 3 →
      4*b=h*j+1 → 4*h*h ≤ T → q.Prime →
      (∑ v ∈ dyadicIndices T h j (2*T/h+1),
        (c^(q*(4*v+j)).primeFactors.card/((q*(4*v+j)).totient:ℝ))*secondWeight (h*v+b)) ≤
        K/(q:ℝ)*(1+Real.log (T:ℝ))^(c+1) := by
  classical
  obtain ⟨K,hK,hm⟩ := four_h_dyadic_harmonic c hc hc3
  refine ⟨1458*K,by positivity,?_⟩
  intro T h j b q hh hj hj3 hdet hsize hq
  let N := 2*T/h+1
  obtain ⟨hN,hNT,hN3,_⟩ := dyadic_prefix_bounds T h j hh hsize
  have hT : 0 < T := (by positivity : 0 < 4*h*h).trans_le hsize
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq1 : 0 < (q:ℝ)-1 := by linarith
  have hfac : c/((q:ℝ)-1) ≤ 6/(q:ℝ) := by
    apply (div_le_div_iff₀ hq1 hq0).mpr
    nlinarith [mul_nonneg (show 0≤3-c by linarith) hq0.le]
  have hratio : (h:ℝ)*(N:ℝ)/(T:ℝ) ≤ 3 := by
    apply (div_le_iff₀ hT0).mpr
    exact_mod_cast hNT
  have hlog : 1+Real.log (N:ℝ) ≤ 3*(1+Real.log (T:ℝ)) := by
    have hlogN := Real.log_le_log (show (0:ℝ)<N by exact_mod_cast (show 0<N by dsimp [N]; omega))
      (show (N:ℝ) ≤ 3*(T:ℝ) by exact_mod_cast hN3)
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hT0.ne'] at hlogN
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      Real.log_nonneg (show (1:ℝ)≤T by exact_mod_cast (show 1≤T by omega))]
  have hL0 : 0 ≤ 1+Real.log (T:ℝ) := by
    linarith [Real.log_nonneg (show (1:ℝ)≤T by exact_mod_cast (show 1≤T by omega))]
  have hNlog : 0 ≤ 1+Real.log (N:ℝ) := by
    linarith [Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by dsimp [N]; omega))]
  have hpow : (1+Real.log (N:ℝ))^(c+1) ≤ 81*(1+Real.log (T:ℝ))^(c+1) := by
    calc
      _ ≤ (3*(1+Real.log (T:ℝ)))^(c+1) := Real.rpow_le_rpow hNlog hlog (by linarith)
      _ = (3:ℝ)^(c+1)*(1+Real.log (T:ℝ))^(c+1) := Real.mul_rpow (by norm_num) hL0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0 _)
        calc
          _ ≤ (3:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 81 := by
            rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
            norm_num
  have hsum := hm T h j b N hT hh hj hj3 hdet hN
  have hmain : (∑ v ∈ dyadicIndices T h j N,
        firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) ≤
        (243*K)*(1+Real.log (T:ℝ))^(c+1) := by
    apply hsum.trans
    calc
      _ ≤ K*3*(81*(1+Real.log (T:ℝ))^(c+1)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hratio hK.le
        · exact hpow
        · exact Real.rpow_nonneg hNlog _
        · positivity
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ dyadicIndices T h j N, (c/((q:ℝ)-1))*
        (firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro v hv
      have hh' := mul_le_mul_of_nonneg_right (remove_prime_weight c hc hc3 q (4*v+j) hq
        (by omega)) (secondWeight_nonneg (h*v+b))
      exact hh'.trans_eq (by ring)
    _ = (c/((q:ℝ)-1))*(∑ v ∈ dyadicIndices T h j N,
        firstWeight c (4*v+j)*secondWeight (h*v+b)/((4*v+j:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (c/((q:ℝ)-1))*((243*K)*(1+Real.log (T:ℝ))^(c+1)) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ (6/(q:ℝ))*((243*K)*(1+Real.log (T:ℝ))^(c+1)) :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = _ := by ring

end
end ESCAffineRankin
