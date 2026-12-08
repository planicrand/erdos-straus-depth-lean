import V14PerPart

/-! The one-dimensional shifted harmonic majorant, including the exact
augmented witness family. No shifted-correlation hypothesis. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 ESCDensityK7
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

abbrev W840 : Family := with840 esFamily

def HB (m T : ℕ) : ℝ := (Real.exp 6*(1+Real.log (T:ℝ)))^(eulerExponent m)

def G (k R : ℕ) : ℝ := (R.divisors.card:ℝ)^(k+5)*((W840 R).card:ℝ)^k

theorem HB_nonneg (m T : ℕ) (hT : 1 ≤ T) : 0 ≤ HB m T := by
  unfold HB
  have hl := Real.log_nonneg (by exact_mod_cast hT : (1:ℝ) ≤ T)
  positivity

theorem G_nonneg (k R : ℕ) : 0 ≤ G k R := by unfold G; positivity

theorem W840_two : W840 2 = ∅ := by
  change with840 esFamily 2 = ∅
  rw [with840,if_neg (by decide : (2:ℕ) ≠ 840)]
  exact es_barrier.1 2 (by decide) (by decide)

/-- Shifted denominator sum: at most four R map to each m=(R+1)/4.
We keep the remainder as a second coordinate, making the reindexing injective. -/
theorem shifted_harmonic (m T : ℕ) (hT : 2 ≤ T) :
    (∑ R ∈ Finset.Icc 3 T, (((R+1)/4).divisors.card:ℝ)^m/(R:ℝ)) ≤ 4*HB m T := by
  classical
  let I := Finset.Icc 3 T
  let f (R : ℕ) : ℕ × ℕ := ((R+1)/4,(R+1)%4)
  let J := (Finset.Ioc 0 T) ×ˢ Finset.range 4
  let g (p : ℕ × ℕ) : ℝ := (p.1.divisors.card:ℝ)^m/(p.1:ℝ)
  have hinj : Set.InjOn f ↑I := by
    intro R hR S hS he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change (R+1)/4=(S+1)/4 at h1
    change (R+1)%4=(S+1)%4 at h2
    omega
  have hsub : I.image f ⊆ J := by
    intro p hp
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h3,hRT⟩ := Finset.mem_Icc.mp hR
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Ioc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  calc
    _ ≤ ∑ R ∈ I,g (f R) := by
      apply Finset.sum_le_sum
      intro R hR
      have hR3 := (Finset.mem_Icc.mp hR).1
      have hpos : (0:ℝ)<((R+1)/4:ℕ) := by exact_mod_cast (show 0<(R+1)/4 by omega)
      have hle : (((R+1)/4:ℕ):ℝ)≤R := by exact_mod_cast (show (R+1)/4≤R by omega)
      exact div_le_div_of_nonneg_left (by positivity) hpos hle
    _ = ∑ p ∈ I.image f,g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ J,g p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [g]; positivity)
    _ = 4*(∑ n ∈ Finset.Ioc 0 T,(n.divisors.card:ℝ)^m/(n:ℝ)) := by
      unfold J g
      rw [Finset.sum_product]
      simp [nsmul_eq_mul,Finset.mul_sum,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (divisor_power_harmonic m T hT) (by norm_num)

/-- A polylogarithmic bound for the l-th moment of the actual crude weight.
AM-GM, rather than a further shifted divisor theorem, is sufficient. -/
def GB (k l T : ℕ) : ℝ := (841:ℝ)^(k*l)*(HB (2*((k+5)*l)) T + 4*HB (4*k*l) T)

theorem G_harmonic (k l T : ℕ) (hk : 0 < k) (hl : 0 < l) (hT : 2 ≤ T) :
    (∑ R ∈ Finset.Icc 2 T,(G k R)^l/(R:ℝ)) ≤ GB k l T := by
  classical
  let a := (k+5)*l
  let b := 2*k*l
  have hpoint (R : ℕ) (hR : 3 ≤ R) : (G k R)^l/(R:ℝ) ≤
      (841:ℝ)^(k*l)*((R.divisors.card:ℝ)^(2*a)/(R:ℝ)+
        (((R+1)/4).divisors.card:ℝ)^(2*b)/(R:ℝ)) := by
    let x := (R.divisors.card:ℝ)^a
    let z := (((R+1)/4).divisors.card:ℝ)^b
    have hcard := with840_card_le_divisor R hR
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((W840 R).card:ℝ)) hcard (k*l)
    have hprod : (G k R)^l ≤ (841:ℝ)^(k*l)*(x*z) := by
      calc
        _ = x*((W840 R).card:ℝ)^(k*l) := by
          unfold G x a
          simp only [mul_pow,pow_mul]
        _ ≤ x*(841*(((R+1)/4).divisors.card:ℝ)^2)^(k*l) :=
          mul_le_mul_of_nonneg_left hp (by dsimp [x]; positivity)
        _ = _ := by
          dsimp [z,b]
          rw [mul_pow,← pow_mul]
          have he : 2*(k*l)=2*k*l := by ring
          rw [he]
          ring
    have hxy : x*z ≤ x^2+z^2 := by nlinarith [sq_nonneg (x-z),sq_nonneg x,sq_nonneg z]
    apply (div_le_div_of_nonneg_right (hprod.trans (mul_le_mul_of_nonneg_left hxy (by positivity))) (by positivity)).trans_eq
    have hx2 : x^2=(R.divisors.card:ℝ)^(2*a) := by
      dsimp [x]; rw [← pow_mul, Nat.mul_comm a 2]
    have hz2 : z^2=(((R+1)/4).divisors.card:ℝ)^(2*b) := by
      dsimp [z]; rw [← pow_mul,Nat.mul_comm b 2]
    rw [hx2,hz2]
    ring
  have hset : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
    ext R; simp; omega
  have hz : G k 2 = 0 := by simp [G,W840_two,hk.ne']
  rw [hset,Finset.sum_insert (by simp),hz,zero_pow hl.ne',zero_div,zero_add]
  calc
    _ ≤ ∑ R ∈ Finset.Icc 3 T,(841:ℝ)^(k*l)*((R.divisors.card:ℝ)^(2*a)/(R:ℝ)+
          (((R+1)/4).divisors.card:ℝ)^(2*b)/(R:ℝ)) := Finset.sum_le_sum (fun R hR => hpoint R (Finset.mem_Icc.mp hR).1)
    _ = (841:ℝ)^(k*l)*((∑ R ∈ Finset.Icc 3 T,(R.divisors.card:ℝ)^(2*a)/(R:ℝ))+
        ∑ R ∈ Finset.Icc 3 T,(((R+1)/4).divisors.card:ℝ)^(2*b)/(R:ℝ)) := by rw [← Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ GB k l T := by
      unfold GB
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (show Finset.Icc 3 T ⊆ Finset.Ioc 0 T by intro R hR; have := Finset.mem_Icc.mp hR; exact Finset.mem_Ioc.mpr ⟨by omega,this.2⟩) (fun _ _ _ => by positivity)).trans (divisor_power_harmonic (2*a) T hT)
      · simpa [b,show 2*(2*k*l)=4*k*l by ring] using shifted_harmonic (2*b) T hT

/-- The actual J integrand in the crude deterministic estimate is bounded
by G/R, for arbitrary subfamilies of moduli. -/
theorem crude_J_le (B y k : ℕ) (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (hk : 0 < k) (I : Finset ℕ) (hI : I ⊆ Finset.Icc 2 B) :
    (∑ R ∈ I,marginalWeight (k-1) (smallPart y R)*rawBase y c R*((W840 R).card:ℝ)^k) ≤
      ∑ R ∈ I,G k R/(R:ℝ) := by
  apply Finset.sum_le_sum
  intro R hR
  have hr := (Finset.mem_Icc.mp (hI hR)).1
  simpa only [G,show k-1+2+4=k+5 by omega] using
    crude_integrand_le W840 y k R c hc hc3 (by omega)

/-- Same estimate for a subset with a prescribed small harmonic mass. -/
theorem G_exception_bound (k B : ℕ) (hk : 0<k) (hB : 2≤B)
    (I : Finset ℕ) (hI : I ⊆ Finset.Icc 2 B) (V : ℝ) (hV : 0≤V)
    (hMass : (∑ R ∈ I,(R:ℝ)⁻¹) ≤ V) :
    (∑ R ∈ I,G k R/(R:ℝ)) ≤ Real.sqrt (V*GB k 2 B) := by
  have h := harmonic_cauchy I (G k) (fun R _ => G_nonneg k R)
  have hGB : (∑ R ∈ I,(G k R)^2/(R:ℝ)) ≤ GB k 2 B :=
    (Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)).trans (G_harmonic k 2 B hk (by decide) hB)
  have h0 : 0 ≤ (∑ R ∈ I,(G k R)^2/(R:ℝ)) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hGB0 : 0 ≤ GB k 2 B := h0.trans hGB
  have hh := h.trans (mul_le_mul hMass hGB (Finset.sum_nonneg (fun _ _ => by positivity)) hV)
  have hn : 0 ≤ (∑ R ∈ I, G k R/(R:ℝ)) :=
    Finset.sum_nonneg (fun R _ => div_nonneg (G_nonneg k R) (by positivity))
  exact (Real.le_sqrt hn (mul_nonneg hV hGB0)).mpr hh

end
end PrimeAvoidanceV11
