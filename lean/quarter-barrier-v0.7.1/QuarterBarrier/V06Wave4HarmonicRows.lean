import QuarterBarrier.V06Wave4Harmonic
open QuarterBarrier.Manuscript Filter Set Real
namespace QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
noncomputable section
attribute [local instance] Classical.propDecidable
variable {p s u v z B : ℕ} {k : Box}

def primes (B s : ℕ) := (Nat.primesBelow B).filter (fun p => ¬p ∣ s)

lemma prime_at (hp : p.Prime) (hu : p ∣ u ∨ p ∣ v) (hn : p ≠ 2)
    (hc : u.Coprime v) :
    factor p u v = (1 - (p:ℝ)⁻¹)⁻¹ := by
  have hm : ¬ (p ∣ u ∧ p ∣ v) :=
    fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h⟩ hc
  have hpos : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h : 1 + ((p:ℝ)-1)⁻¹ = (1 - (p:ℝ)⁻¹)⁻¹ := by
    rw [show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp]
    field_simp
    ring
  rcases hu with h' | h'
  · simpa [factor,h',show ¬ p ∣ v from fun hh => hm ⟨h',hh⟩,a,hn] using h
  · simpa [factor,h',show ¬ p ∣ u from fun hh => hm ⟨hh,h'⟩,a,hn] using h

lemma totient_inv (hB : 2 < B) (ho : Odd s) (hu : 0 < u) (hv : 0 < v)
    (huB : u < B) (hvB : v < B) (hsu : u.Coprime s) (hsv : v.Coprime s)
    (hc : u.Coprime v) :
    ((4*u*v).totient : ℝ)⁻¹ = (2*(u:ℝ)*v)⁻¹ * ∏ p ∈ primes B s, factor p u v := by
  have h₀ : 4*u*v ≠ 0 := by positivity
  have h₂ : 2 ∈ (4*u*v).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _,h₀⟩
  have hdiv (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 4*u*v) : p ∣ u ∨ p ∣ v := by
    rw [hp.dvd_mul,hp.dvd_mul] at hd
    rcases hd with (ht | ht) | ht
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^2 from ht)))).elim
    · exact Or.inl ht
    · exact Or.inr ht
  have hs : (4*u*v).primeFactors ⊆ primes B s := by
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases hne : p = 2
    · subst p; exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hB,h⟩,ho.not_two_dvd_nat⟩
    rcases hdiv p h hne hd with hu'|hv'
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd hu hu').trans_lt huB,h⟩,
        h.coprime_iff_not_dvd.mp (hsu.of_dvd_left hu')⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd hv hv').trans_lt hvB,h⟩,
        h.coprime_iff_not_dvd.mp (hsv.of_dvd_left hv')⟩
  have he : (∏ p ∈ (4*u*v).primeFactors, factor p u v) = ∏ p ∈ primes B s, factor p u v := by
    apply Finset.prod_subset hs
    intro p hp hn
    have h := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have h₁ : ¬p ∣ u := fun h' => hn (Nat.mem_primeFactors.mpr
      ⟨h,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _,h₀⟩)
    have h₃ : ¬p ∣ v := fun h' => hn (Nat.mem_primeFactors.mpr ⟨h,dvd_mul_of_dvd_right h' _,h₀⟩)
    simp [factor,h₁,h₃]
  have ht : ((4*u*v).totient : ℝ) = ((4*u*v:ℕ):ℝ) * ∏ p ∈ (4*u*v).primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (4*u*v))
    push_cast at h ⊢
    exact h
  have he' : (∏ p ∈ (4*u*v).primeFactors.erase 2, factor p u v) =
      ∏ p ∈ (4*u*v).primeFactors.erase 2, (1-(p:ℝ)⁻¹)⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hp
    obtain ⟨h',hd,_⟩ := Nat.mem_primeFactors.mp h
    exact prime_at h' (hdiv p h' hne hd) hne hc
  have hf : factor 2 u v = 1 := by
    have h : ¬ (2 ∣ u ∧ 2 ∣ v) :=
      fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h⟩ hc
    simp [factor,h,a]
  rw [← he,ht,← Finset.mul_prod_erase _ _ h₂,
    ← Finset.mul_prod_erase _ (fun p => factor p u v) h₂,he',hf,Finset.prod_inv_distrib]
  push_cast
  ring
#print axioms totient_inv

def raw (k : Box) (B z s u v : ℕ) : ℝ :=
  if u.Coprime s ∧ v.Coprime s ∧ s ∣ z*v+u ∧ logB u/logB B ∈ Ico k.x₀ k.x₁ ∧
      logB v/logB B ∈ Ico k.w₀ k.w₁ then (2*(u:ℝ)*v)⁻¹ else 0

theorem row_eq (hk : k.valid) (hB : 2 < B) (ho : Odd s) (hz : z.Coprime s) :
    row k B z s = transform (raw k B z s) B (primes B s) 1 1 := by
  obtain ⟨_,hh,hh',hx,hx',hw,hw',_,_,hcross,_⟩ := hk
  have hb : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have small (u : ℕ) (hu : 1 ≤ u) (h : logB u / logB B < 1) : u < B := by
    rw [div_lt_iff₀ hb, one_mul] at h
    exact_mod_cast (Real.log_lt_log_iff (by positivity : 0 < (u:ℝ))
       (by positivity : 0 < (B:ℝ))).mp h
  unfold row transform
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have h₁ := (Finset.mem_Icc.mp hu).1
  have h₂ := (Finset.mem_Icc.mp hv).1
  simp only [applyAt,one_dvd, and_self,ite_true,Nat.cast_one, one_mul]
  by_cases h : s ∣ z*v+u ∧ logB u/logB B ∈ Ico k.x₀ k.x₁ ∧ logB v/logB B ∈ Ico k.w₀ k.w₁
  · have huB := small u h₁ (h.2.1.2.trans (by linarith))
    have hvB := small v h₂ (h.2.2.2.trans (by linarith))
    by_cases hc : u.Coprime v
    · obtain ⟨h₃,h₄⟩ := primitive_lattice_coprime hz hc h.1
      rw [ite_eq_left ⟨hc,h⟩,raw, ite_eq_left ⟨h₃,h₄,h⟩]
      exact totient_inv hB ho h₁ h₂ huB hvB h₃ h₄ hc
    · by_cases hs : u.Coprime s
      · obtain ⟨p,hp,hu',hv'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        have hmem : p ∈ primes B s := Finset.mem_filter.mpr
          ⟨Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd h₁ hu').trans_lt huB,hp⟩,
           hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hu')⟩
        have hprod : ∏ p ∈ primes B s, factor p u v = 0 :=
           Finset.prod_eq_zero hmem (by simp [factor,hu',hv',b]; ring)
        simp [hc,hprod]
      · simp [raw,hc,hs]
  · simp only [h,and_false,ite_false,raw,zero_mul]

#print axioms row_eq

lemma gains_eq (hB : 2 < B) (ho : Odd s) (hs : 0 < s) (hsB : s < B) :
    ((s.totient : ℝ) / s) * (∏ p ∈ primes B s, gain p) = 3/4 * localProduct B s := by
  have h₂ : 2 ∈ Nat.primesBelow B := Nat.mem_primesBelow.mpr ⟨hB,Nat.prime_two⟩
  have ht : (s.totient : ℝ) = s * ∏ p ∈ s.primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors s)
    push_cast at h ⊢
    exact h
  have hp : s.primeFactors = (Nat.primesBelow B).filter (fun p => p ∣ s) := by
    ext p
    simp only [Nat.mem_primeFactors,Finset.mem_filter,Nat.mem_primesBelow]
    exact ⟨fun h => ⟨⟨(Nat.le_of_dvd hs h.2.1).trans_lt hsB,h.1⟩,h.2.1⟩,
      fun h => ⟨h.1.2,h.2,hs.ne'⟩⟩
  rw [ht,mul_div_cancel_left₀ _ (by positivity : (s:ℝ) ≠ 0),hp,primes,
    Finset.prod_filter, Finset.prod_filter,← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ h₂,gain_eq Nat.prime_two]
  simp only [ho.not_two_dvd_nat, ite_false,not_false_eq_true,ite_true,one_mul]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hp
  rw [gain_eq (Nat.mem_primesBelow.mp h).2,ite_eq_right hne]
  by_cases hd : p ∣ s <;> simp [hd]
#print axioms gains_eq

def rawMain (k : Box) (B s : ℕ) := (logB B)^2 *
    ((k.x₁-k.x₀)*(k.w₁-k.w₀)/2) * ((s.totient : ℝ) / s) * (s:ℝ)⁻¹

/-- Unsieved request: an estimate for the harmonic mass on two progressions
with divisibility conditions. No coprimality between the variables, totient
weights, primitive counting, or limits over the modulus occur in the request. -/
def ProgressionInput : Prop :=
  ∀ k : Box, k.valid → ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ s ∈ window k B,
    Odd s → ∀ z : ℕ, z.Coprime s → ∀ d e : ℕ, 0 < d → 0 < e → d.Coprime s → e.Coprime s →
      |transform (raw k B z s) B ∅ d e - rawMain k B s| ≤
        ε * (s:ℝ)⁻¹ * (logB B)^2 * ((d:ℝ)^(1/2:ℝ) + (e:ℝ)^(1/2:ℝ))

theorem rows_of_progressions (h : ProgressionInput) : PrimitiveRowInput := by
  intro k hk ε hε
  have ha : 0 < 2 * ampl (1/2) := by unfold ampl; positivity
  filter_upwards [h k hk (ε/(2*ampl (1/2))) (by positivity),eventually_gt_atTop (2:ℕ)]
    with B h₀ hB
  intro s hs ho z hz
  have hb : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hs
  have hpos := (Finset.mem_Icc.mp h₁).1
  have hsB : s < B := by
    obtain ⟨hu,hu',_,_,_,_,_,_,_,_,_,hkey⟩ := hk
    have hh := (div_lt_iff₀ hb).mp (h₂.2.trans (show k.v₁ < 1 by linarith))
    rw [one_mul] at hh
    exact_mod_cast (Real.log_lt_log_iff (by positivity : 0 < (s:ℝ))
      (by positivity : 0 < (B:ℝ))).mp hh
  have hp (p : ℕ) (hm : p ∈ primes B s) : p.Prime ∧ ¬ p ∣ s :=
    ⟨(Nat.mem_primesBelow.mp (Finset.mem_filter.mp hm).1).2,(Finset.mem_filter.mp hm).2⟩
  have ht := stable_sieve (r := 1/2) (by norm_num) (by norm_num) (by positivity)
    (h₀ s hs ho z hz) hp
  have hg := gains_eq hB ho hpos hsB
  have hm : rawMain k B s * ∏ p ∈ primes B s, gain p =
      3 * (k.x₁-k.x₀)*(k.w₁-k.w₀)/8 * localProduct B s * (s:ℝ)⁻¹ * (logB B)^2 := by
    unfold rawMain
    linear_combination ((logB B)^2 * ((k.x₁-k.x₀)*(k.w₁-k.w₀)/2) * (s:ℝ)⁻¹) * hg
  rw [hm] at ht
  rw [row_eq hk hB ho hz,div_sub' (by positivity),mul_comm ((logB B)^2) _,abs_div,abs_of_pos (by positivity : 0 < (logB B)^2),
    div_le_iff₀ (by positivity : 0 < (logB B)^2)]
  refine ht.trans_eq ?_
  have hpamp : 0 < ampl (1/2) := by unfold ampl; positivity
  field_simp

theorem harmonic_of_progressions (h : ProgressionInput) : HarmonicInput :=
  harmonic_of_rows (rows_of_progressions h)

#print axioms harmonic_of_progressions
end
end QuarterBarrier.PaperV06.WaveMass.Harmonic.Sieve
