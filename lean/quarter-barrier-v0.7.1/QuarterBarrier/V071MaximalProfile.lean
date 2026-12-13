import QuarterBarrier.V06Wave7NarrowSupport

/-! Generalized dyadic normalization of maximal BV, for the entire admissible
box geometry. Adapted from the verified v0.6 quarter-range normalization.
This new module is a source draft, not yet kernel checked. -/
open Filter Finset Real QuarterBarrier.Manuscript
namespace QuarterBarrier.Manuscript.Averaged.V071
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def bands (l : ℝ) (B : ℕ) :=
  (range (Nat.log 2 (2*B)+1)).filter fun j => (B:ℝ)^l ≤ scale j

lemma bands_card {l : ℝ} {B : ℕ} (hB : 2 ≤ B) (hL : 1 ≤ logB B) : ((bands l B).card:ℝ) ≤ 6 * logB B := by
  have hb : 0 < 2*B := by omega
  have h := Nat.pow_log_le_self 2 hb.ne'
  have h' : (2:ℝ)^Nat.log 2 (2*B) ≤ 2*B := by exact_mod_cast h
  have hg := Real.log_le_log (by positivity) h'
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hg
  have hc := card_le_card (filter_subset (fun j => (B:ℝ)^l ≤ scale j)
    (range (Nat.log 2 (2*B)+1)))
  rw [card_range] at hc
  have hc' : ((bands l B).card:ℝ) ≤ (Nat.log 2 (2*B):ℝ)+1 := by exact_mod_cast hc
  have hpos : 0 ≤ (Nat.log 2 (2*B):ℝ) := by positivity
  unfold logB at *
  nlinarith only [hpos,hg,hc',hL,Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma band_of_X {l : ℝ} {B X : ℕ} (hx : (B:ℝ)^l ≤ X) (hx' : X ≤ 2*B) (hX : 0 < X) :
    ∃ j ∈ bands l B, X ≤ scale j ∧ scale j ≤ 2*X := by
  have h₁ := Nat.pow_log_le_self 2 hX.ne'
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  refine ⟨Nat.log 2 X,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_log_of_pow_le (by decide) (h₁.trans hx'))),hx.trans (by exact_mod_cast h₂.le)⟩,h₂.le,?_⟩
  rw [scale,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ h₁

lemma cutoff {l d θ : ℝ} (hθ : 0 < θ) (hd : d < l*θ) :
    ∀ᶠ B : ℕ in atTop, ∀ n X : ℕ, (n:ℝ) ≤ (B:ℝ)^d → (B:ℝ)^l ≤ X →
      ((4*n:ℕ):ℝ) ≤ (X:ℝ)^θ := by
  have ht := (tendsto_rpow_atTop (by linarith : (0:ℝ)< l*θ-d)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 4,eventually_ge_atTop (1:ℕ)] with B h hB n X hn hx
  have h' : 4 ≤ (B:ℝ)^(l*θ-d) := h
  push_cast
  refine (mul_le_mul h' hn (by positivity) (by positivity)).trans ?_
  rw [←Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hx hθ.le

lemma log_band {l : ℝ} {B T : ℕ} (hl : 1/4 ≤ l) (hB : 2 ≤ B) (ht : (B:ℝ)^l ≤ T) :
    logB B / 4 ≤ logB T := by
  have hp := Real.log_le_log (by positivity) ht
  rw [Real.log_rpow (by positivity)] at hp
  unfold logB
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega) : (1:ℝ) ≤ B))]

#print axioms cutoff

def BVprofile (θ : ℝ) (F : ℕ → ℕ → ℕ → ℝ) (T : ℕ) (E : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ E m) ∧
  (logB T)^18 * (∑ m ∈ Icc 1 ⌊(T:ℝ)^θ⌋₊, E m) ≤ (T:ℝ) ∧
  ∀ m r : ℕ, 0 < m → (m:ℝ) ≤ (T:ℝ)^θ → r.Coprime m →
    ∀ X : ℕ, 2 ≤ X → X ≤ T → F X m r ≤ E m

def NormalizedProfile (l d : ℝ) (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
    32 * (2*logB B)^16 * (∑ n ∈ Icc 1 B, e n) ≤ 1 ∧
    ∀ n r : ℕ, 0 < n → (n:ℝ) ≤ (B:ℝ)^d → r.Coprime (4*n) →
      ∀ X : ℕ, (B:ℝ)^l ≤ X → X ≤ 2*B → F X (4*n) r ≤ (X:ℝ)*e n

def scaled (θ : ℝ) (T : ℕ) (E : ℕ → ℝ) (n : ℕ) :=
  if ((4*n:ℕ):ℝ) ≤ (T:ℝ)^θ then 2*E (4*n)/T else 0

lemma scaled_sum {l θ : ℝ} {B T : ℕ} (hl : 1/4 ≤ l) {F : ℕ → ℕ → ℕ → ℝ} {E : ℕ → ℝ} (h : BVprofile θ F T E)
    (hB : 2 ≤ B) (ht : (B:ℝ)^l ≤ T) :
    ∑ n ∈ Icc 1 B, scaled θ T E n ≤ 2 / (logB B / 4)^18 := by
  let J := (Icc 1 B).filter (fun n => ((4*n:ℕ):ℝ) ≤ (T:ℝ)^θ)
  have hpos : 0 < (T:ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < B by omega) : 0 < (B:ℝ)) _) ht
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have h₁ : J.image (fun n => 4*n) ⊆ Icc 1 ⌊(T:ℝ)^θ⌋₊ := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,ht'⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,Nat.le_floor ht'⟩
  have hj : (∑ n ∈ J, E (4*n)) ≤ ∑ m ∈ Icc 1 ⌊(T:ℝ)^θ⌋₊, E m := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₁ (fun i _ _ => h.1 i))
    rw [sum_image (show Set.InjOn (fun n : ℕ => 4*n) (J:Set ℕ) by intro a _ b _ he; dsimp at he; omega)]
  have hm := (mul_le_mul (pow_le_pow_left₀ (by positivity) (log_band hl hB ht) 18) hj
    (sum_nonneg fun n _ => h.1 _) (by positivity)).trans h.2.1
  unfold scaled
  rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum, div_le_div_iff₀ hpos (by positivity)]
  change 2 * (∑ n ∈ J, E (4*n)) * _ ≤ _
  linarith only [hm]

lemma total_log_cost {L : ℝ} (hL : 2^64 ≤ L) :
    32 * (2*L)^16 * (6*L * (2 / (L/4)^18)) ≤ 1 := by
  have hp : 0 < L := by linarith
  field_simp
  linarith

theorem normalized_of_profile {l d θ : ℝ} {F : ℕ → ℕ → ℕ → ℝ}
    (hl₀ : 1/4 ≤ l) (hθ : 0 < θ) (hd : d < l*θ)
    (h : ∀ᶠ T : ℕ in atTop, ∃ E, BVprofile θ F T E) : NormalizedProfile l d F := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have H (T : ℕ) : ∃ E, N ≤ T → BVprofile θ F T E := by
    by_cases ht : N ≤ T
    · obtain ⟨E,he⟩ := hN T ht
      exact ⟨E,fun _ => he⟩
    · exact ⟨fun _ => 0,fun h' => (ht h').elim⟩
  choose E hE using H
  have hpow := (tendsto_rpow_atTop (by linarith : (0:ℝ)<l)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hpow.eventually_ge_atTop (max N 2:ℕ),
    hl.eventually_ge_atTop (2^64),cutoff hθ hd] with B hB hb hL hcut
  have hsmall {T : ℕ} (ht : (B:ℝ)^l ≤ T) : N ≤ T ∧ 2 ≤ T := by
    have hle : max N 2 ≤ T := by exact_mod_cast hb.trans ht
    exact max_le_iff.mp hle
  let f := fun j => scaled θ (scale j) (E (scale j))
  have hn (n j : ℕ) (hj : j ∈ bands l B) : 0 ≤ f j n := by
    have he := (hE _ (hsmall (mem_filter.mp hj).2).1).1 (4*n)
    unfold f scaled
    split <;> positivity
  refine ⟨fun n => ∑ j ∈ bands l B, f j n,fun n => sum_nonneg (hn n),?_,?_⟩
  · rw [sum_comm]
    have hl' : 1 ≤ logB B := by linarith
    have hu : ∑ j ∈ bands l B, ∑ n ∈ Icc 1 B, f j n ≤
        ∑ _ ∈ bands l B, 2 / (logB B / 4)^18 := by
      apply sum_le_sum
      intro j hj
      have ht := (mem_filter.mp hj).2
      exact scaled_sum hl₀ (hE _ (hsmall ht).1) hB ht
    rw [sum_const,nsmul_eq_mul] at hu
    exact (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right (bands_card (l:=l) hB hl') (by positivity)))
      (by positivity)).trans (total_log_cost hL)
  · intro n r hn' hnb hr X hx hx'
    have hX := (hsmall hx).2
    obtain ⟨j,hj,hlo,hhi⟩ := band_of_X hx hx' (by omega)
    have hp := hE _ (hsmall (mem_filter.mp hj).2).1
    have hm := hcut n (scale j) hnb (mem_filter.mp hj).2
    refine (hp.2.2 _ _ (by positivity) hm hr X hX hlo).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (single_le_sum (hn n) hj) (Nat.cast_nonneg X)))
    unfold f scaled
    rw [ite_eq_left hm, ← mul_div_assoc,le_div_iff₀
      (by unfold scale; positivity : 0 < (scale j:ℝ))]
    have hu : (scale j:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hhi
    exact (mul_le_mul_of_nonneg_left hu (hp.1 _)).trans_eq (by ring)
#print axioms normalized_of_profile


def thetaError (X m r : ℕ) : ℝ := |globalAPTheta X m r - (X:ℝ)/m.totient|

/-- Maximal theta BV with its strict sub-square-root exponent exposed. -/
def MaximalThetaBV : Prop := ∀ θ : ℝ, 0 < θ → θ < 1/2 →
    ∀ᶠ T : ℕ in atTop, ∃ E : ℕ → ℝ, BVprofile θ thetaError T E

theorem normalized_theta (h : MaximalThetaBV) {l d : ℝ} (hl : 1/4 ≤ l)
    (hd : d < l/2) : NormalizedProfile l d thetaError := by
  have hlp : 0 < l := by linarith
  have hlt : max 0 (d/l) < 1/2 := max_lt (by norm_num) ((div_lt_iff₀ hlp).mpr (by linarith))
  obtain ⟨θ,hθ,hθ'⟩ := exists_between hlt
  have hp : 0 < θ := (le_max_left _ _).trans_lt hθ
  have hmul : d < l*θ := by
    have hh := (div_lt_iff₀ hlp).mp ((le_max_right 0 (d/l)).trans_lt hθ)
    linarith only [hh, mul_comm l θ]
  exact normalized_of_profile hl hp hmul (h θ hp hθ')

#print axioms normalized_theta
end
end QuarterBarrier.Manuscript.Averaged.V071
