import V13RankinUniform

/-! The positive divisor majorants depend on a pair of integers. The
    affine forms enter only through the incidence count. -/
namespace ESCAffineRankin
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

def pairMajorant (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ x ∈ S, if x.1 ∣ a ∧ x.2 ∣ b then g x.1 * h x.2 else 0

def RankinTerm.pairEval {T : ℕ} (r : RankinTerm T) (a b : ℕ) : ℝ :=
  r.scale * pairMajorant r.S r.g r.h a b

theorem pairMajorant_nonneg (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n) (a b : ℕ) :
    0 ≤ pairMajorant S g h a b := by
  unfold pairMajorant
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> first | exact mul_nonneg (hg _) (hh _) | exact le_rfl

theorem RankinTerm.pairEval_nonneg {T : ℕ} (r : RankinTerm T) (a b : ℕ) :
    0 ≤ r.pairEval a b :=
  mul_nonneg r.hscale (pairMajorant_nonneg r.S r.g r.h r.hg r.hh a b)

theorem pairMajorant_of_divisors (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ)
    (a b d e : ℕ) (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    (hd : d ∣ a) (he : e ∣ b) (hS : d.divisors ×ˢ e.divisors ⊆ S) :
    (∑ u ∈ d.divisors, g u) * (∑ v ∈ e.divisors, h v) ≤ pairMajorant S g h a b := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product' d.divisors e.divisors (fun i j => g i * h j)]
  unfold pairMajorant
  calc
    _ = ∑ x ∈ d.divisors ×ˢ e.divisors,
        if x.1 ∣ a ∧ x.2 ∣ b then g x.1*h x.2 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_product.mp hx
      rw [if_pos ⟨(Nat.dvd_of_mem_divisors hx'.1).trans hd,
        (Nat.dvd_of_mem_divisors hx'.2).trans he⟩]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun x _ _ => by
      split_ifs <;> first | exact mul_nonneg (hg _) (hh _) | exact le_rfl)

theorem pair_prefix_in_majorant (c : ℝ) (hc : 1 < c) (hc3 : c ≤ 3)
    (T a b d e : ℕ) (r z : ℝ) (hr : 0 ≤ r)
    (hd : d ∣ a) (he : e ∣ b) (hde : d*e ≤ T)
    (hs : ∀ p ∈ (d*e).primeFactors, (p:ℝ) ≤ z) :
    ((d*e:ℕ):ℝ)^r * (firstWeight c d*secondWeight e) ≤
      pairMajorant (smoothPairs T z) (coeff (firstWeight c) r) (coeff secondWeight r) a b := by
  let R := concreteTerm c hc hc3 T r z 1 hr (by norm_num)
  have h := pairMajorant_of_divisors R.S R.g R.h a b d e R.hg R.hh hd he
    (smoothPairs_divisor_rect hde hs)
  change (∑ u ∈ d.divisors, coeff (firstWeight c) r u) *
    (∑ v ∈ e.divisors, coeff secondWeight r v) ≤ _ at h
  rw [coeff_sum,coeff_sum] at h
  calc
    _ = ((d:ℝ)^r*firstWeight c d)*((e:ℝ)^r*secondWeight e) := by
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ _ := h

/-- Purely finite incidence condition, with no analytic hypothesis. -/
def SingleClass (F G : ℕ → ℕ) : Prop :=
  ∀ d e m n : ℕ, d ∣ F m → e ∣ G m → d ∣ F n → e ∣ G n →
    m ≡ n [MOD d*e]

def pairHits (F G : ℕ → ℕ) (T d e : ℕ) : Finset ℕ :=
  (Finset.range T).filter (fun m => d ∣ F m ∧ e ∣ G m)

theorem pairHits_card_le (F G : ℕ → ℕ) (hFG : SingleClass F G) (T d e : ℕ) :
    (pairHits F G T d e).card ≤ T/(d*e)+1 := by
  classical
  let q := d*e
  have hsub : (pairHits F G T d e).image (fun m => m/q) ⊆ Finset.range (T/q+1) := by
    intro a ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    have hmt := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmt))
  have hinj : Set.InjOn (fun m : ℕ => m/q) ↑(pairHits F G T d e) := by
    intro m hm n hn hdiv
    have hm' := (Finset.mem_filter.mp hm).2
    have hn' := (Finset.mem_filter.mp hn).2
    exact Nat.ext_div_modEq hdiv (hFG d e m n hm'.1 hm'.2 hn'.1 hn'.2)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

theorem pairHits_card_real (F G : ℕ → ℕ) (hFG : SingleClass F G) (T d e : ℕ)
    (hd : 0 < d) (he : 0 < e) (hde : d*e ≤ T) :
    ((pairHits F G T d e).card:ℝ) ≤ 2*(T:ℝ)/((d:ℝ)*(e:ℝ)) := by
  have hq : 0 < ((d*e:ℕ):ℝ) := by positivity
  have h₁ : ((T/(d*e):ℕ):ℝ) ≤ (T:ℝ)/((d*e:ℕ):ℝ) := by
    apply (le_div_iff₀ hq).2
    exact_mod_cast Nat.div_mul_le_self T (d*e)
  have h₂ : (1:ℝ) ≤ (T:ℝ)/((d*e:ℕ):ℝ) :=
    (le_div_iff₀ hq).2 (by simpa only [one_mul] using (show ((d*e:ℕ):ℝ) ≤ (T:ℝ) by exact_mod_cast hde))
  have h₃ : ((pairHits F G T d e).card:ℝ) ≤ ((T/(d*e):ℕ):ℝ)+1 := by
    exact_mod_cast pairHits_card_le F G hFG T d e
  rw [Nat.cast_mul] at h₁ h₂
  rw [mul_div_assoc]
  linarith

theorem pairMajorant_mean (F G : ℕ → ℕ) (hFG : SingleClass F G)
    (T : ℕ) (S : Finset (ℕ × ℕ)) (g h : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    (hS : ∀ a ∈ S, 0 < a.1 ∧ 0 < a.2 ∧ a.1*a.2 ≤ T) :
    (∑ m ∈ Finset.range T, pairMajorant S g h (F m) (G m)) ≤
      2*(T:ℝ)*harmonicMass S g h := by
  classical
  unfold pairMajorant harmonicMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hs := hS a ha
  have he : (∑ m ∈ Finset.range T,
      if a.1 ∣ F m ∧ a.2 ∣ G m then g a.1*h a.2 else 0) =
      ((pairHits F G T a.1 a.2).card:ℝ)*(g a.1*h a.2) := by
    rw [← Finset.sum_filter]
    simp [pairHits,nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ (2*(T:ℝ)/((a.1:ℝ)*(a.2:ℝ)))*(g a.1*h a.2) :=
      mul_le_mul_of_nonneg_right (pairHits_card_real F G hFG T a.1 a.2 hs.1 hs.2.1 hs.2.2)
        (mul_nonneg (hg _) (hh _))
    _ = _ := by ring

theorem RankinTerm.pairMean {T : ℕ} (r : RankinTerm T) (F G : ℕ → ℕ)
    (hFG : SingleClass F G) :
    (∑ m ∈ Finset.range T, r.pairEval (F m) (G m)) ≤ 2*(T:ℝ)*r.mass := by
  unfold RankinTerm.pairEval RankinTerm.mass
  rw [← Finset.mul_sum]
  calc
    _ ≤ r.scale*(2*(T:ℝ)*harmonicMass r.S r.g r.h) :=
      mul_le_mul_of_nonneg_left (pairMajorant_mean F G hFG T r.S r.g r.h r.hg r.hh r.hS) r.hscale
    _ = _ := by ring

theorem mean_of_pair_terms {T N : ℕ} (F G : ℕ → ℕ) (hFG : SingleClass F G)
    (f : ℕ → ℝ) (r : Fin N → RankinTerm T) (L : ℝ) (hL : 0 ≤ L)
    (hcover : ∀ m ∈ Finset.range T, f m ≤ ∑ j,(r j).pairEval (F m) (G m))
    (hmass : ∀ j : Fin N, (r j).mass ≤ L*(1/2:ℝ)^j.val) :
    (∑ m ∈ Finset.range T, f m) ≤ 4*(T:ℝ)*L := by
  classical
  have hgeo : (∑ j : Fin N,(1/2:ℝ)^j.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact geometric_half N
  calc
    _ ≤ ∑ m ∈ Finset.range T, ∑ j,(r j).pairEval (F m) (G m) := Finset.sum_le_sum hcover
    _ = ∑ j,∑ m ∈ Finset.range T,(r j).pairEval (F m) (G m) := Finset.sum_comm
    _ ≤ ∑ j,2*(T:ℝ)*(r j).mass := Finset.sum_le_sum (fun j _ => (r j).pairMean F G hFG)
    _ ≤ ∑ j,2*(T:ℝ)*(L*(1/2:ℝ)^j.val) := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hmass j) (by positivity))
    _ = 2*(T:ℝ)*L*(∑ j : Fin N,(1/2:ℝ)^j.val) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ 4*(T:ℝ)*L := by
      have h := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ 2*(T:ℝ)*L by positivity)
      linarith
end
end ESCAffineRankin
