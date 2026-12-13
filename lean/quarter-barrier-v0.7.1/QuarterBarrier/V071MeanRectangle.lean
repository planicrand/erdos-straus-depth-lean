import QuarterBarrier.V06Wave5Narrow
import QuarterBarrier.V06Wave5Harmonic

/-! v0.7.1: averaged reciprocal AP error in an arbitrary admissible rectangle.
This source is a new, not yet kernel-replayed patch. The analytic input is
explicitly named, not installed as an axiom. The previously checked narrow
family multiplicity lemma is used on a larger superset of the actual lattice.
The O(log² B) error is sufficient for normalized cubic limits; the stronger
printed o(1) discrepancy is not needed for the main consequences. -/

open Filter Finset Set QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveMass.V071
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

private abbrev I (B : ℕ) := Finset.Icc 1 B

def aWindow (k : Box) (B : ℕ) := (I B).filter fun a => k.x₀ ≤ logB a / logB B

def sWindow (k : Box) (B : ℕ) := (I B).filter fun s => logB s / logB B < k.v₁

/-- The new analytic target: simultaneous reciprocal-prime error, indexed by
n=a*t, capped by (2 log B)^2/n. No GRH. This is a proposition to prove from
maximal BV, not a theorem being asserted here. -/
def ReciprocalMeanInput : Prop :=
  ∀ l u d : ℝ, 1/2 ≤ l → l < u → u ≤ 1 → 0 < d → d < l/2 →
    ∀ᶠ B : ℕ in atTop, ∃ E : ℕ → ℝ,
      (∀ n, 0 ≤ E n) ∧ (∀ n, B < n → E n = 0) ∧
      (∀ n, E n ≤ (2*logB B)^2*(n:ℝ)⁻¹) ∧
      (2*logB B)^14 * (∑ n ∈ I B, E n) ≤ 1 ∧
      ∀ n r : ℕ, 0 < n → (n:ℝ) ≤ Real.exp (d*logB B) → r.Coprime (4*n) →
        |reciprocalAP B (4*n) r l u - Real.log (u/l) * ((4*n).totient:ℝ)⁻¹| ≤ E n

/-- Geometry needed for the existing shifted harmonic second moment. -/
theorem box_lcm_le (k : Box) (hk : k.valid) {B : ℕ} (hB : 2 ≤ B) :
    ∀ s ∈ sWindow k B, ∀ r ∈ sWindow k B, ∀ a ∈ aWindow k B, s.lcm r ≤ a := by
  intro s hs r hr a ha
  obtain ⟨hs',hslog⟩ := Finset.mem_filter.mp hs
  obtain ⟨hr',hrlog⟩ := Finset.mem_filter.mp hr
  obtain ⟨ha',halog⟩ := Finset.mem_filter.mp ha
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hs0 : 0 < s := (Finset.mem_Icc.mp hs').1
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr').1
  have ha0 : 0 < a := (Finset.mem_Icc.mp ha').1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hshort,_⟩ := hk
  have hx : 2*k.v₁ < k.x₀ := (lt_min_iff.mp hshort).1
  have hsum : logB s + logB r < logB a := by
    linarith [(div_lt_iff₀ hL).mp hslog, (div_lt_iff₀ hL).mp hrlog,
      (le_div_iff₀ hL).mp halog, mul_lt_mul_of_pos_right hx hL]
  have hsr : s*r ≤ a := by
    have he := Real.exp_lt_exp.mpr hsum
    rw [Real.exp_add] at he
    simp only [logB, Real.exp_log (by exact_mod_cast hs0 : 0 < (s:ℝ)),
      Real.exp_log (by exact_mod_cast hr0 : 0 < (r:ℝ)), Real.exp_log (by exact_mod_cast ha0 : 0 < (a:ℝ))] at he
    exact_mod_cast he.le
  exact (Nat.le_of_dvd (Nat.mul_pos hs0 hr0)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans hsr

/-- Compatibility second moment on the enlarged product of windows, uniform
in the exterior residue. The exact compatible count is bounded by this. -/
theorem box_second_moment (k : Box) (hk : k.valid) {B : ℕ} (hB : 2 ≤ B) (z : ℕ) :
    (∑ t ∈ I B, ∑ a ∈ aWindow k B,
      Averaged.count (sWindow k B) (z*t+a)^2 * ((a*t:ℕ):ℝ)⁻¹) ≤ (harmonic B:ℝ)^5 := by
  have hH : 0 ≤ (harmonic B:ℝ) := by rw [harmonic_eq_sum_Icc_real]; positivity
  calc
    _ ≤ ∑ t ∈ I B, (harmonic B:ℝ)^4*(t:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro t _
      have hd := Averaged.shifted_second (x:=z*t) (B:=B) (A:=aWindow k B) (S:=sWindow k B)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun s hs r hr a ha _ => box_lcm_le k hk hB s hs r hr a ha)
      simpa only [Finset.sum_mul,Nat.cast_mul,mul_inv,mul_assoc] using
        mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) t))
    _ = _ := by rw [← Finset.mul_sum, ← harmonic_eq_sum_Icc_real, ← pow_succ]

/-- Direct specialization of the old, general two-multiplicity proof. -/
theorem box_lattice_error (k : Box) (hk : k.valid) {B : ℕ} (hB : 2 ≤ B)
    {E : ℕ → ℝ} {T : ℝ} (he : ∀ n, 0 ≤ E n) (hs : ∀ n, B < n → E n = 0)
    (hcap : ∀ n, E n ≤ T^2*(n:ℝ)⁻¹)
    (hsmall : T^14 * (∑ n ∈ I B, E n) ≤ 1) (hT : 1 ≤ T)
    (hH : (harmonic B:ℝ) ≤ T) (z : ℕ) :
    (∑ v ∈ lattice k B z, E (v.1*v.2.1)) ≤ 3*T^2 := by
  let A := aWindow k B
  let S := sWindow k B
  let f := fun (v : Triple) => (if v.2.2 ∣ z*v.2.1+v.1 then (1:ℝ) else 0)*E (v.1*v.2.1)
  apply le_trans _ (Averaged.two_multiplicities (B:=B) (A:=A) (S:=S)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (box_lcm_le k hk hB)
    he hs hcap hsmall hT hH z)
  calc
    _ = ∑ v ∈ lattice k B z, f v := by
      apply Finset.sum_congr rfl
      intro v hv
      have hd := (Finset.mem_filter.mp hv).2.2.2.1
      simp only [f,hd, ↓reduceIte,one_mul]
    _ ≤ ∑ v ∈ A ×ˢ (I B ×ˢ S), f v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · rintro ⟨a,t,s⟩ hv
        obtain ⟨hbox,ho,hcop,hd,hx,hw,hv'⟩ := Finset.mem_filter.mp hv
        have hmem : a ∈ I B ∧ t ∈ I B ∧ s ∈ I B := by
          simpa only [witnessBox,Finset.mem_product] using hbox
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1,hx.1⟩,
          Finset.mem_product.mpr ⟨hmem.2.1,Finset.mem_filter.mpr ⟨hmem.2.2,hv'.2⟩⟩⟩
      · intro v _ _
        exact mul_nonneg (by split <;> norm_num) (he _)
    _ = _ := by
      rw [Finset.sum_comm (s:=I B) (t:=A)]
      simp only [Finset.sum_product, f, Averaged.count, Finset.sum_mul]

/-- Transfer the averaged prime estimate to the actual rectangle count. -/
theorem rectangle_error (hap : ReciprocalMeanInput) {K : Finset Box}
    (hv : validUnion K) {k : Box} (hk : k ∈ K) (l u : ℝ) :
    ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
      |rectangle k B z l u - logSpan (max l k.u₀) (min u k.u₁) *
        (∑ v ∈ lattice k B z, harmonicTerm v)| ≤ 12*(logB B)^2 := by
  let l' := max l k.u₀
  let u' := min u k.u₁
  obtain ⟨hu0,hu01,hu1,hx0,hx1,hw0,hw1,hv0,hv1,hcross,hshort,hend⟩ := hv.1 k hk
  have hl : 1/2 ≤ l' := hu0.le.trans (le_max_right _ _)
  have hu : u' ≤ 1 := (min_le_right _ _).trans hu1.le
  have hd : k.x₁+k.w₁ < l'/2 := hcross.trans_le (by dsimp [l']; gcongr; exact le_max_right _ _)
  have hdp : 0 < k.x₁+k.w₁ := by linarith
  by_cases h : l' < u'
  · have hlog : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hap l' u' _ hl h hu hdp hd, eventually_ge_atTop (2:ℕ),
      hlog.eventually_ge_atTop 1] with B hAP hB hL z hz
    obtain ⟨E,he,hs,hcap,hsmall,hpoint⟩ := hAP
    have hT : 1 ≤ 2*logB B := by linarith
    have hH : (harmonic B:ℝ) ≤ 2*logB B := (harmonic_le_one_add_log B).trans (by change 1+logB B ≤ _; linarith)
    have hbound := box_lattice_error k (hv.1 k hk) hB he hs hcap hsmall hT hH z
    have hterm (v : Triple) (hm : v ∈ lattice k B z) :
        |progression B l' u' v - logSpan l' u' * harmonicTerm v| ≤ E (v.1*v.2.1) := by
      rcases v with ⟨a,t,s⟩
      obtain ⟨r,hm0,hm1,hr,hEq⟩ := lattice_ap hv hk hB hz hm l' u'
      have hn : 0 < a*t := by rw [mul_assoc] at hm0; omega
      have hn' : ((a*t:ℕ):ℝ) ≤ Real.exp ((k.x₁+k.w₁)*logB B) := by
        push_cast at hm1 ⊢
        nlinarith only [hm1]
      rw [hEq, logSpan, if_pos h, harmonicTerm]
      simpa only [mul_assoc] using hpoint (a*t) r hn hn' (by simpa only [mul_assoc] using hr)
    change |(∑ v ∈ lattice k B z, progression B l' u' v) -
      logSpan l' u' * (∑ v ∈ lattice k B z, harmonicTerm v)| ≤ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans
      (hbound.trans_eq (by ring)))
  · exact Filter.Eventually.of_forall fun B z _ => by
      simp [rectangle, progression, logSpan, l',u',h, Set.Ico_eq_empty_of_le (not_lt.mp h)] <;> positivity

private lemma box_small_coprime {K : Finset Box} {k : Box} {B z s : ℕ}
    (hv : validUnion K) (hk : k ∈ K) (hB : 2 ≤ B)
    (hz : z.Coprime (boxOutside K B)) (hs : 1 ≤ s) (hsB : s ≤ B)
    (h : logB s/logB B < k.v₁) : z.Coprime s := by
  apply hz.coprime_dvd_right
  apply BoxCRT.small_dvd_outside hs hsB
  intro p hp
  obtain ⟨_,hp',k',hk',hp''⟩ := Finset.mem_filter.mp hp
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  obtain ⟨hu₀,hu₁,_,_,_,_,_,_,_,_,_,huv⟩ := hv.1 k hk
  have hlog : logB s < logB p :=
    (div_lt_div_iff_of_pos_right hL).mp
      (h.trans ((show k.v₁ < k'.u₀ by linarith [(hv.1 k' hk').1]).trans_le hp''.1))
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hs : 0 < (s:ℝ))
    (by exact_mod_cast hp'.pos : 0 < (p:ℝ))).mp hlog

/-- Normalized cubic rectangle convergence. The only new unclosed input
is ReciprocalMeanInput. The prime-free harmonic calculation is reused. -/
theorem rectangle_limit_of_mean (hap : ReciprocalMeanInput) {K : Finset Box}
    (hv : validUnion K) {k : Box} (hk : k ∈ K) (l u : ℝ) :
    WeightedMass.UniformFiberLimit K (fun B z => rectangle k B z l u / (logB B)^3)
      (logSpan (max l k.u₀) (min u k.u₁) * coeff k) := by
  intro ε hε
  let c := logSpan (max l k.u₀) (min u k.u₁)
  let δ := ε / (2*(|c|+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog : Tendsto logB atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [rectangle_error hap hv hk l u,
    Harmonic.Sieve.harmonic_input k (hv.1 k hk) δ hδ,
    hlog.eventually_ge_atTop (max 1 (24/ε)), eventually_ge_atTop (2:ℕ)] with B he hh hL hB
  intro z hz
  have hc := hh z (fun s hs hsB h => box_small_coprime hv hk hB hz hs hsB h)
  have hp : 0 < logB B := by linarith [le_max_left (1:ℝ) (24/ε)]
  have he' : |rectangle k B z l u / (logB B)^3 - c * harmonicMass k B z| ≤ ε/2 := by
    unfold harmonicMass
    dsimp [c]
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (pow_pos hp 3)]
    apply (div_le_div_of_nonneg_right (he z hz) (by positivity)).trans
    have hh' : 24/ε ≤ logB B := (le_max_right _ _).trans hL
    have hmul := (div_le_iff₀ hε).mp hh'
    apply (div_le_iff₀ (pow_pos hp 3)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hmul (sq_nonneg (logB B))]
  refine (abs_sub_le _ (c * harmonicMass k B z) _).trans (add_le_add he'
    (show |c * harmonicMass k B z - c * coeff k| ≤ |c| * δ from ?_) |>.trans ?_)
  · rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · have hd : δ * (2*(|c|+1)) = ε := div_mul_cancel₀ _ (by positivity)
    have hhδ := mul_nonneg hδ.le (abs_nonneg c)
    nlinarith only [hd, hδ.le, hhδ]

private lemma sum_limit_mean {K J : Finset Box} {g : Box → ℕ → ℕ → ℝ} {r : Box → ℝ}
    (h : ∀ j ∈ J, WeightedMass.UniformFiberLimit K (g j) (r j)) :
    WeightedMass.UniformFiberLimit K (fun B z => ∑ j ∈ J, g j B z) (∑ j ∈ J, r j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro ε hε
    exact .of_forall fun _ _ _ => by simpa using hε.le
  | @insert j J hj ih =>
    intro ε hε
    filter_upwards [h j (Finset.mem_insert_self _ _) (ε/2) (by positivity),
      ih (fun a ha => h a (Finset.mem_insert_of_mem ha)) (ε/2) (by positivity)] with B hx hy
    intro z hz
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hx z hz) (hy z hz)).trans (by linarith))

theorem box_interval_mass_of_mean (hap : ReciprocalMeanInput) {K : Finset Box}
    (hv : validUnion K) : WeightedMass.RectangleMass K (target K) := by
  intro l u hl _ hu
  rw [target_slice hv hl hu]
  have h := sum_limit_mean (K := K) (J := K)
    (g := fun k B z => rectangle k B z l u / (logB B)^3)
    (r := fun k => logSpan (max l k.u₀) (min u k.u₁) * coeff k)
    (fun _ hk => rectangle_limit_of_mean hap hv hk l u)
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop (2:ℕ)] with B h' hB
  intro z hz
  rw [slice_count hv hB, Finset.sum_div]
  exact h' z hz


#print axioms box_lcm_le
#print axioms box_second_moment
#print axioms box_lattice_error
#print axioms rectangle_error
#print axioms rectangle_limit_of_mean
#print axioms box_interval_mass_of_mean

end
end QuarterBarrier.PaperV06.WaveMass.V071
