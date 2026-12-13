import QuarterBarrier.V06WeightedMass
import QuarterBarrier.Manuscript.NarrowProof
import QuarterBarrier.V06BoxCRT
import QuarterBarrier.Manuscript.NarrowAnalyticClosure

/-! v0.6 independent box count. Rectangles are labelled throughout: in particular
the collision argument compares witnesses from different rectangles. -/

open Filter Set MeasureTheory QuarterBarrier.Manuscript
namespace QuarterBarrier.PaperV06.WaveMass
noncomputable section
attribute [local instance] Classical.propDecidable

variable {K : Finset Box} {B q a t s z : ℕ} {k : Box}

private lemma loglt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : logB n < logB m) : n < m := by
  exact_mod_cast (Real.log_lt_log_iff (by positivity : 0 < (n:ℝ))
    (by positivity : 0 < (m:ℝ))).mp h

private lemma logmul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    logB (n*m) = logB n + logB m := by
  rw [logB, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rfl

private lemma geom (hv : k.valid) (hB : 2 ≤ B) (hp : q.Prime)
    (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (h : inBox k B q a t s) :
    2 * logB a < logB q ∧ 2 * logB t < logB q ∧ s < 4*a*t ∧ q*s ≤ B := by
  obtain ⟨_,_,_,hx,hx',hw,hw',_,_,hcross,hshort,hend⟩ := hv
  obtain ⟨⟨hu,hu'⟩,⟨hl,hl'⟩,⟨hr,hr'⟩,⟨_,hs'⟩⟩ := h
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hq := (le_div_iff₀ hL).mp hu
  have hq' := (div_lt_iff₀ hL).mp hu'
  have hsa : logB s < logB a := by
    have h₁ := lt_min_iff.mp hshort
    exact (div_lt_div_iff_of_pos_right hL).mp (show logB s / logB B < logB a / logB B by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · linarith [(div_lt_iff₀ hL).mp hl', mul_lt_mul_of_pos_right
      (show 2*k.x₁ < k.u₀ by linarith) hL]
  · linarith [(div_lt_iff₀ hL).mp hr', mul_lt_mul_of_pos_right
      (show 2*k.w₁ < k.u₀ by linarith) hL]
  · exact (loglt hs ha hsa).trans_le (by nlinarith [Nat.mul_le_mul_left a ht])
  · apply Nat.le_of_lt
    apply loglt (Nat.mul_pos hp.pos hs) (by omega)
    rw [logmul hp.pos hs]
    linarith [(div_lt_iff₀ hL).mp hs', mul_lt_mul_of_pos_right hend hL]

private lemma cross {a' : ℕ} (hp : q.Prime) (ha : 0 < a) (ha' : 0 < a')
    (h : 2 * logB a < logB q) (h' : 2 * logB a' < logB q) : a*a' < q := by
  apply loglt (Nat.mul_pos ha ha') hp.pos
  rw [logmul ha ha']
  linarith

private lemma short (hp : q.Prime) (ha : 0 < a) (h : 2 * logB a < logB q) : a < q :=
  loglt ha hp.pos (by linarith [show 0 ≤ logB a from Real.log_nonneg (by exact_mod_cast ha)])

abbrev Triple := ℕ × ℕ × ℕ

def compatible (k : Box) (B z : ℕ) (v : Triple) : Prop :=
  Odd v.2.2 ∧ v.1.Coprime v.2.1 ∧ v.2.2 ∣ z*v.2.1+v.1 ∧
  logB v.1/logB B ∈ Ico k.x₀ k.x₁ ∧ logB v.2.1/logB B ∈ Ico k.w₀ k.w₁ ∧
  logB v.2.2/logB B ∈ Ico k.v₀ k.v₁

def rows (K : Finset Box) (B q z : ℕ) : Finset (Box × Triple) :=
  (K ×ˢ witnessBox B).filter fun p =>
    compatible p.1 B z p.2 ∧ logB q/logB B ∈ Ico p.1.u₀ p.1.u₁ ∧
    4*p.2.1*p.2.2.1 ∣ q*p.2.2.2+1

def residues (K : Finset Box) (B q z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q-1)).filter fun r =>
    ∃ a t s : ℕ, boxTriple K B q s a t ∧ s ∣ z*t+a ∧ q ∣ r*t+a

private lemma row_iff (hv : validUnion K) (hB : 2 ≤ B) (hp : q.Prime) :
    (k,a,t,s) ∈ rows K B q z ↔
    k ∈ K ∧ boxTriple K B q s a t ∧ inBox k B q a t s ∧ s ∣ z*t+a := by
  constructor
  · intro h
    obtain ⟨hmem,⟨ho,hc,hd,hx,hw,hv'⟩,hu,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨hk,hvB⟩ := Finset.mem_product.mp hmem
    obtain ⟨⟨ha,_⟩,⟨ht,_⟩,hs,_⟩ : (1 ≤ a ∧ a ≤ B) ∧ (1 ≤ t ∧ t ≤ B) ∧ 1 ≤ s ∧ s ≤ B := by
      simpa [witnessBox] using hvB
    have hi : inBox k B q a t s := ⟨hu,hx,hw,hv'⟩
    have hle := (geom (hv.1 k hk) hB hp ha ht hs hi).2.2.2
    obtain ⟨b,hb⟩ := (show 4*a*t ∣ q*s+1 from hm)
    have hbp : 0 < b := Nat.pos_of_ne_zero fun he => by simp [he] at hb
    exact ⟨hk,⟨hp,hs,ho,ha,ht,hc,hle,⟨k,hk,hi⟩,b,hbp,by rw [hb]; ring⟩,hi,hd⟩
  · rintro ⟨hk,⟨_,hs,ho,ha,ht,hc,hle,_,b,_,hb⟩,hi,hd⟩
    obtain ⟨hx,hw,_,_⟩ := geom (hv.1 k hk) hB hp ha ht hs hi
    have hq : q ≤ B := (Nat.le_mul_of_pos_right q hs).trans hle
    have hwit : (a,t,s) ∈ witnessBox B := by
      simp only [witnessBox, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨ha,(short hp ha hx).le.trans hq⟩,⟨ht,(short hp ht hw).le.trans hq⟩,
        hs,(Nat.le_mul_of_pos_left s hp.pos).trans hle⟩
    have hm : 4*a*t ∣ q*s+1 := ⟨b, by rw [hb]; ring⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk,hwit⟩,
      ⟨ho,hc,hd,hi.2.1,hi.2.2.1,hi.2.2.2⟩,hi.1,hm⟩

/-- Exact injectivity across all rectangles, with no condition on the exterior z. -/
theorem rows_card (hv : validUnion K) (hB : 2 ≤ B) (hp : q.Prime) :
    (residues K B q z).card = (rows K B q z).card := by
  classical
  have rowRes (v : ↥(rows K B q z)) : ∃ r : ℕ,
      r ∈ residues K B q z ∧ q ∣ r*v.val.2.2.1+v.val.2.1 := by
    rcases v with ⟨⟨k,a,t,s⟩,hv'⟩
    obtain ⟨hk,hh,hi,hd⟩ := (row_iff hv hB hp).mp hv'
    have ha := hh.2.2.2.1
    have ht := hh.2.2.2.2.1
    obtain ⟨hx,hw,_⟩ := geom (hv.1 k hk) hB hp ha ht hh.2.1 hi
    obtain ⟨r,hr,hr',hrd⟩ := residue_exists_of_pair hp ha (short hp ha hx) ht (short hp ht hw)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr,hr'⟩,a,t,s,hh,hd,hrd⟩,hrd⟩
  choose r hr hd using rowRes
  let E : ↥(rows K B q z) → ↥(residues K B q z) := fun v => ⟨r v,hr v⟩
  have hbij : Function.Bijective E := by
    constructor
    · rintro ⟨⟨k,a,t,s⟩,h⟩ ⟨⟨k',a',t',s'⟩,h'⟩ he
      obtain ⟨hk,hh,hi,_⟩ := (row_iff hv hB hp).mp h
      obtain ⟨hk',hh',hi',_⟩ := (row_iff hv hB hp).mp h'
      obtain ⟨_,hs,_,ha,ht,hc,_⟩ := hh
      obtain ⟨_,hs',_,ha',ht',hc',_⟩ := hh'
      obtain ⟨hx,hw,hv₁,_⟩ := geom (hv.1 k hk) hB hp ha ht hs hi
      obtain ⟨hx',hw',hv₂,_⟩ := geom (hv.1 k' hk') hB hp ha' ht' hs' hi'
      have hr' : r ⟨_,h⟩ = r ⟨_,h'⟩ := congrArg Subtype.val he
      have hg : q ∣ r ⟨_,h⟩*t+a := hd ⟨_,h⟩
      have hg' : q ∣ r ⟨_,h⟩*t'+a' := hr'.symm ▸ (show q ∣ r ⟨_,h'⟩*t'+a' from hd ⟨_,h'⟩)
      obtain ⟨rfl,rfl⟩ := determinant_from_residue hp ha ha' hc hc'
        (cross hp ha ht' hx hw') (cross hp ha' ht hx' hw) hg hg'
      have hss : s = s' := narrow_s_unique hp hv₁ hv₂ (Finset.mem_filter.mp h).2.2.2
        (Finset.mem_filter.mp h').2.2.2
      subst s'
      have hkk : k = k' := by
        by_contra hn
        exact Set.disjoint_left.mp (hv.2 k hk k' hk' hn) hi hi'
      subst k'
      rfl
    · intro x
      obtain ⟨hx,a,t,s,hh,hzs,hqX⟩ := Finset.mem_filter.mp x.property
      obtain ⟨k,hk,hi⟩ := hh.2.2.2.2.2.2.2.1
      let v : ↥(rows K B q z) := ⟨(k,a,t,s),(row_iff hv hB hp).mpr ⟨hk,hh,hi,hzs⟩⟩
      refine ⟨v, Subtype.ext ?_⟩
      change r v = x.val
      have hqp := hp.pos
      have hx' := (Finset.mem_Icc.mp hx).2
      have hvr := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hr v)).1).2
      have ht := hh.2.2.2.2.1
      have hw := (geom (hv.1 k hk) hB hp hh.2.2.2.1 ht hh.2.1 hi).2.1
      exact narrow_residue_unique hp (by omega) (by omega) ht (short hp ht hw) (hd v) hqX
  simpa using (Fintype.card_congr (Equiv.ofBijective E hbij)).symm


/-- Reciprocal sum over the actual prime progression for one triple.
No exterior coordinate, unions or forbidden residues occur here. -/
def progression (B : ℕ) (l u : ℝ) (v : Triple) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 B).filter (fun q => q.Prime ∧ logB q/logB B ∈ Ico l u ∧
    4*v.1*v.2.1 ∣ q*v.2.2+1), ((q-1 : ℕ) : ℝ)⁻¹

def lattice (k : Box) (B z : ℕ) := (witnessBox B).filter (compatible k B z)

def rectangle (k : Box) (B z : ℕ) (l u : ℝ) :=
  ∑ v ∈ lattice k B z, progression B (max l k.u₀) (min u k.u₁) v

private lemma prime_subsum {v : Triple} (hk : k ∈ K) (l u : ℝ) :
    (∑ q ∈ (boxSelected K B).filter (fun q => logB q/logB B ∈ Ico l u),
      if compatible k B z v ∧ logB q/logB B ∈ Ico k.u₀ k.u₁ ∧
        4*v.1*v.2.1 ∣ q*v.2.2+1 then ((q-1 : ℕ) : ℝ)⁻¹ else 0) =
      if compatible k B z v then progression B (max l k.u₀) (min u k.u₁) v else 0 := by
  by_cases hc : compatible k B z v
  · rw [ite_eq_left hc, ← Finset.sum_filter, progression]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [boxSelected, Finset.mem_filter, Set.mem_Ico, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨⟨hB,hp,_⟩,hl,hu⟩,_,⟨hl',hu'⟩,hd⟩
      exact ⟨hB,hp,⟨⟨hl,hl'⟩,hu,hu'⟩,hd⟩
    · rintro ⟨hB,hp,⟨⟨hl,hl'⟩,hu,hu'⟩,hd⟩
      exact ⟨⟨⟨hB,hp,k,hk,hl',hu'⟩,hl,hu⟩,hc,⟨hl',hu'⟩,hd⟩
  · simp [hc]

/-- The entire unweighted slice, including possible empty intersections, is
exactly a sum of single-rectangle reciprocal-prime sums. -/
theorem slice_count (hv : validUnion K) (hB : 2 ≤ B) (z : ℕ) (l u : ℝ) :
    WeightedMass.sliced K B z l u (fun _ => 1) =
      (∑ k ∈ K, rectangle k B z l u) / (logB B)^3 := by
  unfold WeightedMass.sliced
  simp only [mul_one, ← Finset.sum_div]
  congr 1
  let Q := (boxSelected K B).filter fun q => logB q/logB B ∈ Ico l u
  let f (q : ℕ) (p : Box × Triple) := if compatible p.1 B z p.2 ∧
      logB q/logB B ∈ Ico p.1.u₀ p.1.u₁ ∧ 4*p.2.1*p.2.2.1 ∣ q*p.2.2.2+1 then
      ((q-1 : ℕ) : ℝ)⁻¹ else 0
  have he (q) (hq : q ∈ Q) : boxLocalProb K B q z = ∑ p ∈ K ×ˢ witnessBox B, f q p := by
    have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    unfold f
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((residues K B q z).card : ℝ) / ((q-1 : ℕ) : ℝ) =
      ((rows K B q z).card : ℝ) * _
    rw [rows_card hv hB hp, div_eq_mul_inv]
  rw [Finset.sum_congr rfl he, Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [rectangle, lattice, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => prime_subsum hk l u


def reciprocalAP (B m r : ℕ) (l u : ℝ) :=
  ∑ q ∈ (Finset.Icc 2 B).filter (fun q => q.Prime ∧ logB q/logB B ∈ Ico l u ∧
    q ≡ r [MOD m]), ((q-1 : ℕ) : ℝ)⁻¹

/-- A single reduced arithmetic progression. No geometric or lattice variables. -/
def ReciprocalAPInput : Prop :=
  ∀ l u d : ℝ, 1/2 ≤ l → l < u → u ≤ 1 → 0 < d → d < l/2 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ m r : ℕ,
      0 < m → (m : ℝ) ≤ 4 * Real.exp (d*logB B) → r.Coprime m →
      |reciprocalAP B m r l u - Real.log (u/l) * (m.totient : ℝ)⁻¹| ≤
        ε * (m.totient : ℝ)⁻¹

def harmonicTerm (v : Triple) : ℝ := ((4*v.1*v.2.1).totient : ℝ)⁻¹

def harmonicMass (k : Box) (B z : ℕ) : ℝ :=
  (∑ v ∈ lattice k B z, harmonicTerm v) / (logB B)^3

def coeff (k : Box) := 3*(k.x₁-k.x₀)*(k.w₁-k.w₀)*(k.v₁-k.v₀)/(14*zetaThree)

/-- A primitive harmonic sum (without primes, without forbidden local residues,
without exterior fibers, and independent of the u-slice). -/
def HarmonicInput : Prop :=
  ∀ k : Box, k.valid → ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ z : ℕ,
    (∀ s : ℕ, 1 ≤ s → s ≤ B → logB s/logB B < k.v₁ → z.Coprime s) →
    |harmonicMass k B z - coeff k| ≤ ε

private lemma small_coprime (hv : validUnion K) (hk : k ∈ K) (hB : 2 ≤ B)
    (hz : z.Coprime (boxOutside K B)) (hs : 1 ≤ s) (hsB : s ≤ B)
    (h : logB s/logB B < k.v₁) : z.Coprime s := by
  apply hz.coprime_dvd_right
  apply BoxCRT.small_dvd_outside hs hsB
  intro p hp
  obtain ⟨_,hp',k',hk',hp''⟩ := Finset.mem_filter.mp hp
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  obtain ⟨hu₀,hu₁,_,_,_,_,_,_,_,_,_,huv⟩ := hv.1 k hk
  apply loglt hs hp'.pos
  apply (div_lt_div_iff_of_pos_right hL).mp
  exact h.trans ((show k.v₁ < k'.u₀ by linarith [(hv.1 k' hk').1]).trans_le hp''.1)

theorem lattice_ap (hv : validUnion K) (hk : k ∈ K) (hB : 2 ≤ B)
    (hz : z.Coprime (boxOutside K B)) (h : (a,t,s) ∈ lattice k B z) (l u : ℝ) :
    ∃ r : ℕ, 0 < 4*a*t ∧ ((4*a*t : ℕ):ℝ) ≤ 4 * Real.exp ((k.x₁+k.w₁)*logB B) ∧
      r.Coprime (4*a*t) ∧ progression B l u (a,t,s) = reciprocalAP B (4*a*t) r l u := by
  obtain ⟨hbox,ho,hat,hc,hx,hw,hv'⟩ := Finset.mem_filter.mp h
  obtain ⟨⟨ha,_⟩,⟨ht,_⟩,hs,hsB⟩ : (1 ≤ a ∧ a ≤ B) ∧ (1 ≤ t ∧ t ≤ B) ∧ 1 ≤ s ∧ s ≤ B := by
    simpa [witnessBox] using hbox
  have hs' := small_coprime hv hk hB hz hs hsB hv'.2
  obtain ⟨ha',ht'⟩ := primitive_lattice_coprime hs' hat hc
  have h4 : s.Coprime 4 := by
    rw [show 4 = (2:ℕ)^2 by norm_num]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm).pow_right _
  have hsm := (h4.mul_right ha'.symm).mul_right ht'.symm
  have hm : 0 < 4*a*t := by positivity
  refine ⟨narrowAPResidue hsm, hm, ?_, narrowAPResidue_coprime hsm, ?_⟩
  · have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hh : logB a + logB t < (k.x₁+k.w₁)*logB B := by
      rw [add_mul]
      exact add_lt_add ((div_lt_iff₀ hL).mp hx.2) ((div_lt_iff₀ hL).mp hw.2)
    have he := Real.exp_lt_exp.mpr hh
    rw [Real.exp_add, logB, logB, Real.exp_log (by positivity : 0 < (a:ℝ)),
      Real.exp_log (by positivity : 0 < (t:ℝ))] at he
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he.le (by norm_num)
  · simp only [progression, reciprocalAP, div_mul_add_one_iff_narrowAP hm hsm]

def logSpan (l u : ℝ) := if l < u then Real.log (u/l) else 0

/-- Relative error is summed against the harmonic weight, not against the
cardinality of all triples. Empty and touching intervals are handled exactly. -/
theorem rectangle_bound (hap : ReciprocalAPInput) (hv : validUnion K) (hk : k ∈ K)
    (l u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
      |rectangle k B z l u / (logB B)^3 -
        logSpan (max l k.u₀) (min u k.u₁) * harmonicMass k B z| ≤ ε * harmonicMass k B z := by
  let L := max l k.u₀
  let U := min u k.u₁
  obtain ⟨hu,_,hu',hx,hx',hw,hw',_,_,hm,_⟩ := hv.1 k hk
  have h₁ : (1:ℝ)/2 ≤ L := hu.le.trans (le_max_right _ _)
  have h₂ : U ≤ 1 := (min_le_right _ _).trans hu'.le
  have he : ∀ᶠ B in atTop, ∀ z : ℕ, z.Coprime (boxOutside K B) →
      ∀ v ∈ lattice k B z, |progression B L U v - logSpan L U * harmonicTerm v| ≤
        ε * harmonicTerm v := by
    by_cases h : L < U
    · have hd : k.x₁+k.w₁ < L/2 := hm.trans_le (by gcongr; exact le_max_right _ _)
      filter_upwards [hap L U _ h₁ h h₂ (by linarith : 0 < k.x₁ + k.w₁) hd ε hε,
        eventually_ge_atTop (2:ℕ)] with B hA hB
      rintro z hz ⟨a,t,s⟩ hlat
      obtain ⟨r,hm',hle,hr,he⟩ := lattice_ap hv hk hB hz hlat L U
      rw [he, logSpan, ite_eq_left h]
      exact hA _ r hm' hle hr
    · refine .of_forall fun B z _ v _ => ?_

      simp [progression,logSpan,h]
      exact mul_nonneg hε.le (by unfold harmonicTerm; positivity)
  filter_upwards [he, eventually_ge_atTop (2:ℕ)] with B h hB
  intro z hz
  have hL : 0 < logB B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hL' : 0 < (logB B)^3 := by positivity
  unfold rectangle harmonicMass
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hL',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h z hz))) hL'.le

#print axioms rectangle_bound


theorem rectangle_limit (hap : ReciprocalAPInput) (hh : HarmonicInput)
    (hv : validUnion K) (hk : k ∈ K) (l u : ℝ) :
    WeightedMass.UniformFiberLimit K (fun B z => rectangle k B z l u / (logB B)^3)
      (logSpan (max l k.u₀) (min u k.u₁) * coeff k) := by
  intro ε hε
  let c := logSpan (max l k.u₀) (min u k.u₁)
  let δ := ε / (|c| + |coeff k| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [rectangle_bound hap hv hk l u hδ, hh k (hv.1 _ hk) δ hδ,
    hh k (hv.1 _ hk) 1 one_pos, eventually_ge_atTop (2:ℕ)] with B hR hH h1 hB
  intro z hz
  have hc := hH z (fun _ => small_coprime hv hk hB hz)
  have hle : harmonicMass k B z ≤ |coeff k| + 1 := by
    linarith [(abs_le.mp (h1 z (fun _ => small_coprime hv hk hB hz))).2, le_abs_self (coeff k)]
  refine (abs_sub_le _ (c*harmonicMass k B z) _).trans (add_le_add
    ((hR z hz).trans (mul_le_mul_of_nonneg_left hle hδ.le))
      (show |c * harmonicMass k B z - c * coeff k| ≤ |c| * δ from ?_) |>.trans ?_)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · have he : δ * (|c| + |coeff k| + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith

private lemma sum_limit {J : Finset Box} {g : Box → ℕ → ℕ → ℝ} {r : Box → ℝ}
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

def target (K : Finset Box) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ico (1/2 : ℝ) 1)).withDensity (fun u =>
    ENNReal.ofReal ((∑ b ∈ K, if u ∈ Ico b.u₀ b.u₁ then coeff b else 0) / u))

private lemma coeff_nonneg (hv : k.valid) : 0 ≤ coeff k := by
  have hz : 0 ≤ zetaThree := by
    have h : riemannZeta 3 = ((∑' n : ℕ, 1 / (n:ℝ)^3 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_tsum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
        Complex.ofReal_natCast, Nat.cast_ofNat] using zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)
    rw [zetaThree,h,Complex.ofReal_re]
    exact tsum_nonneg fun n => by positivity
  obtain ⟨_,_,_,_,hx,_,hw,_,hs,_⟩ := hv
  unfold coeff
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.le))
    (sub_nonneg.mpr hw.le)) (sub_nonneg.mpr hs.le)) (by positivity)

theorem target_slice (hv : validUnion K) {l u : ℝ} (hl : 1/2 ≤ l) (hu : u ≤ 1) :
    (target K).real (Ico l u) =
      ∑ k ∈ K, logSpan (max l k.u₀) (min u k.u₁) * coeff k := by
  let S := Ico l u
  let f := fun (b : Box) => (Ico b.u₀ b.u₁).indicator (fun x => coeff b * x⁻¹)
  have hi (b) (hb : b ∈ K) : Integrable (f b) (volume.restrict S) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    have hp := (hv.1 b hb).1
    have hc : ContinuousOn (fun x : ℝ => coeff b * x⁻¹) (Icc b.u₀ b.u₁) := by
      apply continuousOn_const.mul
      apply continuousOn_id.inv₀
      intro x hx
      change x ≠ 0
      linarith [hx.1]
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hf : (fun x => ENNReal.ofReal ((∑ b ∈ K, if x ∈ Ico b.u₀ b.u₁ then
      coeff b else 0) / x)) = (fun x => ENNReal.ofReal (∑ b ∈ K, f b x)) := by
    funext x
    rw [Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    simp only [f, indicator, div_eq_mul_inv]
    split <;> simp
  have hn : 0 ≤ᵐ[volume.restrict S] (fun x => ∑ b ∈ K, f b x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (show MeasurableSet S from measurableSet_Ico)] with x hx
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hl.trans hx.1)
    apply Finset.sum_nonneg
    intro b hb
    simp only [f, indicator]
    split
    · exact mul_nonneg (coeff_nonneg (hv.1 _ hb)) (inv_nonneg.mpr hx'.le)
    · exact le_rfl
  rw [target, hf, Measure.real, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, inter_eq_self_of_subset_left (Ico_subset_Ico hl hu)]
  rw [← integral_eq_lintegral_of_nonneg_ae hn (integrable_finsetSum K hi).aestronglyMeasurable,
    integral_finsetSum K hi]
  apply Finset.sum_congr rfl
  intro b hb
  have hp : 0 < max l b.u₀ := lt_of_lt_of_le (by linarith : 0 < l) (le_max_left _ _)
  unfold f S
  rw [setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico,
      integral_const_mul,logSpan]
  split
  · rename_i h
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le,
      integral_inv_of_pos hp (hp.trans h), mul_comm]
  · rename_i h
    simp [Ico_eq_empty_of_le (not_lt.mp h)]

/-- The AP estimate and the prime-free harmonic asymptotic are independent
inputs. All normalization, disjointness, and passage to the u-marginal occur
inside the proof. -/
theorem box_interval_mass_of_inputs (hap : ReciprocalAPInput) (hh : HarmonicInput)
    (hv : validUnion K) : WeightedMass.RectangleMass K (target K) := by
  intro l u hl _ hu
  rw [target_slice hv hl hu]
  have h := sum_limit (K := K) (J := K)
    (g := fun k B z => rectangle k B z l u / (logB B)^3)
    (r := fun k => logSpan (max l k.u₀) (min u k.u₁) * coeff k)
    (fun _ hk => rectangle_limit hap hh hv hk l u)
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop (2:ℕ)] with B h' hB
  intro z hz
  rw [slice_count hv hB, Finset.sum_div]
  exact h' z hz

#print axioms box_interval_mass_of_inputs

#print axioms slice_count
end
end QuarterBarrier.PaperV06.WaveMass
