import QuarterBarrier.V06Wave4LowerCRT
import QuarterBarrier.V06Wave5FiberCRT

/-! # Finite load selection for §4

The two arithmetic estimates that concern the dyadic witness boxes are
separated from the exceptional moment argument. In particular there is no
pointwise hypothesis on any exceptional load.
-/

open scoped BigOperators
namespace QuarterBarrier.Manuscript.LowerCRT.FiberLoads
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev M (B y : ℕ) := smoothPart y (witnessLevel B)
abbrev Ω (B y : ℕ) := fixedSquareClasses (M B y) y
def g (y : ℕ) (c : ℝ) (R : ℕ) := aWeight c (roughPart y R)

def partialLoad (y : ℕ) (c : ℝ) (I : Finset ℕ) (V : ℕ → Finset ℕ) (z : ℕ) : ℝ :=
  ∑ R ∈ I, g y c R * ((V R).filter (fun w => w ≡ z [MOD smoothPart y R])).card

lemma partialLoad_nn {y : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (I : Finset ℕ) (V : ℕ → Finset ℕ) (z : ℕ) : 0 ≤ partialLoad y c I V z := by
  apply Finset.sum_nonneg
  intro R _
  unfold g aWeight
  positivity

def layer (H y q : ℕ) := (Finset.Icc 2 H).filter (fun R => q ∣ roughPart y R)

def factor (C : ℝ) (K H : ℕ) : ℝ := C * (1 + logB H)^K

private lemma factor_pos {C : ℝ} (hC : 0 < C) (K H : ℕ) : 0 < factor C K H := by
  have h : 0 ≤ logB H := by
    by_cases he : H = 0
    · simp [he, logB]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he : (1:ℝ) ≤ H)
  unfold factor
  positivity

/-- The two ways to charge an exceptional family to a deterministic envelope. -/
structure Estimates (B y j : ℕ) (c C : ℝ) (K : ℕ) : Prop where
  hC : 0 < C
  small : ∀ (I : Finset ℕ) (V : ℕ → Finset ℕ), I ⊆ Finset.Icc 2 B →
    (∀ R ∈ I, V R ⊆ witnessClasses R) → ∀ U : ℝ, 0 ≤ U →
    (∀ s, (∑ R ∈ I.filter (fun R => smoothPart y R = s), g y c R * (V R).card) ≤ U) →
    finiteAvg (Ω B y) (fun z => (partialLoad y c I V z)^j) ≤ factor C K y * U^j
  coarse : ∀ (H q : ℕ) (I : Finset ℕ), 2 ≤ H → H ≤ B →
    (q = 1 ∨ (q.Prime ∧ y < q)) → I ⊆ layer H y q →
    finiteAvg (Ω B y) (fun z => (partialLoad y c I witnessClasses z)^j) ≤
      factor C K y * (factor C K H / q)^(j-1) * ∑ R ∈ I, divMomentWeight j R / R
  moment : ∀ H ℓ : ℕ, 2 ≤ H → H ≤ B → (ℓ = 1 ∨ ℓ = 2) →
    (∑ R ∈ Finset.Icc 2 H, divMomentWeight j R ^ ℓ / R) ≤ factor C K H
  tail : ∀ S θ : ℝ, 1 ≤ S → 0 < θ → θ ≤ 1/2 → θ*logB y ≤ 1 →
    (∑ R ∈ (Finset.Icc 1 B).filter (fun R => S < smoothPart y R), (R : ℝ)⁻¹) ≤
      C*logB B*S^(-θ)*(1+logB y)^12

private lemma kernelMass_nn (N k : ℕ) : 0 ≤ kernelMass N k :=
  Finset.sum_nonneg fun d _ => by unfold kernel; positivity

private lemma kernelMass_pred_le (N j : ℕ) : kernelMass N (j-1) ≤ kernelMass N j := by
  apply Finset.sum_le_sum
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hp : (1:ℝ) ≤ tau d := by
    exact_mod_cast (show 1 ≤ tau d from Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd0.ne'⟩)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (Nat.sub_le j 1)) (by unfold kernel; positivity)

theorem all_estimates (j : ℕ) (hj : j = 1 ∨ j = 6) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (B y : ℕ) (c : ℝ), 3 ≤ y → y ≤ B →
      1 ≤ c → c ≤ 2 → 840 ∣ M B y → Estimates B y j c C K := by
  obtain ⟨C,K,hC,h⟩ := exceptional_moment_unconditional j hj
  refine ⟨C,K,hC,?_⟩
  intro B y c hy hyB hc hc' hp
  obtain ⟨hk,hbase,hE,hD,hT⟩ := h B y c hy hyB hc hc' hp
  refine ⟨hC,?_,?_,hD,hT⟩
  · intro I V hI hV U hU hs
    obtain ⟨h₁,h₂,_⟩ := hE I V hI hV
    exact h₁.trans ((h₂ U hU hs).trans (mul_le_mul_of_nonneg_right hk (by positivity)))
  · intro H q I hH hHB hq hI
    have hI' : I ⊆ Finset.Icc 2 B := fun R hR =>
      Finset.Icc_subset_Icc (le_refl 2) hHB (Finset.mem_filter.mp (hI hR)).1
    obtain ⟨ha,_,hb,hd⟩ := hE I witnessClasses hI' (fun _ _ => Finset.Subset.refl _)
    have hu : 0 ≤ factor C K H / q := div_nonneg (factor_pos hC K H).le (by positivity)
    have hs (s : ℕ) : ∑ R ∈ I.filter (fun R => smoothPart y R = s), g y c R ≤
        factor C K H / q := by
      have he : C*(q : ℝ)⁻¹*(1+logB H)^K = factor C K H / q := by
        unfold factor; rw [div_eq_mul_inv]; ring
      refine le_trans ?_ ((hbase H q s hH hHB hq).trans_eq he)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro R hR
        obtain ⟨hi,hsm⟩ := Finset.mem_filter.mp hR
        obtain ⟨hl,hdiv⟩ := Finset.mem_filter.mp (hI hi)
        exact Finset.mem_filter.mpr ⟨hl,hsm,hdiv⟩
      · intro R _ _; unfold g aWeight; positivity
    have h₀ : 0 ≤ kernelMass (M B y) (j-1) * (factor C K H / q)^(j-1) :=
      mul_nonneg (kernelMass_nn _ _) (by positivity)
    refine ha.trans ((hb _ hu hs).trans ((mul_le_mul_of_nonneg_left hd h₀).trans ?_))
    have hn : 0 ≤ ∑ R ∈ I, divMomentWeight j R / R :=
      Finset.sum_nonneg fun R _ => by unfold divMomentWeight; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((kernelMass_pred_le _ j).trans hk) (by positivity)) hn

#print axioms all_estimates

/-- Cutoffs H=R₀, S=S₀, Q as in the manuscript.  V is the class subset
attributable to small-variable boxes (it need not record multiplicities). -/
structure Cut (B y : ℕ) where
  H : ℕ
  Q : ℕ
  S : ℝ
  θ : ℝ
  V : ℕ → Finset ℕ
  U : ℝ
  A : ℝ
  hH : 2 ≤ H
  hHB : H ≤ B
  hQ : y ≤ Q
  hQB : Q ≤ B
  hS : 1 ≤ S
  hθ : 0 < θ
  ht : θ ≤ 1/2
  hty : θ*logB y ≤ 1
  hV : ∀ R, V R ⊆ witnessClasses R
  hU : 0 ≤ U
  hA : 0 ≤ A

variable {B y j : ℕ} {c C : ℝ} {K : ℕ}

def shortH (d : Cut B y) (q : ℕ) := if q ≤ d.Q then d.H else B
def tailI (d : Cut B y) (q : ℕ) :=
  (layer B y q).filter (fun R => d.S < smoothPart y R)
def middle (d : Cut B y) (q : ℕ) :=
  (layer B y q).filter (fun R => shortH d q < R ∧ (smoothPart y R : ℝ) ≤ d.S)
def regular (d : Cut B y) (R : ℕ) := witnessClasses R \ d.V R
def charges (d : Cut B y) (c : ℝ) (q j z : ℕ) : ℝ :=
    partialLoad y c (layer (shortH d q) y q) witnessClasses z ^ j +
    partialLoad y c (tailI d q) witnessClasses z ^ j +
    partialLoad y c (middle d q) d.V z ^ j

/-- Only the two box estimates involve the witness geometry. -/
structure BoxEstimates (d : Cut B y) (c : ℝ) : Prop where
  reg : ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) → q ≤ d.Q → ∀ z ∈ Ω B y,
    partialLoad y c (middle d q) (regular d) z ≤ d.A / q
  exc : ∀ q : ℕ, q = 1 ∨ (q.Prime ∧ y < q) → q ≤ d.Q → ∀ s : ℕ,
    (∑ R ∈ (middle d q).filter (fun R => smoothPart y R = s),
          g y c R * (d.V R).card) ≤ d.U / q

lemma middle_far (d : Cut B y) {q : ℕ} (hq : ¬q ≤ d.Q) : middle d q = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun R h => ?_
  obtain ⟨hR,hL,_⟩ := Finset.mem_filter.mp h
  rw [shortH, ite_eq_right hq] at hL
  exact hL.not_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp hR).1).2

def tailFactor (d : Cut B y) (C : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (factor C K B * (C*logB B*d.S^(-d.θ)*(1+logB y)^12))

lemma tail_cs (h : Estimates B y j c C K) (d : Cut B y) (q : ℕ) :
    (∑ R ∈ tailI d q, divMomentWeight j R / R) ≤ tailFactor d C K := by
  have hb := d.hH.trans d.hHB
  let I := tailI d q
  have hi : I ⊆ Finset.Icc 2 B :=
    fun R hR => (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
  have hs : I ⊆ (Finset.Icc 1 B).filter (fun R => d.S < smoothPart y R) := by
    intro R hR
    exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl
      (hi hR),(Finset.mem_filter.mp hR).2⟩
  let f (R : ℕ) := divMomentWeight j R / Real.sqrt R
  let g' (R : ℕ) := (Real.sqrt R)⁻¹
  have h₁ : ∑ R ∈ I, f R^2 ≤ factor C K B := by
    simp only [f,div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hi (fun R _ _ => by positivity)).trans
      (h.moment B 2 hb le_rfl (.inr rfl))
  have h₂ : ∑ R ∈ I, g' R^2 ≤ C*logB B*d.S^(-d.θ)*(1+logB y)^12 := by
    simp only [g',inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun R _ _ => by positivity)).trans
      (h.tail d.S d.θ d.hS d.hθ d.ht d.hty)
  have he (R : ℕ) : divMomentWeight j R / R = f R * g' R := by
    unfold f g'
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt (Nat.cast_nonneg R)]
  rw [Finset.sum_congr (s₂ := I) rfl (fun R _ => he R)]
  exact Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq I f g').trans
    (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (factor_pos h.hC _ _).le))

def shortCost (C : ℝ) (K y H j : ℕ) :=
  factor C K y * (factor C K H)^(j-1) * factor C K H
def tailCost (d : Cut B y) (C : ℝ) (K j : ℕ) :=
  factor C K y * (factor C K B)^(j-1) * tailFactor d C K
def smallCost (d : Cut B y) (C : ℝ) (K j : ℕ) :=
  factor C K y * d.U^j

theorem charge_moment (h : Estimates B y j c C K) (d : Cut B y)
    (hd : BoxEstimates d c) {q : ℕ} (hq : q = 1 ∨ (q.Prime ∧ y < q)) :
    finiteAvg (Ω B y) (charges d c q j) ≤
      (shortCost C K y (shortH d q) j + tailCost d C K j) / (q:ℝ)^(j-1)
        + smallCost d C K j / (q:ℝ)^j := by
  let H := shortH d q
  have hB := d.hH.trans d.hHB
  have hH : 2 ≤ H := by unfold H shortH; split; exact d.hH; exact hB
  have hb : H ≤ B := by unfold H shortH; split; exact d.hHB; exact le_rfl
  have hY := factor_pos h.hC K y
  have hF := factor_pos h.hC K H
  have hG := factor_pos h.hC K B
  have hs : (∑ R ∈ layer H y q, divMomentWeight j R / R) ≤ factor C K H := by
    have h' := h.moment H 1 hH hb (.inl rfl)
    simp only [pow_one] at h'
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun R _ _ => by unfold divMomentWeight; positivity)).trans h'
  have h₁ := (h.coarse H q _ hH hb hq (Finset.Subset.refl _)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have h₂ := (h.coarse B q _ hB le_rfl hq (Finset.filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_left (tail_cs h d q) (by positivity))
  have he (s : ℕ) : (∑ R ∈ (middle d q).filter (fun R => smoothPart y R = s),
      g y c R * (d.V R).card) ≤ d.U / q := by
    by_cases hq' : q ≤ d.Q
    · exact hd.exc q hq hq' s
    rw [middle_far d hq', Finset.filter_empty, Finset.sum_empty]
    exact div_nonneg d.hU (by positivity)
  have h₃ := h.small (middle d q) d.V
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    (fun R _ => d.hV R) _ (div_nonneg d.hU (by positivity)) he
  unfold charges finiteAvg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold shortCost tailCost smallCost H
  simp only [div_eq_mul_inv]
  ring

#print axioms charge_moment


/-- An elementary tail estimate for summing the sixth moments. -/
lemma inverse_sum {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (I : Finset ℕ) (hi : I ⊆ Finset.Icc (r+1) N)
    (k : ℕ) (hk : 1 ≤ k) (D : ℝ) (hD : 0 ≤ D) :
    (∑ q ∈ I, D / (q:ℝ)^(k+1)) ≤ D / (r:ℝ)^k := by
  rcases hrN.eq_or_lt with e|hle
  · subst N
    have he : I = ∅ := Finset.eq_empty_of_forall_notMem fun q h => by
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp (hi h)
      omega
    rw [he,Finset.sum_empty]; positivity
  let f (q : ℕ) : ℝ := -(D / ((q:ℝ)-1)^k)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => by positivity)).trans ?_
  calc
    _ ≤ ∑ q ∈ Finset.Icc (r+1) N, (f (q+1) - f q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq' := (Finset.mem_Icc.mp hq).1
      have hx : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
      have hp : 0 < (q:ℝ) := by linarith
      have hm : 0 < (q:ℝ)-1 := by linarith
      have hr' : 1 ≤ (q : ℝ)/((q:ℝ)-1) := (one_le_div hm).mpr (by linarith)
      have he : 1 + (q:ℝ)⁻¹ ≤ ((q:ℝ)/((q:ℝ)-1))^k := by
        refine le_trans ?_ (le_self_pow₀ hr' (by omega : k ≠ 0))
        rw [le_div_iff₀ hm]
        field_simp
        nlinarith
      unfold f
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_sub_neg]
      calc
        _ = (D / (q:ℝ)^k) * (1+(q:ℝ)⁻¹) - D / (q:ℝ)^k := by
          rw [pow_succ]; field_simp; ring
        _ ≤ (D / (q:ℝ)^k) * ((q:ℝ)/((q:ℝ)-1))^k - D / (q:ℝ)^k := by
          gcongr
        _ = _ := by rw [div_pow]; field_simp
    _ = f (N+1) - f (r+1) := Finset.sum_Icc_sub hle f
    _ ≤ _ := by
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
      exact sub_le_self _ (by positivity)

def primes (B y : ℕ) : Finset ℕ := (Finset.Icc (y+1) B).filter Nat.Prime

def sixthBudget (d : Cut B y) (C : ℝ) (K : ℕ) : ℝ :=
  (shortCost C K y d.H 6 + tailCost d C K 6)/(y:ℝ)^4 +
  shortCost C K y B 6 / (d.Q:ℝ)^4 +
  smallCost d C K 6 / (y:ℝ)^5

def firstBudget (d : Cut B y) (C : ℝ) (K : ℕ) : ℝ :=
  shortCost C K y d.H 1 + tailCost d C K 1 + smallCost d C K 1

theorem sixth_sum (h : Estimates B y 6 c C K) (d : Cut B y)
    (hd : BoxEstimates d c) (hy : 1 ≤ y) :
    (∑ q ∈ primes B y, finiteAvg (Ω B y) (charges d c q 6)) ≤ sixthBudget d C K := by
  let u := shortCost C K y d.H 6
  let v := shortCost C K y B 6
  let t := tailCost d C K 6
  let s := smallCost d C K 6
  have hy' := factor_pos h.hC K y
  have hH := factor_pos h.hC K d.H
  have hB := factor_pos h.hC K B
  have hU := d.hU
  have hu : 0 ≤ u := by unfold u shortCost; positivity
  have hv : 0 ≤ v := by unfold v shortCost; positivity
  have ht : 0 ≤ t := by unfold t tailCost tailFactor; positivity
  have hs : 0 ≤ s := by unfold s smallCost; positivity
  have hsub : primes B y ⊆ Finset.Icc (y+1) B := Finset.filter_subset _ _
  have hx : (primes B y).filter (fun q => d.Q < q) ⊆ Finset.Icc (d.Q+1) B := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨h₂,(Finset.mem_Icc.mp (hsub h₁)).2⟩
  have hyB := d.hQ.trans d.hQB
  calc
    _ ≤ ∑ q ∈ primes B y, ((u+t)/(q:ℝ)^5 +
        (if d.Q < q then v/(q:ℝ)^5 else 0) + s/(q:ℝ)^6) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hp := (Finset.mem_filter.mp hq).2
      have hq' : y < q := (Finset.mem_Icc.mp (hsub hq)).1
      refine (charge_moment h d hd (.inr ⟨hp,hq'⟩)).trans ?_
      change (shortCost C K y (shortH d q) 6 + t) / (q:ℝ)^5 + s/(q:ℝ)^6 ≤ _
      unfold shortH
      by_cases hl : q ≤ d.Q
      · rw [ite_eq_left hl,ite_eq_right (not_lt.mpr hl),add_zero]
      · rw [ite_eq_right hl,ite_eq_left (lt_of_not_ge hl),add_div,add_div]
        change v/(q:ℝ)^5 + t/(q:ℝ)^5 + _ ≤ _
        linarith [show 0 ≤ u/(q:ℝ)^5 by positivity]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter]
      exact add_le_add (add_le_add (inverse_sum hy hyB _ hsub 4 (by decide) _ (add_nonneg hu ht))
        (inverse_sum (hy.trans d.hQ) d.hQB _ hx 4 (by decide) v hv))
        (inverse_sum hy hyB _ hsub 5 (by decide) s hs)

#print axioms sixth_sum

private lemma charges_nn (d : Cut B y) (hc : 1 ≤ c) (q j z : ℕ) :
    0 ≤ charges d c q j z :=
  add_nonneg (add_nonneg (pow_nonneg (partialLoad_nn hc _ _ _) _)
    (pow_nonneg (partialLoad_nn hc _ _ _) _)) (pow_nonneg (partialLoad_nn hc _ _ _) _)

private lemma half_by_score (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (he : finiteAvg S f ≤ 1/2) :
    S.card ≤ 2*(S.filter (fun z => f z ≤ 1)).card := by
  by_cases hs : S.card = 0
  · simp [hs]
  let T := S.filter (fun z => ¬ f z ≤ 1)
  have hc : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hu := (div_le_iff₀ hc).mp he
  have ht : (T.card:ℝ) ≤ (1/2:ℝ)*S.card := by
    calc
      _ = ∑ _z ∈ T, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ T, f z := Finset.sum_le_sum fun z hz =>
        (lt_of_not_ge (Finset.mem_filter.mp hz).2).le
      _ ≤ ∑ z ∈ S, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _ => hf z)
      _ ≤ _ := hu
  have h : 2 * T.card ≤ S.card := by exact_mod_cast (by linarith : 2*(T.card:ℝ) ≤ S.card)
  have ha : (S.filter (fun z => f z ≤ 1)).card + T.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- Simultaneous selection by a single normalized first/sixth moment score.
It handles all the primes, including those above Q, at once. -/
lemma select_half {C₁ C₆ W t : ℝ} {K₁ K₆ : ℕ}
    (h₁ : Estimates B y 1 c C₁ K₁) (h₆ : Estimates B y 6 c C₆ K₆)
    (d : Cut B y) (hd : BoxEstimates d c) (hy : 1 ≤ y) (hc : 1 ≤ c)
    (hW : 0 < W) (ht : 0 < t)
    (hcost : firstBudget d C₁ K₁ / W + sixthBudget d C₆ K₆ / t^6 ≤ 1/2) :
    ∃ Z : Finset ℕ, Z ⊆ Ω B y ∧ (Ω B y).card ≤ 2*Z.card ∧
      ∀ z ∈ Z, charges d c 1 1 z ≤ W ∧ ∀ q ∈ primes B y, charges d c q 6 z ≤ t^6 := by
  let F (z : ℕ) := charges d c 1 1 z / W + (∑ q ∈ primes B y, charges d c q 6 z) / t^6
  have h₀ (z : ℕ) : 0 ≤ ∑ q ∈ primes B y, charges d c q 6 z :=
    Finset.sum_nonneg fun q _ => charges_nn d hc q 6 z
  have hF (z : ℕ) : 0 ≤ F z :=
    add_nonneg (div_nonneg (charges_nn d hc 1 1 z) hW.le) (div_nonneg (h₀ z) (by positivity))
  have ha : finiteAvg (Ω B y) (charges d c 1 1) ≤ firstBudget d C₁ K₁ := by
    simpa [shortH, hy.trans d.hQ, firstBudget] using
      charge_moment h₁ d hd (q := 1) (.inl rfl)
  have hb := sixth_sum h₆ d hd hy
  have he : finiteAvg (Ω B y) F ≤ 1/2 := by
    refine le_trans ?_ hcost
    refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right ha hW.le)
      (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ t^6)))
    unfold F finiteAvg
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div, Finset.sum_comm
      (s := Ω B y) (t := primes B y), ← Finset.sum_div, add_div, div_right_comm,
      div_right_comm _ (t^6)]
  refine ⟨_, Finset.filter_subset _ _, half_by_score (Ω B y) F hF he,?_⟩
  intro z hz
  have hf : F z ≤ 1 := (Finset.mem_filter.mp hz).2
  unfold F at hf
  constructor
  · have h := (le_add_of_nonneg_right (div_nonneg (h₀ z) (by positivity : 0 ≤ t^6))).trans hf
    exact (div_le_one hW).mp h
  · intro q hq
    have h := (le_add_of_nonneg_left (div_nonneg (charges_nn d hc 1 1 z) hW.le)).trans hf
    exact (Finset.single_le_sum (f := fun q => charges d c q 6 z)
      (fun q _ => charges_nn d hc q 6 z) hq).trans ((div_le_one (by positivity)).mp h)

#print axioms select_half


private lemma load_split (d : Cut B y) (c : ℝ) (q z : ℕ) :
    partialLoad y c (middle d q) witnessClasses z =
    partialLoad y c (middle d q) d.V z + partialLoad y c (middle d q) (regular d) z := by
  unfold partialLoad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← mul_add, ← Nat.cast_add]
  have h := d.hV R
  let P := fun w => w ≡ z [MOD smoothPart y R]
  have he : (regular d R).filter P = (witnessClasses R).filter P \ (d.V R).filter P := by
    ext
    simp only [regular, Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [he,Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ h),
    Nat.add_sub_of_le (Finset.card_le_card (Finset.filter_subset_filter _ h))]

private lemma cover (d : Cut B y) (hc : 1 ≤ c) (q z : ℕ) :
    partialLoad y c (layer B y q) witnessClasses z ≤
      partialLoad y c (layer (shortH d q) y q) witnessClasses z +
      partialLoad y c (tailI d q) witnessClasses z +
      partialLoad y c (middle d q) d.V z +
      partialLoad y c (middle d q) (regular d) z := by
  rw [add_assoc,← load_split]
  let f (R : ℕ) :=
    g y c R * ((witnessClasses R).filter (fun w => w ≡ z [MOD smoothPart y R])).card
  have hn (R : ℕ) : 0 ≤ f R := by unfold f g aWeight; positivity
  let I := layer B y q
  let H := shortH d q
  have hb : H ≤ B := by unfold H shortH; split; exact d.hHB; exact le_rfl
  have he : I.filter (fun R => R ≤ H) = layer H y q := by
    ext R
    simp only [I,layer,Finset.mem_filter,Finset.mem_Icc]
    omega
  have ht : (I.filter (fun R => ¬R ≤ H)).filter (fun R => ¬d.S < (smoothPart y R:ℝ)) =
      middle d q := by
    ext R
    simp only [I,H,middle,Finset.mem_filter,not_le,not_lt,and_assoc]
  change (∑ R ∈ I, f R) ≤ (∑ R ∈ layer H y q, f R) + (∑ R ∈ tailI d q, f R)
      + (∑ R ∈ middle d q, f R)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun R => R ≤ H) f,he,
    ← Finset.sum_filter_add_sum_filter_not (I.filter (fun R => ¬R ≤ H)) (fun R => d.S < (smoothPart y R:ℝ)) f, ht,
    add_assoc]
  exact add_le_add le_rfl (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun R _ _ => hn R)) le_rfl)

lemma from_charge (d : Cut B y) (hd : BoxEstimates d c) (hc : 1 ≤ c)
    {q z : ℕ} (hq : q = 1 ∨ (q.Prime ∧ y < q)) (hz : z ∈ Ω B y) (hj : j ≠ 0)
    {t : ℝ} (ht : 0 < t) (h : charges d c q j z ≤ t^j) :
    partialLoad y c (layer B y q) witnessClasses z ≤ d.A / q + 3*t := by
  have hr : partialLoad y c (middle d q) (regular d) z ≤ d.A / q := by
    by_cases he : q ≤ d.Q
    · exact hd.reg q hq he z hz
    rw [middle_far d he,partialLoad,Finset.sum_empty]
    exact div_nonneg d.hA (by positivity)
  have hn := fun (I : Finset ℕ) (V : ℕ → Finset ℕ) => pow_nonneg (partialLoad_nn (y := y) hc I V z) j
  unfold charges at h
  have ha := (le_add_of_nonneg_right (hn _ _)).trans h
  have h₁ := le_of_pow_le_pow_left₀ hj ht.le ((le_add_of_nonneg_right (hn _ _)).trans ha)
  have h₂ := le_of_pow_le_pow_left₀ hj ht.le ((le_add_of_nonneg_left (hn _ _)).trans ha)
  have h₃ := le_of_pow_le_pow_left₀ hj ht.le
    ((le_add_of_nonneg_left (add_nonneg (hn _ _) (hn _ _))).trans h)
  exact (cover d hc q z).trans (by linarith)

lemma actual_total (B y z : ℕ) (c : ℝ) :
    (∑ i, load B y z c i) = partialLoad y c (layer B y 1) witnessClasses z := by
  unfold partialLoad layer
  rw [Finset.filter_true_of_mem (fun R _ => one_dvd _), Finset.sum_subtype
    (p := fun R => R ∈ Finset.Icc 2 B) _ (fun _ => Iff.rfl)]
  rfl

lemma actual_prime (B y z q : ℕ) (hc : 1 ≤ c) :
    (∑ i ∈ Finset.univ.filter (fun i => q ∈ support B y i), load B y z c i) ≤
      partialLoad y c (layer B y q) witnessClasses z := by
  unfold partialLoad layer
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_subtype
    (p := fun R => R ∈ Finset.Icc 2 B) _ (fun _ => Iff.rfl)]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : q ∈ support B y i
  · rw [ite_eq_left hp,ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
    exact le_rfl
  rw [ite_eq_right hp]
  unfold g aWeight
  split <;> positivity

theorem exists_loads {C₁ C₆ W t : ℝ} {K₁ K₆ : ℕ}
    (h₁ : Estimates B y 1 c C₁ K₁) (h₆ : Estimates B y 6 c C₆ K₆)
    (d : Cut B y) (hd : BoxEstimates d c) (hy : 1 ≤ y) (hc : 1 ≤ c)
    (hW : 0 < W) (ht : 0 < t)
    (hcost : firstBudget d C₁ K₁ / W + sixthBudget d C₆ K₆ / t^6 ≤ 1/2)
    (hfree : d.A / (y:ℝ) + 3*t ≤ Real.log c / 2) :
    ∃ Z : Finset ℕ, Z ⊆ Ω B y ∧ (Ω B y).card ≤ 2*Z.card ∧
      (∀ z ∈ Z, ∀ p, (∑ i ∈ Finset.univ.filter (fun i => p ∈ support B y i),
                            load B y z c i) ≤ Real.log c / 2) ∧
      (∀ z ∈ Z, ∑ i, load B y z c i ≤ d.A + 3*W) := by
  obtain ⟨Z,hZ,hcard,h⟩ := select_half h₁ h₆ d hd hy hc hW ht hcost
  refine ⟨Z,hZ,hcard,?_,?_⟩
  · intro z hz p
    by_cases hp : p ∈ primes B y
    · obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hp
      have hpy : y < p := (Finset.mem_Icc.mp hi).1
      refine (actual_prime B y z p hc).trans ((from_charge d hd hc (.inr ⟨hp',hpy⟩)
        (hZ hz) (by decide) ht ((h z hz).2 p hp)).trans (le_trans ?_ hfree))
      exact add_le_add (div_le_div_of_nonneg_left d.hA
        (by exact_mod_cast hy : (0:ℝ)<y) (by exact_mod_cast hpy.le)) le_rfl
    have he : Finset.univ.filter (fun i => p ∈ support B y i) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => hp ?_
      obtain ⟨hp',hpy,hpb⟩ := support_range (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpy,hpb⟩,hp'⟩
    rw [he, Finset.sum_empty]
    exact div_nonneg (Real.log_nonneg hc) (by norm_num)
  · intro z hz
    rw [actual_total]
    simpa using from_charge d hd hc (q := 1) (.inl rfl) (hZ hz)
      (j := 1) one_ne_zero hW (by simpa using (h z hz).1)

#print axioms exists_loads


/-- Deterministic envelope conditions at one B.  There is no hypothesis on
the number of good fibers or on any probability of avoiding a witness. -/
def Affordable (B : ℕ) (C₁ C₆ : ℝ) (K₁ K₆ : ℕ) (D T : ℝ) : Prop :=
  ∃ (y : ℕ) (c W t : ℝ) (d : Cut B y), 7 ≤ y ∧
    1 ≤ c ∧ c ≤ 2 ∧ 0 < W ∧ 0 < t ∧ BoxEstimates d c ∧
    firstBudget d C₁ K₁ / W + sixthBudget d C₆ K₆ / t^6 ≤ 1/2 ∧
    d.A / (y:ℝ) + 3*t ≤ Real.log c / 2 ∧
    Real.log 1680 + (Nat.primeCounting y:ℝ) * Real.log 2 ≤ D ∧ d.A + 3*W ≤ T

def DyadicInput : Prop :=
  ∀ (C₁ C₆ : ℝ) (K₁ K₆ : ℕ), 0 < C₁ → 0 < C₆ →
    ∃ C : ℝ, 0 < C ∧ ∃ B₀ : ℕ, 840 ≤ B₀ ∧ ∀ B ≥ B₀,
      ∃ D T : ℝ, D + 2*T ≤ C*(logB B)^3 ∧ Affordable B C₁ C₆ K₁ K₆ D T

/-- Closure of the fiber selection and local lemma from explicit dyadic costs. -/
theorem good_fibers_of_dyadic (h : DyadicInput) : GoodFibers := by
  obtain ⟨C₁,K₁,h₁,e₁⟩ := all_estimates 1 (.inl rfl)
  obtain ⟨C₆,K₆,h₆,e₆⟩ := all_estimates 6 (.inr rfl)
  obtain ⟨C,hC,B₀,hB₀,h⟩ := h C₁ C₆ K₁ K₆ h₁ h₆
  refine ⟨C,hC,B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨D,T,hscale,y,c,W,t,d,hy,hc,hc',hW,ht,hd,hcost,hfree,hD,hT⟩ := h B hB
  have h840 := prog_smooth (hB₀.trans hB) hy
  have hyB := d.hQ.trans d.hQB
  have hy' : 3 ≤ y := by omega
  obtain ⟨Z,hZ,hcard,hp,htot⟩ := exists_loads
    (e₁ B y c hy' hyB hc hc' h840) (e₆ B y c hy' hyB hc hc' h840)
    d hd (by omega) hc hW ht hcost hfree
  exact ⟨y,c,D,T,Z,hy',hyB,hscale,
    certificate_of_half hyB hc h840 hZ hcard hD hp hc' (fun z hz => (htot z hz).trans hT)⟩

#print axioms good_fibers_of_dyadic


end
end QuarterBarrier.Manuscript.LowerCRT.FiberLoads

