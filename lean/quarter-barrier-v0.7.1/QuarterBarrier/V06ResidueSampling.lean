import QuarterBarrier.Manuscript.Sieve
import QuarterBarrier.Manuscript.FourierCountClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
namespace QuarterBarrier.Manuscript.ResidueSample
noncomputable section

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

private theorem mgf (w f : Ω → ℝ) (hw : probability w)
    (hf : ∀ x, |f x| ≤ 2) (h0 : ∑ x, w x * f x = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    (∑ x, w x * Real.exp (t*f x)) ≤ Real.exp (4*t^2) := by
  calc
    _ ≤ ∑ x, (w x * (1+4*t^2) + t * (w x * f x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hb : |t*f x| ≤ t*2 := by rw [abs_mul, abs_of_nonneg ht]; gcongr; exact hf x
      have ha := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t*f x) (by linarith))).2
      have hs : (t*f x)^2 ≤ (t*2)^2 := by
        rw [← sq_abs (t*f x)]
        gcongr
      have he : Real.exp (t*f x) ≤ 1+4*t^2+t*f x := by linarith
      exact (mul_le_mul_of_nonneg_left he (hw.1 x)).trans_eq (by ring)
    _ = 4*t^2 + 1 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw.2, h0]; ring
    _ ≤ _ := Real.add_one_le_exp _

private theorem choose_next {n : ℕ} (hn : 0 < n) (w : Ω → ℝ)
    (hw : probability w) (hs : ∀ x, w x * (2*(n:ℝ)^2) ≤ 1)
    (S : Finset Ω) (hS : S.card < n)
    (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 < a)
    (h : (∑ x, w x * g x) ≤ a * Real.exp (-(n:ℝ)⁻¹)) :
    ∃ x, x ∉ S ∧ 0 < w x ∧ g x ≤ a := by
  classical
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have sn : (S.card:ℝ) < n := by exact_mod_cast hS
  have hsmall : (∑ x ∈ S, w x) * (2*(n:ℝ)^2) ≤ S.card := by
    rw [Finset.sum_mul]
    simpa using (Finset.sum_le_sum (fun x (_ : x ∈ S) => hs x))
  have hmass : Real.exp (-(n:ℝ)⁻¹) < ∑ x ∈ Sᶜ, w x := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (Finset.sum_nonneg (fun x _ => hw.1 x)))
    have hc := Finset.sum_add_sum_compl S w
    rw [hw.2] at hc
    rw [show (∑ x ∈ Sᶜ, w x) = 1 - ∑ x ∈ S, w x by linarith]
    have hsum : 0 ≤ ∑ x ∈ S, w x := Finset.sum_nonneg (fun x _ => hw.1 x)
    have ha' : (∑ x ∈ S, w x) * (2*(n:ℝ)) < 1 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n:ℝ) by positivity)
      linarith
    field_simp
    nlinarith [mul_nonneg hsum (sub_nonneg.mpr hn')]
  by_contra! hbad
  have hb : a * (∑ x ∈ Sᶜ, w x) ≤ ∑ x, w x * g x := by
    rw [Finset.mul_sum]
    refine le_trans (b := ∑ x ∈ Sᶜ, w x * g x) (Finset.sum_le_sum fun x hx => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => mul_nonneg (hw.1 x) (hg x)))
    rcases (hw.1 x).eq_or_lt with hx0 | hx0
    · simp [← hx0]
    · rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (hbad x (Finset.mem_compl.mp hx) hx0).le hx0.le
  exact (not_lt_of_ge (hb.trans h)) (mul_lt_mul_of_pos_left hmass ha)

private theorem positive_series (f : I → Ω → ℝ) (w : Ω → ℝ)
    (hw : probability w) (hf : ∀ i x, |f i x| ≤ 2) (h0 : ∀ i, ∑ x, w x * f i x = 0)
    (L t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1/2)
    (hL : ∑ i, Real.exp (-L i) ≤ 1) {n : ℕ} (hn : 0 < n)
    (hs : ∀ x, w x * (2*(n:ℝ)^2) ≤ 1) :
    ∃ S : Finset Ω, S.card = n ∧ (∀ x ∈ S, 0 < w x) ∧
      ∀ i, t i * (∑ x ∈ S, f i x) ≤ L i + n * (4*t i^2) + 1 := by
  classical
  let u (S : Finset Ω) (i : I) := t i * (∑ x ∈ S, f i x) -
    S.card * (4*t i^2 + (n:ℝ)⁻¹) - L i
  have H (k : ℕ) (hk : k ≤ n) : ∃ S : Finset Ω, S.card = k ∧ (∀ x ∈ S, 0 < w x) ∧
      (∑ i, Real.exp (u S i)) ≤ 1 := by
    induction k with
    | zero => exact ⟨∅,rfl,by simp,by simpa [u] using hL⟩
    | succ k ih =>
      obtain ⟨S,hS,hwS,hE⟩ := ih (by omega)
      let g (x : Ω) := ∑ i, Real.exp (u S i - 4*t i^2 - (n:ℝ)⁻¹) * Real.exp (t i * f i x)
      have h : (∑ x, w x * g x) ≤ 1 * Real.exp (-(n:ℝ)⁻¹) := by
        simp only [g, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        simp_rw [mul_left_comm (w _) (Real.exp (u S i - 4*t i^2 - (n:ℝ)⁻¹))]
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (mgf w (f i) hw (hf i) (h0 i) (ht i) (ht' i))
          (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      obtain ⟨x,hx,hp,hg⟩ := choose_next hn w hw hs S (by omega) g (fun x => by unfold g; positivity)
        (by norm_num : (0:ℝ)<1) h
      refine ⟨insert x S,by rw [Finset.card_insert_of_notMem hx,hS],?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hp
        · exact hwS y hy
      · refine le_trans (le_of_eq (b := g x) ?_) hg
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Real.exp_add]
        congr 1
        simp only [u,Finset.sum_insert hx,Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
        ring
  obtain ⟨S,hS,hwS,hE⟩ := H n le_rfl
  refine ⟨S,hS,hwS,fun i => ?_⟩
  have he : Real.exp (u S i) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => Real.exp (u S j))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans hE
  have hu := Real.exp_le_one_iff.mp he
  unfold u at hu
  rw [hS,mul_add (n:ℝ),mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)] at hu
  linarith

theorem distinct_discrepancy (f : I → Ω → ℝ) (w : Ω → ℝ)
    (hw : probability w) (hf : ∀ i x, |f i x| ≤ 2) (h0 : ∀ i, ∑ x, w x * f i x = 0)
    (L : I → ℝ) (hL₁ : ∀ i, 1 ≤ L i) (hL : ∑ i, Real.exp (-L i) ≤ 1)
    {n : ℕ} (hn : 0 < n) (hs : ∀ x, w x * (2*(n:ℝ)^2) ≤ 1) :
    ∃ S : Finset Ω, S.card = n ∧ (∀ x ∈ S, 0 < w x) ∧
      ∀ i, (∑ x ∈ S, f i x) ≤ 6*Real.sqrt (n*L i) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hp (i) : 0 < L i := lt_of_lt_of_le zero_lt_one (hL₁ i)
  let t (i : I) := min (Real.sqrt (n*L i)/(2*n)) (1/2)
  obtain ⟨S,hS,hwS,he⟩ := positive_series f w hw hf h0 L t
    (fun i => by have := hp i; unfold t; positivity) (fun i => min_le_right ..) hL hn hs
  refine ⟨S,hS,hwS,fun i => ?_⟩
  have hl := hp i
  have hq := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*L i)
  by_cases hi : L i ≤ n
  · have hle : Real.sqrt (n*L i) ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨hn'.le,by nlinarith⟩
    have ht : t i = Real.sqrt (n*L i)/(2*n) :=
      min_eq_left ((div_le_iff₀ (by positivity)).mpr (by linarith))
    apply le_of_mul_le_mul_left _ (show 0 < t i by rw [ht]; positivity)
    refine (he i).trans ?_
    rw [ht]
    field_simp
    rw [mul_comm (n:ℝ) (L i)] at hq
    nlinarith [mul_le_mul_of_nonneg_left (hL₁ i) hn'.le]
  · have hle : (n:ℝ) ≤ Real.sqrt (n*L i) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hb := Finset.sum_le_sum (s := S) fun x _ => (abs_le.mp (hf i x)).2
    rw [Finset.sum_const, hS, nsmul_eq_mul] at hb
    linarith

#print axioms distinct_discrepancy

theorem centered_discrepancy (f : I → Ω → ℝ) (w : Ω → ℝ)
    (hw : probability w) (hf : ∀ i x, |f i x| ≤ 1)
    (L : I → ℝ) (hL₁ : ∀ i, 1 ≤ L i) (hL : 2 * ∑ i, Real.exp (-L i) ≤ 1)
    {n : ℕ} (hn : 0 < n) (hs : ∀ x, w x * (2*(n:ℝ)^2) ≤ 1) :
    ∃ S : Finset Ω, S.card = n ∧ (∀ x ∈ S, 0 < w x) ∧
      ∀ i, |(∑ x ∈ S, f i x) - n * integral w (f i)| ≤ 6*Real.sqrt (n*L i) := by
  let a (i : I) (x : Ω) := f i x - integral w (f i)
  let g (i : Bool × I) (x : Ω) := if i.1 then a i.2 x else -a i.2 x
  have ha (i : I) (x : Ω) : |a i x| ≤ 2 := by
    have hb : |integral w (f i)| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hw.2.le)
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul, abs_of_nonneg (hw.1 y)]
      exact mul_le_of_le_one_right (hw.1 y) (hf i y)
    exact (abs_sub _ _).trans (by linarith [hf i x])
  have hz (i : I) : ∑ x, w x * a i x = 0 := by
    simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul, integral, sub_self]
  have hg (i : Bool × I) (x) : |g i x| ≤ 2 := by
    unfold g; split <;> simpa using ha i.2 x
  have hg0 (i : Bool × I) : ∑ x, w x * g i x = 0 := by
    rcases i with ⟨b,i⟩; cases b <;> simp [g,hz]
  have hL' : ∑ i : Bool × I, Real.exp (-L i.2) ≤ 1 := by
    simpa [Fintype.sum_prod_type, two_mul] using hL
  obtain ⟨S,hS,hp,he⟩ := distinct_discrepancy g w hw hg hg0 (fun i => L i.2)
    (fun i => hL₁ i.2) hL' hn hs
  refine ⟨S,hS,hp,fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · have hc := he (false,i)
    simp only [g, Bool.false_eq_true, ↓reduceIte, Finset.sum_neg_distrib, a,
      Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul] at hc
    linarith
  · simpa [g,a,Finset.sum_sub_distrib,hS,nsmul_eq_mul] using he (true,i)


#print axioms centered_discrepancy
end
end QuarterBarrier.Manuscript.ResidueSample
