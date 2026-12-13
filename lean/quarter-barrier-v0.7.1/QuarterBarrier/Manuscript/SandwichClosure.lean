import QuarterBarrier.Manuscript.DigitClosure
import QuarterBarrier.Manuscript.Bridges
import QuarterBarrier.Manuscript.ProductProof
import QuarterBarrier.Manuscript.FourierCountClosure
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Order

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

section FiniteAlphabet
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
variable {m : I → ℝ}

theorem sandwichSupport_mono {a b : ℝ} (h : a ≤ b) {f : (∀ i, X i) → ℝ}
    (hf : AlphabetSupport X m a f) : AlphabetSupport X m b f := by
  obtain ⟨c,hc,hzero,hdep⟩ := hf
  exact ⟨c,hc,fun S hS => hzero S (h.trans_lt hS),hdep⟩

theorem alphabetSupport_sum {J : Type*} [Fintype J] {D : ℝ}
    {f : J → (∀ i, X i) → ℝ} (hf : ∀ j, AlphabetSupport X m D (f j)) :
    AlphabetSupport X m D (fun x => ∑ j, f j x) := by
  classical
  choose a ha hb hc using hf
  refine ⟨fun S x => ∑ j, a j S x, ?_,?_,?_⟩
  · intro x
    simp_rw [ha]
    exact Finset.sum_comm
  · intro S hS x
    exact Finset.sum_eq_zero fun j _ => hb j S hS x
  · intro S x y h
    exact Finset.sum_congr rfl fun j _ => hc j S x y h

theorem alphabetSupport_single {S : Finset I} {D : ℝ} {f : (∀ i, X i) → ℝ}
    (hS : (∑ i ∈ S, m i) ≤ D) (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    AlphabetSupport X m D f := by
  classical
  refine ⟨fun U x => if U = S then f x else 0, ?_,?_,?_⟩
  · intro x
    simp
  · intro U hU x
    dsimp only
    split_ifs with he
    · subst U
      exact ((not_lt_of_ge hS) hU).elim
    · rfl
  · intro U x y h
    dsimp only
    split_ifs with he
    · subst U
      exact hf x y h
    · rfl

theorem alphabetSupport_one {D : ℝ} (hD : 0 ≤ D) :
    AlphabetSupport X m D (fun _ => 1) :=
  alphabetSupport_single (S := ∅) (by simpa using hD) (fun _ _ _ => rfl)

theorem alphabetSupport_one_sub {D : ℝ} {f : (∀ i, X i) → ℝ}
    (hD : 0 ≤ D) (hf : AlphabetSupport X m D f) :
    AlphabetSupport X m D (fun x => 1 - f x) := by
  classical
  obtain ⟨a,ha,h₁,h₂⟩ := alphabetSupport_one (X:=X) (m:=m) hD
  obtain ⟨b,hb,h₃,h₄⟩ := hf
  refine ⟨fun S x => a S x - b S x,?_,?_,?_⟩
  · intro x
    rw [Finset.sum_sub_distrib,← ha x,← hb x]
  · intro S hS x
    change a S x - b S x = 0
    rw [h₁ S hS x,h₃ S hS x,sub_zero]
  · intro S x y h
    change a S x - b S x = a S y - b S y
    rw [h₂ S x y h,h₄ S x y h]

theorem alphabetSupport_mul_test {D W : ℝ} (hm : ∀ i, 0 ≤ m i)
    {S : Finset I} {f g : (∀ i, X i) → ℝ}
    (hS : (∑ i ∈ S, m i) ≤ W) (hg : ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y)
    (hf : AlphabetSupport X m D f) :
    AlphabetSupport X m (D+W) (fun x => g x*f x) := by
  classical
  obtain ⟨a,ha,h₁,h₂⟩ := hf
  let b : Finset I → (∀ i, X i) → ℝ :=
    fun T x => ∑ U : Finset I, if U ∪ S = T then g x * a U x else 0
  refine ⟨b,?_,?_,?_⟩
  · intro x
    dsimp only [b]
    rw [Finset.sum_comm,ha x,Finset.mul_sum]
    simp
  · intro T hT x
    apply Finset.sum_eq_zero
    intro U _
    split_ifs with he
    · have ht : (∑ i ∈ U ∪ S, m i) ≤ (∑ i ∈ U, m i)+(∑ i ∈ S, m i) :=
        by
          have hh := Finset.sum_union_inter (f := m) (s₁ := U) (s₂ := S)
          linarith [Finset.sum_nonneg (s := U ∩ S) (fun i _ => hm i)]
      have hU : D < ∑ i ∈ U, m i := by
        rw [he] at ht
        linarith
      simp [h₁ U hU x]
    · rfl
  · intro T x y h
    apply Finset.sum_congr rfl
    intro U _
    split_ifs with he
    · rw [hg x y (fun i hi => h i (he ▸ Finset.mem_union_right _ hi)),
        h₂ U x y (fun i hi => h i (he ▸ Finset.mem_union_left _ hi))]
    · rfl

def singleTest (S : Finset I) (A : ∀ i, Set (X i)) (x : ∀ i, X i) : ℝ :=
  if ∀ i ∈ S, x i ∈ A i then 1 else 0

theorem singleTest_dep (S : Finset I) (A : ∀ i, Set (X i))
    (x y : ∀ i, X i) (h : ∀ i ∈ S, x i = y i) :
    singleTest S A x = singleTest S A y := by
  unfold singleTest
  have he : (∀ i ∈ S, x i ∈ A i) ↔ (∀ i ∈ S, y i ∈ A i) := by
    constructor <;> intro hx i hi
    · rw [← h i hi]; exact hx i hi
    · rw [h i hi]; exact hx i hi
  simp only [he]

theorem prefix_telescopes {s : ℕ} (c : Fin s → ℝ) :
    1 - ∏ j, (1-c j) =
      ∑ j : Fin s, c j * ∏ i : Fin j.val, (1-c (i.castLE (Nat.le_of_lt j.isLt))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
    have h := ih (fun j => c j.castSucc)
    have he (j : Fin s) (i : Fin j.val) :
        (i.castLE (Nat.le_of_lt j.isLt)).castSucc =
          i.castLE (Nat.le_of_lt j.castSucc.isLt) := by ext; rfl
    have hlast (i : Fin (Fin.last s).val) :
        i.castLE (Nat.le_of_lt (Fin.last s).isLt) = i.castSucc := by ext; rfl
    simp only [hlast]
    change 1 - (∏ i : Fin s, (1-c i.castSucc))*(1-c (Fin.last s)) =
      (∑ j : Fin s, c j.castSucc * ∏ i : Fin j.val, (1-c (i.castLE (Nat.le_of_lt j.isLt)).castSucc)) +
      c (Fin.last s)*(∏ i : Fin s, (1-c i.castSucc))
    rw [← h]
    ring

theorem prod_one_sub_singleTest {s : ℕ} (C : Fin s → Finset I)
    (A : Fin s → ∀ i, Set (X i)) (x : ∀ i, X i) :
    (∏ j, (1-singleTest (C j) (A j) x)) = 1-unionOfTests X C A x := by
  classical
  unfold unionOfTests
  by_cases h : ∃ j, ∀ i ∈ C j, x i ∈ A j i
  · obtain ⟨j,hj⟩ := h
    rw [if_pos ⟨j,hj⟩, sub_self]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by unfold singleTest; rw [if_pos hj,sub_self])
  · rw [if_neg h,sub_zero]
    apply Finset.prod_eq_one
    intro j _
    simp [singleTest,show ¬ (∀ i ∈ C j,x i ∈ A j i) from fun hj => h ⟨j,hj⟩]


theorem avg_le_avg {Y : Type*} [Fintype Y] {f g : Y → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonneg x))

theorem finite_alphabet_sandwich (hw : WeightedAlphabetMinorant) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (X : I → Type) [∀ i, Fintype (X i)]
        [∀ i, Nonempty (X i)] (m : I → ℝ) (W ξ : ℝ) (s : ℕ)
        (C : Fin s → Finset I) (A : Fin s → ∀ i, Set (X i)),
        (∀ i, 0 ≤ m i) → 0 < W → 0 < ξ → ξ < 1 → (∀ j, ∑ i ∈ C j, m i ≤ W) →
        let F₀ := fun x => 1-unionOfTests X C A x
        let D := K*W*(1+Real.log (s+2)+Real.log (1/ξ))
        ∃ lo hi : (∀ i, X i) → ℝ,
          (∀ x, lo x ≤ F₀ x ∧ F₀ x ≤ hi x) ∧
          avg (fun x => hi x-lo x) ≤ ξ ∧ AlphabetSupport X m D lo ∧ AlphabetSupport X m D hi := by
  classical
  obtain ⟨K,hK,hw⟩ := hw
  refine ⟨3*K+1,by positivity,?_⟩
  intro I _ _ X _ _ m W ξ s C A hm hW hξ hξ₁ hcost
  let Y := ∀ i, X i
  let η := ξ/(2*(s+1))
  let D₀ := K*W*(1+Real.log (s+2)+Real.log (1/η))
  let D := (3*K+1)*W*(1+Real.log (s+2)+Real.log (1/ξ))
  let v (x : Y) (j : Fin s) := singleTest (C j) (A j) x
  let P (k : ℕ) (hk : k ≤ s) (x : Y) :=
    ∏ i : Fin k, (1-v x (i.castLE hk))
  have hη : 0 < η := by dsimp [η]; positivity
  have hs : 1 ≤ (s:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hη₁ : η ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hs,hξ₁])
  have hD₀ : D₀+W ≤ D := by
    have hlogη : Real.log (1/η) ≤ 2*Real.log (s+2)+Real.log (1/ξ) := by
      have he : 1/η = (2*((s:ℝ)+1))*(1/ξ) := by dsimp [η]; field_simp [hξ.ne']
      rw [he,Real.log_mul (by positivity : 2*((s:ℝ)+1) ≠ 0) (by positivity : 1/ξ ≠ 0),
        Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (s:ℝ)+1 ≠ 0)]
      have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) s] : (2:ℝ) ≤ ↑s+2)
      have h2 := Real.log_le_log (by positivity : (0:ℝ) < ↑s+1) (by linarith : (s:ℝ)+1 ≤ ↑s+2)
      linarith
    have hl₁ := Real.log_nonneg (by linarith : (1:ℝ) ≤ ↑s+2)
    have hl₂ := Real.log_nonneg ((le_div_iff₀ hξ).mpr (by linarith : (1:ℝ)*ξ ≤ 1))
    unfold D₀ D
    calc
      _ ≤ K*W*(1+Real.log (s+2)+(2*Real.log (s+2)+Real.log (1/ξ)))+W :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (le_refl _)
      _ ≤ _ := by
        have hp : 0 ≤ K*W*(2+2*Real.log (1/ξ)) := by positivity
        have hq : 0 ≤ W*(Real.log (s+2)+Real.log (1/ξ)) := by positivity
        linarith only [show (3*K+1)*W*(1+Real.log (s+2)+Real.log (1/ξ)) -
          (K*W*(1+Real.log (s+2)+(2*Real.log (s+2)+Real.log (1/ξ)))+W) =
          K*W*(2+2*Real.log (1/ξ))+W*(Real.log (s+2)+Real.log (1/ξ)) by ring,
            hp,hq]
  have hDpos : 0 ≤ D := by
    have hl₁ := Real.log_nonneg (by linarith : (1:ℝ) ≤ ↑s+2)
    have hl₂ := Real.log_nonneg ((le_div_iff₀ hξ).mpr (by linarith : (1:ℝ)*ξ ≤ 1))
    dsimp [D]
    positivity
  have hchoose (k : ℕ) (hk : k ≤ s) :
      ∃ f : Y → ℝ, (∀ x, f x ≤ P k hk x) ∧ avg (fun x => P k hk x - f x) ≤ η ∧
        AlphabetSupport X m D₀ f := by
    obtain ⟨f,hf,hgap,hS⟩ := hw I X m W η k (fun j => C (j.castLE hk)) (fun j => A (j.castLE hk))
      hm hW hη hη₁ (fun j => hcost (j.castLE hk))
    have hEq (x : Y) : P k hk x = 1-unionOfTests X (fun j : Fin k => C (j.castLE hk))
        (fun j : Fin k => A (j.castLE hk)) x := prod_one_sub_singleTest _ _ _
    refine ⟨f,fun x => (hf x).trans (hEq x).ge,?_,?_⟩
    · simp only [hEq]
      exact hgap
    · apply sandwichSupport_mono _ hS
      have hk' : (k:ℝ) ≤ s := by exact_mod_cast hk
      have hl := Real.log_le_log (by positivity : (0:ℝ) < (k:ℝ)+2) (by linarith : (k:ℝ)+2 ≤ (s:ℝ)+2)
      exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
  obtain ⟨lo,hlo,hloGap,hloS⟩ := hchoose s le_rfl
  have hper j := hchoose ((j : Fin s).val) (Nat.le_of_lt j.isLt)
  choose pre hpre hpreGap hpreS using hper
  let hi (x : Y) := 1-∑ j, v x j*pre j x
  let F₀ (x : Y) := 1-unionOfTests X C A x
  have hF₀ (x : Y) : P s le_rfl x = F₀ x := by
    simpa [P,F₀,v] using prod_one_sub_singleTest C A x
  have htel (x : Y) : 1-F₀ x = ∑ j : Fin s, v x j*P j.val (Nat.le_of_lt j.isLt) x := by
    rw [← hF₀]
    simpa [P] using prefix_telescopes (v x)
  have hhi := upper_sandwich_prefix (weight : Y → ℝ) F₀ (fun j x => v x j)
    (fun j => P j.val (Nat.le_of_lt j.isLt)) pre weight_nonneg
    (by intro j x; unfold v singleTest; split_ifs <;> norm_num) hpre htel
  refine ⟨lo,hi,fun x => ⟨(hlo x).trans (hF₀ x).le,hhi.1 x⟩,?_,?_,?_⟩
  · have he : avg (fun x => hi x-lo x) = avg (fun x => hi x-F₀ x) + avg (fun x => F₀ x-lo x) := by
      unfold avg integral
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hu : avg (fun x => hi x-F₀ x) ≤ (s:ℝ)*η := by
      refine hhi.2.trans ?_
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) (fun j _ => hpreGap j)
      simpa [avg,Finset.sum_const,nsmul_eq_mul] using hsum
    have hl : avg (fun x => F₀ x-lo x) ≤ η := by simpa only [hF₀] using hloGap
    rw [he]
    have ht : (s:ℝ)*η+η = ξ/2 := by
      dsimp [η]
      field_simp
      <;> ring
    linarith only [hu,hl,ht,hξ]
  · exact sandwichSupport_mono ((le_add_of_nonneg_right hW.le).trans hD₀) hloS
  · apply alphabetSupport_one_sub hDpos
    apply alphabetSupport_sum
    intro j
    exact sandwichSupport_mono hD₀ (alphabetSupport_mul_test hm (hcost j)
      (singleTest_dep (C j) (A j)) (hpreS j))

#print axioms finite_alphabet_sandwich
end FiniteAlphabet
end
end QuarterBarrier.Manuscript

namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Keep only reduced residue classes; the progression constraints are
included in the same finite set, with duplicate tests removed. -/
def forbiddenCRT (B : ℕ) (progress : Bool) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 B) ×ˢ (Finset.range (B+1))).filter fun p =>
    p.2 < p.1 ∧ p.2.Coprime p.1 ∧
    (witnessAt p.1 (p.2 : ℤ) ∨ (progress = true ∧ p.1 = 840 ∧ p.2 ≠ 1))

theorem forbiddenCRT_card (B : ℕ) (progress : Bool) :
    (forbiddenCRT B progress).card ≤ (B+1)^2 := by
  unfold forbiddenCRT
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_range,Nat.card_Icc,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.sub_le ..)

theorem witnessAt_modEq {R a b : ℕ} (h : a ≡ b [MOD R]) :
    witnessAt R (a : ℤ) ↔ witnessAt R (b : ℤ) := by
  have he : (a:ℤ) ≡ (b:ℤ) [ZMOD R] := by exact_mod_cast h
  have transDvd (x y : ℤ) (hz : x ≡ y [ZMOD (R:ℤ)]) (t a : ℕ)
      (hD : (R:ℤ) ∣ x*t+a) : (R:ℤ) ∣ y*t+a := by
    have ht := (hz.mul_right (t:ℤ)).add_right (a:ℤ)
    exact Int.modEq_zero_iff_dvd.mp (ht.symm.trans (Int.modEq_zero_iff_dvd.mpr hD))
  constructor
  · rintro ⟨a',b',t,ha,hb,ht,hm,hd⟩
    exact ⟨a',b',t,ha,hb,ht,hm,transDvd _ _ he _ _ hd⟩
  · rintro ⟨a',b',t,ha,hb,ht,hm,hd⟩
    exact ⟨a',b',t,ha,hb,ht,hm,transDvd _ _ he.symm _ _ hd⟩

theorem forbiddenCRT_exact {B : ℕ} (hB : 840 ≤ B) (progress : Bool) (x : G B) :
    (∃ z ∈ forbiddenCRT B progress, x.val.val ≡ z.2 [MOD z.1]) ↔
      (TypeIIWitness B (x.val.val : ℤ) ∨ (progress = true ∧ x.val.val % 840 ≠ 1)) := by
  classical
  have hc {R : ℕ} (hR : 2 ≤ R) (hR' : R ≤ B) :
      (x.val.val % R).Coprime R :=
    by
      have hd : x.val.val.Coprime R :=
        (ZMod.val_coe_unit_coprime x).coprime_dvd_right (witness_dvd_level (by omega) hR')
      rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec R x.val.val,Nat.gcd_comm]
      exact hd
  constructor
  · rintro ⟨⟨R,r⟩,hz,he⟩
    obtain ⟨hmem,hr,_,hw⟩ := Finset.mem_filter.mp hz
    obtain ⟨hR,hR'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1
    rcases hw with hw | ⟨hp,rfl,hr₁⟩
    · obtain ⟨a,b,t,ha,hb,ht,heq,hd⟩ := (witnessAt_modEq he).mpr hw
      exact Or.inl ⟨a,b,t,R,ha,hb,ht,hR,hR',heq,hd⟩
    · exact Or.inr ⟨hp,fun hz => hr₁ ((Nat.mod_eq_of_lt hr).symm.trans ((show x.val.val % 840 = r % 840 from he).symm.trans hz))⟩
  · have hmod (R : ℕ) : x.val.val ≡ x.val.val % R [MOD R] := (Nat.mod_modEq _ _).symm
    intro hf
    rcases hf with ⟨a,b,t,R,ha,hb,ht,hR,hR',heq,hd⟩ | ⟨hp,hr⟩
    · refine ⟨(R,x.val.val % R), Finset.mem_filter.mpr ⟨?_,?_,hc hR hR',Or.inl ?_⟩,hmod R⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hR,hR'⟩,
          Finset.mem_range.mpr ((Nat.mod_lt _ (by omega)).trans_le (by omega))⟩
      · exact Nat.mod_lt _ (by omega)
      · exact (witnessAt_modEq (hmod R)).mp ⟨a,b,t,ha,hb,ht,heq,hd⟩
    · refine ⟨(840,x.val.val % 840), Finset.mem_filter.mpr ⟨?_,?_,hc (by decide) hB,Or.inr ⟨hp,rfl,hr⟩⟩,hmod _⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨show 2 ≤ (840:ℕ) by decide,hB⟩,
          Finset.mem_range.mpr ((Nat.mod_lt _ (by decide)).trans_le (by omega))⟩
      · exact Nat.mod_lt _ (by decide)

theorem forbiddenCRT_indicator {B : ℕ} (hB : 840 ≤ B) (progress : Bool) (x : G B) :
    F B progress x =
      if ∃ z ∈ forbiddenCRT B progress, x.val.val ≡ z.2 [MOD z.1] then 0 else 1 := by
  rw [if_congr (forbiddenCRT_exact hB progress x) rfl rfl]
  unfold F avoidance
  by_cases h : progress = true ∧ x.val.val % 840 ≠ 1
  · rw [if_pos h,if_pos (Or.inr h)]
  · rw [if_neg h]
    by_cases hw : TypeIIWitness B (x.val.val : ℤ)
    · rw [if_pos hw,if_pos (Or.inl hw)]
    · rw [if_neg hw,if_neg (not_or.mpr ⟨hw,h⟩)]

#print axioms forbiddenCRT_indicator
end
end QuarterBarrier.Manuscript

namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem avg_comp_equiv {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V)
    (f : V → ℝ) : avg (f ∘ e) = avg f := by
  unfold avg integral
  apply Fintype.sum_equiv e
  intro x
  rw [equiv_weight e x]
  rfl

theorem avg_diff {U : Type*} [Fintype U] (f g : U → ℝ) :
    avg (fun x => f x-g x) = avg f-avg g := by
  simp only [avg,integral,mul_sub,Finset.sum_sub_distrib]

theorem avg_abs_sandwich {U : Type*} [Fintype U] [Nonempty U] (F₀ lo hi : U → ℝ) {ξ : ℝ}
    (hξ : ξ ≤ 1) (hF : ∀ x, 0 ≤ F₀ x ∧ F₀ x ≤ 1)
    (hpts : ∀ x, lo x ≤ F₀ x ∧ F₀ x ≤ hi x) (hgap : avg (fun x => hi x-lo x) ≤ ξ) :
    avg (fun x => |lo x|) ≤ 2 ∧ avg (fun x => |hi x|) ≤ 2 := by
  have hf : avg F₀ ≤ 1 := (avg_le_avg (fun x => (hF x).2)).trans
    (show avg (fun _ : U => 1) ≤ 1 by
      rw [show avg (fun _ : U => 1) = 1 from by simpa [avg,integral] using (weight_total (A:=U))])
  constructor
  · have hpt (x : U) : |lo x| ≤ F₀ x+(hi x-lo x) := by
      exact abs_le.mpr ⟨by linarith [(hF x).1,(hpts x).2],by linarith [(hpts x).1,(hpts x).2]⟩
    have hm := avg_le_avg hpt
    have he : avg (fun x => F₀ x+(hi x-lo x)) = avg F₀ + avg (fun x => hi x-lo x) := by
      simp only [avg,integral,mul_add,Finset.sum_add_distrib]
    rw [he] at hm
    linarith
  · have hh (x : U) : |hi x| = hi x := abs_of_nonneg ((hF x).1.trans (hpts x).2)
    have he := avg_diff hi lo
    have hm := avg_le_avg (fun x => (hpts x).1)
    simp only [hh]
    linarith

theorem twoSided_from_weighted (hw : WeightedAlphabetMinorant) : TwoSidedApproximation := by
  classical
  obtain ⟨K,hK,h⟩ := finite_alphabet_sandwich hw
  refine ⟨max 2 (20*K),lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _),?_⟩
  intro B hB progress ξ hξ hξ₁
  have hBpos : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hL : 1 ≤ logB B := (Real.le_log_iff_exp_le hBpos).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ B)))
  obtain ⟨e,_,hc,ht,hchar⟩ := crtDigitCosts_proved B
  letI (i : Block B) : Fintype (digitAlphabet i) := by unfold digitAlphabet; infer_instance
  letI (i : Block B) : Nonempty (digitAlphabet i) := ⟨e 1 i⟩
  let T := forbiddenCRT B progress
  let s := T.card
  let idx : Fin s ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hs (j : Fin s) : 2 ≤ (idx j).val.1 ∧ (idx j).val.1 ≤ B ∧
      (idx j).val.2.Coprime (idx j).val.1 := by
    have h := Finset.mem_filter.mp (idx j).property
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp h.1).1).1,
      (Finset.mem_Icc.mp (Finset.mem_product.mp h.1).1).2,h.2.2.1⟩
  have htest j := ht (idx j).val.1 (idx j).val.2
    (witness_dvd_level (by have := (hs j).1; omega) (hs j).2.1) (hs j).2.2
  choose C A hcost hA using htest
  have hcost' (j : Fin s) : (∑ i ∈ C j, digitCost i) ≤ 4*logB B := by
    have hpos : (0:ℝ) < (idx j).val.1 := by exact_mod_cast (by have := (hs j).1; omega)
    exact (hcost j).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (by exact_mod_cast (hs j).2.1)) (by norm_num))
  have hEsc (x : G B) : F B progress x = 1-unionOfTests digitAlphabet C A (e x) := by
    rw [forbiddenCRT_indicator hB]
    unfold unionOfTests
    have he : (∃ j, ∀ i ∈ C j,e x i ∈ A j i) ↔
        ∃ z ∈ forbiddenCRT B progress, x.val.val ≡ z.2 [MOD z.1] := by
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨(idx j).val,(idx j).property,(hA j x).mpr hj⟩
      · rintro ⟨z,hz,hm⟩
        obtain ⟨j,hj⟩ := idx.surjective ⟨z,hz⟩
        exact ⟨j,(hA j x).mp (by rw [hj]; exact hm)⟩
    by_cases hx : ∃ j, ∀ i ∈ C j,e x i ∈ A j i
    · simp only [if_pos hx,if_pos (he.mp hx),sub_self]
    · simp only [if_neg hx,if_neg (fun hz => hx (he.mpr hz)),sub_zero]
  obtain ⟨a,b,hab,hgap,ha,hb⟩ := h (Block B) digitAlphabet digitCost (4*logB B) ξ s C A
    (fun i => (hc i).1) (by linarith) hξ hξ₁ hcost'
  let D := K*(4*logB B)*(1+Real.log (s+2)+Real.log (1/ξ))
  let lo := a ∘ e
  let hi := b ∘ e
  have hpts (x : G B) : lo x ≤ F B progress x ∧ F B progress x ≤ hi x := by
    rw [hEsc]; exact hab (e x)
  have hG : avg (fun x => hi x-lo x) ≤ ξ := by
    change avg ((fun z => b z-a z) ∘ e) ≤ ξ
    rw [avg_comp_equiv]
    exact hgap
  have hs₀ : s ≤ (B+1)^2 := forbiddenCRT_card B progress
  have hs₁ : (s:ℝ)+2 ≤ (B:ℝ)^4 := by
    have hu : (s:ℝ) ≤ ((B:ℝ)+1)^2 := by exact_mod_cast hs₀
    have htw : (3:ℝ) ≤ B := by exact_mod_cast (by omega : 3 ≤ B)
    have htB : (B:ℝ)+1 ≤ 2*B := by linarith
    have hBsq := pow_le_pow_left₀ (by positivity : 0 ≤ (B:ℝ)+1) htB 2
    have hsB : (9:ℝ) ≤ (B:ℝ)^2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) htw 2
      norm_num at this
      exact this
    have hx := mul_le_mul_of_nonneg_right hsB (sq_nonneg (B:ℝ))
    nlinarith only [hu,hBsq,hsB,hx]
  have hlogS := Real.log_le_log (by positivity : 0 < (s:ℝ)+2) hs₁
  rw [Real.log_pow] at hlogS
  have hlogξ := Real.log_nonneg ((le_div_iff₀ hξ).mpr (by linarith : (1:ℝ)*ξ ≤ 1))
  have hL₀ : 0 ≤ logB B := by linarith
  have hD : D ≤ (20*K)*logB B*(logB B+Real.log (1/ξ)) := by
    have hlogS' : Real.log ((s:ℝ)+2) ≤ 4*logB B := by simpa [logB] using hlogS
    have hh := mul_le_mul_of_nonneg_left
      (show 1+Real.log ((s:ℝ)+2)+Real.log (1/ξ) ≤ 5*(logB B+Real.log (1/ξ)) by linarith)
      (show 0 ≤ K*(4*logB B) by positivity)
    calc D ≤ K*(4*logB B)*(5*(logB B+Real.log (1/ξ))) := hh
         _ = _ := by ring
  have heα (f : (∀ i : Block B,digitAlphabet i) → ℝ) : (f ∘ e) ∘ e.symm = f := by
    funext x
    simp
  have hlow := hchar D lo (by simpa only [lo,heα] using ha)
  have hhigh := hchar D hi (by simpa only [hi,heα] using hb)
  have hF (x : G B) : 0 ≤ F B progress x ∧ F B progress x ≤ 1 := by
    rw [forbiddenCRT_indicator hB]
    split_ifs <;> norm_num
  obtain ⟨hmag₁,hmag₂⟩ := avg_abs_sandwich (F B progress) lo hi hξ₁.le hF hpts hG
  have hlogS₀ : 0 ≤ Real.log ((s:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have hD₀ : 0 ≤ D := mul_nonneg (mul_nonneg hK.le (by positivity)) (by linarith)
  refine ⟨D,lo,hi,hD₀,hD.trans ?_,hpts,hG,hlow,hhigh,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL₀) (by positivity)
  · calc
      _ ≤ Real.exp (2*D) * avg (fun x => |lo x|) := fourier_norm_le_exp_two_mul_avg_abs hlow
      _ ≤ max 2 (20*K)*Real.exp (2*D) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hmag₁.trans (le_max_left _ _)) (by positivity)
  · calc
      _ ≤ Real.exp (2*D) * avg (fun x => |hi x|) := fourier_norm_le_exp_two_mul_avg_abs hhigh
      _ ≤ max 2 (20*K)*Real.exp (2*D) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hmag₂.trans (le_max_left _ _)) (by positivity)

#print axioms twoSided_from_weighted
end
end QuarterBarrier.Manuscript
