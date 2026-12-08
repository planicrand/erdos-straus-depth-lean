import LMNPrefix
import ESCDepthBRBridge

/-! ESC-specific quantitative adapter to the supplied DNF-only LMN proof.
The normalization helpers below are from the supplied LMNPrefix.lean
(Apache-2.0, see LICENSE and NOTICE). No general AC⁰ theorem is needed.
The integrated v7 build checks this adapter. See v7-full-build.log. -/
open scoped BigOperators
open BooleanAnalysis
noncomputable section
namespace BazziRazborov
private def encodeTerm (a : Term n) : _root_.Term n :=
  a.support.toList.map fun i => ⟨i, !(a.bits i)⟩

private theorem literal_eval (x : Cube n) (b : Cube n) (i : Fin n) :
    Literal.eval ⟨i, !(b i)⟩ x = true ↔ x i = b i := by
  cases hx : x i <;> cases hb : b i <;> simp [Literal.eval, hx]

private theorem encodeTerm_eval (a : Term n) (x : Cube n) :
    _root_.Term.eval (encodeTerm a) x = true ↔ a.holds x := by
  simp only [_root_.Term.eval, List.all_eq_true, encodeTerm, List.mem_map, Term.holds]
  constructor
  · intro h i hi
    exact (literal_eval x a.bits i).mp
      (h ⟨i, !(a.bits i)⟩ ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  · rintro h l ⟨i,hi,rfl⟩
    exact (literal_eval x a.bits i).mpr (h i (Finset.mem_toList.mp hi))

private theorem encodeTerm_nodup (a : Term n) : (encodeTerm a).Nodup := by
  unfold encodeTerm
  apply List.Nodup.map (fun i j h => congrArg Literal.var h) a.support.nodup_toList

private theorem encodeTerm_unique (a : Term n) (l₁ l₂ : Literal n)
    (h₁ : l₁ ∈ encodeTerm a) (h₂ : l₂ ∈ encodeTerm a) (h : l₁.var = l₂.var) : l₁=l₂ := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h₁
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h₂
  change i = j at h
  subst j
  rfl

private def prefixIndices (A : Fin m → Term n) (s : ℕ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j < i ∧ (A j).support.card ≤ s)

private def encodePrefix (A : Fin m → Term n) (s : ℕ) (i : Fin m) : _root_.DNF n :=
  ⟨(prefixIndices A s i).toList.map (fun j => encodeTerm (A j))⟩

private theorem width_bound (F : List (_root_.Term n)) (w : ℕ)
    (h : ∀ t ∈ F, t.length ≤ w) : Depth2.width F ≤ w := by
  induction F with
  | nil => simp [Depth2.width]
  | cons a F ih =>
      change max a.length (Depth2.width F) ≤ w
      exact max_le (h a (by simp)) (ih (fun u hu => h u (by simp [hu])))

private theorem encodePrefix_width (A : Fin m → Term n) (s : ℕ) (i : Fin m) :
    (encodePrefix A s i).width ≤ max s 1 := by
  apply width_bound
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.2
  simpa [encodeTerm] using h.trans (le_max_left s 1)

private theorem encodePrefix_eval (A : Fin m → Term n) (s : ℕ) (i : Fin m) (x : Cube n) :
    (encodePrefix A s i).eval x = true ↔ ∃ j : Fin m, j < i ∧ truncate A s j x := by
  simp only [_root_.DNF.eval, List.any_eq_true, encodePrefix, List.mem_map]
  constructor
  · rintro ⟨t,⟨j,hj,rfl⟩,ht⟩
    have h := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    exact ⟨j,h.1,h.2,(encodeTerm_eval _ _).mp ht⟩
  · rintro ⟨j,hj,hs,ht⟩
    refine ⟨encodeTerm (A j), ⟨j, ?_, rfl⟩, (encodeTerm_eval _ _).mpr ht⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨by simp, hj, hs⟩)


/-- Full fairness determines the mass of each point. -/
private theorem full_fair_mass (n : ℕ) (ν : Distribution (Cube n))
    (hν : KWiseFair n ν) (x : Cube n) : ν.mass x = (uniform n).mass x := by
  classical
  have hx (y : Cube n) : (∀ i ∈ (Finset.univ : Finset (Fin n)), y i = x i) ↔ y = x := by
    constructor
    · intro h; funext i; exact h i (Finset.mem_univ i)
    · rintro rfl; simp
  have hm (μ : Distribution (Cube n)) :
      expect μ.mass (fun y => ind (∀ i ∈ (Finset.univ : Finset (Fin n)), y i = x i)) = μ.mass x := by
    unfold expect
    simp only [hx, ind]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have h := (hν Finset.univ x (by simp)).trans
    ((uniform_fair n n) Finset.univ x (by simp)).symm
  simpa only [hm] using h

/-- Approximation of truncated prefix ORs, using only DNF LMN. -/
theorem esc_prefix_approx (n m s t : ℕ) (ν : Distribution (Cube n))
    (A : Fin m → Term n) (hν : KWiseFair n ν) :
    ∃ g : Fin m → Cube n → ℝ,
      (∀ i, DegreeLE n (120*(max s 1)*(t+1)) (g i)) ∧
      (∀ i, expect ν.mass (fun x => (prefixOR (truncate A s) i x-g i x)^2)
        ≤ 2*(1/2:ℝ)^t) := by
  classical
  have hmass : ν.mass = (uniform n).mass := funext (full_fair_mass n ν hν)
  rw [hmass]
  have each (i : Fin m) : ∃ g : Cube n → ℝ,
      DegreeLE n (120*(max s 1)*(t+1)) g ∧
      expect (uniform n).mass (fun x => (prefixOR (truncate A s) i x-g x)^2)
        ≤ 2*(1/2:ℝ)^t := by
    obtain ⟨g,hg,he⟩ := dnf_low_degree_approximation (encodePrefix A s i) (max s 1) t
      (encodePrefix_width A s i) (by omega)
      (fun u hu => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
        intro l₁ h₁ l₂ h₂ h
        exact encodeTerm_unique (A j) l₁ l₂ h₁ h₂ h)
      (fun u hu => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
        exact encodeTerm_nodup (A j))
    refine ⟨g,hg,?_⟩
    simpa only [encodePrefix_eval,prefixOR] using he
  choose g hg he using each
  exact ⟨g,hg,he⟩

private theorem esc_log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

/-- Direct quadratic-log parameter selection for the supplied width-specific
LMN theorem. This does NOT assert the older, unnecessarily general PrefixLMN
interface, which had a logarithmic dependence on the width parameter. -/
theorem esc_quantitative_prefix : ESCDepthBRBridge.QuantitativePrefixApproximation := by
  classical
  refine ⟨30000,by norm_num,?_⟩
  intro n m ν A η hη hη1 hν
  let T : ℝ := Real.log ((m:ℝ)+2)+Real.log η⁻¹
  have hηinv : 1 ≤ η⁻¹ := (le_inv_comm₀ (by norm_num) hη).mpr (by simpa using hη1.le)
  have hlogη := Real.log_nonneg hηinv
  have hlogm : (1:ℝ)/2 ≤ Real.log ((m:ℝ)+2) :=
    esc_log_two_half.trans (Real.log_le_log (by norm_num) (by
      have hm0 : (0:ℝ) ≤ m := by positivity
      linarith))
  have hT : (1:ℝ)/2 ≤ T := by dsimp [T]; linarith
  let r : ℕ := ⌈8*T⌉₊
  have hrlo : 8*T ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) ≤ 10*T := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 8*T by linarith)).le
    change (r:ℝ) ≤ 8*T+1 at h
    linarith
  have hrpos : 0 < r := by
    by_contra hn
    have hz : r = 0 := by omega
    simp [hz] at hrlo
    linarith
  let d : ℕ := 120*(max r 1)*(r+1)
  let ε : ℝ := 2*(1/2:ℝ)^r
  obtain ⟨g,hg,he⟩ := esc_prefix_approx n m r r ν A hν
  refine ⟨r,d,ε,g,?_,hg,he,?_⟩
  · have hmax : max r 1 = r := max_eq_left (by omega)
    have hr1 : (r:ℝ)+1 ≤ 12*T := by linarith
    have hp := mul_le_mul hrhi hr1 (by positivity : 0 ≤ (r:ℝ)+1)
      (by linarith : 0 ≤ 10*T)
    dsimp [d]
    rw [hmax]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ T by linarith) (show 0 ≤ 2*T-1 by linarith)]
  · have hmul : 4*T ≤ (r:ℝ)*Real.log 2 := by
      have hh := mul_le_mul hrlo esc_log_two_half (by norm_num : (0:ℝ)≤1/2)
        (show 0≤(r:ℝ) by positivity)
      linarith
    have hexp : Real.exp (-T) = η/((m:ℝ)+2) := by
      dsimp [T]
      rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg,
        Real.exp_log (by positivity : (0:ℝ)<(m:ℝ)+2),
        Real.exp_log (by positivity : (0:ℝ)<η⁻¹),inv_inv]
      ring
    have htail : (1/2:ℝ)^r ≤ (η/((m:ℝ)+2))^4 := by
      have hrew : (1/2:ℝ)^r = Real.exp (-(r:ℝ)*Real.log 2) := by
        rw [show -(r:ℝ)*Real.log 2 = (r:ℝ)*(-Real.log 2) by ring,
          Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
        norm_num
      calc
        _ = Real.exp (-(r:ℝ)*Real.log 2) := hrew
        _ ≤ Real.exp (-4*T) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-T))^4 := by
          rw [show -4*T = (4:ℕ)*(-T) by push_cast; ring,Real.exp_nat_mul]
        _ = _ := by rw [hexp]
    have hm : 2*(m:ℝ)^3+(m:ℝ) ≤ ((m:ℝ)+2)^4 := by
      apply sub_nonneg.mp
      calc
        0 ≤ (m:ℝ)^4+6*(m:ℝ)^3+24*(m:ℝ)^2+31*(m:ℝ)+16 := by positivity
        _ = _ := by ring
    have hη2 : η^2 ≤ η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1.le)]
    have hη4 : η^4 ≤ η := by
      calc
        η^4 = (η^2)^2 := by ring
        _ ≤ η^2 := pow_le_pow_left₀ (by positivity) hη2 2
        _ ≤ η := hη2
    dsimp [ε]
    calc
      _ = (2*(m:ℝ)^3+(m:ℝ))*(1/2:ℝ)^r := by ring
      _ ≤ (2*(m:ℝ)^3+(m:ℝ))*(η/((m:ℝ)+2))^4 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ ((m:ℝ)+2)^4*(η/((m:ℝ)+2))^4 :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = η^4 := by field_simp
      _ ≤ η := hη4

#print axioms esc_prefix_approx
#print axioms esc_quantitative_prefix
end BazziRazborov
