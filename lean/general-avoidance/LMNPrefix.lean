import LMNBridge

/-!
# Connecting the low-degree approximation to the finite Bazzi–Razborov reduction
-/

open scoped BigOperators
open BooleanAnalysis

noncomputable section
namespace BazziRazborov

theorem uniform_fair (n k : ℕ) : KWiseFair k (uniform n) := by
  classical
  intro S b _
  let events := Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = b i)
  let E : {x : Cube n // ∀ i ∈ S, x i = b i} ≃ ((↑Sᶜ : Type) → Bool) :=
    { toFun := fun x j => x.val j.val
      invFun := fun y => ⟨fun i => if hi : i ∈ S then b i else y ⟨i, Finset.mem_compl.mpr hi⟩,
        fun i hi => dite_eq_left hi⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi, (x.property i hi).symm]
        · simp [hi]
      right_inv := fun y => by
        funext i
        have hi : i.val ∉ S := Finset.mem_compl.mp i.property
        simp [hi] }
  have hc : events.card = 2^(n-S.card) := by
    change (Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = b i)).card = _
    rw [← Fintype.card_subtype, Fintype.card_congr E]
    simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_coe]
  have hS : S.card ≤ n := by simpa using S.card_le_univ
  rw [uniform_expect]
  unfold BooleanAnalysis.expect
  have hsum : (∑ x : Cube n, ind (∀ i ∈ S, x i = b i)) = (events.card : ℝ) := by
    unfold ind
    calc
      _ = ∑ _x ∈ events, (1 : ℝ) := by
        simp only [events, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : ∀ i ∈ S, x i = b i
        · simp only [ite_eq_left hx]
        · simp only [ite_eq_right hx]
      _ = _ := by simp
  rw [hsum, hc]
  unfold uniformWeight
  push_cast
  have hp : ((2:ℝ)⁻¹)^n = ((2:ℝ)⁻¹)^S.card * ((2:ℝ)⁻¹)^(n-S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS]
  rw [hp, mul_assoc, ← mul_pow]
  norm_num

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

/-- An explicit parameterized form of Bazzi's theorem for general DNFs.
All approximation inputs have been discharged by the DNF specialization
of LMN above. With s,t logarithmic in m/error, k is quadratic in those logs. -/
theorem bazzi_dnf_bias (μ : Distribution (Cube n)) (A : Fin m → Term n)
    (k s t : ℕ) (hm : KWiseFair k μ)
    (hk : s + ((s+120*(max s 1)*(t+1)) + (s+120*(max s 1)*(t+1))) ≤ k) :
    |expect μ.mass (dnf fun i => (A i).holds) -
        expect (uniform n).mass (dnf fun i => (A i).holds)| ≤
          (m:ℝ)^3 * (2*(1/2:ℝ)^t) + (m:ℝ)*(1/2:ℝ)^s := by
  classical
  have H (i : Fin m) : ∃ g : Cube n → ℝ,
      DegreeLE n (120*(max s 1)*(t+1)) g ∧
      expect (uniform n).mass (fun x => (prefixOR (truncate A s) i x - g x)^2)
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
    simpa only [encodePrefix_eval, prefixOR] using he
  choose g hg he using H
  exact dnf_bias_of_truncated_prefix_approximation μ (uniform n) A g s
    (120*(max s 1)*(t+1)) k _ hk hm (uniform_fair n k) hg he

/-- A single natural-number parameter gives quadratic independence
and exponentially small error. -/
theorem bazzi_dnf_bias_power (μ : Distribution (Cube n)) (A : Fin m → Term n)
    (k r : ℕ) (hr : 0 < r) (hm : KWiseFair k μ)
    (hk : 3*r + 240*r*(r+1) ≤ k) :
    |expect μ.mass (dnf fun i => (A i).holds) -
        expect (uniform n).mass (dnf fun i => (A i).holds)| ≤
          (2*(m:ℝ)^3 + m)*(1/2:ℝ)^r := by
  have hmax : max r 1 = r := max_eq_left (by omega)
  have hEq : r + ((r+120*(max r 1)*(r+1)) + (r+120*(max r 1)*(r+1))) =
      3*r + 240*r*(r+1) := by rw [hmax]; ring
  have hb := bazzi_dnf_bias μ A k r r hm (hEq ▸ hk)
  exact hb.trans_eq (by ring)

#print axioms uniform_fair
#print axioms bazzi_dnf_bias
#print axioms bazzi_dnf_bias_power
end BazziRazborov
