import QuarterBarrier.FactorTwoV06
import QuarterBarrier.Manuscript.WeightedClosure

/-! Finite projection and boundary flux for the upper half of the v0.6
factor-two theorem. We work in the original local alphabets, using the
unnormalised orthogonal factors pᵢ − Yᵢ and 1 − pᵢ. This avoids all divisions,
including in the degenerate cases pᵢ = 0 or pᵢ = 1. -/

open scoped BigOperators
namespace QuarterBarrier.PaperV06.Stage
open QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

variable (S : Stage) {a : ℝ}

def badBit (i : S.I) (u : S.Ω i) : ℝ := if S.forbidden i u then 1 else 0

def hits (x : S.Assignment) : ℝ := ∑ i, S.badBit i (x i)

def price (J : Finset S.I) : ℝ := ∑ i ∈ J, S.cost i

def atoms (J : Finset S.I) : ℝ := ∏ i, if i ∈ J then S.p i else 1 - S.p i

def lowSets (D : ℝ) := Finset.univ.filter (fun J : Finset S.I => S.price J ≤ D)

def lowMass (D : ℝ) := ∑ J ∈ S.lowSets D, S.atoms J

def highMass (D : ℝ) := ∑ J : Finset S.I, if D < S.price J then S.atoms J else 0

def factor (J : Finset S.I) (i : S.I) (u : S.Ω i) : ℝ :=
  if i ∈ J then S.p i - S.badBit i u else 1 - S.p i

def mode (J : Finset S.I) (x : S.Assignment) : ℝ := ∏ i, S.factor J i (x i)

def project (D : ℝ) (x : S.Assignment) : ℝ := ∑ J ∈ S.lowSets D, S.mode J x

def flux (D : ℝ) := ∑ J ∈ S.lowSets D, S.atoms J *
  ∑ i, if i ∉ J ∧ D < S.price J + S.cost i then S.p i else 0

def squareLower (D : ℝ) (x : S.Assignment) := (1 - S.hits x) * S.project D x ^ 2

theorem atoms_sum : ∑ J, S.atoms J = 1 := by
  unfold atoms
  have h (J : Finset S.I) :
      (∏ i, if i ∈ J then S.p i else 1 - S.p i) =
        (∏ i ∈ J, S.p i) * ∏ i ∈ Jᶜ, (1 - S.p i) := by
    rw [Finset.prod_ite]
    have e : Finset.univ.filter (fun i => i ∉ J) = Jᶜ := by ext; simp
    simp [e]
  simp_rw [h]
  rw [← Fintype.prod_add S.p (fun i => 1 - S.p i)]
  simp

theorem mass_partition (D : ℝ) : S.lowMass D + S.highMass D = 1 := by
  unfold lowMass lowSets highMass
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← S.atoms_sum]
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : S.price J ≤ D <;> simp [← not_le, h]

theorem p_range (h : S.Valid a) (i : S.I) : 0 ≤ S.p i ∧ S.p i ≤ 1 := by
  unfold p
  constructor
  · exact Finset.sum_nonneg fun u _ => by split; exacts [(h.2.2.2 i u).le, le_rfl]
  · rw [← h.2.2.1 i]
    exact Finset.sum_le_sum fun u _ => by split; exacts [le_rfl, (h.2.2.2 i u).le]

theorem atoms_nonneg (h : S.Valid a) (J : Finset S.I) : 0 ≤ S.atoms J :=
  Finset.prod_nonneg fun i _ => by
    split
    · exact (S.p_range h i).1
    · exact sub_nonneg.mpr (S.p_range h i).2

theorem lowMass_range (h : S.Valid a) (D : ℝ) : 0 ≤ S.lowMass D ∧ S.lowMass D ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun J _ => S.atoms_nonneg h J, ?_⟩
  rw [← S.atoms_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun J _ _ =>
    S.atoms_nonneg h J

theorem eval_tensor (f : ∀ i : S.I, S.Ω i → ℝ) :
    S.expected (fun x => ∏ i, f i (x i)) = ∏ i, ∑ u, S.localWeight i u * f i u := by
  unfold expected
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i u => S.localWeight i u * f i u)).symm

private theorem eval_bool (h : S.Valid a) (i : S.I) (f : Bool → ℝ) :
    (∑ u, S.localWeight i u * f (S.forbidden i u)) =
      (1 - S.p i) * f false + S.p i * f true := by
  unfold p
  rw [← h.2.2.1 i, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  cases S.forbidden i u <;> simp

theorem mean_prod (h : S.Valid a) : S.mean = ∏ i, (1 - S.p i) := by
  have hg : S.allGood = fun x => ∏ i, if S.forbidden i (x i) = false then (1:ℝ) else 0 := by
    funext x
    simp [allGood, Finset.prod_boole]
  unfold mean
  rw [hg, S.eval_tensor (fun i u => if S.forbidden i u = false then 1 else 0)]
  apply Finset.prod_congr rfl
  intro i _
  simpa using S.eval_bool h i (fun b => if b = false then 1 else 0)

private theorem factor_dot (h : S.Valid a) (J K : Finset S.I) (i : S.I) :
    (∑ u, S.localWeight i u * (S.factor J i u * S.factor K i u)) =
      if i ∈ J ↔ i ∈ K then (1 - S.p i) * (if i ∈ J then S.p i else 1 - S.p i)
      else 0 := by
  let f (A : Finset S.I) (b : Bool) := if i ∈ A then S.p i - (if b then 1 else 0)
    else 1 - S.p i
  refine (S.eval_bool h i (fun b => f J b * f K b)).trans ?_
  by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [f, hj, hk] <;> ring

theorem mode_dot (h : S.Valid a) (J K : Finset S.I) :
    S.expected (fun x => S.mode J x * S.mode K x) =
      if J = K then S.mean * S.atoms J else 0 := by
  unfold mode
  simp_rw [← Finset.prod_mul_distrib]
  rw [S.eval_tensor (fun i u => S.factor J i u * S.factor K i u)]
  simp_rw [S.factor_dot h]
  rw [Finset.prod_ite_zero, Finset.prod_mul_distrib, S.mean_prod h]
  simp [atoms, Finset.ext_iff]

theorem mode_proj (h : S.Valid a) (D : ℝ) (J : Finset S.I) :
    S.expected (fun x => S.mode J x * S.project D x) =
      if S.price J ≤ D then S.mean * S.atoms J else 0 := by
  have eq : S.expected (fun x => S.mode J x * S.project D x) =
      ∑ K ∈ S.lowSets D, S.expected (fun x => S.mode J x * S.mode K x) := by
    unfold project expected
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [eq]
  simp [S.mode_dot h, lowSets]

theorem projection_energy (h : S.Valid a) (D : ℝ) :
    S.expected (fun x => S.project D x ^ 2) = S.mean * S.lowMass D := by
  have eq : S.expected (fun x => S.project D x ^ 2) =
      ∑ J ∈ S.lowSets D, S.expected (fun x => S.mode J x * S.project D x) := by
    unfold expected
    simp only [sq]
    conv_lhs => enter [2, x, 2, 1]; unfold project
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [eq, lowMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [S.mode_proj h, ite_eq_left (Finset.mem_filter.mp hJ).2]

theorem project_on_good (D : ℝ) {x : S.Assignment}
    (hx : ∀ i, S.forbidden i (x i) = false) : S.project D x = S.lowMass D := by
  unfold project lowMass mode factor badBit atoms
  simp [hx]

theorem squareLower_le (h : S.Valid a) (D : ℝ) (x : S.Assignment) :
    S.squareLower D x ≤ S.allGood x := by
  unfold squareLower allGood
  split
  · rename_i hx
    rw [S.project_on_good D hx]
    have hz : S.hits x = 0 := by simp [hits, badBit, hx]
    rw [hz, sub_zero, one_mul, sq]
    have hm := S.lowMass_range h D
    simpa using mul_le_mul hm.2 hm.2 hm.1 zero_le_one
  · rename_i hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hy : S.badBit i (x i) = 1 := by simp [badBit, Bool.eq_true_of_not_eq_false hi]
    have hs : 1 ≤ S.hits x := by
      rw [← hy]
      exact Finset.single_le_sum (f := fun j => S.badBit j (x j))
        (fun _ _ => by unfold badBit; split <;> norm_num) (Finset.mem_univ i)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sq_nonneg _)

theorem project_support {D : ℝ} (hD : 0 ≤ D) : S.SupportBudget D (S.project D) := by
  apply alphabetSupport_finset_sum (S.lowSets D) S.mode hD
  intro J hJ
  apply alphabetSupport_of_depends (S := J) (Finset.mem_filter.mp hJ).2
  intro x y hxy
  unfold mode
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · rw [hxy i hi]
  · simp [factor, hi]

theorem squareLower_support (ha : 0 < a) (h : S.Valid a) {D : ℝ} (hD : 0 ≤ D) :
    S.SupportBudget (2*D + S.scale) (S.squareLower D) := by
  have hm (i : S.I) : 0 ≤ S.cost i := (mul_pos ha h.1).le.trans (h.2.1 i).1
  have hc : S.SupportBudget S.scale S.hits := by
    apply alphabetSupport_finset_sum Finset.univ (fun i x => S.badBit i (x i)) h.1.le
    intro i _
    apply alphabetSupport_of_depends (S := {i}) (by simpa using (h.2.1 i).2)
    intro x y hxy
    rw [hxy i (Finset.mem_singleton_self i)]
  have hq := S.project_support hD
  rw [two_mul, add_comm]
  unfold squareLower
  simp only [sq]
  exact alphabetSupport_mul hm (alphabetSupport_sub (alphabetSupport_const 1 h.1.le) hc)
    (alphabetSupport_mul hm hq hq)

private theorem insert_mode (J : Finset S.I) (i : S.I) (hi : i ∉ J) (x : S.Assignment) :
    S.badBit i (x i) * S.mode J x =
      S.p i * S.mode J x - (1 - S.p i) * S.mode (insert i J) x ∧
    S.badBit i (x i) * S.mode (insert i J) x = - (S.badBit i (x i) * S.mode J x) := by
  have eq : (∏ j ∈ Finset.univ.erase i, S.factor (insert i J) j (x j)) =
      ∏ j ∈ Finset.univ.erase i, S.factor J j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [factor, (Finset.mem_erase.mp hj).1]
  unfold mode
  rw [← Finset.prod_erase_mul _ (fun j => S.factor J j (x j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => S.factor (insert i J) j (x j)) (Finset.mem_univ i), eq]
  simp only [factor, Finset.mem_insert_self, hi, ↓reduceIte, badBit]
  cases S.forbidden i (x i) <;> constructor <;> simp <;> ring

private theorem atoms_balance (J : Finset S.I) (i : S.I) (hi : i ∉ J) :
    S.p i * S.atoms J = (1 - S.p i) * S.atoms (insert i J) := by
  let f (A : Finset S.I) (j : S.I) := if j ∈ A then S.p j else 1 - S.p j
  have eq : (∏ j ∈ Finset.univ.erase i, f (insert i J) j) =
      ∏ j ∈ Finset.univ.erase i, f J j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [f, (Finset.mem_erase.mp hj).1]
  change S.p i * (∏ j, f J j) = (1 - S.p i) * ∏ j, f (insert i J) j
  rw [← Finset.prod_erase_mul _ (f J) (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (f (insert i J)) (Finset.mem_univ i), eq]
  simp [f, hi]
  ring

private theorem edge_out (h : S.Valid a) (D : ℝ) (J : Finset S.I)
    (hJ : S.price J ≤ D) (i : S.I) (hi : i ∉ J) :
    S.expected (fun x => S.badBit i (x i) * S.mode J x * S.project D x) =
      S.mean * S.atoms J * (if D < S.price J + S.cost i then S.p i else 0) := by
  have e : S.price (insert i J) = S.price J + S.cost i := by
    rw [price, Finset.sum_insert hi, add_comm]; rfl
  calc
    _ = S.p i * S.expected (fun x => S.mode J x * S.project D x) -
        (1 - S.p i) * S.expected (fun x => S.mode (insert i J) x * S.project D x) := by
          unfold expected
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          simp only [(S.insert_mode J i hi x).1]
          ring
    _ = _ := by
      rw [S.mode_proj h, S.mode_proj h, e]
      by_cases ht : S.price J + S.cost i ≤ D
      · simp only [hJ, ht, not_lt.mpr ht, ↓reduceIte]
        linear_combination S.mean * S.atoms_balance J i hi
      · simp only [hJ, ht, not_le.mp ht, ↓reduceIte]
        ring

private theorem edge_all (ha : 0 < a) (h : S.Valid a) (D : ℝ) (J : Finset S.I)
    (hJ : S.price J ≤ D) (i : S.I) :
    S.expected (fun x => S.badBit i (x i) * S.mode J x * S.project D x) =
      S.mean * S.atoms J * (if i ∉ J ∧ D < S.price J + S.cost i then S.p i else 0) := by
  by_cases hi : i ∈ J
  · have hcost : 0 ≤ S.cost i := (mul_pos ha h.1).le.trans (h.2.1 i).1
    have he : S.price (J.erase i) + S.cost i = S.price J :=
      Finset.sum_erase_add J S.cost hi
    have hle : S.price (J.erase i) ≤ D := by linarith
    have hneg (x : S.Assignment) :
        S.badBit i (x i) * S.mode J x =
        -(S.badBit i (x i) * S.mode (J.erase i) x) := by
      simpa only [Finset.insert_erase hi] using
        (S.insert_mode (J.erase i) i (Finset.notMem_erase _ _) x).2
    calc
      _ = -S.expected (fun x => S.badBit i (x i) * S.mode (J.erase i) x * S.project D x) := by
        simp only [hneg]
        unfold expected
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
      _ = _ := by
        rw [S.edge_out h D _ hle _ (Finset.notMem_erase _ _)]
        simp [hi, he, not_lt.mpr hJ]
  · simpa only [hi, not_false_eq_true, true_and] using S.edge_out h D J hJ i hi

/-- Equation (boundaryflux), without the normalisation by b. -/
theorem boundary_identity (ha : 0 < a) (h : S.Valid a) (D : ℝ) :
    S.expected (fun x => S.hits x * S.project D x ^ 2) = S.mean * S.flux D := by
  calc
    _ = ∑ J ∈ S.lowSets D, ∑ i, S.expected (fun x =>
          S.badBit i (x i) * S.mode J x * S.project D x) := by
      unfold expected
      conv_lhs =>
        enter [2, x]
        simp only [sq, ← mul_assoc (S.hits x)]
        rw [show S.hits x * S.project D x =
          ∑ J ∈ S.lowSets D, ∑ i, S.badBit i (x i) * S.mode J x by
            unfold hits project
            rw [Finset.mul_sum]
            simp_rw [Finset.sum_mul]]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [flux, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => S.edge_all ha h D J (Finset.mem_filter.mp hJ).2 i

theorem squareLower_mean (ha : 0 < a) (h : S.Valid a) (D : ℝ) :
    S.expected (S.squareLower D) = S.mean * (S.lowMass D - S.flux D) := by
  rw [mul_sub, ← S.projection_energy h, ← S.boundary_identity ha h]
  unfold expected squareLower
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem projection_error (h : S.Valid a) (D : ℝ) :
    S.expected (fun x => |S.project D x - S.allGood x| ^ 2) = S.mean * S.highMass D := by
  have hp (x : S.Assignment) :
      |S.project D x - S.allGood x| ^ 2 =
        S.project D x ^ 2 + (1 - 2 * S.lowMass D) * S.allGood x := by
    rw [sq_abs]
    unfold allGood
    split
    · rename_i hg
      rw [S.project_on_good D hg]; ring
    · ring
  calc
    _ = S.expected (fun x => S.project D x ^ 2) + (1 - 2 * S.lowMass D) * S.mean := by
      simp only [hp]
      unfold mean expected
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [S.projection_energy h]
      linear_combination - S.mean * S.mass_partition D

theorem flux_upper (h : S.Valid a) (D : ℝ) :
    S.flux D ≤ S.intensity * S.highMass (D - S.scale) := by
  unfold flux lowSets highMass
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J _
  have hA := S.atoms_nonneg h J
  have hI : 0 ≤ S.intensity := Finset.sum_nonneg fun i _ => (S.p_range h i).1
  by_cases hu : D - S.scale < S.price J
  · simp only [hu, ↓reduceIte]
    split
    · rw [mul_comm S.intensity]
      apply mul_le_mul_of_nonneg_left _ hA
      apply Finset.sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact (S.p_range h i).1
    · exact mul_nonneg hI hA
  · have he (i : S.I) : ¬D < S.price J + S.cost i := by
      linarith [not_lt.mp hu, (h.2.1 i).2]
    simp [he, hu]

theorem mean_nonneg (h : S.Valid a) : 0 ≤ S.mean := by
  rw [S.mean_prod h]
  exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (S.p_range h i).2

theorem highMass_antitone (h : S.Valid a) : Antitone S.highMass := by
  intro D E hDE
  unfold highMass
  apply Finset.sum_le_sum
  intro J _
  split_ifs with he hd
  · exact le_rfl
  · exact (hd (hDE.trans_lt he)).elim
  · exact S.atoms_nonneg h J
  · exact le_rfl

theorem squareLower_mean_lower (ha : 0 < a) (h : S.Valid a) (D : ℝ) :
    S.mean * (1 - (1 + S.intensity) * S.highMass (D - S.scale)) ≤
      S.expected (S.squareLower D) := by
  rw [S.squareLower_mean ha h]
  apply mul_le_mul_of_nonneg_left _ (S.mean_nonneg h)
  linarith [S.mass_partition D, S.flux_upper h D,
    S.highMass_antitone h (sub_le_self D h.1.le)]

theorem squareLower_L1 (h : S.Valid a) (D : ℝ) :
    S.expected (fun x => |S.squareLower D x - S.allGood x| ^ 1) =
      S.mean - S.expected (S.squareLower D) := by
  unfold mean expected
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [pow_one, abs_of_nonpos (sub_nonpos.mpr (S.squareLower_le h D x))]
  ring

/-- The two finite upper witnesses, on arbitrary alphabets and without
probability nondegeneracy requirements. -/
theorem upper_witnesses (ha : 0 < a) (h : S.Valid a) {D : ℝ} (hD : 0 ≤ D) :
    S.SupportBudget D (S.project D) ∧
    S.expected (fun x => |S.project D x - S.allGood x| ^ 2) = S.mean * S.highMass D ∧
    S.SupportBudget (2*D + S.scale) (S.squareLower D) ∧
    (∀ x, S.squareLower D x ≤ S.allGood x) ∧
    S.mean * (1 - (1 + S.intensity) * S.highMass (D - S.scale)) ≤
      S.expected (S.squareLower D) ∧
    S.expected (fun x => |S.squareLower D x - S.allGood x| ^ 1) ≤
      S.mean * ((1 + S.intensity) * S.highMass (D - S.scale)) := by
  refine ⟨S.project_support hD, S.projection_error h D, S.squareLower_support ha h hD,
    S.squareLower_le h D, S.squareLower_mean_lower ha h D, ?_⟩
  rw [S.squareLower_L1 h]
  linarith [S.squareLower_mean_lower ha h D]


/-- The exact product transform of the spectral distribution. -/
theorem price_mgf (r : ℝ) :
    (∑ J, S.atoms J * Real.exp (r * S.price J)) =
      ∏ i, (S.p i * Real.exp (r * S.cost i) + (1 - S.p i)) := by
  rw [Fintype.prod_add (fun i => S.p i * Real.exp (r * S.cost i)) (fun i => 1 - S.p i)]
  apply Finset.sum_congr rfl
  intro J _
  unfold atoms price
  rw [Finset.prod_ite, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  have e : Finset.univ.filter (fun i => i ∉ J) = Jᶜ := by ext; simp
  simp [e]
  ring

theorem price_mgf_upper (ha : 0 < a) (h : S.Valid a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ J, S.atoms J * Real.exp (t / S.scale * S.price J)) ≤
      Real.exp ((t + t^2) / S.scale * S.costIntensity) := by
  rw [S.price_mgf, costIntensity, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact add_nonneg (mul_nonneg (S.p_range h i).1 (Real.exp_pos _).le)
      (sub_nonneg.mpr (S.p_range h i).2)
  intro i _
  let x := t / S.scale * S.cost i
  have hn : 0 ≤ S.cost i := (mul_pos ha h.1).le.trans (h.2.1 i).1
  have hx : 0 ≤ x := mul_nonneg (div_nonneg ht h.1.le) hn
  have hxt : x ≤ t := by
    calc
      _ ≤ t / S.scale * S.scale :=
        mul_le_mul_of_nonneg_left (h.2.1 i).2 (div_nonneg ht h.1.le)
      _ = t := div_mul_cancel₀ t h.1.ne'
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |x| ≤ 1 by rw [abs_of_nonneg hx]; exact hxt.trans ht'))).2
  have hb : Real.exp x ≤ 1 + x + t*x := by nlinarith [mul_le_mul_of_nonneg_right hxt hx]
  apply le_trans _ (Real.add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_left hb (S.p_range h i).1
  unfold x at hh
  simp only [div_eq_mul_inv] at *
  linarith

/-- Direct Chernoff bound with an explicit parameter; no limiting argument. -/
theorem highMass_chernoff (ha : 0 < a) (h : S.Valid a) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) :
    S.highMass ((1 + 2*t) * S.costIntensity) ≤
      Real.exp (-(t^2 * (S.costIntensity / S.scale))) := by
  let D := (1 + 2*t) * S.costIntensity
  have H : S.highMass D * Real.exp (t / S.scale * D) ≤
      ∑ J, S.atoms J * Real.exp (t / S.scale * S.price J) := by
    rw [highMass, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro J _
    split
    · rename_i hD
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hD.le (div_nonneg ht h.1.le))) (S.atoms_nonneg h J)
    · rw [zero_mul]
      exact mul_nonneg (S.atoms_nonneg h J) (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t / S.scale * D))
  rw [← Real.exp_add, show -(t^2 * (S.costIntensity / S.scale)) + t / S.scale * D =
      (t + t^2) / S.scale * S.costIntensity by unfold D; ring]
  exact H.trans (S.price_mgf_upper ha h ht ht')

open Filter

def normCost := S.costIntensity / S.scale

def tilt := (Real.sqrt (Real.sqrt S.normCost))⁻¹

def truncation := (1 + 2*S.tilt) * S.costIntensity + S.scale

def upperCost := 2 * S.truncation + S.scale

theorem normCost_lower (h : S.Valid a) : a * S.intensity ≤ S.normCost := by
  unfold normCost intensity costIntensity
  rw [le_div_iff₀ h.1, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  convert mul_le_mul_of_nonneg_right (h.2.1 i).1 (S.p_range h i).1 using 1
  ring

theorem truncation_tail (ha : 0 < a) (h : S.Valid a) (hr : 1 ≤ S.normCost) :
    S.highMass (S.truncation - S.scale) ≤ Real.exp (-Real.sqrt S.normCost) := by
  have hrt : 1 ≤ Real.sqrt S.normCost := by
    simpa using Real.sqrt_le_sqrt hr
  have hrt' : 1 ≤ Real.sqrt (Real.sqrt S.normCost) := by
    simpa using Real.sqrt_le_sqrt hrt
  have ht : 0 ≤ S.tilt := by unfold tilt; positivity
  have ht' : S.tilt ≤ 1 := inv_le_one_of_one_le₀ hrt'
  have he : S.tilt ^ 2 * S.normCost = Real.sqrt S.normCost := by
    unfold tilt
    rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), inv_mul_eq_div, div_eq_iff (by linarith : Real.sqrt S.normCost ≠ 0),
      ← sq, Real.sq_sqrt (by linarith : 0 ≤ S.normCost)]
  rw [truncation, add_sub_cancel_right, ← he]
  exact S.highMass_chernoff ha h ht ht'

theorem upper_relative_mean (ha : 0 < a) (h : S.Valid a) (hr : 1 ≤ S.normCost)
    (hb : 0 < S.mean) :
    1 - (1 + S.normCost / a) * Real.exp (-Real.sqrt S.normCost) ≤
      S.expected (S.squareLower S.truncation) / S.mean ∧
      S.expected (S.squareLower S.truncation) / S.mean ≤ 1 := by
  have hi : 0 ≤ S.intensity := Finset.sum_nonneg fun i _ => (S.p_range h i).1
  have hl : S.intensity ≤ S.normCost / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact S.normCost_lower h
  constructor
  · rw [le_div_iff₀ hb, mul_comm]
    apply le_trans _ (S.squareLower_mean_lower ha h S.truncation)
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply sub_le_sub_left
    exact (mul_le_mul_of_nonneg_left (S.truncation_tail ha h hr) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · rw [div_le_iff₀ hb, one_mul]
    unfold mean expected
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (S.squareLower_le h _ x)
      (Finset.prod_nonneg fun i _ => (h.2.2.2 i (x i)).le)

theorem truncation_nonneg (h : S.Valid a) (hr : 1 ≤ S.normCost) : 0 ≤ S.truncation := by
  have hn := h.1
  have hc : 0 < S.costIntensity := (div_pos_iff_of_pos_right hn).mp
    (show 0 < S.normCost by linarith)
  unfold truncation tilt
  positivity

theorem upperCost_ratio (h : S.Valid a) (hr : 1 ≤ S.normCost) :
    S.upperCost / S.costIntensity = 2 + 4 * S.tilt + 3 * S.normCost⁻¹ := by
  have hc : 0 < S.costIntensity := (div_pos_iff_of_pos_right h.1).mp
    (show 0 < S.normCost by linarith)
  unfold upperCost truncation normCost
  rw [inv_div]
  field_simp
  ring

variable (F : ℕ → Stage)

theorem normCost_diverges (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop) :
    Tendsto (fun n => (F n).normCost) atTop atTop :=
  tendsto_atTop_mono' atTop (Eventually.of_forall fun n => (F n).normCost_lower (hv n))
    (hi.const_mul_atTop ha)

theorem upperCost_converges (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop) :
    Tendsto (fun n => (F n).upperCost / (F n).costIntensity) atTop (nhds 2) := by
  have hu := normCost_diverges F ha hv hi
  have ht : Tendsto (fun n => (F n).tilt) atTop (nhds 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hu)).inv_tendsto_atTop
  have hs : Tendsto (fun n => (F n).normCost⁻¹) atTop (nhds 0) := hu.inv_tendsto_atTop
  have hh := ((tendsto_const_nhds (x := (2:ℝ))).add (ht.const_mul 4)).add (hs.const_mul 3)
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with n hn
  exact ((F n).upperCost_ratio (hv n) hn).symm

theorem mean_eventually_pos (hv : ∀ n, (F n).Valid a)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε) :
    ∀ᶠ n in atTop, 0 < (F n).mean := by
  filter_upwards [hp 1 one_pos] with n hn
  rw [(F n).mean_prod (hv n)]
  exact Finset.prod_pos fun i _ => sub_pos.mpr (hn i)

theorem upperMean_converges (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε) :
    Tendsto (fun n => (F n).expected ((F n).squareLower (F n).truncation) / (F n).mean)
      atTop (nhds 1) := by
  have hu := normCost_diverges F ha hv hi
  have hsq := Real.tendsto_sqrt_atTop.comp hu
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).add
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hsq).div_const a)
  have hl : Tendsto (fun n => 1 - (1 + (F n).normCost / a) *
      Real.exp (-Real.sqrt (F n).normCost)) atTop (nhds 1) := by
    have hh' := (tendsto_const_nhds (x := (1:ℝ))).sub hh
    simp only [zero_div, add_zero, sub_zero] at hh'
    apply hh'.congr'
    filter_upwards [hu.eventually (eventually_ge_atTop 0)] with n hn
    simp only [Function.comp_apply, Real.sq_sqrt hn]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hu.eventually (eventually_ge_atTop 1), mean_eventually_pos F hv hp]
      with n hn hb
    exact ((F n).upper_relative_mean ha (hv n) hn hb).1
  · filter_upwards [hu.eventually (eventually_ge_atTop 1), mean_eventually_pos F hv hp]
      with n hn hb
    exact ((F n).upper_relative_mean ha (hv n) hn hb).2

/-- The complete near-full-mean existence clause of `SharpFactorTwo`.
A single explicit sequence uses t = (m/L)^(-1/4) and D = (1+2t)m + L
for the projection, hence budget 2D + L for the minorant. -/
theorem sharpFactorTwo_upper (ha : 0 < a) (hv : ∀ n, (F n).Valid a)
    (hi : Tendsto (fun n => (F n).intensity) atTop atTop)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (F n).p i < ε) :
    ∃ (D : ℕ → ℝ) (f : ∀ n, (F n).Assignment → ℝ),
      (∀ᶠ n in atTop, 0 ≤ D n ∧ (F n).SupportBudget (D n) (f n) ∧
        (∀ x, f n x ≤ (F n).allGood x) ∧ 0 < (F n).expected (f n)) ∧
      Tendsto (fun n => D n/(F n).costIntensity) atTop (nhds 2) ∧
      Tendsto (fun n => (F n).expected (f n)/(F n).mean) atTop (nhds 1) := by
  have hb := upperMean_converges F ha hv hi hp
  refine ⟨fun n => (F n).upperCost, fun n => (F n).squareLower (F n).truncation,
    ?_, upperCost_converges F ha hv hi, hb⟩
  filter_upwards [(normCost_diverges F ha hv hi).eventually (eventually_ge_atTop 1),
    mean_eventually_pos F hv hp, hb.eventually (lt_mem_nhds one_pos)] with n hn hm hpos
  have hd := (F n).truncation_nonneg (hv n) hn
  refine ⟨add_nonneg (mul_nonneg (by norm_num) hd) (hv n).1.le,
    (F n).squareLower_support ha (hv n) hd, (F n).squareLower_le (hv n) _, ?_⟩
  exact (div_pos_iff_of_pos_right hm).mp hpos
end
end QuarterBarrier.PaperV06.Stage
