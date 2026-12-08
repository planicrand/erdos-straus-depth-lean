import ESCDepthStretched_v7

/-! A width-sensitive CNF sandwich. Unlike the full Tal theorem, the bound
    depends on the maximum clause width. The CRT-produced CNFs already have
    width O(log(B)^2), so this suffices for the same stretched exponent.
    The proof uses the v7 DNF LMN theorem and direct pointwise Bazzi–Razborov
    sandwich construction, not LP duality or a new external input.
    Kernel verification of this new file is pending. -/

namespace PrimeAvoidanceWidth
open ESCDepthStretched (Bits Literal CNF cnfValue FourierPoly fourierChar expect uniform)
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

private theorem clause_term_iff {ι : Type*} {N : ℕ} (e : ι ≃ Fin N)
    (clause : List (Literal ι)) (a x : _root_.BazziRazborov.Cube N)
    (ha : ∀ l ∈ clause, a (e l.1) ≠ l.2) :
    (_root_.BazziRazborov.Term.mk ((clause.map (fun l => e l.1)).toFinset) a).holds x ↔
      ∀ l ∈ clause, x (e l.1) ≠ l.2 := by
  classical
  constructor
  · intro hx l hl
    have hm : e l.1 ∈ (clause.map (fun l => e l.1)).toFinset := by
      simp only [List.mem_toFinset,List.mem_map]
      exact ⟨l,hl,rfl⟩
    exact (hx (e l.1) hm) ▸ ha l hl
  · intro hx j hj
    simp only [List.mem_toFinset,List.mem_map] at hj
    obtain ⟨l,hl,rfl⟩ := hj
    have h1 := hx l hl
    have h2 := ha l hl
    cases h3 : x (e l.1) <;> cases h4 : a (e l.1) <;> cases h5 : l.2 <;> simp_all

/-- Remove tautological clauses and normalize the other negated clauses.
The output has at most as many terms as the original CNF has clauses. -/
private theorem cnf_to_terms {ι : Type*} {N : ℕ} (e : ι ≃ Fin N) (F : CNF ι)
    (w : ℕ) (hw : ∀ cl ∈ F, cl.length ≤ w) :
    ∃ m : ℕ, m ≤ F.length ∧ ∃ A : Fin m → _root_.BazziRazborov.Term N,
      (∀ i, (A i).support.card ≤ w) ∧
      ∀ b : Bits ι, cnfValue F b =
        1-_root_.BazziRazborov.dnf (fun i => (A i).holds) (fun j => b (e.symm j)) := by
  classical
  let bad (cl : List (Literal ι)) : Prop :=
    ∃ x : _root_.BazziRazborov.Cube N, ∀ l ∈ cl, x (e l.1) ≠ l.2
  let L := F.filter (fun cl => decide (bad cl))
  have hbad (i : Fin L.length) : bad (L.get i) := by
    have hi := List.get_mem L i
    have hh := (List.mem_filter.mp hi).2
    simpa using hh
  let a (i : Fin L.length) : _root_.BazziRazborov.Cube N := Classical.choose (hbad i)
  let A (i : Fin L.length) : _root_.BazziRazborov.Term N :=
    ⟨((L.get i).map (fun l => e l.1)).toFinset,a i⟩
  have ha (i : Fin L.length) : ∀ l ∈ L.get i, a i (e l.1) ≠ l.2 :=
    Classical.choose_spec (hbad i)
  refine ⟨L.length,by dsimp [L]; exact List.length_filter_le _ _,A,?_,?_⟩
  · intro i
    have hmem : L.get i ∈ F := (List.mem_filter.mp (List.get_mem L i)).1
    change (((L.get i).map (fun l => e l.1)).toFinset).card ≤ w
    calc
      _ ≤ ((L.get i).map (fun l => e l.1)).length := List.toFinset_card_le _
      _ = (L.get i).length := by simp
      _ ≤ w := hw _ hmem
  · intro b
    have hterm (i : Fin L.length) :
        (A i).holds (fun j => b (e.symm j)) ↔ ∀ l ∈ L.get i,b l.1 ≠ l.2 := by
      simpa [A] using clause_term_iff e (L.get i) (a i) (fun j => b (e.symm j)) (ha i)
    have hiff : (∃ i, (A i).holds (fun j => b (e.symm j))) ↔
        ∃ cl ∈ F, ∀ l ∈ cl, b l.1 ≠ l.2 := by
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨L.get i,(List.mem_filter.mp (List.get_mem L i)).1,(hterm i).mp hi⟩
      · rintro ⟨cl,hcl,hfail⟩
        have hb : bad cl := ⟨fun j => b (e.symm j),by simpa using hfail⟩
        have hl : cl ∈ L := List.mem_filter.mpr ⟨hcl,by simpa using hb⟩
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp hl
        exact ⟨i,(hterm i).mpr (by rw [hi]; exact hfail)⟩
    unfold cnfValue _root_.BazziRazborov.dnf _root_.BazziRazborov.ind
    rw [hiff]
    by_cases h : ∀ cl ∈ F, ∃ l ∈ cl,b l.1=l.2
    · have hh : ¬ ∃ cl ∈ F, ∀ l ∈ cl,b l.1 ≠ l.2 := by
        rintro ⟨cl,hcl,hfail⟩
        obtain ⟨l,hl,heq⟩ := h cl hcl
        exact hfail l hl heq
      rw [if_pos h, if_neg hh, sub_zero]
    · have hh : ∃ cl ∈ F, ∀ l ∈ cl,b l.1 ≠ l.2 := by
        have h' := h
        push Not at h'
        exact h'
      rw [if_neg h, if_pos hh, sub_self]

private def reindexBits {ι : Type*} {N : ℕ} (e : ι ≃ Fin N) :
    Bits ι ≃ _root_.BazziRazborov.Cube N where
  toFun b j := b (e.symm j)
  invFun x i := x (e i)
  left_inv b := by funext i; simp
  right_inv x := by funext j; simp

private theorem uniform_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (e : ι ≃ Fin N) (f : _root_.BazziRazborov.Cube N → ℝ) :
    expect uniform (fun b : Bits ι => f (reindexBits e b)) =
      _root_.BazziRazborov.expect ESCDepthBRBridge.cubeMass f := by
  classical
  unfold expect _root_.BazziRazborov.expect
  apply Fintype.sum_equiv (reindexBits e)
  intro b
  congr 1
  unfold uniform ESCDepthBRBridge.cubeMass
  rw [Fintype.card_congr (reindexBits e)]
  simp [_root_.BazziRazborov.Cube,Fintype.card_pi_const]

private theorem map_finset_back {ι : Type*} {N : ℕ} (e : ι ≃ Fin N)
    (S : Finset (Fin N)) : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  classical
  ext j
  simp [Finset.mem_map]

/-- Convert the library's polynomial degree predicate into the ESC Walsh
representation. The uniform L1 estimate supplies the coefficient cap. -/
private theorem fourier_of_degree {ι : Type*} [Fintype ι] {N k : ℕ}
    (e : ι ≃ Fin N) (f p : _root_.BazziRazborov.Cube N → ℝ)
    (hd : _root_.BazziRazborov.DegreeLE N k p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hle : ∀ x,p x ≤ f x)
    (he : _root_.BazziRazborov.expect ESCDepthBRBridge.cubeMass (fun x => f x-p x) ≤ 1) :
    ∃ P : FourierPoly ι, P.degreeLE k ∧
      (∀ b,P.eval b = p (reindexBits e b)) ∧
      (∀ S ∈ P.support, |P.coeff S| ≤ 2) := by
  classical
  obtain ⟨c,hzero,hrep⟩ := ESCDepthBRBridge.degree_walsh hd
  let V : Finset (Finset (Fin N)) := Finset.univ.filter (fun S => S.card ≤ k)
  let P : FourierPoly ι := ⟨V.map ⟨fun S => S.map e.symm.toEmbedding,by
    intro S T h
    have hh := congrArg (fun U : Finset ι => U.map e.toEmbedding) h
    simpa only [map_finset_back] using hh⟩,fun S => c (S.map e.toEmbedding)⟩
  refine ⟨P,?_,?_,?_⟩
  · intro S hS
    have hh := Finset.mem_map.mp hS
    obtain ⟨T,hT,rfl⟩ := hh
    change (T.map e.symm.toEmbedding).card ≤ k
    rw [Finset.card_map]
    exact (Finset.mem_filter.mp hT).2
  · intro b
    have hre : p (reindexBits e b) = ∑ S ∈ V,c S*ESCDepthBRBridge.walsh S (reindexBits e b) := by
      rw [hrep]
      symm
      apply Finset.sum_subset (Finset.subset_univ V)
      intro S _ hS
      have hh : k < S.card := by simpa [V] using hS
      simp [hzero S hh]
    rw [hre]
    unfold FourierPoly.eval
    dsimp only [P]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro S _
    change c ((S.map e.symm.toEmbedding).map e.toEmbedding) *
        fourierChar (S.map e.symm.toEmbedding) b =
      c S * ESCDepthBRBridge.walsh S (reindexBits e b)
    rw [map_finset_back]
    congr 1
    unfold fourierChar ESCDepthBRBridge.walsh ESCDepthBRBridge.sign
    rw [Finset.prod_map]
    rfl
  · intro S _
    exact ESCDepthBRBridge.lower_coeff_bound f p c hrep hf hle he (S.map e.toEmbedding)


private theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

private theorem small_prefix_error (m r : ℕ) (η : ℝ)
    (hη : 0 < η) (hη1 : η < 1)
    (hrlo : 8*(Real.log ((m:ℝ)+2)+Real.log η⁻¹) ≤ (r:ℝ)) :
    (m:ℝ)^3*(2*(1/2:ℝ)^r)+(m:ℝ)*(1/2:ℝ)^r ≤ η := by
  let T : ℝ := Real.log ((m:ℝ)+2)+Real.log η⁻¹
  change 8*T ≤ (r:ℝ) at hrlo
  have hmul : 4*T ≤ (r:ℝ)*Real.log 2 := by
    have hh := mul_le_mul hrlo log_two_half (by norm_num : (0:ℝ)≤1/2)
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
  calc
    _ = (2*(m:ℝ)^3+(m:ℝ))*(1/2:ℝ)^r := by ring
    _ ≤ (2*(m:ℝ)^3+(m:ℝ))*(η/((m:ℝ)+2))^4 :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ ((m:ℝ)+2)^4*(η/((m:ℝ)+2))^4 :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = η^4 := by field_simp
    _ ≤ η := hη4


/-- Direct lower sandwich of a CNF of maximum clause width w. The full
    arbitrary-width Tal estimate is not asserted here. -/
theorem bounded_cnf_sandwich (n t w : ℕ) (F : CNF (Fin n × Fin t))
    (hw : ∀ cl ∈ F, cl.length ≤ w) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ (k : ℕ) (P : FourierPoly (Fin n × Fin t)),
      (k:ℝ) ≤ 3000*((w:ℝ)+1)*(Real.log ((F.length:ℝ)+2)+Real.log η⁻¹) ∧
      P.degreeLE k ∧ (∀ b, P.eval b ≤ cnfValue F b) ∧
      expect uniform (fun b => cnfValue F b-P.eval b) ≤ η ∧
      (∀ S ∈ P.support, |P.coeff S| ≤ 2) := by
  classical
  let ι := Fin n × Fin t
  letI : DecidableEq ι := instDecidableEqProd
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  obtain ⟨m,hm,A,hAw,hcnf⟩ := cnf_to_terms e F w hw
  let ν := ESCDepthBRBridge.fairCube N
  let T : ℝ := Real.log ((m:ℝ)+2)+Real.log η⁻¹
  have hηinv : 1 ≤ η⁻¹ := (le_inv_comm₀ (by norm_num) hη).mpr (by simpa using hη1.le)
  have hlogη := Real.log_nonneg hηinv
  have hlogm : (1:ℝ)/2 ≤ Real.log ((m:ℝ)+2) :=
    log_two_half.trans (Real.log_le_log (by norm_num) (by
      have hm0 : (0:ℝ) ≤ m := by positivity
      linarith))
  have hT : (1:ℝ)/2 ≤ T := by dsimp [T]; linarith
  let r : ℕ := ⌈8*T⌉₊
  have hrlo : 8*T ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) ≤ 10*T := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 8*T by linarith)).le
    change (r:ℝ) ≤ 8*T+1 at h
    linarith
  let d : ℕ := 120*(max w 1)*(r+1)
  obtain ⟨g,hg,he⟩ := _root_.BazziRazborov.esc_prefix_approx N m w r ν A
    (ESCDepthBRBridge.fairCube_fair N N)
  obtain ⟨p,hp,hbelow,hgap⟩ := ESCDepthBRBridge.lower_of_prefix ν
    (_root_.BazziRazborov.truncate A w) g (2*(1/2:ℝ)^r)
    (_root_.BazziRazborov.truncate_degree A w) hg he
  have htr : _root_.BazziRazborov.truncate A w = fun i x => (A i).holds x := by
    funext i x
    simp [_root_.BazziRazborov.truncate, hAw i]
  rw [htr] at hbelow hgap
  let k := w+((w+d)+(w+d))
  let f : _root_.BazziRazborov.Cube N → ℝ := fun x =>
    1-_root_.BazziRazborov.dnf (fun i => (A i).holds) x
  have hf (x : _root_.BazziRazborov.Cube N) : 0 ≤ f x ∧ f x ≤ 1 := by
    unfold f _root_.BazziRazborov.dnf _root_.BazziRazborov.ind
    split_ifs <;> norm_num
  have hδ := small_prefix_error m r η hη hη1 hrlo
  have hgap' : _root_.BazziRazborov.expect ESCDepthBRBridge.cubeMass (fun x => f x-p x) ≤ η := by
    refine hgap.trans ?_
    linarith only [hδ, show 0 ≤ (m:ℝ)*(1/2:ℝ)^r by positivity]
  obtain ⟨P,hPk,hP,hcoeff⟩ := fourier_of_degree e f p hp hf hbelow (hgap'.trans hη1.le)
  refine ⟨k,P,?_,hPk,?_,?_,hcoeff⟩
  · have hr1 : (r:ℝ)+1 ≤ 12*T := by linarith
    have hw1 : (max w 1:ℕ) ≤ w+1 := by omega
    have hw1' : ((max w 1:ℕ):ℝ) ≤ (w:ℝ)+1 := by exact_mod_cast hw1
    have hp := mul_le_mul hw1' hr1 (by positivity : 0 ≤ (r:ℝ)+1)
      (by positivity : 0 ≤ (w:ℝ)+1)
    have hlin : 3*(w:ℝ) ≤ 6*((w:ℝ)+1)*T := by
      have hh := mul_le_mul_of_nonneg_left hT (show 0 ≤ 6*((w:ℝ)+1) by positivity)
      nlinarith only [hh]
    have hdegree : (k:ℝ) ≤ 3000*((w:ℝ)+1)*T := by
      have heq : (k:ℝ) = 3*(w:ℝ)+240*((max w 1:ℕ):ℝ)*((r:ℝ)+1) := by
        dsimp [k,d]
        norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        ring
      rw [heq]
      nlinarith only [hp,hlin,show 0 ≤ ((w:ℝ)+1)*T from
        mul_nonneg (by positivity) (by linarith)]
    have hlog : Real.log ((m:ℝ)+2) ≤ Real.log ((F.length:ℝ)+2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
    exact hdegree.trans (mul_le_mul_of_nonneg_left (by dsimp [T]; linarith)
      (by positivity : 0 ≤ 3000*((w:ℝ)+1)))
  · intro b
    rw [hP,hcnf]
    exact hbelow (reindexBits e b)
  · have heq : (fun b => cnfValue F b-P.eval b) =
        (fun b => f (reindexBits e b)-p (reindexBits e b)) := by
      funext b; rw [hcnf,hP]; rfl
    rw [heq]
    have hRe := uniform_reindex e (fun x => f x-p x)
    calc
      _ = _root_.BazziRazborov.expect ESCDepthBRBridge.cubeMass (fun x => f x-p x) := hRe
      _ ≤ _ := hgap'

/-- Specialization to the exact error used in the prime-counting proof. -/
theorem bounded_cnf_sandwich_exp (n t w : ℕ) (F : CNF (Fin n × Fin t))
    (hw : ∀ cl ∈ F, cl.length ≤ w) (H : ℝ) (hH : 1 ≤ H) :
    ∃ (k : ℕ) (P : FourierPoly (Fin n × Fin t)),
      (k:ℝ) ≤ 3000*((w:ℝ)+1)*(Real.log ((F.length:ℝ)+2)+10*H) ∧
      P.degreeLE k ∧ (∀ b, P.eval b ≤ cnfValue F b) ∧
      expect uniform (fun b => cnfValue F b-P.eval b) ≤ Real.exp (-10*H) ∧
      (∀ S ∈ P.support, |P.coeff S| ≤ 2) := by
  have hε : Real.exp (-10*H) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hlog : Real.log ((Real.exp (-10*H))⁻¹) = 10*H := by
    rw [← Real.exp_neg, Real.log_exp]
    ring
  simpa only [hlog] using bounded_cnf_sandwich n t w F hw (Real.exp (-10*H))
    (Real.exp_pos _) hε

#print axioms bounded_cnf_sandwich
#print axioms bounded_cnf_sandwich_exp
end
end PrimeAvoidanceWidth
