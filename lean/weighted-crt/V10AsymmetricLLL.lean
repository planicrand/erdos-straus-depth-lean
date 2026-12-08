import ESCDepthFiniteLLL

/-! Division-free asymmetric local lemma on a finite space. -/
namespace V10AsymmetricLLL
open scoped BigOperators
open ESCDepthFiniteLLL
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

 theorem prod_anti {ι : Type*} [DecidableEq ι] (I J : Finset ι)
    (x : ι → ℝ) (h : J ⊆ I) (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    (∏ i ∈ I, (1-x i)) ≤ ∏ i ∈ J, (1-x i) := by
  classical
  have hu : J ∪ (I \ J) = I := Finset.union_sdiff_of_subset h
  have hd : Disjoint J (I \ J) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  have hp : (∏ i ∈ I \ J, (1-x i)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i hi; linarith [(hx i (Finset.mem_sdiff.mp hi).1).2]
    · intro i hi; linarith [(hx i (Finset.mem_sdiff.mp hi).1).1]
  have hn : 0 ≤ ∏ i ∈ J, (1-x i) :=
    Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hx i (h hi)).2
  rw [← hu, Finset.prod_union hd]
  simpa using mul_le_mul_of_nonneg_left hp hn

 theorem asymmetric {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a : Finset ι → ℝ) (p x : ι → ℝ) (adj : ι → ι → Prop)
    (ha : ∀ S, 0 ≤ a S) (ha0 : a ∅ = 1)
    (hloss : ∀ i S T, T ⊆ S → a S-a (insert i S) ≤ a T-a (insert i T))
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (hp : ∀ i ∈ I, p i ≤ x i * ∏ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), (1-x j))
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬adj i j) →
      a T-a (insert i T) = p i*a T) :
    (∏ i ∈ I, (1-x i)) ≤ a I := by
  classical
  have step : ∀ n : ℕ, ∀ S : Finset ι, S.card = n → S ⊆ I →
      ∀ i ∈ I, i ∉ S → (1-x i)*a S ≤ a (insert i S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hn hSI i hi hiS
      let T := S.filter (fun j => ¬adj i j)
      let D := S.filter (fun j => adj i j)
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hDS : D ⊆ S := Finset.filter_subset _ _
      have hTD : Disjoint T D := by
        rw [Finset.disjoint_left]
        intro j hjT hjD
        exact (Finset.mem_filter.mp hjT).2 (Finset.mem_filter.mp hjD).2
      have hpart : T ∪ D = S := by
        ext j; simp only [T,D,Finset.mem_union,Finset.mem_filter]; tauto
      have hDnear : D ⊆ I.filter (fun j => j ≠ i ∧ adj i j) := by
        intro j hj
        obtain ⟨hjS,hjA⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨hSI hjS,?_,hjA⟩
        intro he; exact hiS (he ▸ hjS)
      have chain : ∀ V : Finset ι, V ⊆ D →
          (∏ j ∈ V, (1-x j))*a T ≤ a (T ∪ V) := by
        intro V
        induction V using Finset.induction_on with
        | empty => intro _; simp
        | @insert j V hjV ihV =>
          intro hsub
          have hjD := hsub (Finset.mem_insert_self j V)
          have hjT : j ∉ T := fun hj => Finset.disjoint_left.mp hTD hj hjD
          have hVD : V ⊆ D := fun k hk => hsub (Finset.mem_insert_of_mem hk)
          let Z := T ∪ V
          have hjZ : j ∉ Z := by simp [Z,hjT,hjV]
          have hZS : Z ⊆ S := by
            intro k hk
            rcases Finset.mem_union.mp hk with hk|hk
            · exact hTS hk
            · exact hDS (hVD hk)
          have hjS := hDS hjD
          have hins : insert j Z ⊆ S := by
            intro k hk; rcases Finset.mem_insert.mp hk with rfl|hk
            · exact hjS
            · exact hZS hk
          have hlt : Z.card < n := by
            have h := Finset.card_le_card hins
            rw [Finset.card_insert_of_notMem hjZ,hn] at h
            omega
          have hr := ih Z.card hlt Z rfl (hZS.trans hSI) j (hSI hjS) hjZ
          have he : T ∪ insert j V = insert j Z := by
            ext k; simp only [Z,Finset.mem_union,Finset.mem_insert]; tauto
          rw [Finset.prod_insert hjV, he, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (ihV hVD)
            (sub_nonneg.mpr (hx j (hSI hjS)).2)).trans hr
      have hchain := chain D (by rfl)
      rw [hpart] at hchain
      have hprod := prod_anti _ D x hDnear (fun j hj=>hx j (Finset.mem_filter.mp hj).1)
      have hpn : p i ≤ x i * ∏ j ∈ D, (1-x j) :=
        (hp i hi).trans (mul_le_mul_of_nonneg_left hprod (hx i hi).1)
      have hbound : p i*a T ≤ x i*a S := by
        calc
          _ ≤ (x i*∏ j ∈ D, (1-x j))*a T := mul_le_mul_of_nonneg_right hpn (ha T)
          _ = x i*((∏ j ∈ D, (1-x j))*a T) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hchain (hx i hi).1
      have hI := hind i hi T (hTS.trans hSI) (fun h=>hiS (hTS h))
        (fun j hj=>(Finset.mem_filter.mp hj).2)
      have h := (hloss i S T hTS).trans (hI.le.trans hbound)
      linarith
  have hprod : ∀ S : Finset ι, S ⊆ I → (∏ i ∈ S, (1-x i)) ≤ a S := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [ha0]
    | @insert i S hiS ih =>
      intro hsub
      have hi := hsub (Finset.mem_insert_self i S)
      have hSI : S ⊆ I := fun j hj=>hsub (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hiS]
      exact (mul_le_mul_of_nonneg_left (ih hSI) (sub_nonneg.mpr (hx i hi).2)).trans
        (step S.card S rfl hSI i hi hiS)
  exact hprod I (by rfl)

 theorem finite_asymmetric {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (U : Finset Ω) (hU : U.Nonempty) (I : Finset ι) (bad : ι → Ω → Prop)
    (adj : ι → ι → Prop) (x : ι → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (hp : ∀ i ∈ I, ESCDepthFiniteLLL.u U bad i ≤ x i * ∏ j ∈ I.filter (fun j => j ≠ i ∧ adj i j), (1-x j))
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → (∀ j ∈ T, ¬adj i j) →
      ESCDepthFiniteLLL.mass U (ESCDepthFiniteLLL.hit U bad i T) =
      ESCDepthFiniteLLL.u U bad i * ESCDepthFiniteLLL.A U bad T) :
    (∏ i ∈ I, (1-x i)) ≤ ESCDepthFiniteLLL.A U bad I := by
  classical
  apply asymmetric I (A U bad) (u U bad) x adj
  · intro S; exact ESCDepthFiniteLLL.mass_nonneg _ _
  · have hpos : (U.card:ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
    have he : ESCDepthFiniteLLL.avoid U bad ∅ = U := by ext y; simp
    simp [ESCDepthFiniteLLL.A,ESCDepthFiniteLLL.mass,he,hpos]
  · intro i S T h; exact ESCDepthFiniteLLL.loss_mono U bad i h
  · exact hx
  · exact hp
  · intro i hi T hT hiT hnon
    rw [ESCDepthFiniteLLL.loss_eq]
    exact hind i hi T hT hiT hnon

end
end V10AsymmetricLLL
