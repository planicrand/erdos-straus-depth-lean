import QuarterBarrier.Manuscript.MetricUpperProof

open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable

theorem critical_top_residual :
    ({u : ProfiniteUnits | critical u false = ⊤} : Set ProfiniteUnits) ∈ residual ProfiniteUnits ∧
    ({u : ProgressionUnits | critical u.val true = ⊤} : Set ProgressionUnits) ∈ residual ProgressionUnits := by
  obtain ⟨⟨S,hS,hSO,hSc⟩,T,hT,hTO,hTc⟩ := topological_contrast_proved
  exact ⟨Filter.mem_of_superset (residual_of_dense_Gδ hSO hS) hSc,
    Filter.mem_of_superset (residual_of_dense_Gδ hTO hT) hTc⟩

theorem critical_top_null_from_narrow_mass (hm : UnconditionalIndependentMass) :
    (∀ μ : Measure ProfiniteUnits, UniformCylinderLaw (fun n u => u.val n) μ →
      μ {u | critical u false = ⊤} = 0) ∧
    (∀ μ : Measure ProgressionUnits, UniformCylinderLaw (fun n u => u.val.val n) μ →
      μ {u | critical u.val true = ⊤} = 0) := by
  have h := metric_upper_from_narrow_mass hm
  have ht : ¬ (⊤ : EReal) ≤ ((1/3:ℝ):EReal) :=
    not_le_of_gt (EReal.coe_lt_top _)
  constructor
  · intro μ hμ
    have hk : ∀ᵐ u ∂μ, critical u false ≠ ⊤ :=
      (h.1 μ hμ).mono (fun u hu he => ht (he ▸ hu))
    simpa only [ae_iff,not_ne_iff] using hk
  · intro μ hμ
    have hk : ∀ᵐ u ∂μ, critical u.val true ≠ ⊤ :=
      (h.2 μ hμ).mono (fun u hu he => ht (he ▸ hu))
    simpa only [ae_iff,not_ne_iff] using hk

theorem beats_of_no_witness (u : ProfiniteUnits) (g : ℕ → ℝ) (p : ℕ)
    (h : ∀ R ≤ ⌈g p⌉₊, ¬ twistedWitness u p R) : beatsDepth u g p := by
  have hbound : (↑(⌈g p⌉₊ + 1) : WithTop ℕ) ≤ twistedDepth u p := by
    apply le_sInf
    rintro _ ⟨r,rfl,hr⟩
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hr' => h r hr' hr))
  unfold beatsDepth
  cases he : twistedDepth u p with
  | top => trivial
  | coe r =>
    rw [he] at hbound
    have hr := Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hbound)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hr)

theorem arbitrary_cutoff_residual_both (g : ℕ → ℝ) :
    ({u : ProfiniteUnits | oftenBeats u g false} : Set ProfiniteUnits) ∈ residual ProfiniteUnits ∧
    ({u : ProgressionUnits | oftenBeats u.val g true} : Set ProgressionUnits) ∈ residual ProgressionUnits := by
  let bound := fun p => ⌈g p⌉₊
  obtain ⟨S,hS,hSO,hSc⟩ := arbitrary_cutoff_residual_full bound
  constructor
  · apply Filter.mem_of_superset (residual_of_dense_Gδ hSO hS)
    intro u hu N
    obtain ⟨p,hpN,hp,hw⟩ := hSc u hu N
    exact ⟨p,hpN,hp,by simp,beats_of_no_witness u g p hw⟩
  · let A := fun N : ℕ => (Subtype.val ⁻¹' arbitraryTrial bound N true : Set ProgressionUnits)
    have hO n : IsOpen (A n) := (arbitrary_trial_open bound n true).preimage continuous_subtype_val
    have hd (n : ℕ) : Dense (A n) := by
      apply dense_iff_inter_open.mpr
      intro O hO' ⟨x,hx⟩
      let f : ProgressionUnits → ProfiniteUnits := Subtype.val
      have hf : Topology.IsInducing (fun x => (f x).val) :=
        let h₁ : Topology.IsInducing (Subtype.val : ProfiniteUnits → UnitProduct) := ⟨rfl⟩
        let h₂ : Topology.IsInducing (Subtype.val : ProgressionUnits → ProfiniteUnits) := ⟨rfl⟩
        h₁.comp h₂
      obtain ⟨m,hm840,hm⟩ := cylinder_basis f hf O hO' x hx
      obtain ⟨p,hpN,hp,hclass,u,hu,hs⟩ := cylinder_avoiding_extension m (x.val.val m) n bound
      have hup : u.val level840 = 1 := by
        rw [← u.property level840 m hm840,hu,x.val.property level840 m hm840]
        exact x.property
      have hmod : p % 840 = 1 := by
        have hz := congrArg (ZMod.castHom hm840 (ZMod 840)) hclass
        have hex : ZMod.castHom hm840 (ZMod 840) (((f x).val m)⁻¹).val = 1 := by
          have hunit : ZMod.unitsMap hm840 (((f x).val m)⁻¹) = 1 := by
            rw [map_inv]
            have hmap : ZMod.unitsMap (n := 840) hm840 ((f x).val m) = x.val.val level840 :=
              (f x).property level840 m hm840
            rw [hmap]
            change (x.val.val level840)⁻¹ = 1
            rw [x.property,inv_one]
          exact congrArg Units.val hunit
        rw [map_natCast,hex] at hz
        have hh := (ZMod.natCast_eq_natCast_iff' p 1 840).mp (by simpa using hz)
        simpa using hh
      exact ⟨⟨u,hup⟩,hm ⟨u,hup⟩ hu,⟨p,hpN,hp,fun _ => hmod,hs⟩⟩
    have hres : (⋂ n, A n) ∈ residual ProgressionUnits :=
      residual_of_dense_Gδ (IsGδ.iInter_of_isOpen hO) (dense_iInter_of_isOpen hO hd)
    apply Filter.mem_of_superset hres
    intro u hu N
    obtain ⟨p,hpN,hp,hprog,hs⟩ := Set.mem_iInter.mp hu N
    exact ⟨p,hpN,hp,hprog,beats_of_no_witness u.val g p hs⟩

#print axioms critical_top_residual
#print axioms critical_top_null_from_narrow_mass
#print axioms arbitrary_cutoff_residual_both
end
end QuarterBarrier.Manuscript
