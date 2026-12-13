import QuarterBarrier.V06WaveResidue
import QuarterBarrier.V06WaveResidueGrowth

open Filter
namespace QuarterBarrier.Manuscript.ResidueSample
noncomputable section

/-- The abstract CRT residue sets in v0.6, not a statement about primes. -/
theorem residue_sets_proved (ho : FourierObstruction) (hc : SharpCRTExponent) : ResidueSets := by
  intro α ha ha'
  refine ⟨25,by norm_num,?_⟩
  intro ε he
  obtain ⟨c,hc₀,B₀,_,hobs⟩ := ho
  obtain ⟨C,hC,B₁,_,hm⟩ := hc.1
  filter_upwards [cubic_scalar_budgets ha ha' hc₀ hC he (max B₀ B₁)] with X h
  rcases h with ⟨hX,hB,hn,hsize,hbias,hfreq⟩
  apply two_residue_sets_at _ hX hn
    (hobs _ ((le_max_left _ _).trans hB)).1 hsize (by simpa only [neg_mul] using hbias)
  refine hfreq.trans ?_
  exact mul_le_mul_of_nonneg_left (hm _ ((le_max_right _ _).trans hB)).1 (by positivity)

#print axioms residue_sets_proved

end
end QuarterBarrier.Manuscript.ResidueSample
