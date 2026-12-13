import QuarterBarrier.V06Wave5RoughAffine

/-! Extraction of the quotient progression in the largest dyadic variable. -/
namespace QuarterBarrier.Manuscript.LowerCRT.Progression
noncomputable section
attribute [local instance] Classical.propDecidable

def length (N h : ℕ) : ℕ := N/h + 1

structure Valid (N m h v₀ D : ℕ) : Prop where
  base : N ≤ v₀ ∧ v₀ < N + h
  identity : 4*m*v₀ = h*D+1
  cop : IsCoprime ((4*m:ℕ) : ℤ) (D:ℤ)
  span : N ≤ h*length N h ∧ h*length N h ≤ 2*N
  large : 4 ≤ length N h
  quotient : ∀ u, 4*m*(v₀ + h*u) = h*(4*m*u+D)+1
  bounds : ∀ u < length N h, 1 ≤ affineValue (4*m) D u ∧
    affineValue (4*m) D u ≤ (length N h:ℤ)^6
  cover : ∀ v, N ≤ v → v < 2*N → h ∣ 4*m*v-1 →
    ∃ u < length N h, v = v₀ + h*u

private lemma sizes {N h : ℕ} (hN : 64 ≤ N) (hh : 0 < h) (hc : h^3 ≤ N) :
    N ≤ h*length N h ∧ h*length N h ≤ 2*N ∧ 4 ≤ length N h ∧
    64*N^3 ≤ (length N h)^6 := by
  have he : 4*h ≤ N := by
    by_cases hx : 2 ≤ h
    · have h2 : 4 ≤ h^2 := by nlinarith
      exact (Nat.mul_le_mul_right h h2).trans (by rw [← pow_succ]; exact hc)
    · omega
  have hlo : N ≤ h*length N h := by
    rw [length,Nat.mul_add,mul_one]
    have := Nat.div_add_mod N h
    have := Nat.mod_lt N hh
    omega
  have hhi : h*length N h ≤ 2*N := by
    rw [length,Nat.mul_add,mul_one,mul_comm h]
    have := Nat.div_mul_le_self N h
    omega
  have hu : 4 ≤ length N h := by
    have hx := (Nat.le_div_iff_mul_le hh).mpr he
    unfold length; omega
  have hu2 : N^2 ≤ (length N h)^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < N by omega)
    calc
      N*N^2 = N^3 := by ring
      _ ≤ (h*length N h)^3 := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr
  refine ⟨hlo,hhi,hu,?_⟩
  calc
    _ ≤ N*N^3 := by gcongr
    _ = (N^2)^2 := by ring
    _ ≤ ((length N h)^3)^2 := by gcongr
    _ = _ := by ring

theorem extract {N m h v : ℕ} (hN : 64 ≤ N) (hm : 0 < m) (hm' : m ≤ 4*N^2)
    (hh : 0 < h) (hc : h^3 ≤ N) (hv : N ≤ v) (hd : h ∣ 4*m*v-1) :
    ∃ v₀ D, Valid N m h v₀ D := by
  obtain ⟨hl,hu,h4,h6⟩ := sizes hN hh hc
  let v₀ := N + (v-N)%h
  have hlo : N ≤ v₀ := Nat.le_add_right _ _
  have hhi : v₀ < N + h := Nat.add_lt_add_left (Nat.mod_lt _ hh) N
  have hev : v₀ ≡ v [MOD h] := by
    simpa [Nat.add_sub_of_le hv] using (Nat.mod_modEq (v-N) h).add_left N
  have hp (w : ℕ) (hw : N ≤ w) : 1 ≤ 4*m*w := by
    have : 0 < w := by omega
    exact Nat.succ_le_of_lt (by positivity)
  have hb : 1 ≡ 4*m*v₀ [MOD h] :=
    ((Nat.modEq_iff_dvd' (hp v hv)).mpr hd).trans (hev.symm.mul_left _)
  obtain ⟨D,he⟩ := (Nat.modEq_iff_dvd' (hp v₀ hlo)).mp hb
  have hm1 := hp v₀ hlo
  have hD : 4*m*v₀ = h*D+1 := by omega
  have hcop : IsCoprime ((4*m:ℕ) : ℤ) (D:ℤ) := by
    refine ⟨v₀,-(h:ℤ),?_⟩
    have hi : ((4*m:ℕ):ℤ) * v₀ = h * (D:ℤ) + 1 := by exact_mod_cast hD
    linarith
  have heq (u : ℕ) : 4*m*(v₀+h*u) = h*(4*m*u+D)+1 := by
    rw [Nat.mul_add,hD]; ring
  refine ⟨v₀,D,⟨hlo,hhi⟩,hD,hcop,⟨hl,hu⟩,h4,heq,?_,?_⟩
  · intro u hu'
    have hi := heq u
    have hn : 1 ≤ N := by omega
    have hlow : 4 ≤ 4*m*(v₀+h*u) := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) (show 1 ≤ v₀+h*u by omega)
    have hpos : 1 ≤ 4*m*u+D := by
      by_contra! he
      rw [show 4*m*u+D = 0 by omega,mul_zero] at hi
      omega
    have hmax : v₀+h*u ≤ 4*N := by
      have := Nat.mul_le_mul_left h (show u+1 ≤ length N h from hu')
      rw [Nat.mul_add,mul_one] at this
      omega
    have hupper : 4*m*u+D ≤ (length N h)^6 := by
      calc
        _ ≤ h*(4*m*u+D) := Nat.le_mul_of_pos_left _ hh
        _ ≤ 4*m*(v₀+h*u) := by omega
        _ ≤ 4*(4*N^2)*(4*N) := by gcongr
        _ = 64*N^3 := by ring
        _ ≤ _ := h6
    unfold affineValue
    exact ⟨by exact_mod_cast hpos,by exact_mod_cast hupper⟩
  · intro w hw hw' hd'
    have hw1 := (Nat.modEq_iff_dvd' (hp w hw)).mpr hd'
    have hw2 : v₀ ≡ w [MOD h] := by
      have hx := (hb.symm.trans hw1).mul_left v₀
      have hx' (a : ℕ) : a ≡ v₀*(4*m*a) [MOD h] := by
        simpa [mul_assoc,mul_left_comm,mul_comm] using hb.mul_right a
      exact (hx' v₀).trans (hx.trans (hx' w).symm)
    have hx := (hw2.sub_right hlo hw)
    have he : (v-N)%h = (w-N)%h := by
      simpa [v₀,Nat.ModEq,Nat.mod_mod] using hx
    refine ⟨(w-N)/h, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)),?_⟩
    unfold v₀
    rw [he,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hw]

#print axioms extract


def quotient (m h v : ℕ) := (4*m*v-1)/h

lemma extraction_sum {N m h v₀ D : ℕ} (a : Valid N m h v₀ D) (hh : 0 < h)
    (I J : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hI : ∀ v ∈ I, N ≤ v ∧ v < 2*N ∧ h ∣ 4*m*v-1)
    (hJ : ∀ v ∈ I, ∀ u < length N h, v = v₀+h*u → u ∈ J) :
    ∑ v ∈ I, f (quotient m h v) ≤ ∑ u ∈ J, f (affineValue (4*m) D u).toNat := by
  let p (u : ℕ) := v₀+h*u
  have hs : I ⊆ J.image p := by
    intro v hv
    obtain ⟨h₁,h₂,h₃⟩ := hI v hv
    obtain ⟨u,hu,he⟩ := a.cover v h₁ h₂ h₃
    exact Finset.mem_image.mpr ⟨u,hJ v hv u hu he,he.symm⟩
  have hi : Set.InjOn p ↑J := fun _ _ _ _ e =>
    Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel e)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf _)).trans_eq ?_
  rw [Finset.sum_image hi]
  refine Finset.sum_congr rfl fun u _ => congrArg f ?_
  unfold p
  rw [quotient,a.quotient, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hh]
  unfold affineValue
  rw [← Int.natCast_mul,← Int.natCast_add,Int.toNat_natCast]

/-- The rough affine bound transferred to an arbitrary (possibly truncated)
subset of the original dyadic interval. -/
theorem dyadic_mean :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (N m h : ℕ) (c : ℝ),
      64 ≤ N → 0 < m → m ≤ 4*N^2 → 0 < h → h^3 ≤ N → 1 ≤ c → c ≤ 2 →
      ∀ (I : Finset ℕ), (∀ v ∈ I, N ≤ v ∧ v < 2*N ∧ h ∣ 4*m*v-1) →
      let U := length N h
      let scale := (U:ℝ)*(1+logB U)^(c-1)
      (∑ v ∈ I, roughWeight c (quotient m h v)) ≤ C*scale ∧
      ∀ y : ℕ, 3 ≤ y → K*logB y*(1+Real.log (logB y)) ≤ logB U →
        (∑ v ∈ I.filter (fun v => rough y (quotient m h v)), roughWeight c (quotient m h v)) ≤
          C*scale*∏ p ∈ (Finset.range (y+1)).filter (fun p => p.Prime ∧ ¬p ∣ 4*m), (1-(p:ℝ)⁻¹) := by
  obtain ⟨C,K,hC,hK,H⟩ := RoughAffine.rough_affine_mean
  refine ⟨C,K,hC,hK,?_⟩
  intro N m h c hN hm hm' hh h3 hc hc' I hI U scale
  have hn (n : ℕ) : 0 ≤ roughWeight c n := by unfold roughWeight aWeight; positivity
  rcases I.eq_empty_or_nonempty with he | ⟨v,hv⟩
  · subst I
    have hL : 0 ≤ logB U := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ U from Nat.succ_pos _) : (1:ℝ) ≤ U)
    have hsc : 0 ≤ scale := by unfold scale; positivity
    rw [Finset.sum_empty]
    refine ⟨by positivity,?_⟩
    intro y _ _
    rw [Finset.filter_empty,Finset.sum_empty]
    refine mul_nonneg (by positivity) (Finset.prod_nonneg ?_)
    intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt.le))
  obtain ⟨v₀,D,a⟩ := extract hN hm hm' hh h3 (hI v hv).1 (hI v hv).2.2
  obtain ⟨h₁,h₂⟩ := H c (4*m) U D hc hc' (by positivity) a.large a.cop a.bounds
  refine ⟨(extraction_sum a hh I (Finset.range U) _ hn hI
    (fun _ _ _ hu _ => Finset.mem_range.mpr hu)).trans h₁,?_⟩
  intro y hy hk
  refine le_trans ?_ (h₂ y hy hk)
  apply extraction_sum a hh _ _ _ hn (fun w hw => hI w (Finset.mem_filter.mp hw).1)
  intro w hw u hu e
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,?_⟩
  have hr := (Finset.mem_filter.mp hw).2
  rw [e,quotient,a.quotient, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hh] at hr
  unfold affineValue
  rw [← Int.natCast_mul,← Int.natCast_add,Int.toNat_natCast]
  exact hr

#print axioms dyadic_mean

end
end QuarterBarrier.Manuscript.LowerCRT.Progression


