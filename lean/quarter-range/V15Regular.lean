import V15ShiftedHarmonic
import V15AffineUnit

/-! Reindex the regular shells by the exact quotients and residue classes. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open PrimeCongruenceAvoidanceV8 ESCDensityK7 ESCDepthMain ESCAffineRankin
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 6000000

theorem W840_zero_off (R : ℕ) (hR : R ≠ 840) (hmod : R % 4 ≠ 3) : W840 R = ∅ := by
  change with840 esFamily R = ∅
  rw [with840,if_neg hR]
  unfold esFamily ESCDepthStretched.witnessClasses
  have he : ((Finset.range R).filter (fun a => Witness a R)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hmod (Finset.mem_filter.mp ha).2.1
  rw [he,Finset.image_empty]

theorem W840_card_regular (R : ℕ) (hR : R ≠ 840) : (W840 R).card ≤ tau 3 ((R+1)/4) := by
  change (with840 esFamily R).card ≤ _
  rw [with840,if_neg hR]
  exact esFamily_card_le_tau R

/-- An odd multiplier permits precisely one remainder in {1,3}. -/
theorem odd_remainder_unique (h n m : ℕ) (hn : (h*n)%4=3) (hm : (h*m)%4=3) :
    n%4=m%4 ∧ 1≤n%4 ∧ n%4≤3 := by
  have hh := Nat.mod_lt h (by decide : 0<4)
  have hnn := Nat.mod_lt n (by decide : 0<4)
  have hmm := Nat.mod_lt m (by decide : 0<4)
  rw [Nat.mul_mod h n 4] at hn
  rw [Nat.mul_mod h m 4] at hm
  generalize he : h%4 = a at hn hm hh
  generalize hne : n%4 = b at hn hnn ⊢
  generalize hme : m%4 = d at hm hmm ⊢
  interval_cases a <;> interval_cases b <;> interval_cases d <;> norm_num at *

/-- One shell, at fixed smooth part. Arbitrary additional filters are allowed. -/
theorem regular_shell (c : ℝ) (hc : 1<c) (hc3 : c≤3) :
    ∃ C : ℝ, 0<C ∧ ∀ (y q s T : ℕ) (I : Finset ℕ),
      (q=1 ∨ q.Prime) → 0<s → 4*(s*q)*(s*q)≤T →
      (∀ R ∈ I, T<R ∧ R≤2*T ∧ R≠840 ∧ smallPart y R=s ∧ q∣roughPart y R) →
      (∑ R ∈ I,rawEnvelope W840 y c R) ≤ C/(q:ℝ)*(1+Real.log (T:ℝ))^(c+1) := by
  classical
  obtain ⟨C,hC,hmean⟩ := four_h_unit_or_prime_dyadic_bound c hc hc3
  refine ⟨C,hC,?_⟩
  intro y q s T I hq hs hsize hI
  let h := s*q
  have hq0 : 0<q := hq.elim (fun h => by omega) Nat.Prime.pos
  have hh : 0<h := Nat.mul_pos hs hq0
  let J := I.filter (fun R => R%4=3)
  let n (R : ℕ) := roughPart y R/q
  have hprod (R : ℕ) (hR : R∈I) : h*n R=R := by
    obtain ⟨hRT,_,_,hsR,hdiv⟩ := hI R hR
    dsimp [h,n]
    rw [mul_assoc,Nat.mul_div_cancel' hdiv,← hsR,smallPart_mul_roughPart y R (by omega)]
  have hsum : (∑ R ∈ I,rawEnvelope W840 y c R) = ∑ R ∈ J,rawEnvelope W840 y c R := by
    rw [show J=I.filter (fun R => R%4=3) by rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro R hR
    by_cases hm : R%4=3
    · simp [hm]
    · simp [hm,rawEnvelope,W840_zero_off R (hI R hR).2.2.1 hm]
  rw [hsum]
  by_cases hJ : J.Nonempty
  · obtain ⟨R₀,hR₀⟩ := hJ
    let j := n R₀ % 4
    let b := (h*j+1)/4
    let v (R : ℕ) := n R / 4
    have hmod (R : ℕ) (hR : R∈J) : (h*n R)%4=3 := by
      rw [hprod R (Finset.mem_filter.mp hR).1]
      exact (Finset.mem_filter.mp hR).2
    have hj := odd_remainder_unique h (n R₀) (n R₀) (hmod R₀ hR₀) (hmod R₀ hR₀)
    have hj1 : 1≤j := hj.2.1
    have hj3 : j≤3 := hj.2.2
    have hb : 4*b=h*j+1 := by
      have hm := hmod R₀ hR₀
      have hm' : (h*j)%4=3 := by
        dsimp [j]
        rw [Nat.mul_mod h (n R₀ % 4) 4, Nat.mod_mod, ← Nat.mul_mod h (n R₀) 4]
        exact hm
      dsimp [b]; omega
    have hvn (R : ℕ) (hR : R∈J) : n R=4*v R+j := by
      have he := (odd_remainder_unique h (n R) (n R₀) (hmod R hR) (hmod R₀ hR₀)).1
      change n R%4=j at he
      dsimp [v]; omega
    have hRform (R : ℕ) (hR : R∈J) : R=h*(4*v R+j) := by
      rw [← hvn R hR,hprod R (Finset.mem_filter.mp hR).1]
    have hshift (R : ℕ) (hR : R∈J) : (R+1)/4=h*v R+b := by
      have he : R+1=4*(h*v R+b) := by
        calc
          R+1 = h*(4*v R+j)+1 := congrArg (fun t : ℕ => t+1) (hRform R hR)
          _ = 4*(h*v R)+(h*j+1) := by ring
          _ = _ := by rw [← hb]; ring
      rw [he]; omega
    have hinj : Set.InjOn v ↑J := by
      intro R hR R' hR' he
      rw [hRform R hR,hRform R' hR',he]
    have hsub : J.image v ⊆ dyadicIndices T h j (2*T/h+1) := by
      intro x hx
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hx
      have hr := hI R (Finset.mem_filter.mp hR).1
      have hf := hRform R hR
      have hle : h*(4*v R+j)≤2*T := hf ▸ hr.2.1
      obtain ⟨_,_,_,hp⟩ := dyadic_prefix_bounds T h j hh hsize
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hp _ hle),by rw [← hf]; exact ⟨hr.1,hr.2.1⟩⟩
    let f (x : ℕ) : ℝ := c^(q*(4*x+j)).primeFactors.card/((q*(4*x+j)).totient:ℝ)*secondWeight (h*x+b)
    have hf0 (x : ℕ) : 0≤f x := by dsimp [f]; exact mul_nonneg (by positivity) (secondWeight_nonneg _)
    calc
      _ ≤ ∑ R ∈ J,f (v R) := by
        apply Finset.sum_le_sum
        intro R hR
        have hr := hI R (Finset.mem_filter.mp hR).1
        have hrough : roughPart y R=q*(4*v R+j) := by rw [← hvn R hR]; exact (Nat.mul_div_cancel' hr.2.2.2.2).symm
        have hcard : ((W840 R).card:ℝ) ≤ secondWeight (h*v R+b) := by
          change ((W840 R).card:ℝ) ≤ (tau 3 (h*v R+b):ℝ)
          rw [← hshift R hR]; exact_mod_cast W840_card_regular R hr.2.2.1
        unfold rawEnvelope rawBase
        rw [hrough]
        exact mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = ∑ x ∈ J.image v,f x := (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ dyadicIndices T h j (2*T/h+1),f x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf0 x)
      _ ≤ _ := hmean T h j b q hh hj1 hj3 hb hsize hq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ,Finset.sum_empty]
    positivity

/-- Every R≥2 has a dyadic shell; there are at most 2 log B+1 shells. -/
theorem shell_index (B R : ℕ) (hR : R∈Finset.Icc 2 B) :
    ∃ j ∈ Finset.range (Nat.log 2 B+1), 2^j<R ∧ R≤2*2^j := by
  obtain ⟨hR2,hRB⟩ := Finset.mem_Icc.mp hR
  let j := Nat.log 2 (R-1)
  have h1 := Nat.pow_log_le_self 2 (show R-1≠0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (R-1)
  have hj : j≤Nat.log 2 B := Nat.log_mono_right (by omega)
  refine ⟨j,Finset.mem_range.mpr (by omega),by dsimp [j]; omega,?_⟩
  rw [pow_succ,mul_comm] at h2
  dsimp [j]; omega

theorem log_shell_count (B : ℕ) (hB : 2≤B) :
    ((Nat.log 2 B+1:ℕ):ℝ) ≤ 3*(1+Real.log (B:ℝ)) := by
  have hpow := Nat.pow_log_le_self 2 (show B≠0 by omega)
  have hlog := Real.log_le_log (show (0:ℝ)<((2^Nat.log 2 B:ℕ):ℝ) by positivity) (show ((2^Nat.log 2 B:ℕ):ℝ)≤B by exact_mod_cast hpow)
  push_cast at hlog
  rw [Real.log_pow] at hlog
  have h2 : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h; linarith
  push_cast
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  nlinarith [mul_nonneg (show 0≤(Nat.log 2 B:ℝ) by positivity) (sub_nonneg.mpr h2), Real.log_nonneg hB1]

/-- Sum the shells using a finite cover; no exact partition is needed. -/
theorem regular_perPart (c : ℝ) (hc : 1<c) (hc3 : c≤3) :
    ∃ C : ℝ, 0<C ∧ ∀ (B y q s : ℕ) (I : Finset ℕ), 2≤B → (q=1 ∨ q.Prime) →
      I ⊆ Finset.Icc 2 B →
      (∀ R ∈ I, R≠840 ∧ q∣roughPart y R ∧ 8*(smallPart y R*q)*(smallPart y R*q)≤R) →
      (∑ R ∈ I, if smallPart y R=s then rawEnvelope W840 y c R else 0) ≤
        C/(q:ℝ)*(1+Real.log (B:ℝ))^(c+2) := by
  classical
  obtain ⟨C,hC,hsh⟩ := regular_shell c hc hc3
  refine ⟨3*C,by positivity,?_⟩
  intro B y q s I hB hq hI hr
  let J := I.filter (fun R => smallPart y R=s)
  let Jj (j : ℕ) := J.filter (fun R => 2^j<R ∧ R≤2*2^j)
  let K := Finset.range (Nat.log 2 B+1)
  have hbound (j : ℕ) (hj : j∈K) : (∑ R ∈ Jj j,rawEnvelope W840 y c R) ≤ C/(q:ℝ)*(1+Real.log (B:ℝ))^(c+1) := by
    by_cases hn : (Jj j).Nonempty
    · obtain ⟨R,hR⟩ := hn
      have hRJ := Finset.mem_filter.mp hR
      have hRI := Finset.mem_filter.mp hRJ.1
      have hs : 0<s := hRI.2 ▸ smallPart_pos y R
      have hsize := (hr R hRI.1).2.2
      rw [hRI.2] at hsize
      have hsize' : 4*(s*q)*(s*q)≤2^j := by
        have hh := hsize.trans hRJ.2.2
        rw [show 8*(s*q)*(s*q)=2*(4*(s*q)*(s*q)) by ring] at hh
        omega
      have hTB : 2^j≤B := hRJ.2.1.le.trans (Finset.mem_Icc.mp (hI hRI.1)).2
      have h := hsh y q s (2^j) (Jj j) hq hs hsize' (fun V hV => by
        obtain ⟨hVJ,hV⟩ := Finset.mem_filter.mp hV
        obtain ⟨hVI,hsV⟩ := Finset.mem_filter.mp hVJ
        exact ⟨hV.1,hV.2,(hr V hVI).1,hsV,(hr V hVI).2.1⟩)
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow
      · have hp : 0 < (2:ℕ)^j := by positivity
        have h1 : (1:ℝ) ≤ ((2^j:ℕ):ℝ) := by exact_mod_cast hp
        linarith [Real.log_nonneg h1]
      · linarith [Real.log_le_log (by positivity : (0:ℝ)<((2^j:ℕ):ℝ)) (by exact_mod_cast hTB : ((2^j:ℕ):ℝ)≤B)]
      · linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]; positivity
  rw [← Finset.sum_filter]
  change (∑ R ∈ J,rawEnvelope W840 y c R) ≤ _
  calc
    _ ≤ ∑ R ∈ J,∑ j ∈ K,if 2^j<R ∧ R≤2*2^j then rawEnvelope W840 y c R else 0 := by
      apply Finset.sum_le_sum
      intro R hR
      obtain ⟨j,hj,hshell⟩ := shell_index B R (hI (Finset.mem_filter.mp hR).1)
      have h := Finset.single_le_sum (s:=K) (f:=fun j => if 2^j<R ∧ R≤2*2^j then rawEnvelope W840 y c R else 0) (a:=j)
        (fun t _ => by split_ifs <;> first | exact rawEnvelope_nonneg W840 y c (by linarith) R | positivity) hj
      simpa [hshell] using h
    _ = ∑ j ∈ K,∑ R ∈ Jj j,rawEnvelope W840 y c R := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [← Finset.sum_filter]
    _ ≤ ∑ j ∈ K,C/(q:ℝ)*(1+Real.log (B:ℝ))^(c+1) := Finset.sum_le_sum hbound
    _ = ((Nat.log 2 B+1:ℕ):ℝ)*(C/(q:ℝ)*(1+Real.log (B:ℝ))^(c+1)) := by simp [K,nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (log_shell_count B hB) (show 0≤C/(q:ℝ)*(1+Real.log (B:ℝ))^(c+1) by positivity)
      refine h.trans_eq ?_
      have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
      have hL : 0<1+Real.log (B:ℝ) := by linarith [Real.log_nonneg hB1]
      have he : (1+Real.log (B:ℝ))^(c+2) =
          (1+Real.log (B:ℝ))^(c+1) * (1+Real.log (B:ℝ)) := by
        calc
          _ = (1+Real.log (B:ℝ))^((c+1)+1) := by congr 1 <;> ring
          _ = _ := by simpa only [Real.rpow_one] using (Real.rpow_add hL (c+1) 1)
      rw [he]
      ring

end
end PrimeAvoidanceV11
