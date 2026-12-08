import ESCShiftedRankinUniform

/-! Concrete RankinCoverInput construction using linear log-size buckets.
    The elementary prime bounds are proved in the separate Mertens adapter.
    This source is a build candidate, not a kernel verification report. -/
namespace ESCShiftedRankin
open ESCDensityShifted ESCDensityK7 ESCShiftedSieveBridge
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 8000000

private theorem log_two_half : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem affine_prod_le (T m : ℕ) (hT : 4 ≤ T) (hm : m ≤ T) :
    (((4*m-1)*m:ℕ):ℝ) ≤ (T:ℝ)^3 := by
  have h1 : (4*m-1)*m ≤ (4*T)*T := Nat.mul_le_mul (by omega) hm
  have h2 : 4*T*T ≤ T^3 := by
    calc
      _ ≤ T*T*T := Nat.mul_le_mul_right T (Nat.mul_le_mul_right T hT)
      _ = _ := by ring
  exact_mod_cast h1.trans h2

private theorem TaggedCut.post_le {a b : ℕ} (C : TaggedCut a b) (ha : 0 < a) (hb : 0 < b) :
    C.post.prod ≤ a*b := by
  have h := Nat.prod_primeFactorsList (Nat.mul_pos ha hb).ne'
  rw [C.hlist,List.prod_append] at h
  exact Nat.le_of_dvd (Nat.mul_pos ha hb) ⟨C.pre.prod,by simpa [Nat.mul_comm] using h.symm⟩

private theorem TaggedCut.pre_smooth {a b : ℕ} (C : TaggedCut a b) (z : ℝ)
    (h : ∀ p ∈ C.pre,(p:ℝ) ≤ z) :
    ∀ p ∈ (C.a₀*C.b₀).primeFactors,(p:ℝ) ≤ z := by
  intro p hp
  rw [C.pre_prod] at hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have aux (l : List ℕ) (hl : ∀ q ∈ l,q.Prime) (hd : p ∣ l.prod) : p ∈ l := by
    induction l with
    | nil => change p ∣ 1 at hd; exact (hprime.not_dvd_one hd).elim
    | cons q l ih =>
      rw [List.prod_cons] at hd
      rcases hprime.dvd_mul.mp hd with hq | ht
      · have hqp := hl q (by simp)
        have he : p=q := (Nat.prime_dvd_prime_iff_eq hprime hqp).mp hq
        simp [he]
      · exact List.mem_cons_of_mem _ (ih (fun q hq => hl q (by simp [hq])) ht)
  exact h p (aux C.pre C.prime_pre hdvd)

private theorem TaggedCut.pre_smooth_of_size {a b : ℕ} (C : TaggedCut a b) (z : ℝ)
    (h : (C.pre.prod:ℝ) ≤ z) : ∀ p ∈ (C.a₀*C.b₀).primeFactors,(p:ℝ) ≤ z := by
  intro p hp
  rw [C.pre_prod] at hp
  have hpN := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2) (Nat.dvd_of_mem_primeFactors hp)
  exact (show (p:ℝ) ≤ C.pre.prod by exact_mod_cast hpN).trans h

private theorem TaggedCut.shift_le {m : ℕ} (C : TaggedCut (4*m-1) m) (hm : 0 < m)
    (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3) :
    shifted c m ≤ (firstWeight c C.a₀*secondWeight C.b₀)*
      (firstWeight c C.a₁*secondWeight C.b₁) := by
  have ha : 0 < 4*m-1 := by omega
  obtain ⟨hA,hB⟩ := C.split ha.ne' hm.ne' (shifted_coprime m hm)
  have ha0 : C.a₀ ≠ 0 := by intro h; rw [h,zero_mul] at hA; omega
  have ha1 : C.a₁ ≠ 0 := by intro h; rw [h,mul_zero] at hA; omega
  have hb0 : C.b₀ ≠ 0 := by intro h; rw [h,zero_mul] at hB; omega
  have hb1 : C.b₁ ≠ 0 := by intro h; rw [h,mul_zero] at hB; omega
  calc
    shifted c m = firstWeight c (C.a₀*C.a₁)*secondWeight (C.b₀*C.b₁) := by
      change firstWeight c (4*m-1)*secondWeight m = _
      rw [hA,hB]
    _ ≤ (firstWeight c C.a₀*firstWeight c C.a₁)*(secondWeight C.b₀*secondWeight C.b₁) :=
      mul_le_mul (firstWeight_submul c hc hc3 _ _ ha0 ha1) (secondWeight_submul _ _ hb0 hb1)
        (secondWeight_nonneg _) (mul_nonneg (firstWeight_nonneg c (by linarith) _) (firstWeight_nonneg c (by linarith) _))
    _ = _ := by ring

/-- All pointwise comparisons now reduce to bounding the residual weight by
    scale * (prefix product)^r. -/
private theorem cut_le_term (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3) (T m : ℕ) (hm : 0 < m)
    (C : TaggedCut (4*m-1) m) (r z scale : ℝ) (hr : 0 ≤ r) (hscale : 0 ≤ scale)
    (hpre : C.pre.prod ≤ T)
    (hsmooth : ∀ p ∈ (C.a₀*C.b₀).primeFactors,(p:ℝ) ≤ z)
    (hrest : firstWeight c C.a₁*secondWeight C.b₁ ≤ scale*(C.pre.prod:ℝ)^r) :
    shifted c m ≤ (concreteTerm c hc hc3 T r z scale hr hscale).eval m := by
  have ha : 0 < 4*m-1 := by omega
  obtain ⟨hA,hB⟩ := C.split ha.ne' hm.ne' (shifted_coprime m hm)
  have hd : C.a₀ ∣ 4*m-1 := ⟨C.a₁,hA.symm⟩
  have he : C.b₀ ∣ m := ⟨C.b₁,hB.symm⟩
  have hh := prefix_in_majorant c hc hc3 T m C.a₀ C.b₀ r z hr hd he
    (by rw [C.pre_prod]; exact hpre) hsmooth
  rw [C.pre_prod] at hh
  calc
    _ ≤ (firstWeight c C.a₀*secondWeight C.b₀)*(firstWeight c C.a₁*secondWeight C.b₁) := C.shift_le hm c hc hc3
    _ ≤ (firstWeight c C.a₀*secondWeight C.b₀)*(scale*(C.pre.prod:ℝ)^r) :=
      mul_le_mul_of_nonneg_left hrest (mul_nonneg (firstWeight_nonneg c (by linarith) _) (secondWeight_nonneg _))
    _ = scale*((C.pre.prod:ℝ)^r*(firstWeight c C.a₀*secondWeight C.b₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hscale

private theorem residual_subpower (c C η : ℝ) (hc : 2 < c) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hweights : ∀ n : ℕ,0 < n → firstWeight c n ≤ C*(n:ℝ)^η ∧ secondWeight n ≤ C*(n:ℝ)^η)
    {m : ℕ} (hm : 0 < m) (S : TaggedCut (4*m-1) m) :
    firstWeight c S.a₁*secondWeight S.b₁ ≤ C^2*(S.post.prod:ℝ)^η := by
  have ha : 0 < 4*m-1 := by omega
  obtain ⟨ha',hb'⟩ := S.split ha.ne' hm.ne' (shifted_coprime m hm)
  have h1 : 0 < S.a₁ := by
    by_contra! h
    have hz : S.a₁ = 0 := by omega
    rw [hz, mul_zero] at ha'
    omega
  have h2 : 0 < S.b₁ := by
    by_contra! h
    have hz : S.b₁ = 0 := by omega
    rw [hz, mul_zero] at hb'
    omega
  calc
    _ ≤ (C*(S.a₁:ℝ)^η)*(C*(S.b₁:ℝ)^η) := mul_le_mul (hweights _ h1).1 (hweights _ h2).2 (secondWeight_nonneg _) (by positivity)
    _ = C^2*(((S.a₁*S.b₁:ℕ):ℝ)^η) := by
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ = _ := by rw [S.post_prod]

/-- Valid parameter record for the uniform harmonic mass lemma. -/
structure CutParams (T : ℕ) where
  r : ℝ
  z : ℝ
  scale : ℝ
  hr : 0 ≤ r
  hr4 : r ≤ 1/4
  hz : 1 ≤ z
  hzT : z ≤ T
  hcost : r*Real.log z ≤ 100
  hs : 0 ≤ scale

def CutParams.term {T : ℕ} (P : CutParams T) (c : ℝ) (hc : 2 < c) (hc3 : c ≤ 3) : RankinTerm T :=
  concreteTerm c hc hc3 T P.r P.z P.scale P.hr P.hs

private def zeroParams (T : ℕ) (hT : 1 ≤ T) : CutParams T :=
  ⟨0,1,0,by norm_num,by norm_num,le_rfl,by exact_mod_cast hT,by simp,by norm_num⟩

private def easyParams (T : ℕ) (hT : 1 ≤ T) (C : ℝ) : CutParams T :=
  ⟨0,T,(6:ℝ)^12+36*C^2,by norm_num,by norm_num,by exact_mod_cast hT,le_rfl,by simp,by positivity⟩

private def smallParams (T : ℕ) (hT : 1 ≤ T) (C : ℝ) : CutParams T := by
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hE : 1 ≤ Real.exp 400 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  let z := min (T:ℝ) (Real.exp 400)
  have hz : 1 ≤ z := le_min hT1 hE
  refine ⟨1/4,z,C^2,by norm_num,le_rfl,hz,min_le_left _ _,?_,by positivity⟩
  have hl := Real.log_le_log (by linarith : 0 < z) (show z ≤ Real.exp 400 from min_le_right _ _)
  rw [Real.log_exp] at hl
  linarith

private def bucketR (T j : ℕ) : ℝ := 100*(j:ℝ)/Real.log (T:ℝ)
private def bucketZ (T j : ℕ) : ℝ := Real.exp (Real.log (T:ℝ)/(j:ℝ))
private def bucketValid (T j : ℕ) : Prop := 4 ≤ j ∧ 0 < Real.log (T:ℝ) ∧ bucketR T j ≤ 1/4

private def bucketParams (T j : ℕ) (hT : 1 ≤ T) (h : bucketValid T j) : CutParams T := by
  have hj : (0:ℝ) < j := by exact_mod_cast (show 0 < j by have := h.1; omega)
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hz : 1 ≤ bucketZ T j := by
    unfold bucketZ; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (div_nonneg h.2.1.le hj.le)
  have hzT : bucketZ T j ≤ T := by
    unfold bucketZ
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := h.1; omega)
    calc
      _ ≤ Real.exp (Real.log (T:ℝ)) := Real.exp_le_exp.mpr ((div_le_iff₀ hj).2 (by nlinarith [mul_nonneg h.2.1.le (sub_nonneg.mpr hj1)]))
      _ = _ := Real.exp_log hT0
  refine ⟨bucketR T j,bucketZ T j,Real.exp (-(j:ℝ)),div_nonneg (by positivity) h.2.1.le,
    h.2.2,hz,hzT,?_,Real.exp_nonneg _⟩
  unfold bucketR bucketZ
  rw [Real.log_exp]
  have he : 100*(j:ℝ)/Real.log (T:ℝ)*(Real.log (T:ℝ)/(j:ℝ)) = 100 := by
    field_simp [h.2.1.ne',hj.ne'] <;> ring
  linarith

private def params (T : ℕ) (hT : 1 ≤ T) (C : ℝ) (j : ℕ) : CutParams T :=
  if j=0 then easyParams T hT C else if j=1 then smallParams T hT C else
    if h : bucketValid T j then bucketParams T j hT h else zeroParams T hT

private theorem params_scale (T : ℕ) (hT : 1 ≤ T) (C : ℝ) (j : ℕ) :
    (params T hT C j).scale ≤ ((6:ℝ)^12+38*C^2+1)*(1/2:ℝ)^j := by
  unfold params
  split_ifs with h0 h1 hv
  · subst j; simp only [easyParams,pow_zero,mul_one] <;> nlinarith [sq_nonneg C]
  · subst j; change C^2 ≤ ((6:ℝ)^12+38*C^2+1)*(1/2:ℝ)^1
    nlinarith [sq_nonneg C]
  · change Real.exp (-(j:ℝ)) ≤ ((6:ℝ)^12+38*C^2+1)*(1/2:ℝ)^j
    have he : Real.exp (-(j:ℝ)) ≤ (1/2:ℝ)^j := by
      rw [show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div],← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr log_two_le_one)])
    exact he.trans (by have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (6:ℝ)^12+38*C^2+1 by nlinarith [sq_nonneg C]) (show 0 ≤ (1/2:ℝ)^j by positivity); simpa using this)
  · change 0 ≤ _; positivity

/-- Finite linear buckets. For q>exp(400), floor(log T/log q) supplies a
    cutoff z>=q and tilt r<=1/4 with exactly r log z=100. -/
private theorem bucket_choice (T p : ℕ) (hT : 4 ≤ T) (hp : p.Prime)
    (hpY : (p:ℝ) ≤ (T:ℝ)^(1/4:ℝ)) (hpbig : Real.exp 400 < (p:ℝ)) :
    ∃ j : ℕ, j < 2*T+1 ∧ bucketValid T j ∧ (p:ℝ) ≤ bucketZ T j ∧
      Real.log (T:ℝ)/Real.log (p:ℝ) < (j:ℝ)+1 ∧
      (T:ℝ)^((1/4:ℝ)*bucketR T j) = Real.exp (25*(j:ℝ)) := by
  have hL : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpl : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp400 : 400 < Real.log (p:ℝ) := by
    have hh := Real.log_lt_log (Real.exp_pos 400) hpbig
    simpa only [Real.log_exp] using hh
  have hpL := Real.log_le_log hp0 hpY
  rw [Real.log_rpow (by positivity : 0 < (T:ℝ))] at hpL
  let v := Real.log (T:ℝ)/Real.log (p:ℝ)
  have hv4 : 4 ≤ v := (le_div_iff₀ hpl).2 (by linarith)
  let j := ⌊v⌋₊
  have hj4 : 4 ≤ j := (Nat.le_floor_iff (by linarith : 0 ≤ v)).mpr (by exact_mod_cast hv4)
  have hjv : (j:ℝ) ≤ v := Nat.floor_le (by linarith)
  have hvj : v < (j:ℝ)+1 := Nat.lt_floor_add_one v
  have hjL : (j:ℝ)*Real.log p ≤ Real.log T := (le_div_iff₀ hpl).mp hjv
  have hlogT := Real.log_le_sub_one_of_pos (by positivity : 0 < (T:ℝ))
  have hj2 : (j:ℝ) ≤ 2*(T:ℝ) := by
    have hpl2 := log_two_half.trans (Real.log_le_log (by norm_num : 0 < (2:ℝ)) (show (2:ℝ) ≤ (p:ℝ) by exact_mod_cast hp.two_le))
    have hmul := mul_le_mul_of_nonneg_left hpl2 (Nat.cast_nonneg (α:=ℝ) j)
    linarith
  have hjT : j < 2*T+1 := by exact_mod_cast (show (j:ℝ) < (2*T+1:ℕ) by push_cast; linarith)
  have hvalid : bucketValid T j := by
    refine ⟨hj4,hL,?_⟩
    unfold bucketR
    apply (div_le_iff₀ hL).2
    have hh := mul_le_mul_of_nonneg_left hp400.le (Nat.cast_nonneg (α:=ℝ) j)
    linarith
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hz : (p:ℝ) ≤ bucketZ T j := by
    unfold bucketZ
    calc
      _ = Real.exp (Real.log p) := (Real.exp_log hp0).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((le_div_iff₀ hj0).2 (by simpa [mul_comm] using hjL))
  refine ⟨j,hjT,hvalid,hz,hvj,?_⟩
  rw [Real.rpow_def_of_pos (by positivity : 0 < (T:ℝ))]
  congr 1
  unfold bucketR
  field_simp [hL.ne'] <;> ring

private theorem rough_len_easy (T : ℕ) (hT : 4 ≤ T) (l : List ℕ)
    (hrough : ∀ p ∈ l,(T:ℝ)^(1/4:ℝ) ≤ (p:ℝ)) (hprod : (l.prod:ℝ) ≤ (T:ℝ)^3) :
    l.length ≤ 12 := by
  have hT1 : (1:ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hY : 1 < (T:ℝ)^(1/4:ℝ) := Real.one_lt_rpow hT1 (by norm_num)
  have h := rough_log_count l _ _ hY hT1.le hrough hprod
  rw [Real.log_rpow (by positivity : 0 < (T:ℝ))] at h
  have hlog := Real.log_pos hT1
  have hh : (l.length:ℝ)*Real.log T ≤ 12*Real.log T := by nlinarith
  exact_mod_cast (le_of_mul_le_mul_right hh hlog)

/-- A single concrete parameter choice covers each summand.  This is the
    main missing existence step in the old RankinCoverInput. -/
private theorem choose_cover_index (c C : ℝ) (hc : 2 < c) (hc3 : c ≤ 3) (hC : 1 ≤ C)
    (hw : ∀ n : ℕ,0 < n → firstWeight c n ≤ C*(n:ℝ)^(1/100:ℝ) ∧
      secondWeight n ≤ C*(n:ℝ)^(1/100:ℝ))
    (T : ℕ) (hT : 1 ≤ T) (m : ℕ) (hm : 0 < m) (hmT : m ≤ T) :
    ∃ j : ℕ, j < 2*T+1 ∧ shifted c m ≤ ((params T hT C j).term c hc hc3).eval m := by
  let a := 4*m-1
  have ha : 0 < a := by dsimp [a]; omega
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  let Y := (T:ℝ)^(1/4:ℝ)
  have hY : 1 ≤ Y := by dsimp [Y]; exact Real.one_le_rpow hT1 (by norm_num)
  have hYT : Y ≤ T := by dsimp [Y]; simpa using Real.rpow_le_rpow_of_exponent_le hT1 (show (1/4:ℝ)≤1 by norm_num)
  have hY2 : Y*Y ≤ T := by
    dsimp [Y]
    rw [← Real.rpow_add hT0]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (show (1/4:ℝ)+1/4 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hsmallT : T < 4 → ∃ j : ℕ, j < 2*T+1 ∧ shifted c m ≤ ((params T hT C j).term c hc hc3).eval m := by
    intro ht
    let S : TaggedCut a m := ⟨[],(a*m).primeFactorsList,by simp⟩
    have hprod : S.post.prod = a*m := Nat.prod_primeFactorsList (Nat.mul_pos ha hm).ne'
    have hn : (S.post.prod:ℝ) ≤ 36 := by
      rw [hprod]
      have hm3 : m ≤ 3 := by omega
      have ha11 : a ≤ 11 := by dsimp [a]; omega
      have h33 : a*m ≤ 33 := Nat.mul_le_mul ha11 hm3
      exact_mod_cast (h33.trans (by decide : (33:ℕ) ≤ 36))
    have hn1 : (1:ℝ) ≤ S.post.prod := by rw [hprod]; exact_mod_cast (Nat.mul_pos ha hm)
    have hres := residual_subpower c C (1/100) hc (by linarith) (by norm_num) hw hm S
    have hp : (S.post.prod:ℝ)^(1/100:ℝ) ≤ 36 :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (show (1/100:ℝ) ≤ 1 by norm_num)).trans (by simpa using hn)
    have hs : firstWeight c S.a₁*secondWeight S.b₁ ≤ ((6:ℝ)^12+36*C^2)*(S.pre.prod:ℝ)^(0:ℝ) := by
      rw [Real.rpow_zero,mul_one]
      exact hres.trans ((mul_le_mul_of_nonneg_left hp (sq_nonneg C)).trans (by nlinarith [sq_nonneg C]))
    refine ⟨0,by omega,?_⟩
    simpa [params,easyParams,CutParams.term] using cut_le_term c hc hc3 T m hm S 0 T ((6:ℝ)^12+36*C^2)
      (by norm_num) (by positivity) (by simp [S,hT]) (S.pre_smooth_of_size T (by simp [S,hT1])) hs
  by_cases ht : T < 4
  · exact hsmallT ht
  have hT4 : 4 ≤ T := by omega
  have hprod : ∀ S : TaggedCut a m, (S.post.prod:ℝ) ≤ (T:ℝ)^3 := fun S =>
    (by exact_mod_cast S.post_le ha hm : (S.post.prod:ℝ) ≤ ((a*m:ℕ):ℝ)).trans (affine_prod_le T m hT4 hmT)
  have heasy (S : TaggedCut a m) (hs : (S.pre.prod:ℝ) ≤ Y)
      (hrough : ∀ p ∈ S.post,Y ≤ (p:ℝ)) :
      ∃ j : ℕ, j < 2*T+1 ∧ shifted c m ≤ ((params T hT C j).term c hc hc3).eval m := by
    have hlen := rough_len_easy T hT4 S.post hrough (hprod S)
    have hrest := (S.rough_weight c hc hc3).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hlen)
    have hrest' : firstWeight c S.a₁*secondWeight S.b₁ ≤ ((6:ℝ)^12+36*C^2)*(S.pre.prod:ℝ)^(0:ℝ) := by
      rw [Real.rpow_zero,mul_one]; linarith [sq_nonneg C]
    refine ⟨0,by omega,?_⟩
    have hsT := hs.trans hYT
    simpa [params,easyParams,CutParams.term] using cut_le_term c hc hc3 T m hm S 0 T ((6:ℝ)^12+36*C^2)
      (by norm_num) (by positivity) (by exact_mod_cast hsT) (S.pre_smooth_of_size T hsT) hrest'
  rcases tagged_cut_exists a m Y hY with ⟨S,hs,hpost⟩ | ⟨pre,post,p,he,hpre,hcross,hpreP,hpostP⟩
  · exact heasy S hs (by rw [hpost]; simp)
  · by_cases hpY : Y < (p:ℝ)
    · let S : TaggedCut a m := ⟨pre,p::post,he⟩
      apply heasy S hpre
      intro q hq
      change q ∈ p :: post at hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        exact hpY.le
      · exact hpY.le.trans (by exact_mod_cast hpostP q hq)
    · have hpY' : (p:ℝ) ≤ Y := le_of_not_gt hpY
      let S : TaggedCut a m := ⟨pre++[p],post,by simpa [List.append_assoc] using he⟩
      have hSprod : (S.pre.prod:ℝ) = (pre.prod:ℝ)*(p:ℝ) := by simp [S,List.prod_append,Nat.cast_mul]
      have hSY : Y < (S.pre.prod:ℝ) := by rwa [hSprod]
      have hST : (S.pre.prod:ℝ) ≤ T := by
        rw [hSprod]
        exact (mul_le_mul hpre hpY' (by positivity) (by linarith)).trans hY2
      have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (n:=a*m) (by rw [he]; simp)
      have hSm (z : ℝ) (hz : (p:ℝ) ≤ z) : ∀ q ∈ (S.a₀*S.b₀).primeFactors,(q:ℝ) ≤ z := by
        apply S.pre_smooth z
        intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact (show (q:ℝ) ≤ (p:ℝ) by exact_mod_cast hpreP q hq).trans hz
        · have heq : q=p := by simpa using hq
          simpa [heq] using hz
      by_cases hpSmall : (p:ℝ) ≤ Real.exp 400
      · let P := smallParams T hT C
        have hpz : (p:ℝ) ≤ P.z := le_min (hpY'.trans hYT) hpSmall
        have hres := residual_subpower c C (1/100) hc (by linarith) (by norm_num) hw hm S
        have hpow : (S.post.prod:ℝ)^(1/100:ℝ) ≤ (S.pre.prod:ℝ)^(1/4:ℝ) := by
          calc
            _ ≤ ((T:ℝ)^3)^(1/100:ℝ) := Real.rpow_le_rpow (by positivity) (hprod S) (by norm_num)
            _ = (T:ℝ)^(3/100:ℝ) := by rw [← Real.rpow_natCast,← Real.rpow_mul hT0.le]; norm_num
            _ ≤ (T:ℝ)^(1/16:ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
            _ = Y^(1/4:ℝ) := by dsimp [Y]; rw [← Real.rpow_mul hT0.le]; norm_num
            _ ≤ _ := Real.rpow_le_rpow (by linarith) hSY.le (by norm_num)
        have hrest := hres.trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg C))
        refine ⟨1,by omega,?_⟩
        have h := cut_le_term c hc hc3 T m hm S P.r P.z P.scale P.hr P.hs
          (by exact_mod_cast hST) (hSm P.z hpz) hrest
        simpa [params,P,CutParams.term] using h
      · obtain ⟨j,hj,hvalid,hpz,hupper,hpow⟩ := bucket_choice T p hT4 hpp hpY' (lt_of_not_ge hpSmall)
        let P := bucketParams T j hT hvalid
        have hp1 : (1:ℝ) < p := by exact_mod_cast hpp.one_lt
        have hlogp := Real.log_pos hp1
        have hlen := rough_log_count S.post (p:ℝ) T hp1 hT1
          (fun q hq => by exact_mod_cast hpostP q hq) (hprod S)
        have hupper' := (div_lt_iff₀ hlogp).mp hupper
        have hj4 : 4 ≤ j := hvalid.1
        have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have hlen' : S.post.length ≤ 6*j := by
          have hh : (S.post.length:ℝ)*Real.log p ≤ (6*(j:ℝ))*Real.log p := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hlogp.le]
          exact_mod_cast le_of_mul_le_mul_right hh hlogp
        have hrest0 := (S.rough_weight c hc hc3).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hlen')
        have hrest1 : (6:ℝ)^(6*j) ≤ Real.exp (-(j:ℝ))*Real.exp (25*(j:ℝ)) := by
          rw [← Real.exp_add]
          have hlog6 : Real.log 6 ≤ 3 := by
            have h := Real.log_le_log (by norm_num : 0 < (6:ℝ)) (by norm_num : (6:ℝ) ≤ 8)
            rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at h
            norm_num at h; linarith [log_two_le_one]
          rw [show (6:ℝ)^(6*j) = Real.exp (((6*j:ℕ):ℝ)*Real.log 6) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<6)]]
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr hlog6)]
        have hpow' : Real.exp (25*(j:ℝ)) ≤ (S.pre.prod:ℝ)^P.r := by
          rw [← hpow]
          change (T:ℝ)^((1/4:ℝ)*P.r) ≤ _
          rw [Real.rpow_mul hT0.le]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hT0.le _) hSY.le P.hr
        have hrest : firstWeight c S.a₁*secondWeight S.b₁ ≤ P.scale*(S.pre.prod:ℝ)^P.r :=
          hrest0.trans (hrest1.trans (mul_le_mul_of_nonneg_left hpow' (Real.exp_nonneg _)))
        refine ⟨j,hj,?_⟩
        have hh := cut_le_term c hc hc3 T m hm S P.r P.z P.scale P.hr P.hs
          (by exact_mod_cast hST) (hSm P.z hpz) hrest
        have hj0 : j ≠ 0 := by omega
        have hjne : j ≠ 1 := by omega
        simpa [params,hj0,hjne,hvalid,P,CutParams.term] using hh

/-- Explicit finite majorants.  No existence of a cover is assumed. -/
theorem rankin_cover_from_uniform_mass (hMass : UniformMassInput) : RankinCoverInput := by
  intro c hc hc3
  obtain ⟨C,hC,hw⟩ := weights_subpower c (1/100) hc hc3 (by norm_num)
  obtain ⟨D,hD,hMass⟩ := hMass c hc hc3
  let A := D*((6:ℝ)^12+38*C^2+1)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro T hT
  let N := 2*T+1
  let terms (j : Fin N) := (params T hT C j.val).term c hc hc3
  refine ⟨N,terms,?_,?_⟩
  · intro m hm
    obtain ⟨j,hj,hcover⟩ := choose_cover_index c C hc hc3 hC hw T hT m (Finset.mem_Ioc.mp hm).1 (Finset.mem_Ioc.mp hm).2
    let i : Fin N := ⟨j,hj⟩
    have hpoint : shifted c m ≤ (terms i).eval m := hcover
    have hsign (k : Fin N) : 0 ≤ (terms k).eval m :=
      concreteTerm_eval_nonneg (terms k) m
    have hsingle : (terms i).eval m ≤ ∑ k : Fin N, (terms k).eval m :=
      Finset.single_le_sum (s := (Finset.univ : Finset (Fin N)))
        (f := fun k : Fin N => (terms k).eval m) (a := i)
        (fun k _ => hsign k) (Finset.mem_univ i)
    exact hpoint.trans hsingle
  · intro j
    let P := params T hT C j.val
    have hM := hMass T P.z P.r hT P.hz P.hzT P.hr P.hr4 P.hcost
    have hL : 0 ≤ (1+Real.log (T:ℝ))^(c+1) := by
      exact Real.rpow_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hT : (1:ℝ) ≤ T)]) _
    change P.scale * harmonicMass (smoothPairs T P.z) (coeff (firstWeight c) P.r) (coeff secondWeight P.r) ≤ _
    calc
      _ ≤ P.scale*(D*(1+Real.log (T:ℝ))^(c+1)) := mul_le_mul_of_nonneg_left hM P.hs
      _ ≤ (((6:ℝ)^12+38*C^2+1)*(1/2:ℝ)^j.val)*(D*(1+Real.log (T:ℝ))^(c+1)) :=
        mul_le_mul_of_nonneg_right (params_scale T hT C j.val) (mul_nonneg hD.le hL)
      _ = _ := by dsimp [A]; ring

theorem rankin_cover_from_prime_bounds (hM : WeakMertensProductInput) (hP : PrimeLogBound) : RankinCoverInput :=
  rankin_cover_from_uniform_mass (uniform_mass_from_prime_bounds hM hP)

#print axioms rankin_cover_from_uniform_mass
#print axioms rankin_cover_from_prime_bounds
end
end ESCShiftedRankin
