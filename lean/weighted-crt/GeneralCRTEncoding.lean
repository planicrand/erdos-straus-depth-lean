import GeneralCRTFinite
import PrimeCongruenceAvoidanceV8Spec

open scoped BigOperators
namespace GeneralCRTProof
noncomputable section
open ESCDepthStretched (Bits Literal CNF cnfValue uniform expect)
open ESCDepthMain PrimeCongruenceAvoidanceV8
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 4000000
variable {cfg : Config}

structure Encoding (B : ℕ) (H : ℝ) (c : FixedCRT cfg B H) where
  n : ℕ
  t : ℕ
  d : Fin n → ℕ
  g : Fin n → Bits (Fin t) → ℕ
  F : CNF (Fin n × Fin t)
  hn : n ≤ B
  ht : (t:ℝ) ≤ 100*(1+1+Real.log (B:ℝ))
  hmod : ∀ i, 0 < d i ∧ d i ≤ B ∧ Nat.Coprime (d i) c.M
  hpair : ∀ i j, i ≠ j → Nat.Coprime (d i) (d j)
  hprod : c.M * (∏ i, d i) = Nat.lcmUpto B
  hunit : ∀ i b, g i b < d i ∧ Nat.Coprime (g i b) (d i)
  hsurj : ∀ i a, a < d i → Nat.Coprime a (d i) → ∃ b, g i b = a
  hclauses : Real.log ((F.length:ℝ)+2) ≤ 300*(1+1+Real.log (B:ℝ))*(1+Real.log (B:ℝ))
  hwidth : ∀ cl ∈ F, (cl.length:ℝ) ≤ 400*(1+Real.log (B:ℝ))^2
  haccept : ∀ p b, p % c.M = c.a →
    (∀ i, p % d i = g i (fun j => b (i,j))) →
    cnfValue F b = (if Good cfg B p then 1 else 0)

variable {B : ℕ} {H : ℝ} {c : FixedCRT cfg B H}

def Encoding.fiber (E : Encoding B H c) (i : Fin E.n) (r : ℕ) : Finset (Bits (Fin E.t)) := by
  classical
  exact Finset.univ.filter (fun b => E.g i b = r)

def Encoding.modelWeight (E : Encoding B H c) (b : Bits (Fin E.n × Fin E.t)) : ℝ :=
  ∏ i, ((E.d i).totient:ℝ)⁻¹ *
    ((E.fiber i (E.g i (fun j => b (i,j)))).card:ℝ)⁻¹

def Encoding.liftWeight (E : Encoding B H c) (p : ℕ) (b : Bits (Fin E.n × Fin E.t)) : ℝ :=
  ∏ i, if E.g i (fun j => b (i,j)) = p % E.d i then
    ((E.fiber i (p % E.d i)).card:ℝ)⁻¹ else 0

theorem liftWeight_nonneg (E : Encoding B H c) (p : ℕ) (b : Bits (Fin E.n × Fin E.t)) :
    0 ≤ E.liftWeight p b := by
  unfold Encoding.liftWeight
  apply Finset.prod_nonneg
  intro i hi
  split_ifs <;> positivity

/-! Balanced finite encoding. The construction uses only finite sets, CRT,
    and real inequalities; no probabilistic or analytic axiom is needed. -/
namespace EncodingProof
open ESCDepthCRTCounting GeneralCRTProof.CRTState

private theorem log2_bounds : (1:ℝ)/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith

private theorem modEq_product {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j))
    (x y : ℕ) (h : ∀ i ∈ s, x ≡ y [MOD d i]) :
    x ≡ y [MOD ∏ i ∈ s, d i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hc : Nat.Coprime (d i) (∏ j ∈ s,d j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hp i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun he => hi (by simpa [he] using hj))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h i (Finset.mem_insert_self _ _),
       ih (fun j hj l hl hne => hp j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl) hne)
         (fun j hj => h j (Finset.mem_insert_of_mem hj))⟩

private theorem crt_tuple {ι : Type*} (s : Finset ι) (M a : ℕ) (d v : ι → ℕ)
    (hM : 0 < M) (ha : a < M) (hd : ∀ i ∈ s, 0 < d i)
    (hv : ∀ i ∈ s, v i < d i) (hm : ∀ i ∈ s, Nat.Coprime M (d i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    ∃ r < M*(∏ i ∈ s,d i), r%M=a ∧ ∀ i ∈ s,r%d i=v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a,by simpa using ha,Nat.mod_eq_of_lt ha,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,hrM,hrd⟩ := ih
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
      (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j hj l hl hne => hp j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl) hne)
    let N := M*(∏ j ∈ s,d j)
    have hN : 0 < N := by
      exact Nat.mul_pos hM (Finset.prod_pos (fun j hj => hd j (Finset.mem_insert_of_mem hj)))
    have hNi : Nat.Coprime N (d i) := by
      apply (hm i (Finset.mem_insert_self _ _)).mul_left
      apply Nat.coprime_prod_left_iff.mpr
      intro j hj
      exact hp j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
        (fun he => hi (he ▸ hj))
    let u := Nat.chineseRemainder hNi r (v i)
    have huN : (u:ℕ) ≡ r [MOD N] := u.property.1
    have hui : (u:ℕ) ≡ v i [MOD d i] := u.property.2
    refine ⟨u,?_,?_,?_⟩
    · rw [Finset.prod_insert hi]
      have hh := Nat.chineseRemainder_lt_mul hNi r (v i) hN.ne' (hd i (Finset.mem_insert_self _ _)).ne'
      simpa [N,mul_assoc,mul_left_comm,mul_comm] using hh
    · exact (show (u:ℕ)%M=r%M from huN.of_dvd (dvd_mul_right _ _)).trans hrM
    · intro j hj
      rcases Finset.mem_insert.mp hj with hj' | hj
      · subst j
        exact (show (u:ℕ)%d i=v i%d i from hui).trans (Nat.mod_eq_of_lt (hv i (Finset.mem_insert_self _ _)))
      · have hjN : d j ∣ N := (Finset.dvd_prod_of_mem d hj).trans (dvd_mul_left _ _)
        exact (show (u:ℕ)%d j=r%d j from huN.of_dvd hjN).trans (hrd j hj)

private theorem full_agree (E : Encoding B H c) (x y : ℕ)
    (hm : x% c.M=y%c.M) (hd : ∀ i,x%E.d i=y%E.d i) :
    x ≡ y [MOD Nat.lcmUpto B] := by
  rw [← E.hprod]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.coprime_fintype_prod_right_iff.mpr (fun i => (E.hmod i).2.2.symm))).mp
    ⟨hm,modEq_product Finset.univ E.d (fun i _ j _ hij => E.hpair i j hij) x y (fun i _ => hd i)⟩

private theorem card_bits (t : ℕ) : Fintype.card (Bits (Fin t)) = 2^t := by
  simp [Bits,Fintype.card_fun]

private def bitIndex (t : ℕ) : Bits (Fin t) ≃ Fin (2^t) := Fintype.equivFinOfCardEq (card_bits t)
private def unitIndex (d : ℕ) : (unitsRange d : Type) ≃ Fin d.totient :=
  Finset.equivFinOfCardEq (by simp [unitsRange,Nat.totient_eq_card_coprime,Nat.coprime_comm])

private def balanced (t d : ℕ) (hd : 0 < d) (b : Bits (Fin t)) : ℕ :=
  ((unitIndex d).symm ⟨(bitIndex t b).val % d.totient,
    Nat.mod_lt _ (Nat.totient_pos.mpr hd)⟩).val

private theorem balanced_unit (t d : ℕ) (hd : 0 < d) (b : Bits (Fin t)) :
    balanced t d hd b < d ∧ Nat.Coprime (balanced t d hd b) d := by
  have h := ((unitIndex d).symm ⟨(bitIndex t b).val % d.totient,Nat.mod_lt _ (Nat.totient_pos.mpr hd)⟩).property
  exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩

private theorem balanced_surj (t d : ℕ) (hd : 0 < d) (hT : d.totient ≤ 2^t)
    (a : ℕ) (ha : a < d) (hc : Nat.Coprime a d) : ∃ b,balanced t d hd b=a := by
  let j := unitIndex d ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hc⟩⟩
  let b := (bitIndex t).symm ⟨j.val,j.isLt.trans_le hT⟩
  refine ⟨b,?_⟩
  have hj : (⟨(bitIndex t b).val % d.totient,
      Nat.mod_lt _ (Nat.totient_pos.mpr hd)⟩ : Fin d.totient) = j := by
    apply Fin.ext
    simp [b,Nat.mod_eq_of_lt j.isLt]
  unfold balanced
  rw [hj]
  simp [j]

/-- Each balanced fiber contains at least floor(2^t/phi(d)) elements. -/
private theorem balanced_floor (t d : ℕ) (hd : 0 < d) (a : ℕ) (ha : a < d)
    (hc : Nat.Coprime a d) :
    2^t / d.totient ≤ ((Finset.univ : Finset (Bits (Fin t))).filter
      (fun b => balanced t d hd b=a)).card := by
  classical
  let N := d.totient
  have hN : 0 < N := Nat.totient_pos.mpr hd
  let T := 2^t
  let j := unitIndex d ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hc⟩⟩
  let z (k : ℕ) := k*N+j.val
  have hz (k : ℕ) (hk : k ∈ Finset.range (T/N)) : z k < T := by
    have hk' := Finset.mem_range.mp hk
    have hh : (k+1)*N ≤ T := (Nat.mul_le_mul_right N (by omega : k+1 ≤ T/N)).trans (Nat.div_mul_le_self T N)
    calc
      z k < (k+1)*N := by
        dsimp [z]
        rw [Nat.add_mul,one_mul]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ T := hh
  let f (k : ℕ) : Bits (Fin t) := if hk : k ∈ Finset.range (T/N) then
    (bitIndex t).symm ⟨z k,hz k hk⟩ else fun _ => false
  change T/N ≤ _
  rw [← Finset.card_range (T/N)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hk' : k ∈ Finset.range (T/N) := hk
    simp only [f,dif_pos hk',balanced,Equiv.apply_symm_apply,z,N]
    have hmod : (k*d.totient+j.val)%d.totient=j.val := by
      simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
    simp [hmod,j]
  · intro k hk l hl he
    change f k = f l at he
    have hfval (j : ℕ) (hj : j ∈ Finset.range (T/N)) : (bitIndex t (f j)).val = z j := by
      simp only [f,dif_pos hj,Equiv.apply_symm_apply]
    have he' := congrArg (fun b => (bitIndex t b).val) he
    change (bitIndex t (f k)).val = (bitIndex t (f l)).val at he'
    rw [hfval k hk,hfval l hl] at he'
    dsimp [z] at he'
    exact Nat.eq_of_mul_eq_mul_right hN (by omega)

private theorem product_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hf : ∀ i ∈ s, 1-a ≤ f i) (hf0 : ∀ i ∈ s, 0 ≤ f i) :
    1-(s.card:ℝ)*a ≤ ∏ i ∈ s,f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases h : 1 ≤ ((insert i s).card:ℝ)*a
    · exact (by linarith : 1-((insert i s).card:ℝ)*a ≤ 0).trans (Finset.prod_nonneg hf0)
    · have htail := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
      have hcard : ((insert i s).card:ℝ) = (s.card:ℝ)+1 := by
        rw [Finset.card_insert_of_notMem hi,Nat.cast_succ]
      rw [hcard] at h
      have hs : 0 ≤ 1-(s.card:ℝ)*a := by nlinarith
      have h1 : 0 ≤ 1-a := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) ha]
      rw [Finset.prod_insert hi,hcard]
      calc
        _ ≤ (1-a)*(1-(s.card:ℝ)*a) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) (sq_nonneg a)]
        _ ≤ _ := mul_le_mul (hf i (Finset.mem_insert_self _ _)) htail hs (hf0 i (Finset.mem_insert_self _ _))

private def bitCount (B : ℕ) (H : ℝ) : ℕ := ⌈40*(H+1+Real.log (B:ℝ))⌉₊
private theorem bitCount_bounds (B : ℕ) (hB : 840 ≤ B) (H : ℝ) (hH : 1 ≤ H) :
    ((bitCount B H:ℕ):ℝ) ≤ 100*(H+1+Real.log (B:ℝ)) ∧
    2*(B:ℝ)^2 ≤ (2:ℝ)^(bitCount B H)*Real.exp (-10*H) := by
  let Q := H+1+Real.log (B:ℝ)
  have hb : 0 < (B:ℝ) := by positivity
  have hlog : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hq : 0 ≤ 40*Q := by linarith
  have hceil := Nat.le_ceil (40*Q)
  have hceil' := Nat.ceil_lt_add_one hq
  constructor
  · change (⌈40*Q⌉₊:ℝ) ≤ 100*Q
    linarith
  · have hh : Real.log (2*(B:ℝ)^2) ≤ (bitCount B H:ℝ)*Real.log 2-10*H := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      have ht : 40*Q ≤ (bitCount B H:ℝ) := hceil
      have htl := mul_le_mul_of_nonneg_left log2_bounds.1 (Nat.cast_nonneg (α:=ℝ) (bitCount B H))
      dsimp [Q] at ht
      norm_num only [Nat.cast_ofNat]
      linarith only [ht,htl,log2_bounds.2,hH,hlog]
    calc
      _ = Real.exp (Real.log (2*(B:ℝ)^2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((bitCount B H:ℝ)*Real.log 2-10*H) := Real.exp_le_exp.mpr hh
      _ = _ := by rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),div_eq_mul_inv,← Real.exp_neg]; ring

/-- Product-space normalization of every inverse-fiber measure. -/
theorem sum_lift (E : Encoding B H c) (p : ℕ) (hp : ∀ i,Nat.Coprime p (E.d i)) :
    expect (E.liftWeight p) (fun _ => 1) = 1 := by
  classical
  let e : Bits (Fin E.n × Fin E.t) ≃ (Fin E.n → Bits (Fin E.t)) :=
    { toFun := fun b i j => b (i,j), invFun := fun b ij => b ij.1 ij.2,
      left_inv := by intro b; funext ij; cases ij; rfl,
      right_inv := by intro b; rfl }
  let w (i : Fin E.n) (b : Bits (Fin E.t)) : ℝ :=
    if E.g i b = p%E.d i then ((E.fiber i (p%E.d i)).card:ℝ)⁻¹ else 0
  have h : ∀ i, ∑ b,w i b = 1 := by
    intro i
    have hco := (CRTState.mod_coprime p (E.d i)).mpr (hp i)
    obtain ⟨b,hb⟩ := E.hsurj i (p%E.d i) (Nat.mod_lt _ (E.hmod i).1) hco
    have hpos : 0 < (E.fiber i (p%E.d i)).card := Finset.card_pos.mpr ⟨b,by simp [Encoding.fiber,hb]⟩
    calc
      ∑ b,w i b = ∑ b ∈ E.fiber i (p%E.d i), ((E.fiber i (p%E.d i)).card:ℝ)⁻¹ := by
        simp only [Encoding.fiber,Finset.sum_filter,w]
      _ = 1 := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_inv_cancel₀ (by exact_mod_cast hpos.ne')
  unfold expect
  simp only [mul_one]
  calc
    _ = ∑ b : Fin E.n → Bits (Fin E.t), ∏ i,w i (b i) := by
      apply Fintype.sum_equiv e
      intro b; rfl
    _ = ∏ i,∑ b,w i b := (Fintype.prod_sum w).symm
    _ = 1 := by simp [h]

private def activeBits {n t : ℕ} (q : Fin n → ℕ) (R : ℕ) : Finset (Fin n × Fin t) :=
  Finset.univ.filter (fun ij => q ij.1 ∣ R)

private def rejectClause {ι : Type*} (A : Finset ι) (v : A → Bool) : List (Literal ι) :=
  (Finset.univ : Finset A).toList.map (fun j => (j.val, !(v j)))

private theorem rejectClause_iff {ι : Type*} (A : Finset ι) (v : A → Bool) (b : Bits ι) :
    (∃ l ∈ rejectClause A v,b l.1=l.2) ↔ ∃ j : A,b j.val ≠ v j := by
  classical
  simp only [rejectClause,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨l,⟨j,rfl⟩,hj⟩
    exact ⟨j,by cases h : v j <;> simp_all⟩
  · rintro ⟨j,hj⟩
    exact ⟨(j.val,!(v j)),⟨j,rfl⟩,by cases h : v j <;> simp_all⟩

/-- Only patterns on the prime factors of R are enumerated, never the full cube. -/
private def forbiddenPatterns {n t : ℕ} (B M a : ℕ) (q d : Fin n → ℕ)
    (g : Fin n → Bits (Fin t) → ℕ) (R : ℕ) : Finset (activeBits (t:=t) q R → Bool) :=
  Finset.univ.filter (fun v => ∃ p : ℕ, p%M=a ∧ Bad cfg p R ∧
    ∃ b : Bits (Fin n × Fin t), (∀ i,p%d i=g i (fun j => b (i,j))) ∧
      ∀ j : activeBits (t:=t) q R,b j.val=v j)

private def makeCNF {n t : ℕ} (B M a : ℕ) (q d : Fin n → ℕ)
    (g : Fin n → Bits (Fin t) → ℕ) : CNF (Fin n × Fin t) :=
  (witnessModuli B).toList.flatMap (fun R =>
    (forbiddenPatterns (cfg := cfg) B M a q d g R).toList.map (rejectClause (activeBits q R)))

private theorem makeCNF_accept {n t : ℕ} (B M a : ℕ) (q d : Fin n → ℕ)
    (g : Fin n → Bits (Fin t) → ℕ)
    (hag : ∀ R ∈ witnessModuli B, ∀ x y : ℕ, x%M=y%M →
      (∀ i,q i ∣ R → x%d i=y%d i) → x ≡ y [MOD R])
    (p : ℕ) (b : Bits (Fin n × Fin t)) (hp : p%M=a)
    (hb : ∀ i,p%d i=g i (fun j => b (i,j))) :
    cnfValue (makeCNF (cfg := cfg) B M a q d g) b = if Good cfg B p then 1 else 0 := by
  classical
  have hiff : (∀ clause ∈ makeCNF (cfg := cfg) B M a q d g, ∃ l ∈ clause,b l.1=l.2) ↔ Good cfg B p := by
    constructor
    · intro h R hR hw
      have hRm : R ∈ witnessModuli B := by simp [witnessModuli,hw.1,hw.2.1]; omega
      let v : activeBits (t:=t) q R → Bool := fun j => b j.val
      have hv : v ∈ forbiddenPatterns (cfg := cfg) B M a q d g R := by
        simp only [forbiddenPatterns,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨p,hp,hw,b,hb,fun _ => rfl⟩
      have hc : rejectClause (activeBits q R) v ∈ makeCNF (cfg := cfg) B M a q d g := by
        simp only [makeCNF,List.mem_flatMap,Finset.mem_toList,List.mem_map]
        exact ⟨R,hRm,v,hv,rfl⟩
      obtain ⟨j,hj⟩ := (rejectClause_iff _ _ _).mp (h _ hc)
      exact hj rfl
    · intro h clause hc
      simp only [makeCNF,List.mem_flatMap,Finset.mem_toList,List.mem_map] at hc
      obtain ⟨R,hR,v,hv,rfl⟩ := hc
      apply (rejectClause_iff _ _ _).mpr
      by_contra hn
      push_neg at hn
      simp only [forbiddenPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hv
      obtain ⟨x,hx,hw,b',hb',hv⟩ := hv
      have hxy : x ≡ p [MOD R] := hag R hR x p (hx.trans hp.symm) (by
        intro i hi
        rw [hb',hb]
        congr 1
        funext j
        let z : activeBits (t:=t) q R := ⟨(i,j),by simp [activeBits,hi]⟩
        exact (hv z).trans (hn z).symm)
      exact h R (density_modulus_mem B R hR).2.1 ((CRTState.witness_congr (cfg := cfg) R x p hxy).mp hw)
  unfold cnfValue
  by_cases h : Good cfg B p
  · rw [if_pos (hiff.mpr h), if_pos h]
  · have hn : ¬ (∀ clause ∈ makeCNF (cfg := cfg) B M a q d g, ∃ l ∈ clause, b l.1 = l.2) :=
      fun hgood => h (hiff.mp hgood)
    rw [if_neg hn, if_neg h]

private theorem active_card {n t : ℕ} (q : Fin n → ℕ) (hq : Function.Injective q)
    (hprime : ∀ i,(q i).Prime) (R : ℕ) (hR : 0 < R) :
    (activeBits (t:=t) q R).card ≤ R.primeFactors.card*t := by
  classical
  let f : ↥(activeBits (t:=t) q R) → ↥(R.primeFactors) × Fin t := fun ij =>
    (⟨q ij.val.1,Nat.mem_primeFactors.mpr ⟨hprime _,by simpa [activeBits] using ij.property,hR.ne'⟩⟩,ij.val.2)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (hq (congrArg (fun z : ↥(R.primeFactors) × Fin t => z.1.val) h)) (congrArg (fun z : ↥(R.primeFactors) × Fin t => z.2) h)
  simpa using Fintype.card_le_of_injective f hf

/-- Each clause fixes the active bits of just one modulus. The number of
    active prime blocks is at most ω(R), regardless of the forbidden set. -/
private theorem clause_width_bound {n t : ℕ} (B : ℕ) (hB : 840 ≤ B)
    (M a : ℕ) (q d : Fin n → ℕ) (g : Fin n → Bits (Fin t) → ℕ)
    (hq : Function.Injective q) (hprime : ∀ i,(q i).Prime)
    (ht : (t:ℝ) ≤ 100*(1+1+Real.log (B:ℝ))) :
    ∀ cl ∈ makeCNF (cfg := cfg) B M a q d g,
      (cl.length:ℝ) ≤ 400*(1+Real.log (B:ℝ))^2 := by
  classical
  intro cl hcl
  simp only [makeCNF,List.mem_flatMap,Finset.mem_toList,List.mem_map] at hcl
  obtain ⟨R,hR,v,hv,rfl⟩ := hcl
  have hlen : (rejectClause (activeBits (t:=t) q R) v).length =
      (activeBits (t:=t) q R).card := by
    simp [rejectClause,Fintype.card_coe]
  rw [hlen]
  have hRdata := density_modulus_mem B R hR
  have hactive : ((activeBits (t:=t) q R).card:ℝ) ≤
      (R.primeFactors.card:ℝ)*(t:ℝ) := by
    exact_mod_cast active_card (t:=t) q hq hprime R hRdata.1
  have hω := CRTState.omega_log R hRdata.1
  have hlogR : Real.log (R:ℝ) ≤ Real.log (B:ℝ) :=
    Real.log_le_log (by exact_mod_cast hRdata.1) (by exact_mod_cast hRdata.2.1)
  have hlogB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ B by omega))
  let L : ℝ := 1+Real.log (B:ℝ)
  have hωL : (R.primeFactors.card:ℝ) ≤ 2*L := by dsimp [L]; linarith
  have htL : (t:ℝ) ≤ 200*L := by dsimp [L]; linarith
  have hL : 0 ≤ L := by dsimp [L]; linarith
  calc
    _ ≤ (R.primeFactors.card:ℝ)*(t:ℝ) := hactive
    _ ≤ (2*L)*(200*L) := mul_le_mul hωL htL (by positivity) (by linarith)
    _ = _ := by dsimp [L]; ring

private theorem clause_bound {n t : ℕ} (B : ℕ) (H : ℝ) (hB : 840 ≤ B) (hH : 1 ≤ H)
    (M a : ℕ) (q d : Fin n → ℕ) (g : Fin n → Bits (Fin t) → ℕ)
    (hq : Function.Injective q) (hprime : ∀ i,(q i).Prime)
    (ht : (t:ℝ) ≤ 100*(H+1+Real.log (B:ℝ))) :
    Real.log (((makeCNF (cfg := cfg) B M a q d g).length:ℝ)+2) ≤ 300*(H+1+Real.log (B:ℝ))*(1+Real.log (B:ℝ)) := by
  classical
  let L := Real.log (B:ℝ)
  let Q := H+1+L
  let K : ℕ := ⌈2*L⌉₊
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have hK : (K:ℝ) ≤ 2*L+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*L)).le
  have hK' : ∀ R ∈ witnessModuli B, R.primeFactors.card ≤ K := by
    intro R hR
    have hr := density_modulus_mem B R hR
    have hh := CRTState.omega_log R hr.1
    have hl : Real.log (R:ℝ) ≤ Real.log (B:ℝ) :=
      Real.log_le_log (by exact_mod_cast hr.1) (by exact_mod_cast hr.2.1)
    have hk := Nat.le_ceil (2*L)
    exact_mod_cast (show (R.primeFactors.card:ℝ) ≤ (K:ℝ) from by dsimp [L] at *; linarith)
  have hcard : ∀ R ∈ witnessModuli B, (forbiddenPatterns (cfg := cfg) B M a q d g R).card ≤ 2^(K*t) := by
    intro R hR
    calc
      _ ≤ Fintype.card (activeBits (t:=t) q R → Bool) := Finset.card_le_univ _
      _ = 2^((activeBits (t:=t) q R).card) := by simp [Fintype.card_fun]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) ((active_card q hq hprime R (density_modulus_mem B R hR).1).trans (Nat.mul_le_mul_right t (hK' R hR)))
  have hm : (makeCNF (cfg := cfg) B M a q d g).length ≤ (B+1)*2^(K*t) := by
    unfold makeCNF
    rw [List.length_flatMap]
    simp only [List.length_map,Finset.length_toList]
    -- The sum of the clause counts is bounded by the constant bound per modulus.
    have hs : ∑ R ∈ witnessModuli B,(forbiddenPatterns (cfg := cfg) B M a q d g R).card ≤ (witnessModuli B).card*2^(K*t) := by
      calc
        _ ≤ ∑ R ∈ witnessModuli B,2^(K*t) := Finset.sum_le_sum hcard
        _ = _ := by simp
    have hmods : (witnessModuli B).card ≤ B+1 := by
      unfold witnessModuli
      simpa using (Finset.card_filter_le (s:=Finset.range (B+1)) (fun R => 2 ≤ R ∧ R % 2 = 1))
    have hsum : ((witnessModuli B).toList.map (fun R => (forbiddenPatterns (cfg := cfg) B M a q d g R).card)).sum =
        ∑ R ∈ witnessModuli B,(forbiddenPatterns (cfg := cfg) B M a q d g R).card := by
      simp [Finset.sum_map_toList]
    rw [hsum]
    exact hs.trans (Nat.mul_le_mul_right _ hmods)
  have hpow : 1 ≤ (2:ℝ)^(K*t) := one_le_pow₀ (by norm_num)
  have hm' : ((makeCNF (cfg := cfg) B M a q d g).length:ℝ)+2 ≤ ((B:ℝ)+3)*2^(K*t) := by
    have h := (show ((makeCNF (cfg := cfg) B M a q d g).length:ℝ) ≤ ((B:ℝ)+1)*2^(K*t) by exact_mod_cast hm)
    nlinarith
  have hb4 : (B:ℝ)+3 ≤ 4*(B:ℝ) := by
    have hB1 : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
    linarith
  have hlb := Real.log_le_log (by positivity : 0 < (B:ℝ)+3) hb4
  rw [Real.log_mul (by norm_num) (by positivity),show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num] at hlb
  calc
    _ ≤ Real.log (((B:ℝ)+3)*2^(K*t)) := Real.log_le_log (by positivity) hm'
    _ = Real.log ((B:ℝ)+3)+(K:ℝ)*(t:ℝ)*Real.log 2 := by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_mul]
    _ ≤ 300*Q*(1+L) := by
      have ht' : (t:ℝ) ≤ 100*Q := ht
      have hmul := mul_le_mul hK ht' (Nat.cast_nonneg (α:=ℝ) t) (by positivity : 0 ≤ 2*L+1)
      have hlogmul := mul_le_mul_of_nonneg_left log2_bounds.2 (show 0 ≤ (K:ℝ)*(t:ℝ) by positivity)
      have hQ : 1 ≤ Q := by dsimp [Q]; linarith
      change Real.log ((B:ℝ)+3)+(K:ℝ)*(t:ℝ)*Real.log 2 ≤ 300*Q*(1+L)
      have hLB : Real.log ((B:ℝ)+3) ≤ L+2 := by dsimp [L]; linarith [log2_bounds.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hQ) hL,mul_nonneg (show 0 ≤ Q by linarith) hL]

private theorem selected_factor {n : ℕ} (L : ℕ) (q : Fin n → ℕ)
    (hq : Function.Injective q) (hp : ∀ i,(q i).Prime) (s : Finset (Fin n)) (p : ℕ) :
    (∏ i ∈ s,q i ^ L.factorization (q i)).factorization p =
      if ∃ i ∈ s,q i=p then L.factorization p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
  have hterm (i : Fin n) (hi : i ∈ s) :
      (q i ^ L.factorization (q i)).factorization p = if q i=p then L.factorization (q i) else 0 := by
    rw [(hp i).factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · obtain ⟨i,hi,hip⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hip]
    · intro j hj hji
      have hne : q j ≠ p := fun hh => hji (hq (hh.trans hip.symm))
      simp [hne]
    · exact fun hh => (hh hi).elim
  · apply Finset.sum_eq_zero
    intro i hi
    simp [show q i ≠ p from fun hh => h ⟨i,hi,hh⟩]

private theorem fixed_factor (c : FixedCRT cfg B H) (p : ℕ) :
    c.M.factorization p = if p ∈ c.M.primeFactors then (Nat.lcmUpto B).factorization p else 0 := by
  classical
  by_cases hp : p ∈ c.M.primeFactors
  · rw [if_pos hp]
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl := (Nat.factorization_le_iff_dvd c.hM.ne' (Nat.lcmUpto_ne_zero B)).mpr c.hdvd p
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hpr.ne_zero) c.hM.ne').mpr (c.hfull p hp) p
    rw [Nat.factorization_pow_self hpr,← Nat.factorization_lcmUpto B hpr] at h
    exact le_antisymm hl h
  · rw [if_neg hp]
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

private theorem unit_tuple_card (E : Encoding B H c) :
    (residueSpace B c.M c.a).card = ∏ i,(E.d i).totient := by
  classical
  let A := residueSpace B c.M c.a
  let G (i : Fin E.n) := (unitsRange (E.d i) : Type)
  let f : A → ∀ i,G i := fun r i => ⟨r.val%E.d i,by
    have hr := (Finset.mem_filter.mp r.property).2.1
    have hdvd : E.d i ∣ Nat.lcmUpto B := by
      rw [← E.hprod]
      exact (Finset.dvd_prod_of_mem E.d (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    have hco := Nat.Coprime.coprime_dvd_right hdvd hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (E.hmod i).1), (CRTState.mod_coprime _ _).mpr hco⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hx := Finset.mem_filter.mp x.property
    have hy := Finset.mem_filter.mp y.property
    exact (full_agree E x.val y.val (hx.2.2.trans hy.2.2.symm) (fun i =>
      congrArg (fun v => (v i).val) h)).eq_of_lt_of_lt (Finset.mem_range.mp hx.1) (Finset.mem_range.mp hy.1)
  have hsurj : Function.Surjective f := by
    intro v
    have hv : ∀ i,(v i).val < E.d i ∧ Nat.Coprime (v i).val (E.d i) := by
      intro i; simpa [G,unitsRange] using (v i).property
    obtain ⟨r,hr,hrM,hrd⟩ := crt_tuple Finset.univ c.M c.a E.d (fun i => (v i).val)
      c.hM c.ha (fun i _ => (E.hmod i).1) (fun i _ => (hv i).1)
      (fun i _ => (E.hmod i).2.2.symm) (fun i _ j _ hij => E.hpair i j hij)
    have hrco : Nat.Coprime r (Nat.lcmUpto B) := by
      rw [← E.hprod]
      have hcM : Nat.Coprime r c.M := (CRTState.mod_coprime _ _).mp (by simpa [hrM] using c.hcop)
      exact hcM.mul_right (Nat.coprime_fintype_prod_right_iff.mpr (fun i =>
        (CRTState.mod_coprime _ _).mp (by simpa [hrd i (Finset.mem_univ i)] using (hv i).2)))
    have hr' : r < Nat.lcmUpto B := by rwa [← E.hprod]
    refine ⟨⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr',hrco,hrM⟩⟩,?_⟩
    funext i
    apply Subtype.ext
    exact hrd i (Finset.mem_univ i)
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  rw [Fintype.card_coe, Fintype.card_pi] at he
  calc
    _ = ∏ i, Fintype.card (G i) := he
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      change Fintype.card ↥(unitsRange (E.d i)) = (E.d i).totient
      rw [Fintype.card_coe]
      simp [unitsRange,Nat.totient_eq_card_coprime,Nat.coprime_comm]

theorem lift_supported (E : Encoding B H c) (r : ℕ) (b : Bits (Fin E.n × Fin E.t))
    (h : E.liftWeight r b ≠ 0) (i : Fin E.n) : r%E.d i = E.g i (fun j => b (i,j)) := by
  by_contra hn
  apply h
  unfold Encoding.liftWeight
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hn])

private theorem survival_identity (E : Encoding B H c) :
    expect E.modelWeight (cnfValue E.F) = survival cfg B c.M c.a := by
  classical
  let A := residueSpace B c.M c.a
  have hcard := unit_tuple_card E
  have hmass (b : Bits (Fin E.n × Fin E.t)) :
      E.modelWeight b = (∑ r ∈ A,E.liftWeight r b)/(A.card:ℝ) := by
    let v (i : Fin E.n) := E.g i (fun j => b (i,j))
    obtain ⟨r,hr,hrM,hrd⟩ := crt_tuple Finset.univ c.M c.a E.d v c.hM c.ha
      (fun i _ => (E.hmod i).1) (fun i _ => (E.hunit i _).1)
      (fun i _ => (E.hmod i).2.2.symm) (fun i _ j _ hij => E.hpair i j hij)
    have hrd' : ∀ i,r%E.d i=v i := fun i => hrd i (Finset.mem_univ i)
    have hco : Nat.Coprime r (Nat.lcmUpto B) := by
      rw [← E.hprod]
      have hcM : Nat.Coprime r c.M := (CRTState.mod_coprime _ _).mp (by simpa [hrM] using c.hcop)
      exact hcM.mul_right (Nat.coprime_fintype_prod_right_iff.mpr (fun i =>
        (CRTState.mod_coprime _ _).mp (by rw [hrd' i]; exact (E.hunit i _).2)))
    have hrA : r ∈ A := by
      have hr' : r < Nat.lcmUpto B := by rwa [← E.hprod]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr', hco, hrM⟩
    have hsum : (∑ x ∈ A,E.liftWeight x b) = E.liftWeight r b := by
      apply Finset.sum_eq_single r
      · intro x hx hxr
        by_contra hn
        apply hxr
        have hx' := Finset.mem_filter.mp hx
        apply (full_agree E x r (hx'.2.2.trans hrM.symm) (fun i => (lift_supported E x b hn i).trans (hrd' i).symm)).eq_of_lt_of_lt
        · exact Finset.mem_range.mp hx'.1
        · rwa [← E.hprod]
      · exact fun hh => (hh hrA).elim
    rw [hsum,show A.card = ∏ i,(E.d i).totient from hcard]
    unfold Encoding.modelWeight Encoding.liftWeight
    have hh (i : Fin E.n) : E.g i (fun j => b (i,j)) = r%E.d i := (hrd' i).symm
    have heq : (∏ i : Fin E.n, if E.g i (fun j => b (i,j)) = r%E.d i then
        ((E.fiber i (r%E.d i)).card:ℝ)⁻¹ else 0) =
        ∏ i : Fin E.n, ((E.fiber i (E.g i (fun j => b (i,j)))).card:ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _
      simp [← hh i]
    rw [heq,Nat.cast_prod,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]
    ring
  have hnorm : ∀ r ∈ A, expect (E.liftWeight r) (fun _ => 1) = 1 := by
    intro r hr
    apply sum_lift E r
    intro i
    have hdvd : E.d i ∣ Nat.lcmUpto B := by
      rw [← E.hprod]
      exact (Finset.dvd_prod_of_mem E.d (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    exact Nat.Coprime.coprime_dvd_right hdvd (Finset.mem_filter.mp hr).2.1
  have hrow (r : ℕ) (hr : r ∈ A) :
      expect (E.liftWeight r) (cnfValue E.F) = if Good cfg B r then 1 else 0 := by
    have hh : ∀ b,E.liftWeight r b * cnfValue E.F b = E.liftWeight r b * (if Good cfg B r then 1 else 0) := by
      intro b
      by_cases hz : E.liftWeight r b=0
      · simp [hz]
      · rw [E.haccept r b (Finset.mem_filter.mp hr).2.2 (lift_supported E r b hz)]
    unfold expect
    rw [Finset.sum_congr rfl (fun b _ => hh b),← Finset.sum_mul]
    have hh' := hnorm r hr
    simp only [expect,mul_one] at hh'
    rw [hh',one_mul]
  unfold expect
  calc
    _ = ∑ b, (∑ r ∈ A,E.liftWeight r b * cnfValue E.F b)/(A.card:ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hmass,← Finset.sum_mul]
      ring
    _ = (∑ r ∈ A,∑ b,E.liftWeight r b * cnfValue E.F b)/(A.card:ℝ) := by
      rw [← Finset.sum_div,Finset.sum_comm]
    _ = survival cfg B c.M c.a := by
      unfold survival
      congr 1
      calc
        _ = ∑ r ∈ A,if Good cfg B r then (1:ℝ) else 0 := Finset.sum_congr rfl (fun r hr => hrow r hr)
        _ = _ := by simp [← Finset.sum_filter,A]

private theorem ratio_of_floors (E : Encoding B H c) (hB : 840 ≤ B) (hH : 1 ≤ H)
    (hT : 2*(B:ℝ)^2 ≤ (2:ℝ)^E.t*Real.exp (-10*(1:ℝ)))
    (hf : ∀ i b, 2^E.t/(E.d i).totient ≤ (E.fiber i (E.g i b)).card) :
    ∀ b,E.modelWeight b ≤ (1+Real.exp (-10*(1:ℝ)))*uniform b := by
  classical
  intro b
  let T : ℝ := 2^E.t
  let ε := Real.exp (-10*(1:ℝ))
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := by
    calc
      ε ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num [ε])
      _ = 1 := Real.exp_zero
  have hT0 : 0 < T := by dsimp [T]; positivity
  let f (i : Fin E.n) : ℝ := ((E.d i).totient:ℝ)*((E.fiber i (E.g i (fun j => b (i,j)))).card:ℝ)/T
  have hfi : ∀ i, 1-(B:ℝ)/T ≤ f i := by
    intro i
    let N := (E.d i).totient
    let m := (E.fiber i (E.g i (fun j => b (i,j)))).card
    have hN : N ≤ B := (Nat.totient_le _).trans (E.hmod i).2.1
    have hN0 : 0 < N := Nat.totient_pos.mpr (E.hmod i).1
    have hm : 2^E.t/N ≤ m := hf i _
    have hh := Nat.mod_add_div (2^E.t) N
    have hmod := Nat.mod_lt (2^E.t) hN0
    have hmul := Nat.mul_le_mul_left N hm
    have hn : 2^E.t ≤ N*m+B := by omega
    apply (le_div_iff₀ hT0).2
    have hh' : T ≤ (N:ℝ)*(m:ℝ)+(B:ℝ) := by dsimp [T]; exact_mod_cast hn
    change (1-(B:ℝ)/T)*T ≤ (N:ℝ)*(m:ℝ)
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hT0.ne']
    linarith
  have hfp : ∀ i,f i ≥ 0 := fun i => by dsimp [f]; positivity
  have hprod := product_lower (Finset.univ : Finset (Fin E.n)) f ((B:ℝ)/T) (by positivity)
    (fun i _ => hfi i) (fun i _ => hfp i)
  simp only [Finset.card_univ,Fintype.card_fin] at hprod
  have hnB : (E.n:ℝ) ≤ B := by exact_mod_cast E.hn
  have hsmall : (E.n:ℝ)*((B:ℝ)/T) ≤ ε/2 := by
    have h' : 2*(B:ℝ)^2 ≤ T*ε := hT
    calc
      (E.n:ℝ)*((B:ℝ)/T) = ((E.n:ℝ)*(B:ℝ))/T := by ring
      _ ≤ (B:ℝ)^2/T := div_le_div_of_nonneg_right (by simpa [pow_two] using mul_le_mul_of_nonneg_right hnB (Nat.cast_nonneg (α:=ℝ) B)) hT0.le
      _ ≤ ε/2 := (div_le_iff₀ hT0).2 (by nlinarith)
  have hlower : 1-ε/2 ≤ ∏ i,f i := by linarith
  have hunitprod : E.modelWeight b * (∏ i,f i) = uniform b := by
    unfold Encoding.modelWeight uniform
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ i : Fin E.n, (((E.d i).totient:ℝ)⁻¹ *
      ((E.fiber i (E.g i (fun j => b (i,j)))).card:ℝ)⁻¹)*f i = T⁻¹ := by
      intro i
      have hN : ((E.d i).totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (E.hmod i).1).ne'
      have hm : ((E.fiber i (E.g i (fun j => b (i,j)))).card:ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨fun j => b (i,j),by simp [Encoding.fiber]⟩).ne'
      dsimp [f]
      field_simp [hN,hm,hT0.ne'] <;> ring
    rw [Finset.prod_congr rfl (fun i _ => hterm i),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    simp [Bits,Fintype.card_fun,T,← pow_mul,mul_comm,inv_pow]
  have hm0 : 0 ≤ E.modelWeight b := by unfold Encoding.modelWeight; positivity
  have hu0 : 0 ≤ uniform b := by unfold uniform; positivity
  have hmul : E.modelWeight b*(1-ε/2) ≤ uniform b :=
    (mul_le_mul_of_nonneg_left hlower hm0).trans_eq hunitprod
  have hpos : 0 < 1-ε/2 := by linarith
  apply (mul_le_mul_iff_left₀ hpos).mp
  refine hmul.trans ?_
  have hscalar : 1 ≤ (1+ε)*(1-ε/2) := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  calc
    uniform b = 1*uniform b := by ring
    _ ≤ ((1+ε)*(1-ε/2))*uniform b := mul_le_mul_of_nonneg_right hscalar hu0
    _ = _ := by ring

/-- Concrete construction, with only the unmodified FixedCRT input. -/
theorem construct (hB : 840 ≤ B) (hH : 1 ≤ H) :
    ∃ E : Encoding B H c,
      (∀ b,E.modelWeight b ≤ (1+Real.exp (-10*(1:ℝ)))*uniform b) ∧
      Real.exp (-4*H) ≤ expect E.modelWeight (cnfValue E.F) ∧
      (∀ p,(∀ i,Nat.Coprime p (E.d i)) → expect (E.liftWeight p) (fun _ => 1)=1) := by
  classical
  let L := Nat.lcmUpto B
  let F := L.primeFactors \ c.M.primeFactors
  let n := F.card
  let e : Fin n ≃ (F : Type) := (Finset.equivFinOfCardEq (s:=F) rfl).symm
  let q (i : Fin n) : ℕ := (e i).val
  have hqF (i : Fin n) : q i ∈ F := (e i).property
  have hqL (i : Fin n) : q i ∈ L.primeFactors := (Finset.mem_sdiff.mp (hqF i)).1
  have hqM (i : Fin n) : q i ∉ c.M.primeFactors := (Finset.mem_sdiff.mp (hqF i)).2
  have hq (i : Fin n) : (q i).Prime := Nat.prime_of_mem_primeFactors (hqL i)
  have hinj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hall (p : ℕ) (hp : p ∈ F) : ∃ i : Fin n,q i=p := ⟨e.symm ⟨p,hp⟩,by simp [q]⟩
  let d (i : Fin n) := q i ^ L.factorization (q i)
  have hd0 (i : Fin n) : 0 < d i := pow_pos (hq i).pos _
  have hdB (i : Fin n) : d i ≤ B := by
    dsimp [d,L]
    rw [Nat.factorization_lcmUpto B (hq i)]
    exact Nat.pow_log_le_self _ (by omega)
  have hdM (i : Fin n) : Nat.Coprime (d i) c.M := by
    exact ((hq i).coprime_iff_not_dvd.mpr (fun hd => hqM i (Nat.mem_primeFactors.mpr ⟨hq i,hd,c.hM.ne'⟩))).pow_left _
  have hpair (i j : Fin n) (hij : i ≠ j) : Nat.Coprime (d i) (d j) :=
    Nat.coprime_pow_primes _ _ (hq i) (hq j) (fun he => hij (hinj he))
  have hn : n ≤ B := by
    have hsub : F ⊆ Finset.Ioc 0 B := by
      intro p hp
      have hp' := (Finset.mem_sdiff.mp hp).1
      have hpr := Nat.prime_of_mem_primeFactors hp'
      have hle : p ≤ B := by
        have hm : p ∈ Nat.primesLE B := by rwa [← Nat.primeFactors_lcmUpto]
        exact Nat.le_of_mem_primesLE hm
      exact Finset.mem_Ioc.mpr ⟨hpr.pos,hle⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hprod : c.M*(∏ i,d i)=L := by
    have hp0 : (∏ i,d i) ≠ 0 := (Finset.prod_pos (fun i _ => hd0 i)).ne'
    have hL := Nat.lcmUpto_ne_zero B
    have he : (c.M*(∏ i,d i)).factorization = L.factorization := by
      ext p
      rw [Nat.factorization_mul c.hM.ne' hp0,Finsupp.add_apply,fixed_factor c]
      change (if p ∈ c.M.primeFactors then L.factorization p else 0) +
        (∏ i ∈ Finset.univ,q i ^ L.factorization (q i)).factorization p = L.factorization p
      rw [selected_factor L q hinj hq]
      by_cases hp : p ∈ c.M.primeFactors
      · have hh : ¬∃ i ∈ (Finset.univ : Finset (Fin n)),q i=p := by
          rintro ⟨i,_,rfl⟩; exact hqM i hp
        simp only [if_pos hp, if_neg hh, add_zero]
      · by_cases hpL : p ∈ L.primeFactors
        · obtain ⟨i,hi⟩ := hall p (Finset.mem_sdiff.mpr ⟨hpL,hp⟩)
          have hh : ∃ i ∈ (Finset.univ : Finset (Fin n)),q i=p := ⟨i,Finset.mem_univ _,hi⟩
          simp only [if_neg hp, if_pos hh, zero_add]
        · have hz : L.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          simp [hp,hz]
    apply Nat.dvd_antisymm
    · exact (Nat.factorization_le_iff_dvd (mul_ne_zero c.hM.ne' hp0) hL).mp (le_of_eq he)
    · exact (Nat.factorization_le_iff_dvd hL (mul_ne_zero c.hM.ne' hp0)).mp (le_of_eq he.symm)
  have hag : ∀ R ∈ witnessModuli B,∀ x y : ℕ,x%c.M=y%c.M →
      (∀ i,q i ∣ R → x%d i=y%d i) → x ≡ y [MOD R] := by
    intro R hR x y hxy hlocal
    let s := (Finset.univ : Finset (Fin n)).filter (fun i => q i ∣ R)
    have hco : Nat.Coprime c.M (∏ i ∈ s,d i) := Nat.coprime_prod_right_iff.mpr (fun i _ => (hdM i).symm)
    have hh : x ≡ y [MOD c.M*(∏ i ∈ s,d i)] := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨hxy,modEq_product s d (fun i _ j _ hij => hpair i j hij) x y (fun i hi => hlocal i (Finset.mem_filter.mp hi).2)⟩
    have hR0 := (density_modulus_mem B R hR).1.ne'
    have hprod0 : (∏ i ∈ s,d i) ≠ 0 := (Finset.prod_pos (fun i _ => hd0 i)).ne'
    have hdvd : R ∣ c.M*(∏ i ∈ s,d i) := by
      apply (Nat.factorization_le_iff_dvd hR0 (mul_ne_zero c.hM.ne' hprod0)).mp
      have hRL := (Nat.factorization_le_iff_dvd hR0 (Nat.lcmUpto_ne_zero B)).mpr (CRTState.modulus_dvd_lcm B R hR)
      intro p
      rw [Nat.factorization_mul c.hM.ne' hprod0,Finsupp.add_apply,fixed_factor c]
      change R.factorization p ≤ (if p ∈ c.M.primeFactors then L.factorization p else 0)+
        (∏ i ∈ s,q i ^ L.factorization (q i)).factorization p
      rw [selected_factor L q hinj hq]
      by_cases hp : p ∈ R.primeFactors
      · have hRLp := hRL p
        by_cases hpm : p ∈ c.M.primeFactors
        · simp only [if_pos hpm]
          exact hRLp.trans (Nat.le_add_right _ _)
        · have hpL := CRTState.primeFactors_subset_of_dvd (Nat.lcmUpto_ne_zero B) (CRTState.modulus_dvd_lcm B R hR) hp
          obtain ⟨i,hi⟩ := hall p (Finset.mem_sdiff.mpr ⟨hpL,hpm⟩)
          have his : i ∈ s := by simp [s,hi,Nat.dvd_of_mem_primeFactors hp]
          have hh : ∃ i ∈ s,q i=p := ⟨i,his,hi⟩
          simpa only [if_neg hpm, if_pos hh, zero_add] using hRLp
      · have hz : R.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hz]
    exact hh.of_dvd hdvd
  let t := bitCount B 1
  obtain ⟨ht,hT⟩ := bitCount_bounds B hB 1 (by norm_num)
  have hTB : B ≤ 2^t := by
    have hε : Real.exp (-10*(1:ℝ)) ≤ 1 := by
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
        _ = 1 := Real.exp_zero
    have h := mul_le_mul_of_nonneg_left hε (show 0 ≤ (2:ℝ)^t by positivity)
    have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    exact_mod_cast (show (B:ℝ) ≤ (2:ℝ)^t from by change 2*(B:ℝ)^2 ≤ (2:ℝ)^t*Real.exp (-10*(1:ℝ)) at hT; nlinarith)
  let g (i : Fin n) := balanced t (d i) (hd0 i)
  let E : Encoding B H c :=
    { n := n
      t := t
      d := d
      g := g
      F := makeCNF (cfg := cfg) B c.M c.a q d g
      hn := hn
      ht := ht
      hmod := fun i => ⟨hd0 i,hdB i,hdM i⟩
      hpair := hpair
      hprod := hprod
      hunit := fun i b => balanced_unit t (d i) (hd0 i) b
      hsurj := fun i a ha hc => balanced_surj t (d i) (hd0 i) ((Nat.totient_le _).trans ((hdB i).trans hTB)) a ha hc
      hclauses := clause_bound (cfg := cfg) B 1 hB (by norm_num) c.M c.a q d g hinj hq ht
      hwidth := clause_width_bound (cfg := cfg) B hB c.M c.a q d g hinj hq ht
      haccept := fun p b hp hb => makeCNF_accept (cfg := cfg) B c.M c.a q d g hag p b hp hb }
  refine ⟨E,ratio_of_floors E hB hH hT ?_,?_,sum_lift E⟩
  · intro i b
    exact balanced_floor t (d i) (hd0 i) (g i b) (balanced_unit t (d i) (hd0 i) b).1 (balanced_unit t (d i) (hd0 i) b).2
  · rw [survival_identity E]
    exact c.hsurv

end EncodingProof


/-- Obligation ENCODING: balanced surjections, exact product/CRT counting,
    CNF size, and density-ratio estimate. It also supplies normalization of
    the inverse-fiber measures, which is needed when transferring to primes. -/
theorem encoding_exists (hB : 840 ≤ B) (hH : 1 ≤ H) :
    ∃ E : Encoding B H c,
      (∀ b, E.modelWeight b ≤ (1+Real.exp (-10*(1:ℝ)))*uniform b) ∧
      Real.exp (-4*H) ≤ expect E.modelWeight (cnfValue E.F) ∧
      (∀ p, (∀ i, Nat.Coprime p (E.d i)) → expect (E.liftWeight p) (fun _ => 1) = 1) := by
  exact EncodingProof.construct hB hH

#print axioms EncodingProof.construct
#print axioms encoding_exists


end
end GeneralCRTProof
