import QuarterBarrier.Manuscript.DimensionClosure
import QuarterBarrier.Manuscript.DigitClosure
import QuarterBarrier.Manuscript.TwoAdicClosure
import Mathlib.RingTheory.ZMod.UnitsCyclic

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open Filter MeasureTheory
namespace QuarterBarrier.Manuscript
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 350000

private def localOnes (p B : ℕ) (u : ProfiniteUnits) : Prop :=
  ∀ q : ℕ, ∀ hq : q.Prime, q ≤ B → q ≠ p →
    (u.val ⟨q,hq.pos⟩).val*(p : ZMod q) = 1

/-- Extend a given cylinder to make all relevant local residues exactly one
after multiplication by a single new prime. -/
private theorem cylinder_ones_extension (m : PosLevel) (v : UnitAt m)
    (N : ℕ) (bound : ℕ → ℕ) :
    ∃ p > N, p.Prime ∧ (p : ZMod m.val) = (v⁻¹).val ∧
      ∃ u : ProfiniteUnits, u.val m = v ∧ localOnes p (bound p) u := by
  obtain ⟨p,hpN,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (v⁻¹).isUnit (max N m.val)
  have hpN' : N < p := (le_max_left _ _).trans_lt hpN
  let S := (Finset.range (bound p+1)).filter fun q => q.Prime ∧ q ≠ p
  let T : ℕ := ∏ q ∈ S, q
  have hTp : 0 < T := by
    exact Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos
  let n : PosLevel := ⟨m.val*T, Nat.mul_pos m.property hTp⟩
  have hm : p.Coprime m.val := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt ((le_max_right _ _).trans_lt hpN)) (Nat.le_of_dvd m.property hd)
  have hT : p.Coprime T := Nat.Coprime.prod_right (fun q hq =>
    (hp.coprime_iff_not_dvd.mpr fun hd => (Finset.mem_filter.mp hq).2.2
       ((((Finset.mem_filter.mp hq).2.1).dvd_iff_eq hp.ne_one).mp hd)))
  let P : UnitAt n := ZMod.unitOfCoprime p (hm.mul_right hT)
  obtain ⟨u,hu⟩ := evaluation_surjective n P⁻¹
  have loc (k : PosLevel) (hk : k.val ∣ n.val) :
      (u.val k).val*(p : ZMod k.val) = 1 := by
    have he : ZMod.castHom hk (ZMod k.val) ((P⁻¹).val*(p : ZMod n.val)) = 1 := by
      rw [← ZMod.coe_unitOfCoprime p (hm.mul_right hT), ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    simpa only [map_mul, map_natCast, ← hu, reduce_unit u k n hk] using he
  have hm₁ : m.val ∣ n.val := dvd_mul_right _ _
  have hu₁ : u.val m = v := by
    have he := loc m hm₁
    rw [hpm] at he
    have hh : u.val m * v⁻¹ = 1 := Units.ext he
    calc
      u.val m = (u.val m * v⁻¹) * v := by simp [mul_assoc]
      _ = v := by rw [hh, one_mul]
  refine ⟨p,hpN',hp,hpm,u,hu₁,?_⟩
  intro q hq hqB hqp
  have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq,hqp⟩
  exact loc ⟨q,hq.pos⟩ ((Finset.dvd_prod_of_mem id hmem).trans (dvd_mul_left _ _))

private theorem localOnes_open (p B : ℕ) : IsOpen {u | localOnes p B u} := by
  let J := {q : Fin (B+1) // q.val.Prime ∧ q.val ≠ p}
  let jlevel (j : J) : PosLevel := ⟨j.1.val,j.2.1.pos⟩
  let U (j : J) : Set (UnitAt (jlevel j)) := {x | x.val*(p : ZMod j.1.val) = 1}
  have he : {u | localOnes p B u} =
      ⋂ j : J, (fun u : ProfiniteUnits => u.val (jlevel j)) ⁻¹' U j := by
    ext u
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,localOnes]
    constructor
    · intro h j
      exact h j.1.val j.2.1 (Nat.lt_succ_iff.mp j.1.isLt) j.2.2
    · intro h q hq hqB hqp
      exact h ⟨⟨q,Nat.lt_succ_iff.mpr hqB⟩,hq,hqp⟩
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  letI : TopologicalSpace (UnitAt (jlevel j)) := unitAtTopology (jlevel j)
  letI : DiscreteTopology (UnitAt (jlevel j)) := ⟨rfl⟩
  exact (isOpen_discrete (U j)).preimage ((continuous_apply (jlevel j)).comp continuous_subtype_val)

private def onesTrial (N : ℕ) (bound : ℕ → ℕ) (prog : Bool) : Set ProfiniteUnits :=
  {u | ∃ p > N, p.Prime ∧ (prog = true → p % 840 = 1) ∧ localOnes p (bound p) u}

private theorem onesTrial_open (N : ℕ) (bound : ℕ → ℕ) (prog : Bool) :
    IsOpen (onesTrial N bound prog) := by
  let J := {p : ℕ // N < p ∧ p.Prime ∧ (prog = true → p % 840 = 1)}
  have he : onesTrial N bound prog =
      ⋃ p : J, {u : ProfiniteUnits | localOnes p.val (bound p.val) u} := by
    ext u
    simp only [onesTrial,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨p,hp,hp',hq,ht⟩
      exact ⟨⟨p,hp,hp',hq⟩,ht⟩
    · rintro ⟨⟨p,hp,hp',hq⟩,ht⟩
      exact ⟨p,hp,hp',hq,ht⟩
  rw [he]
  exact isOpen_iUnion (fun j : J => localOnes_open j.val (bound j.val))

private theorem onesTrial_dense (N : ℕ) (bound : ℕ → ℕ) :
    Dense (onesTrial N bound false) := by
  rw [dense_iff_inter_open]
  intro O hO ⟨x,hx⟩
  obtain ⟨m,_,hm⟩ := cylinder_basis id ⟨rfl⟩ O hO x hx
  obtain ⟨p,hpN,hp,_,u,hu,hs⟩ := cylinder_ones_extension m (x.val m) N bound
  exact ⟨u,hm u hu,⟨p,hpN,hp,by simp,hs⟩⟩

private theorem onesTrial_prog_dense (N : ℕ) (bound : ℕ → ℕ) :
    Dense (Subtype.val ⁻¹' onesTrial N bound true : Set ProgressionUnits) := by
  rw [dense_iff_inter_open]
  intro O hO ⟨x,hx⟩
  let f : ProgressionUnits → ProfiniteUnits := Subtype.val
  have hf : Topology.IsInducing (fun x => (f x).val) :=
    let h₁ : Topology.IsInducing (Subtype.val : ProfiniteUnits → UnitProduct) := ⟨rfl⟩
    let h₂ : Topology.IsInducing (Subtype.val : ProgressionUnits → ProfiniteUnits) := ⟨rfl⟩
    h₁.comp h₂
  obtain ⟨m,hm₀,hm⟩ := cylinder_basis f hf O hO x hx
  obtain ⟨p,hpN,hp,hpm,u,hu,hs⟩ :=
    cylinder_ones_extension m ((f x).val m) N bound
  have he : u.val level840 = 1 := by
    rw [← u.property level840 m hm₀, hu, (f x).property level840 m hm₀]
    exact x.property
  have hprime : p % 840 = 1 := by
    have he' := congrArg (ZMod.castHom hm₀ (ZMod 840)) hpm
    have hex : ZMod.castHom hm₀ (ZMod 840) (((f x).val m)⁻¹).val = 1 := by
      have hunit : ZMod.unitsMap hm₀ (((f x).val m)⁻¹) = 1 := by
        rw [map_inv]
        have hmap : ZMod.unitsMap (n := 840) hm₀ ((f x).val m) = x.val.val level840 :=
          (f x).property level840 m hm₀
        rw [hmap]
        change (x.val.val level840)⁻¹ = 1
        rw [x.property, inv_one]
      exact congrArg Units.val hunit
    rw [map_natCast,hex] at he'
    have hh := (ZMod.natCast_eq_natCast_iff' p 1 840).mp (by simpa using he')
    simpa using hh
  let y : ProgressionUnits := ⟨u,he⟩
  exact ⟨y,hm y hu,⟨p,hpN,hp,fun _ => hprime,hs⟩⟩

private def centerBound (g : ℕ → ℝ) (k p : ℕ) := max ⌈g p⌉₊ (extremeCutoff k p)

private theorem centers_exist (g : ℕ → ℝ) :
    (∃ u₀ : ProfiniteUnits, ∀ k N, u₀ ∈ onesTrial (max 3 N) (centerBound g k) false) ∧
    (∃ u₀ : ProgressionUnits, ∀ k N, u₀.val ∈ onesTrial (max 3 N) (centerBound g k) true) := by
  constructor
  · let A := fun j : ℕ × ℕ => onesTrial (max 3 j.2) (centerBound g j.1) false
    have hO (j : ℕ × ℕ) : IsOpen (A j) := onesTrial_open _ _ _
    have hD (j : ℕ × ℕ) : Dense (A j) := onesTrial_dense _ _
    have hd := dense_iInter_of_isOpen hO hD
    obtain ⟨u,hu⟩ := hd.nonempty
    exact ⟨u,fun k N => Set.mem_iInter.mp hu (k,N)⟩
  · let A := fun j : ℕ × ℕ => (Subtype.val ⁻¹' onesTrial (max 3 j.2) (centerBound g j.1) true :
      Set ProgressionUnits)
    have hO (j : ℕ × ℕ) : IsOpen (A j) := (onesTrial_open _ _ _).preimage continuous_subtype_val
    have hD (j : ℕ × ℕ) : Dense (A j) := onesTrial_prog_dense _ _
    have hd := dense_iInter_of_isOpen hO hD
    obtain ⟨u,hu⟩ := hd.nonempty
    exact ⟨u,fun k N => Set.mem_iInter.mp hu (k,N)⟩

private theorem squares_noWitness {u v : ProfiniteUnits} {p B : ℕ} (h : localOnes p B u) :
    ∀ R ≤ B, ¬ twistedWitness (u*v^2) p R := by
  apply no_twisted_witness_of_local_squares
  intro q hq hqB hqp
  let m : PosLevel := ⟨q,hq.pos⟩
  refine ⟨v.val m,?_⟩
  change (v.val m).val^2 = ((projection m) (u*v^2)).val*(p : ZMod q)
  have he := h q hq hqB hqp
  rw [map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val]
  calc
    _ = ((u.val m).val * (p : ZMod q)) * (v.val m).val^2 := by rw [he,one_mul]
    _ = _ := by
      change (u.val m).val * (p : ZMod q) * (v.val m).val^2 =
        (u.val m).val * (v.val m).val^2 * (p : ZMod q)
      ring

private theorem center_translate (g : ℕ → ℝ) {u₀ : ProfiniteUnits} {prog : Bool}
    (hu : ∀ k N, u₀ ∈ onesTrial (max 3 N) (centerBound g k) prog) (v : ProfiniteUnits) :
    oftenBeats (u₀*v^2) g prog ∧ critical (u₀*v^2) prog = ⊤ := by
  constructor
  · intro N
    obtain ⟨p,hp,hprime,hmod,hs⟩ := hu 0 N
    refine ⟨p,(le_max_right _ _).trans_lt hp,hprime,hmod,beats_of_no_witness _ _ _ ?_⟩
    exact fun R hR => squares_noWitness (v := v) hs R (hR.trans (le_max_left _ _))
  · apply limsup_top_of_trials
    intro k N
    obtain ⟨p,hp,hprime,hmod,hs⟩ := hu k N
    exact ⟨p,hp,hprime,hmod,fun R hR => squares_noWitness (v := v) hs R (hR.trans (le_max_right _ _))⟩

/-- For each prescribed cutoff, the exceptional set contains a coset of the
global square subgroup. The same coset also has infinite critical exponent. -/
theorem exceptional_square_cosets (g : ℕ → ℝ) :
    (∃ u₀ : ProfiniteUnits, ∀ v : ProfiniteUnits, oftenBeats (u₀*v^2) g false ∧
      critical (u₀*v^2) false = ⊤) ∧
    (∃ u₀ : ProgressionUnits, ∀ v : ProgressionUnits, oftenBeats (u₀.val*v.val^2) g true ∧
      critical (u₀.val*v.val^2) true = ⊤) := by
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := centers_exist g
  exact ⟨⟨u,center_translate g hu⟩,⟨w,fun v => center_translate g hw v.val⟩⟩

private abbrev squareKernel (G₀ : Type*) [CommGroup G₀] :=
  (powMonoidHom 2 : G₀ →* G₀).ker

private theorem squareKernel_cyclic_le_two (G₀ : Type*) [CommGroup G₀] [Finite G₀] [IsCyclic G₀] :
    Nat.card (squareKernel G₀) ≤ 2 := by
  rw [IsCyclic.card_powMonoidHom_ker]
  exact Nat.gcd_le_right _ (by decide)

private theorem squareKernel_prime_power_le_four (q e : ℕ) (hq : q.Prime) :
    Nat.card (squareKernel (ZMod (q^e))ˣ) ≤ 4 := by
  letI : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  by_cases hq₂ : q = 2
  · subst q
    by_cases he : e ≤ 2
    · letI : IsCyclic (ZMod (2^e))ˣ := (ZMod.isCyclic_units_two_pow_iff e).mpr he
      exact (squareKernel_cyclic_le_two _).trans (by decide)
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, e = n+3 := ⟨e-3,by omega⟩
      let h₈ : 8 ∣ (2:ℕ)^(n+3) := by rw [pow_add]; exact dvd_mul_left 8 _
      let f := ZMod.unitsMap h₈
      let g : (ZMod (2^(n+3)))ˣ →* (ZMod (2^(n+3)))ˣ := powMonoidHom 2
      have hle : f.ker ≤ g.range := by
        intro x hx
        have hx' : ZMod.unitsMap h₈ x = 1 := hx
        have hval := congrArg Units.val hx'
        change ZMod.castHom h₈ (ZMod 8) x.val = 1 at hval
        have heq : ZMod.castHom h₈ (ZMod 8) x.val = (x.val.val : ZMod 8) := by
          nth_rw 1 [← ZMod.natCast_zmod_val x.val]
          exact map_natCast _ _
        rw [heq] at hval
        have hxmod : x.val.val % 8 = 1 :=
          (ZMod.natCast_eq_natCast_iff' x.val.val 1 8).mp (by simpa using hval)
        obtain ⟨y,hy⟩ := two_power_square_of_mod_eight n x hxmod
        exact ⟨y,by simpa [g,pow_two] using hy⟩
      have hidx : g.range.index ≤ f.ker.index := Subgroup.index_antitone hle
      rw [Subgroup.index_range,Subgroup.index_ker] at hidx
      have hcard : Nat.card f.range ≤ 4 := by
        have hi := Nat.card_le_card_of_injective (Subtype.val : f.range → (ZMod 8)ˣ) Subtype.val_injective
        rw [Nat.card_eq_fintype_card (α := (ZMod 8)ˣ),ZMod.card_units_eq_totient] at hi
        exact hi.trans (by decide)
      exact hidx.trans hcard
  · letI : IsCyclic (ZMod (q^e))ˣ := ZMod.isCyclic_units_of_prime_pow q hq hq₂ e
    exact (squareKernel_cyclic_le_two _).trans (by decide)

private theorem squareKernel_CRT_bound (B : ℕ) :
    Nat.card (squareKernel (G B)) ≤ 4^(joint B).primeFactors.card := by
  classical
  let U : DigitPrime B → Type := fun p => (ZMod (digitPrimeModulus p))ˣ
  letI (p : DigitPrime B) : NeZero (digitPrimeModulus p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let f : squareKernel (G B) → (∀ p : DigitPrime B, squareKernel (U p)) := fun x p =>
    ⟨digitUnitCRT B x.val p, by
      have he : x.val ^ 2 = 1 := x.property
      have hh := congrArg (fun v => digitUnitCRT B v p) he
      change (digitUnitCRT B x.val p)^2=1
      simpa only [map_pow,map_one,Pi.pow_apply,Pi.one_apply] using hh⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply (digitUnitCRT B).injective
    funext p
    exact congrArg (fun z => (z p).val) h
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_pi,← Fintype.card_coe]
  calc
    _ ≤ ∏ _ : DigitPrime B, 4 := by
      apply Finset.prod_le_prod'
      intro p _
      exact squareKernel_prime_power_le_four _ _ (Nat.prime_of_mem_primeFactors p.property)
    _ = _ := by simp

private def squareFiber {B : ℕ} (c x : G B) : Finset (G B) :=
  Finset.univ.filter fun v => c*v^2=x

private theorem squareFiber_card_le (B : ℕ) (c x : G B) :
    (squareFiber c x).card ≤ Nat.card (squareKernel (G B)) := by
  classical
  by_cases hn : (squareFiber c x).Nonempty
  · obtain ⟨y,hy⟩ := hn
    have hy' : c*y^2=x := (Finset.mem_filter.mp hy).2
    let f : squareFiber c x → squareKernel (G B) := fun v =>
      ⟨y⁻¹*v.val,by
        have hv : c*v.val^2=x := (Finset.mem_filter.mp v.property).2
        have he : v.val^2=y^2 := mul_left_cancel (hv.trans hy'.symm)
        change (y⁻¹*v.val)^2=1
        rw [mul_pow,inv_pow,he,inv_mul_cancel]⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f (fun v w hv => Subtype.ext (mul_left_cancel
      (congrArg Subtype.val hv)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    exact Nat.zero_le _

/-- Every translated-square map at a finite CRT level has fibers no larger
than four per distinct prime divisor of the joint modulus. -/
theorem squareFiber_CRT_bound (B : ℕ) (c x : G B) :
    (squareFiber c x).card ≤ 4^(joint B).primeFactors.card :=
  (squareFiber_card_le B c x).trans (squareKernel_CRT_bound B)


/-- The loss from the square fibres is uniformly smaller than every
positive power of the group cardinality. This proof is elementary:
each large prime contributes at least (q-1) to the totient. -/
theorem squareFiber_CRT_subpower (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ B : ℕ, ∀ c x : G B,
        ((squareFiber c x).card : ℝ≥0∞) ≤ C * (Fintype.card (G B) : ℝ≥0∞)^s := by
  classical
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt
    (ENNReal.rpow_ne_top_of_ne_zero (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num) (y := s⁻¹))
  let C : ℝ≥0∞ := 4^(N+1)
  refine ⟨C,by finiteness,by finiteness,?_⟩
  intro B c x
  letI (q : DigitPrime B) : NeZero (digitPrimeModulus q) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero⟩
  let V (q : DigitPrime B) : Type := (ZMod (digitPrimeModulus q))ˣ
  let t (q : DigitPrime B) : ℝ≥0∞ := Fintype.card (V q)
  let a (q : DigitPrime B) : ℝ≥0∞ := if q.val ≤ N then 4 else 1
  let Small := (Finset.univ : Finset (DigitPrime B)).filter fun q => q.val ≤ N
  have hcount : Small.card ≤ N+1 := by
    rw [← Finset.card_range (N+1)]
    apply Finset.card_le_card_of_injOn (f := (Subtype.val : DigitPrime B → ℕ))
    · intro q hq
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2)
    · exact Subtype.val_injective.injOn
  have hsmall : (∏ q, a q) ≤ C := by
    change (∏ q : DigitPrime B, if q.val ≤ N then (4 : ℝ≥0∞) else 1) ≤ 4^(N+1)
    rw [← Finset.prod_filter]
    change (∏ _q ∈ Small, (4 : ℝ≥0∞)) ≤ 4^(N+1)
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) hcount
  have htone (q : DigitPrime B) : 1 ≤ t q := by
    change (1:ℝ≥0∞) ≤ ((Fintype.card (V q):ℕ):ℝ≥0∞)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := V q))
  have hpoint (q : DigitPrime B) : (4 : ℝ≥0∞) ≤ a q*(t q)^s := by
    by_cases hqN : q.val ≤ N
    · dsimp [a]
      rw [ite_eq_left hqN]
      have ht := ENNReal.rpow_le_rpow (htone q) hs.le
      rw [ENNReal.one_rpow] at ht
      calc
        (4:ℝ≥0∞) = 4*1 := by simp
        _ ≤ _ := by gcongr
    · have hq := Nat.prime_of_mem_primeFactors q.property
      have he : 0 < (joint B).factorization q.val :=
        hq.factorization_pos_of_dvd (NeZero.ne _) (Nat.dvd_of_mem_primeFactors q.property)
      have htot : q.val-1 ≤ Fintype.card (V q) := by
        rw [show Fintype.card (V q) = (digitPrimeModulus q).totient from
          ZMod.card_units_eq_totient _]
        unfold digitPrimeModulus
        rw [Nat.totient_prime_pow hq he]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hq.pos)
      have hNt : (N : ℝ≥0∞) ≤ t q := by
        change (N:ℝ≥0∞) ≤ ((Fintype.card (V q):ℕ):ℝ≥0∞)
        exact_mod_cast (show N ≤ Fintype.card (V q) from
          (by omega : N ≤ q.val-1).trans htot)
      have hp := ENNReal.rpow_le_rpow (hN.le.trans hNt) hs.le
      rw [ENNReal.rpow_inv_rpow hs.ne'] at hp
      simpa [a,hqN] using hp
  have hG : (∏ q : DigitPrime B, t q) = (Fintype.card (G B) : ℝ≥0∞) := by
    have he := Fintype.card_congr (digitUnitCRT B).toEquiv
    rw [Fintype.card_pi] at he
    change (∏ q : DigitPrime B, ((Fintype.card (V q):ℕ):ℝ≥0∞)) =
      ((Fintype.card (G B):ℕ):ℝ≥0∞)
    simpa only [Nat.cast_prod] using (congrArg (fun x : ℕ => (x : ℝ≥0∞)) he.symm)
  have hp : (∏ _q : DigitPrime B, (4 : ℝ≥0∞)) ≤ ∏ q : DigitPrime B, a q*(t q)^s :=
    Finset.prod_le_prod' (fun q _ => hpoint q)
  have hPow : (∏ q : DigitPrime B, t q)^s = ∏ q : DigitPrime B, (t q)^s :=
    (ENNReal.prod_rpow_of_nonneg (s := Finset.univ) (f := t) hs.le).symm
  rw [Finset.prod_mul_distrib, ← hPow, hG] at hp
  have hbase : ((squareFiber c x).card : ℝ≥0∞) ≤ ∏ _q : DigitPrime B, (4 : ℝ≥0∞) := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
    exact_mod_cast squareFiber_CRT_bound B c x
  exact hbase.trans (hp.trans (by gcongr))


private abbrev evalCylinder (B : ℕ) (x : G B) : Set ProfiniteUnits :=
  {u | u.val (depthLevel B) = x}

private theorem evalCylinder_measurable (B : ℕ) (x : G B) : MeasurableSet (evalCylinder B x) := by
  let m := depthLevel B
  let U : Set (UnitAt m) := {x}
  have hU : IsOpen U := isOpen_discrete U
  exact (hU.preimage ((continuous_apply m).comp continuous_subtype_val)).measurableSet

private theorem translated_square_preimage (u₀ : ProfiniteUnits) (B : ℕ) (x : G B) :
    (fun u : ProfiniteUnits => u₀*u^2) ⁻¹' evalCylinder B x =
      ⋃ y ∈ squareFiber (u₀.val (depthLevel B)) x, evalCylinder B y := by
  ext u
  simp only [Set.mem_preimage,Set.mem_setOf_eq,Set.mem_iUnion,evalCylinder,
    squareFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  let f : ProfiniteUnits →* G B := projection (depthLevel B)
  change f (u₀*u^2) = x ↔ ∃ y : G B, ∃ (_ : f u₀*y^2=x), f u=y
  simp only [map_mul,map_pow]
  constructor
  · intro hu
    exact ⟨f u,hu,rfl⟩
  · rintro ⟨y,hy,hu⟩
    rw [hu]
    exact hy

private theorem translated_square_cylinder_measure_le
    (μ : Measure ProfiniteUnits) (hμ : UniformCylinderLaw (fun n u => u.val n) μ)
    (u₀ : ProfiniteUnits) (P : Set ProfiniteUnits) (B : ℕ) (x : G B) :
    (Measure.map (fun u : ProfiniteUnits => u₀*u^2) (μ.restrict P)) (evalCylinder B x) ≤
      ((squareFiber (u₀.val (depthLevel B)) x).card : ℝ≥0∞) * crtERadius B := by
  let f := fun u : ProfiniteUnits => u₀*u^2
  have hf : Continuous f := continuous_const.mul (continuous_id.pow 2)
  rw [Measure.map_apply hf.measurable (evalCylinder_measurable B x)]
  refine (Measure.restrict_le_self (f ⁻¹' evalCylinder B x)).trans ?_
  rw [translated_square_preimage u₀ B x]
  calc
    _ ≤ ∑ y ∈ squareFiber (u₀.val (depthLevel B)) x, μ (evalCylinder B y) :=
      measure_biUnion_finset_le _ _
    _ = _ := by
      have he (y : G B) : μ (evalCylinder B y) = crtERadius B := crtCylinder_measure μ hμ B y
      simp_rw [he]
      rw [Finset.sum_const,nsmul_eq_mul]

private theorem translated_square_dimension
    (μ : Measure ProfiniteUnits) (hμ : UniformCylinderLaw (fun n u => u.val n) μ)
    (u₀ : ProfiniteUnits) (P : Set ProfiniteUnits) (hP : IsCompact P) (hPN : μ P ≠ 0) :
    letI : MetricSpace ProfiniteUnits := crtMetric
    dimH ((fun u : ProfiniteUnits => u₀*u^2) '' P) = 1 := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  let f := fun u : ProfiniteUnits => u₀*u^2
  let K := f '' P
  let ν := Measure.map f (μ.restrict P)
  have hf : Continuous f := continuous_const.mul (continuous_id.pow 2)
  have hK : MeasurableSet K := (hP.image hf).isClosed.measurableSet
  have hmass : ν K ≠ 0 := by
    dsimp [ν]
    rw [Measure.map_apply hf.measurable hK,Measure.restrict_apply (hf.measurable hK)]
    have he : f ⁻¹' K ∩ P = P :=
      Set.inter_eq_right.mpr (fun u hu => ⟨u,hu,rfl⟩)
    rwa [he]
  refine le_antisymm ((dimH_mono (Set.subset_univ K)).trans_eq crtAmbient_dimH) ?_
  by_contra! h
  obtain ⟨d,hd₁,hd₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hd : 0 < d := by
    have hp : (0:ℝ≥0∞) < d := (zero_le (a := dimH K)).trans_lt hd₁
    exact_mod_cast hp
  have hd' : (d : ℝ) < 1 := by exact_mod_cast hd₂
  obtain ⟨C,hC,hC',hsub⟩ := squareFiber_CRT_subpower (1-(d:ℝ)) (by linarith)
  apply hd₁.not_ge
  apply crt_dimH_ge_of_cylinder_bound ν K hmass hd hC hC'
  intro B _ x
  change ν (evalCylinder B x) ≤ C * crtERadius B ^ (d:ℝ)
  refine (translated_square_cylinder_measure_le μ hμ u₀ P B x).trans ?_
  calc
    _ ≤ (C * (Fintype.card (G B) : ℝ≥0∞)^(1-(d:ℝ))) * crtERadius B := by
      gcongr
      exact hsub B _ x
    _ = _ := by
      let D : ℝ≥0∞ := Fintype.card (G B)
      have hD : D ≠ 0 := by
        change ((Fintype.card (G B):ℕ):ℝ≥0∞) ≠ 0
        exact_mod_cast Fintype.card_ne_zero
      have hD' : D ≠ ⊤ := by finiteness
      rw [crtERadius_eq_card,mul_assoc]
      change C * (D ^ (1-(d:ℝ)) * D⁻¹) = C * (D⁻¹ ^ (d:ℝ))
      congr 1
      calc
        _ = D ^ (1-(d:ℝ))*D ^ (-1 : ℝ) := by rw [ENNReal.rpow_neg,ENNReal.rpow_one]
        _ = D ^ (-(d:ℝ)) := by
          rw [← ENNReal.rpow_add _ _ hD hD',show 1-(d:ℝ)+ -1 = -(d:ℝ) by ring]
        _ = _ := by rw [ENNReal.rpow_neg, ENNReal.inv_rpow]

private def progressionSet : Set ProfiniteUnits := {u | u.val level840 = 1}

private theorem progressionSet_positive
    (μ : Measure ProfiniteUnits) (hμ : UniformCylinderLaw (fun n u => u.val n) μ) :
    μ progressionSet ≠ 0 := by
  let f : ProfiniteUnits → UnitAt level840 := fun u => u.val level840
  have hone : (1 : UnitAt level840) ∈ Set.range f := ⟨1,rfl⟩
  have h := hμ.2 level840 1
  change μ progressionSet =
    (if (1 : UnitAt level840) ∈ Set.range f then ((Set.range f).toFinset.card : ℝ≥0∞)⁻¹ else 0) at h
  rw [ite_eq_left hone] at h
  rw [h]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem progressionSet_mul_square (w : ProgressionUnits) (v : ProfiniteUnits)
    (hv : v ∈ progressionSet) : w.val*v^2 ∈ progressionSet := by
  change projection level840 (w.val*v^2) = 1
  rw [map_mul,map_pow]
  change w.val.val level840 * (v.val level840)^2 = 1
  rw [w.property,show v.val level840 = 1 from hv]
  simp

/-- Both exceptional sets in both progression modes have dimension one,
without a GRH or analytic prime-counting-density premise. -/
theorem exceptionalSets_dimH (g : ℕ → ℝ) :
    letI : MetricSpace ProfiniteUnits := crtMetric
    dimH {u : ProfiniteUnits | oftenBeats u g false} = 1 ∧
    dimH {u : ProgressionUnits | oftenBeats u.val g true} = 1 ∧
    dimH {u : ProfiniteUnits | critical u false = ⊤} = 1 ∧
    dimH {u : ProgressionUnits | critical u.val true = ⊤} = 1 := by
  letI : MetricSpace ProfiniteUnits := crtMetric
  obtain ⟨⟨μ,hμ⟩,_⟩ := uniform_haar_exists
  letI : IsProbabilityMeasure μ := hμ.1
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := exceptional_square_cosets g
  let U := (fun v : ProfiniteUnits => u*v^2) '' Set.univ
  let W := (fun v : ProfiniteUnits => w.val*v^2) '' progressionSet
  have hdU : dimH U = 1 :=
    translated_square_dimension μ hμ u _ isCompact_univ (by simp)
  have hdW : dimH W = 1 :=
    translated_square_dimension μ hμ w.val _ prog_closed.isCompact (progressionSet_positive μ hμ)
  have hIso : Isometry (Subtype.val : ProgressionUnits → ProfiniteUnits) := fun _ _ => rfl
  have enclose_full (S : Set ProfiniteUnits) (hS : U ⊆ S) : dimH S = 1 :=
    le_antisymm ((dimH_mono (Set.subset_univ S)).trans_eq crtAmbient_dimH)
      (hdU.symm ▸ dimH_mono hS)
  have enclose_prog (S : Set ProgressionUnits) (hS : W ⊆ Subtype.val '' S) : dimH S = 1 :=
    le_antisymm ((dimH_mono (Set.subset_univ S)).trans_eq crtProgression_dimH)
      (by rw [← hIso.dimH_image]; exact hdW.symm ▸ dimH_mono hS)
  refine ⟨enclose_full _ ?_,enclose_prog _ ?_,enclose_full _ ?_,enclose_prog _ ?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact (hu v).1
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨⟨w.val*v^2,progressionSet_mul_square w v hv⟩,?_,rfl⟩
    change oftenBeats (w.val*v^2) g true
    exact (hw ⟨v,hv⟩).1
  · rintro _ ⟨v,_,rfl⟩
    exact (hu v).2
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨⟨w.val*v^2,progressionSet_mul_square w v hv⟩,?_,rfl⟩
    change critical (w.val*v^2) true = ⊤
    exact (hw ⟨v,hv⟩).2

/-- Only the independent-mass theorem is needed for the remaining Haar-null
clause of the exact paper statement, not for the dimension lower bounds. -/
theorem fullDimensionalExceptionalSets_of_mass (hm : UnconditionalIndependentMass) :
    FullDimensionalExceptionalSets := by
  refine ⟨crtMetric,crt_metric_exact.1,crt_metric_exact.2,?_⟩
  letI : MetricSpace ProfiniteUnits := crtMetric
  have h := exceptionalSets_dimH (fun _ => 1)
  obtain ⟨hres₁,hres₂⟩ := critical_top_residual
  obtain ⟨hnull₁,hnull₂⟩ := critical_top_null_from_narrow_mass hm
  exact ⟨fun g _ => ⟨(exceptionalSets_dimH g).1,(exceptionalSets_dimH g).2.1⟩,
    ⟨hres₁,h.2.2.1,hnull₁⟩,⟨hres₂,h.2.2.2,hnull₂⟩⟩

#print axioms exceptional_square_cosets
#print axioms squareFiber_CRT_bound
#print axioms squareFiber_CRT_subpower
#print axioms exceptionalSets_dimH
#print axioms fullDimensionalExceptionalSets_of_mass
end
end QuarterBarrier.Manuscript
