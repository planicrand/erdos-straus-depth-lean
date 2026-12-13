import QuarterBarrier.Manuscript.Metric
import Mathlib.Analysis.Complex.ExponentialBounds
import QuarterBarrier.Manuscript.Jacobi
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Nat.Factorial.Basic

open scoped BigOperators
open Filter
namespace QuarterBarrier.Manuscript
noncomputable section

instance (n : PosLevel) : DiscreteTopology (UnitAt n) := ⟨rfl⟩
instance (n : PosLevel) : CompactSpace (UnitAt n) := Finite.compactSpace
instance (n : PosLevel) : T2Space (UnitAt n) := inferInstance

abbrev UnitProduct := ∀ n : PosLevel, UnitAt n

theorem compatible_closed : IsClosed {u : UnitProduct | Compatible u} := by
  have he : {u : UnitProduct | Compatible u} =
      ⋂ m : PosLevel, ⋂ n : PosLevel, ⋂ h : m.val ∣ n.val,
        {u : UnitProduct | ZMod.unitsMap h (u n) = u m} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Compatible]
  rw [he]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq ((continuous_of_discreteTopology (f := ZMod.unitsMap h)).comp (continuous_apply n))
      (continuous_apply m)

instance : CompactSpace ProfiniteUnits := isCompact_iff_compactSpace.mp compatible_closed.isCompact

theorem prog_closed : IsClosed {u : ProfiniteUnits | u.val level840 = 1} :=
  isClosed_eq ((continuous_apply level840).comp continuous_subtype_val) continuous_const

instance : CompactSpace ProgressionUnits := isCompact_iff_compactSpace.mp prog_closed.isCompact

def towerLevel (m : PosLevel) (n : ℕ) : PosLevel :=
  ⟨m.val * n.factorial, Nat.mul_pos m.property n.factorial_pos⟩

theorem tower_dvd (m : PosLevel) {n k : ℕ} (h : n ≤ k) :
    (towerLevel m n).val ∣ (towerLevel m k).val :=
  Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)

def towerLift (m : PosLevel) (x : UnitAt m) : (n : ℕ) → UnitAt (towerLevel m n)
  | 0 => ZMod.unitsMap (by simp [towerLevel] : (towerLevel m 0).val ∣ m.val) x
  | n+1 => Classical.choose (ZMod.unitsMap_surjective (tower_dvd m (Nat.le_succ n)) (towerLift m x n))

theorem tower_step (m : PosLevel) (x : UnitAt m) (n : ℕ) :
    ZMod.unitsMap (tower_dvd m (Nat.le_succ n)) (towerLift m x (n+1)) =
      towerLift m x n := Classical.choose_spec
    (ZMod.unitsMap_surjective (tower_dvd m (Nat.le_succ n)) (towerLift m x n))

theorem tower_compatible (m : PosLevel) (x : UnitAt m) {n k : ℕ} (h : n ≤ k) :
    ZMod.unitsMap (tower_dvd m h) (towerLift m x k) = towerLift m x n := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [← ZMod.unitsMap_comp (tower_dvd m hk) (tower_dvd m (Nat.le_succ k)),
      MonoidHom.comp_apply, tower_step, ih]

theorem local_to_tower (m n : PosLevel) :
    n.val ∣ (towerLevel m n.val).val :=
  (Nat.dvd_factorial n.property le_rfl).trans (dvd_mul_left _ _)

theorem evaluation_surjective (m : PosLevel) (x : UnitAt m) :
    ∃ u : ProfiniteUnits, u.val m = x := by
  let u : UnitProduct := fun n => ZMod.unitsMap (local_to_tower m n) (towerLift m x n.val)
  have hu : Compatible u := by
    intro a b hab
    have hab' : a.val ≤ b.val := Nat.le_of_dvd b.property hab
    unfold u
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      ← ZMod.unitsMap_comp (local_to_tower m a) (tower_dvd m hab'), MonoidHom.comp_apply,
      tower_compatible m x hab']
  refine ⟨⟨u,hu⟩,?_⟩
  change u m = x
  unfold u
  have h0 : m.val ∣ (towerLevel m 0).val := by simp [towerLevel]
  rw [← ZMod.unitsMap_comp h0 (tower_dvd m (Nat.zero_le m.val)), MonoidHom.comp_apply,
    tower_compatible m x (Nat.zero_le m.val), towerLift]
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self]
  rfl

#print axioms evaluation_surjective

theorem reduce_unit (u : ProfiniteUnits) (m n : PosLevel) (h : m.val ∣ n.val) :
    ZMod.castHom h (ZMod m.val) (u.val n).val = (u.val m).val :=
  congrArg Units.val (u.property m n h)

theorem no_twisted_witness_of_local_ones (u : ProfiniteUnits) (p B : ℕ)
    (h : ∀ q : ℕ, ∀ hq : q.Prime, q ≤ B → q ≠ p →
      (u.val ⟨q,hq.pos⟩).val*(p : ZMod q) = 1) :
    ∀ R ≤ B, ¬ twistedWitness u p R := by
  rintro R hRB ⟨a,b,t,ha,hb,ht,hR,hRpos,hw⟩
  letI : NeZero R := ⟨hRpos.ne'⟩
  let r : PosLevel := ⟨R,hRpos⟩
  let w : ℕ := ((u.val r).val*(p : ZMod R)).val
  have hd : R ∣ w*t+a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    dsimp [w]
    rwa [ZMod.natCast_zmod_val]
  have hs (q : ℕ) (hqR : q ∣ R) (hq : q.Prime) :
      ∃ x : ℤ, IsCoprime x (q : ℤ) ∧ (q : ℤ) ∣ (w : ℤ)-x^2 := by
    letI : NeZero q := ⟨hq.ne_zero⟩
    let q₀ : PosLevel := ⟨q,hq.pos⟩
    have he := congrArg (ZMod.castHom hqR (ZMod q))
      (ZMod.natCast_zmod_val ((u.val r).val*(p : ZMod R)))
    simp only [map_natCast, map_mul] at he
    change (w : ZMod q) = ZMod.castHom hqR (ZMod q) (u.val r).val * (p : ZMod q) at he
    rw [reduce_unit u q₀ r hqR] at he
    by_cases hp : q = p
    · have hz : (w : ZMod q) = 0 := by rw [he, ← hp, ZMod.natCast_self, mul_zero]
      have hg := (ZMod.natCast_eq_zero_iff _ _).mpr (hqR.trans hd)
      push_cast at hg
      rw [hz, zero_mul, zero_add] at hg
      have hdA := (ZMod.natCast_eq_zero_iff _ _).mp hg
      have hdP : q ∣ 4*a*b*t := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdA 4) b).mul_right _
      rw [← hR] at hdP
      exact False.elim (hq.not_dvd_one ((Nat.dvd_add_iff_right hqR).mpr hdP))
    · have hqB : q ≤ B := (Nat.le_of_dvd hRpos hqR).trans hRB
      have he1 := he.trans (h q hq hqB hp)
      have hm : (q : ℤ) ∣ (1 : ℤ)-(w : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub w 1 q).mp (by exact_mod_cast he1)
      refine ⟨1,isCoprime_one_left,?_⟩
      rw [one_pow, show (w : ℤ)-1 = -(1-(w : ℤ)) by ring]
      exact Int.dvd_neg.mpr hm
  exact jacobi_obstruction_proved.2 R w hs ⟨a,b,t,ha,hb,ht,hR,by exact_mod_cast hd⟩

private def goodPrimes (p B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter fun q => q.Prime ∧ q ≠ p

theorem cylinder_avoiding_extension (m : PosLevel) (v : UnitAt m) (N : ℕ) (bound : ℕ → ℕ) :
    ∃ p > N, p.Prime ∧ (p : ZMod m.val) = (v⁻¹).val ∧
      ∃ u : ProfiniteUnits, u.val m = v ∧ ∀ R ≤ bound p, ¬ twistedWitness u p R := by
  obtain ⟨p,hpN,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (v⁻¹).isUnit (max N m.val)
  have hpN' : N < p := (le_max_left _ _).trans_lt hpN
  let T : ℕ := ∏ q ∈ goodPrimes p (bound p), q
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
  refine ⟨p,hpN',hp,hpm,u,hu₁, no_twisted_witness_of_local_ones u p (bound p) ?_⟩
  intro q hq hqB hqp
  have hmem : q ∈ goodPrimes p (bound p) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),hq,hqp⟩
  exact loc ⟨q,hq.pos⟩ ((Finset.dvd_prod_of_mem id hmem).trans (dvd_mul_left _ _))

#print axioms cylinder_avoiding_extension

theorem cylinder_basis {X : Type*} [TopologicalSpace X] (f : X → ProfiniteUnits)
    (hf : Topology.IsInducing (fun x => (f x).val)) (O : Set X) (hO : IsOpen O) (x : X) (hx : x ∈ O) :
    ∃ m : PosLevel, 840 ∣ m.val ∧
      ∀ y : X, (f y).val m = (f x).val m → y ∈ O := by
  obtain ⟨V,hV,rfl⟩ := hf.isOpen_iff.mp hO
  obtain ⟨s,sets,hs,hsub⟩ := isOpen_pi_iff.mp hV _ hx
  let m : PosLevel := ⟨840 * ∏ n ∈ s,n.val,
    Nat.mul_pos (by decide) (Finset.prod_pos fun n _ => n.property)⟩
  refine ⟨m,dvd_mul_right _ _,?_⟩
  intro y hy
  apply hsub
  intro n hn
  have hd : n.val ∣ m.val :=
    (Finset.dvd_prod_of_mem Subtype.val hn).trans (dvd_mul_left _ _)
  have he := congrArg (ZMod.unitsMap hd) hy
  rw [(f y).property n m hd, (f x).property n m hd] at he
  change (f y).val n ∈ sets n
  rw [he]
  exact (hs n hn).2

def extremeCutoff (k p : ℕ) : ℕ :=
  ⌈Real.exp (Real.exp ((k : ℝ)*Real.log (Real.log p)))⌉₊

def trial (k N : ℕ) (progress : Bool) : Set ProfiniteUnits :=
  {u | ∃ p : ℕ, max 3 N < p ∧ p.Prime ∧ (progress = true → p % 840 = 1) ∧
    ∀ R ≤ extremeCutoff k p, ¬ twistedWitness u p R}

theorem no_twisted_witness_open (p R : ℕ) :
    IsOpen {u : ProfiniteUnits | ¬ twistedWitness u p R} := by
  by_cases h : 0 < R
  · let r : PosLevel := ⟨R,h⟩
    let A : Set (UnitAt r) := {x | ¬∃ a b t : ℕ,
      0 < a ∧ 0 < b ∧ 0 < t ∧ R+1 = 4*a*b*t ∧
      x.val*(p : ZMod R)*(t : ZMod R)+(a : ZMod R) = 0}
    have he : {u : ProfiniteUnits | ¬ twistedWitness u p R} =
        (fun u : ProfiniteUnits => u.val r) ⁻¹' A := by
      ext u
      simp [twistedWitness,A,r,h]
    rw [he]
    letI : TopologicalSpace (UnitAt r) := unitAtTopology r
    letI : DiscreteTopology (UnitAt r) := ⟨rfl⟩
    exact (isOpen_discrete A).preimage ((continuous_apply r).comp continuous_subtype_val)
  · have he : {u : ProfiniteUnits | ¬ twistedWitness u p R} = Set.univ := by
      ext u
      simp [twistedWitness,h]
    rw [he]
    exact isOpen_univ

theorem trial_open (k N : ℕ) (progress : Bool) : IsOpen (trial k N progress) := by
  let Ps := {p : ℕ // max 3 N < p ∧ p.Prime ∧ (progress = true → p % 840 = 1)}
  have he : trial k N progress =
      ⋃ p : Ps, ⋂ R : Fin (extremeCutoff k p.val + 1),
        {u : ProfiniteUnits | ¬ twistedWitness u p.val R.val} := by
    ext u
    simp only [trial, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨p, hpN, hp, hprog, ht⟩
      exact ⟨⟨p,hpN,hp,hprog⟩,fun R => ht R.val (Nat.le_of_lt_succ R.isLt)⟩
    · rintro ⟨⟨p,hpN,hp,hprog⟩,ht⟩
      exact ⟨p,hpN,hp,hprog,fun R hR => ht ⟨R,Nat.lt_succ_of_le hR⟩⟩
  rw [he]
  exact isOpen_iUnion fun p => isOpen_iInter_of_finite fun R => no_twisted_witness_open p.val R.val

theorem trial_dense (k N : ℕ) : Dense (trial k N false) := by
  rw [dense_iff_inter_open]
  intro O hO ⟨x,hx⟩
  obtain ⟨m,_,hm⟩ := cylinder_basis id ⟨rfl⟩ O hO x hx
  obtain ⟨p,hpN,hp,_,u,hu,hs⟩ :=
    cylinder_avoiding_extension m (x.val m) (max 3 N) (extremeCutoff k)
  exact ⟨u,hm u hu,⟨p,hpN,hp,by simp,hs⟩⟩

theorem trial_prog_dense (k N : ℕ) :
    Dense (Subtype.val ⁻¹' trial k N true : Set ProgressionUnits) := by
  rw [dense_iff_inter_open]
  intro O hO ⟨x,hx⟩
  let f : ProgressionUnits → ProfiniteUnits := Subtype.val
  have hf : Topology.IsInducing (fun x => (f x).val) :=
    let h₁ : Topology.IsInducing (Subtype.val : ProfiniteUnits → UnitProduct) :=
      ⟨rfl⟩
    let h₂ : Topology.IsInducing (Subtype.val : ProgressionUnits → ProfiniteUnits) :=
      ⟨rfl⟩
    h₁.comp h₂
  obtain ⟨m,hm₀,hm⟩ := cylinder_basis f hf O hO x hx
  obtain ⟨p,hpN,hp,hpm,u,hu,hs⟩ :=
    cylinder_avoiding_extension m ((f x).val m) (max 3 N) (extremeCutoff k)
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

#print axioms trial_dense
#print axioms trial_prog_dense

theorem depth_above_cutoff (u : ProfiniteUnits) (k p : ℕ) (hp : 3 < p)
    (h : ∀ R ≤ extremeCutoff k p, ¬ twistedWitness u p R) :
    ((k : ℝ) : EReal) ≤ normalizedDepth u p := by
  have hbound : ((extremeCutoff k p + 1 : ℕ) : WithTop ℕ) ≤ twistedDepth u p := by
    apply le_sInf
    rintro _ ⟨r,rfl,hr⟩
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun h₁ => h r h₁ hr)
  unfold normalizedDepth
  cases he : twistedDepth u p with
  | top => exact le_top
  | coe R =>
    rw [he] at hbound
    have hR : extremeCutoff k p < R := Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hbound)
    have hp' : (3 : ℝ) < p := by exact_mod_cast hp
    have hlogp : 1 < Real.log p :=
      (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ) < p)).mpr (Real.exp_one_lt_three.trans hp')
    have hlogp' : 0 < Real.log (Real.log p) := Real.log_pos hlogp
    let z : ℝ := (k : ℝ)*Real.log (Real.log p)
    have hz : Real.exp (Real.exp z) < R :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hR)
    have h1 : Real.exp z < Real.log R := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hz
    have h2 : z < Real.log (Real.log R) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hlogp').mpr h2.le)

theorem limsup_top_of_trials (u : ProfiniteUnits) (progress : Bool)
    (h : ∀ k N, u ∈ trial k N progress) : critical u progress = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro a
  obtain ⟨k,hk⟩ := exists_nat_gt a
  have hf : ∃ᶠ p in primesTowardsInfinity progress, ((k : ℝ) : EReal) ≤ normalizedDepth u p := by
    rw [primesTowardsInfinity, frequently_inf_principal, frequently_atTop]
    intro N
    obtain ⟨p,hpN,hp,hprog,hcut⟩ := h k N
    exact ⟨p,(le_max_right _ _).trans hpN.le,⟨hp,hprog⟩,
      depth_above_cutoff u k p ((le_max_left _ _).trans_lt hpN) hcut⟩
  exact (EReal.coe_lt_coe_iff.mpr hk).trans_le (le_limsup_of_frequently_le hf)

theorem topological_contrast_proved : TopologicalContrast := by
  constructor
  · let V := fun kN : ℕ × ℕ => trial kN.1 kN.2 false
    refine ⟨⋂ i, V i, dense_iInter_of_isOpen (fun i => trial_open i.1 i.2 false)
      (fun i => trial_dense i.1 i.2), IsGδ.iInter_of_isOpen (fun i => trial_open i.1 i.2 false),?_⟩
    intro u hu
    exact limsup_top_of_trials u false (fun k N => Set.mem_iInter.mp hu (k,N))
  · let V := fun kN : ℕ × ℕ => (Subtype.val ⁻¹' trial kN.1 kN.2 true : Set ProgressionUnits)
    have hO (i : ℕ × ℕ) : IsOpen (V i) := (trial_open i.1 i.2 true).preimage continuous_subtype_val
    refine ⟨⋂ i, V i, dense_iInter_of_isOpen hO (fun i => trial_prog_dense i.1 i.2),
      IsGδ.iInter_of_isOpen hO,?_⟩
    intro u hu
    exact limsup_top_of_trials u.val true (fun k N => Set.mem_iInter.mp hu (k,N))

#print axioms topological_contrast_proved

def arbitraryTrial (bound : ℕ → ℕ) (N : ℕ) (progress : Bool) : Set ProfiniteUnits :=
  {u | ∃ p > N, p.Prime ∧ (progress = true → p % 840 = 1) ∧
    ∀ R ≤ bound p, ¬ twistedWitness u p R}

theorem arbitrary_trial_open (bound : ℕ → ℕ) (N : ℕ) (progress : Bool) :
    IsOpen (arbitraryTrial bound N progress) := by
  let Ps := {p : ℕ // N < p ∧ p.Prime ∧ (progress = true → p % 840 = 1)}
  have he : arbitraryTrial bound N progress =
      ⋃ p : Ps, ⋂ R : Fin (bound p.val + 1),
        {u : ProfiniteUnits | ¬ twistedWitness u p.val R.val} := by
    ext u
    simp only [arbitraryTrial, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨p, hpN, hp, hprog, ht⟩
      exact ⟨⟨p,hpN,hp,hprog⟩,fun R => ht R.val (Nat.le_of_lt_succ R.isLt)⟩
    · rintro ⟨⟨p,hpN,hp,hprog⟩,ht⟩
      exact ⟨p,hpN,hp,hprog,fun R hR => ht ⟨R,Nat.lt_succ_of_le hR⟩⟩
  rw [he]
  exact isOpen_iUnion fun p => isOpen_iInter_of_finite fun R => no_twisted_witness_open p.val R.val

/-- A strengthened category statement: every prescribed finite cutoff is
evaded along infinitely many primes for a residual set of twists. -/
theorem arbitrary_cutoff_residual_full (bound : ℕ → ℕ) :
    ∃ S : Set ProfiniteUnits, Dense S ∧ IsGδ S ∧ ∀ u ∈ S, ∀ N : ℕ,
      ∃ p > N, p.Prime ∧ ∀ R ≤ bound p, ¬ twistedWitness u p R := by
  have hO n := arbitrary_trial_open bound n false
  have hd (n : ℕ) : Dense (arbitraryTrial bound n false) := by
    apply dense_iff_inter_open.mpr
    intro O hO' ⟨x,hx⟩
    obtain ⟨m,_,hm⟩ := cylinder_basis id ⟨rfl⟩ O hO' x hx
    obtain ⟨p,hpN,hp,_,u,hu,hs⟩ := cylinder_avoiding_extension m (x.val m) n bound
    exact ⟨u,hm u hu,⟨p,hpN,hp,by simp,hs⟩⟩
  refine ⟨⋂ n, arbitraryTrial bound n false, dense_iInter_of_isOpen hO hd,
    IsGδ.iInter_of_isOpen hO,?_⟩
  intro u hu N
  obtain ⟨p,hpN,hp,_,hs⟩ := Set.mem_iInter.mp hu N
  exact ⟨p,hpN,hp,hs⟩

#print axioms arbitrary_cutoff_residual_full
end
end QuarterBarrier.Manuscript
