import WeightedCRT.ConcreteSpectrum

/-! Concrete finite digit layouts with no repeated truncated endpoint. -/
namespace WeightedCRT
open scoped BigOperators
noncomputable section

private theorem dyadicDepthExists (a : ℕ) : ∃ k : ℕ, a ≤ 2^k := by
  refine ⟨a,?_⟩
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    have : 0 < (2:ℕ)^a := by positivity
    omega

def dyadicDepth (a : ℕ) : ℕ := Nat.find (dyadicDepthExists a)

theorem dyadicDepth_spec (a : ℕ) : a ≤ 2^dyadicDepth a :=
  Nat.find_spec (dyadicDepthExists a)

theorem dyadicDepth_min (a j : ℕ) (hj : j < dyadicDepth a) : 2^j < a :=
  lt_of_not_ge (Nat.find_min (dyadicDepthExists a) hj)

def blockLo (a j : ℕ) : ℕ := if j=0 then 0 else endpoint a (j-1)

theorem blockLo_lt_endpoint (a j : ℕ) (ha : 0<a) (hj : j≤dyadicDepth a) :
    blockLo a j<endpoint a j := by
  cases j with
  | zero => simp [blockLo,endpoint,ha]
  | succ j =>
    have hj' : j<dyadicDepth a := by omega
    have h := dyadicDepth_min a j hj'
    have hp : 0 < (2:ℕ)^j := by positivity
    simp only [blockLo, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, endpoint]
    rw [min_eq_right h.le, lt_min_iff]
    exact ⟨h,by rw [pow_succ]; omega⟩

theorem endpoint_le_blockLo (a j k : ℕ) (h : j<k) : endpoint a j≤blockLo a k := by
  have hk : k≠0 := by omega
  unfold endpoint blockLo
  rw [if_neg hk]
  exact min_le_min le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))

variable {P : Type*} [Fintype P] [DecidableEq P]

def DyadicIndex (a : P→ℕ) := Σ p : P, Fin (dyadicDepth (a p)+1)

instance (a : P→ℕ) : Fintype (DyadicIndex a) := inferInstanceAs (Fintype (Σ p : P, Fin (dyadicDepth (a p)+1)))
instance (a : P→ℕ) : DecidableEq (DyadicIndex a) := inferInstanceAs (DecidableEq (Σ p : P, Fin (dyadicDepth (a p)+1)))

def dyadicLayout (q a : P→ℕ) (hq : ∀ p,(q p).Prime) (ha : ∀ p,0<a p)
    (hinj : Function.Injective q) : DigitLayout (DyadicIndex a) where
  q := fun i=>q i.1
  lo := fun i=>blockLo (a i.1) i.2.val
  hi := fun i=>endpoint (a i.1) i.2.val
  prime := fun i=>hq i.1
  lt := fun i=>blockLo_lt_endpoint _ _ (ha i.1) (by have := i.2.isLt; omega)
  disjoint := by
    rintro ⟨p,i⟩ ⟨r,j⟩ hneq hpr
    have h : p=r := hinj hpr
    subst r
    have hne : i≠j := fun he=>hneq (by subst j; rfl)
    have hj : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun he=>hne (Fin.ext he))
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    rcases Finset.mem_Ico.mp hki with ⟨hl,hu⟩
    rcases Finset.mem_Ico.mp hkj with ⟨hl',hu'⟩
    change blockLo (a p) i.val ≤ k at hl
    change k < endpoint (a p) i.val at hu
    change blockLo (a p) j.val ≤ k at hl'
    change k < endpoint (a p) j.val at hu'
    rcases hj with hlt|hlt
    · have h := endpoint_le_blockLo (a p) i.val j.val hlt
      omega
    · have h := endpoint_le_blockLo (a p) j.val i.val hlt
      omega

/-- The first base-q digit has q-1 possible values, while all subsequent
mixed-radix digits are unconstrained. This exact bijection uses no rounding. -/
def unitRadixEquiv (q r : ℕ) (hq : 1<q) :
    Fin (q-1) × Fin r ≃ {x : Fin (q*r) // x.val % q ≠ 0} := by
  classical
  apply Equiv.ofBijective (fun v => ⟨⟨v.1.val+1+q*v.2.val,join_lt q r _ _ (by have := v.1.isLt; omega) v.2.isLt⟩, by
    change (v.1.val+1+q*v.2.val)%q≠0
    have h : v.1.val+1<q := by have := v.1.isLt; omega
    rw [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt h,add_zero,Nat.mod_eq_of_lt h]
    omega⟩)
  constructor
  · intro x y he
    have h : x.1.val+1+q*x.2.val=y.1.val+1+q*y.2.val := congrArg (fun z : {v : Fin (q*r) // v.val%q≠0} => z.val.val) he
    obtain ⟨hl,hr⟩ := join_injective q _ _ _ _ (by have := x.1.isLt; omega) (by have := y.1.isLt; omega) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hr)
  · intro x
    have hq0 : 0<q := by omega
    have hd : x.val.val/q<r := (Nat.div_lt_iff_lt_mul hq0).mpr (by simpa [Nat.mul_comm] using x.val.isLt)
    have hm := Nat.mod_lt x.val.val hq0
    have hn := x.property
    refine ⟨(⟨x.val.val%q-1,by omega⟩,⟨x.val.val/q,hd⟩), Subtype.ext (Fin.ext ?_)⟩
    change x.val.val%q-1+1+q*(x.val.val/q)=x.val.val
    rw [show x.val.val%q-1+1=x.val.val%q by omega]
    exact Nat.mod_add_div _ _

end
end WeightedCRT
