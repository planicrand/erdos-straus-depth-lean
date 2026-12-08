import V10Main

/-! Construct the CRT model before proving survival. Adapted from
    V10ES.model_of_fixed. -/
namespace PrimeAvoidanceV11
open scoped BigOperators
open V10ExactModel
noncomputable section

private theorem selected_factor {n : ℕ} (L : ℕ) (q : Fin n → ℕ)
    (hq : Function.Injective q) (hp : ∀ i,(q i).Prime) (s : Finset (Fin n)) (p : ℕ) :
    (∏ i ∈ s,q i ^ L.factorization (q i)).factorization p =
      if ∃ i ∈ s,q i=p then L.factorization p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
  have hterm (i : Fin n) (hi : i ∈ s) : (q i ^ L.factorization (q i)).factorization p = if q i=p then L.factorization (q i) else 0 := by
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

private theorem fixed_factor {B M : ℕ} (hM : 0 < M) (hdvd : M ∣ Nat.lcmUpto B)
    (hfull : ∀ p ∈ M.primeFactors, p^(Nat.log p B) ∣ M) (p : ℕ) :
    M.factorization p = if p ∈ M.primeFactors then (Nat.lcmUpto B).factorization p else 0 := by
  classical
  by_cases hp : p ∈ M.primeFactors
  · rw [if_pos hp]
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl := (Nat.factorization_le_iff_dvd hM.ne' (Nat.lcmUpto_ne_zero B)).mpr hdvd p
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hpr.ne_zero) hM.ne').mpr (hfull p hp) p
    rw [Nat.factorization_pow_self hpr,← Nat.factorization_lcmUpto B hpr] at h
    exact le_antisymm hl h
  · rw [if_neg hp]
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

/-- A model from any union of full prime-power coordinates, independently
    of its survival probability. -/
theorem model_of_full_fixed {B M a : ℕ} (hB : 840≤B) (hM : 0<M)
    (hdvd : M ∣ Nat.lcmUpto B) (ha : a<M) (hcop : Nat.Coprime a M)
    (hfull : ∀ p ∈ M.primeFactors, p^(Nat.log p B) ∣ M) :
    ∃ g : Model B, g.M=M ∧ g.r=a := by
  classical
  let L := Nat.lcmUpto B
  let F := L.primeFactors \ M.primeFactors
  let n := F.card
  let e : Fin n ≃ (F : Type) := (Finset.equivFinOfCardEq (s:=F) rfl).symm
  let q (i : Fin n) : ℕ := (e i).val
  have hqF (i : Fin n) : q i ∈ F := (e i).property
  have hqL (i : Fin n) : q i ∈ L.primeFactors := (Finset.mem_sdiff.mp (hqF i)).1
  have hqM (i : Fin n) : q i ∉ M.primeFactors := (Finset.mem_sdiff.mp (hqF i)).2
  have hq (i : Fin n) : (q i).Prime := Nat.prime_of_mem_primeFactors (hqL i)
  have hinj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hall (p : ℕ) (hp : p ∈ F) : ∃ i : Fin n,q i=p := ⟨e.symm ⟨p,hp⟩,by simp [q]⟩
  let d (i : Fin n) := q i ^ L.factorization (q i)
  have hd0 (i : Fin n) : 0 < d i := pow_pos (hq i).pos _
  have hdB (i : Fin n) : d i ≤ B := by
    dsimp [d,L]
    rw [Nat.factorization_lcmUpto B (hq i)]
    exact Nat.pow_log_le_self _ (by omega)
  have hdM (i : Fin n) : Nat.Coprime (d i) M := by
    exact ((hq i).coprime_iff_not_dvd.mpr (fun hd => hqM i (Nat.mem_primeFactors.mpr ⟨hq i,hd,hM.ne'⟩))).pow_left _
  have hprod : M*(∏ i,d i)=L := by
    have hp0 : (∏ i,d i) ≠ 0 := (Finset.prod_pos (fun i _ => hd0 i)).ne'
    have hL := Nat.lcmUpto_ne_zero B
    have he : (M*(∏ i,d i)).factorization = L.factorization := by
      ext p
      rw [Nat.factorization_mul hM.ne' hp0,Finsupp.add_apply,fixed_factor hM hdvd hfull]
      change (if p ∈ M.primeFactors then L.factorization p else 0) +
        (∏ i ∈ Finset.univ,q i ^ L.factorization (q i)).factorization p = L.factorization p
      rw [selected_factor L q hinj hq]
      by_cases hp : p ∈ M.primeFactors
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
    · exact (Nat.factorization_le_iff_dvd (mul_ne_zero hM.ne' hp0) hL).mp (le_of_eq he)
    · exact (Nat.factorization_le_iff_dvd hL (mul_ne_zero hM.ne' hp0)).mp (le_of_eq he.symm)
  have he (i : Fin n) : 0<L.factorization (q i) := by
    apply Nat.pos_of_ne_zero
    simpa only [← Nat.support_factorization,Finsupp.mem_support_iff] using hqL i
  let g : Model B := {
    M := M
    r := a
    n := n
    q := q
    e := fun i=>L.factorization (q i)
    hM := hM
    hr := ha
    hrc := hcop
    hq := hq
    he := he
    hi := hinj
    hsmall := hdB
    hco := Nat.coprime_fintype_prod_right_iff.mpr (fun i=>(hdM i).symm)
    hprod := hprod
    hfull := hfull }
  exact ⟨g,rfl,rfl⟩

end
end PrimeAvoidanceV11
