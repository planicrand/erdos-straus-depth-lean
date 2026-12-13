import QuarterBarrier.Manuscript.Finite

namespace QuarterBarrier.Manuscript

private theorem jacobi_aux (R n : ℕ) (hn : 0 < n) (h : 4*n ∣ R+1) :
    jacobiSym (n : ℤ) R = 1 := by
  have h4 : 4 ∣ R+1 := (dvd_mul_right 4 n).trans h
  have hR4 : R % 4 = 3 := by omega
  have hRo : Odd R := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hR4)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · let m := n/2
      have heq : n = 2*m := by dsimp [m]; omega
      have hm : 0 < m := by omega
      have hlt : m < n := by omega
      have h4m : 4*m ∣ R+1 := by
        apply dvd_trans _ h
        rw [heq]
        exact ⟨2, by ring⟩
      have h8 : 8 ∣ R+1 := by
        apply dvd_trans _ h
        rw [heq]
        exact ⟨m, by ring⟩
      have hR8 : R % 8 = 7 := by omega
      rw [heq, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
        jacobiSym.at_two hRo, ZMod.χ₈_nat_eq_if_mod_eight, hR8, ih m hlt hm h4m]
      norm_num <;> omega
    · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
      have hdiv : n ∣ R+1 := (dvd_mul_left n 4).trans h
      have hmod : (R : ℤ) ≡ (-1 : ℤ) [ZMOD (n : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        have hi : (n : ℤ) ∣ ((R+1 : ℕ) : ℤ) := by exact_mod_cast hdiv
        rw [show (-1 : ℤ) - (R : ℤ) = -((R+1 : ℕ) : ℤ) by push_cast; ring]
        exact Int.dvd_neg.mpr hi
      have hJ' := jacobiSym.mod_left' hmod
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h1 | h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hRo, hJ',
          jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four h1]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hR4, hJ',
          jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four h3, neg_neg]

theorem jacobi_obstruction_proved : JacobiObstruction := by
  have core (a b t R : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
      (hR : R+1 = 4*a*b*t) (w : ℤ) (hw : (R : ℤ) ∣ w*t+a) :
      jacobiSym w R = -1 := by
    have h4 : 4*(a*t) ∣ R+1 := ⟨b, by rw [hR]; ring⟩
    have hJ := jacobi_aux R (a*t) (Nat.mul_pos ha ht) h4
    have hd4 : 4 ∣ R+1 := (dvd_mul_right 4 (a*t)).trans h4
    have h40 : R % 4 = 3 := by omega
    have hRo := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three h40)
    have hd : t ∣ R+1 := ⟨4*a*b, by rw [hR]; ring⟩
    have hc : t.Coprime R :=
      ((Nat.coprime_self_add_left).mpr (Nat.coprime_one_left R)).coprime_dvd_left hd
    have hc' : (t : ℤ).gcd (R : ℤ) = 1 := by simpa [Int.gcd] using hc
    have hmod : w*(t : ℤ)^2 ≡ -(a : ℤ)*(t : ℤ) [ZMOD (R : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      have hh := dvd_mul_of_dvd_left hw (-(t : ℤ))
      convert hh using 1 <;> ring
    have hj := jacobiSym.mod_left' hmod
    rw [jacobiSym.mul_left, jacobiSym.sq_one' hc', mul_one] at hj
    rw [hj, neg_mul, jacobiSym.neg _ hRo, ZMod.χ₄_nat_three_mod_four h40]
    push_cast at hJ
    rw [hJ, mul_one]
  refine ⟨core, ?_⟩
  intro R w hs hw
  obtain ⟨a,b,t,ha,hb,ht,hr,hw⟩ := hw
  obtain ⟨q,hq,hqR,hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (core a b t R ha hb ht hr w hw)
  obtain ⟨u,_,hu⟩ := hs q hqR hq
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(u : ZMod q), ?_⟩
  rw [← sq, ← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [show u ^ 2 - w = -(w - u ^ 2) by ring]
  exact Int.dvd_neg.mpr hu

#print axioms jacobi_obstruction_proved
end QuarterBarrier.Manuscript
