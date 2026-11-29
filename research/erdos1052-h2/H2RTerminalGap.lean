import H2PrimeTerminal

/-! The terminal quotient at R = 3967 has a gap depending on the exponent. -/
namespace Erdos1052H2Path

/-- The alternating geometric cofactor for an odd power has residue e modulo 3968. -/
theorem R_geometric_cofactor {e : ℕ} (he : Odd e) :
    ∃ N : ℕ, 3967^e+1 = 3968*N ∧ N ≡ e [MOD 3968] := by
  obtain ⟨k,rfl⟩ := he
  change ∃ N : ℕ, 3967^(2*k+1)+1 = 3968*N ∧ N ≡ 2*k+1 [MOD 3968]
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨N,hN,hm⟩ := ih
    refine ⟨N+3966*3967^(2*k+1),?_,?_⟩
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add]
      nlinarith only [hN]
    · have a : (3967:ℕ)^(2*k+1) ≡ 3967 [MOD 3968] := by
        rw [pow_succ, pow_mul]
        simpa using ((by decide : (3967:ℕ)^2 ≡ 1 [MOD 3968]).pow k).mul_right 3967
      have two : 3966*3967^(2*k+1) ≡ 2 [MOD 3968] :=
        (a.mul_left 3966).trans (by decide)
      rw [show 2 * (k + 1) + 1 = 2*k+1+2 by omega]
      exact hm.add two

private theorem R_cofactor_prime_not_dvd {p N e : ℕ} (pp : p.Prime)
    (hd : p ∣ N) (hm : N ≡ e [MOD 3968]) (he : Odd e) (h31 : ¬31 ∣ e) : ¬p ∣ 3968 := by
  intro bad
  have pe := (hm.dvd_iff bad).mp hd
  change p ∣ 2^7*31 at bad
  rcases pp.dvd_mul.mp bad with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h)
    exact he.not_two_dvd_nat pe
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 31)).mp h
    exact h31 pe

/-- For prime odd e, an odd prime of the cofactor has order e for -3967 modulo p. -/
theorem R_cofactor_order {p e : ℕ} (pp : p.Prime) (ep : e.Prime) (he : Odd e)
    (primeRow : p ∣ 3967^e+1) (away : ¬p ∣ 3968) : 2*e ∣ p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact e.Prime := ⟨ep⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr primeRow
  push_cast at zero
  let x : ZMod p := -(3967 : ZMod p)
  have xp : x ^ e = 1 := by
    dsimp [x]
    rw [he.neg_pow]
    linear_combination -zero
  have x1 : x ≠ 1 := by
    intro eq
    apply away
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (3968 : ZMod p) = 0
    dsimp [x] at eq
    linear_combination -eq
  have xn : x ≠ 0 := by
    intro hx
    rw [hx,zero_pow ep.ne_zero] at xp
    exact zero_ne_one xp
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)
  rw [orderOf_eq_prime xp x1] at dv
  have p2 : p ≠ 2 := by rintro rfl; exact away (by decide)
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two p2
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr he.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd (by omega) dv

/-- With prime exponent, every nontrivial extra factor in the terminal quotient
is at least 2e+1. -/
theorem R_prime_terminal_gap {e r d : ℕ} (he : Odd e) (ep : e.Prime) (h31 : ¬31 ∣ e)
    (rp : r.Prime) (rl : 3968 < r) (eq : 3967^e+1=d*r) :
    d=3968 ∨ 3968*(2*e+1) ≤ d := by
  obtain ⟨N,hN,hm⟩ := R_geometric_cofactor he
  have rfull : r ∣ 3968*N := by rw [←hN,eq]; exact dvd_mul_left _ _
  have rn : r ∣ N := (rp.dvd_mul.mp rfull).resolve_left (fun h =>
    (Nat.not_le_of_lt rl) (Nat.le_of_dvd (by decide) h))
  obtain ⟨s,rs⟩ := rn
  have ds : d=3968*s := by
    apply Nat.eq_of_mul_eq_mul_right rp.pos
    rw [←eq,hN,rs]
    ac_rfl
  by_cases small : s=1
  · left; simp [ds,small]
  right
  obtain ⟨p,pp,ps⟩ := Nat.exists_prime_and_dvd small
  have pn : p ∣ N := ps.trans (rs ▸ dvd_mul_left _ _)
  have away := R_cofactor_prime_not_dvd pp pn hm he h31
  have prow : p ∣ 3967^e+1 := hN ▸ (pn.trans (dvd_mul_left _ _))
  have po := R_cofactor_order pp ep he prow away
  have pos : 0 < s := by
    by_contra! h
    have : N = 0 := by rw [rs,show s=0 by omega,mul_zero]
    simp [this] at hN
  have lo := Nat.le_of_dvd (show 0<p-1 by have := pp.two_le; omega) po
  have psle := Nat.le_of_dvd pos ps
  exact ds ▸ Nat.mul_le_mul_left 3968 (by omega)

private theorem R_exponential_lower (t : ℕ) (ht : 3 ≤ t) :
    3968*(2*t^2+1) ≤ 3967^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => decide
  | succ k ih =>
    change 3968*(2*(3+k+1)^2+1) ≤ 3967^(3+k+1)
    rw [pow_succ]
    calc
      _ ≤ 3968*(2*(3+k)^2+1)*3967 := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

/-- With composite exponent the larger complementary index contributes an
exponential factor, which already clears the same gap. -/
theorem R_composite_terminal_gap {e r d : ℕ} (he : Odd e) (el : 3 ≤ e)
    (notp : ¬e.Prime) (rp : r.Prime) (eq : 3967^e+1=d*r) : 3968*(2*e+1) ≤ d := by
  let m := e.minFac
  let t := e/m
  have md : m ∣ e := Nat.minFac_dvd e
  have mp : m.Prime := Nat.minFac_prime (by omega)
  have mo : Odd m := he.of_dvd_nat md
  have mn : m ≠ 2 := he.ne_two_of_dvd_nat md
  have ml : 3 ≤ m := by have := mp.two_le; omega
  have mt : m ≤ t := Nat.minFac_le_div (by omega) notp
  have fac : t*m=e := Nat.div_mul_cancel md
  have et : e ≤ t^2 := by rw [←fac,pow_two]; exact Nat.mul_le_mul_left t mt
  have exp := R_exponential_lower t (ml.trans mt)
  have bound := terminal_quotient_lower (by decide : 3≤3967) (by omega : e≠0) mo ml md rp eq
  change 3967^t+1 ≤ d at bound
  omega

/-- An actual R row admitting a prime terminal above 3968 has a sharp
alternative between the base cofactor and an exponent-dependent gap. -/
theorem R_terminal_gap {e r d : ℕ} (he : Odd e) (el : 3 ≤ e) (h31 : ¬31 ∣ e)
    (rp : r.Prime) (rl : 3968 < r) (eq : 3967^e+1=d*r) :
    (d=3968 ∧ e.Prime) ∨ 3968*(2*e+1) ≤ d := by
  by_cases ep : e.Prime
  · rcases R_prime_terminal_gap he ep h31 rp rl eq with h|h
    · exact Or.inl ⟨h,ep⟩
    · exact Or.inr h
  · exact Or.inr (R_composite_terminal_gap he el ep rp eq)

open Erdos1052H2Supply.Support

private theorem donor_above_3968 {q z c : ℕ} (zl : 7756 ≤ z) (cl : 4 ≤ c)
    (eq : q+1=c*z) : 3968 < q := by
  have ge := Nat.mul_le_mul_right z cl
  omega

/-- For an actual R-terminal path from a repeated Fermat seed, the same
alternative holds for its recorded terminal quotient d. -/
theorem ActualCoefficients.R_terminal_quotient_gap {n z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (hc : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (zp : z.Prime) (z2 : z ≠ 2) (zsq : z^2 ∣ n) (zm : z%3=2) :
    (d=3968 ∧ (n.factorization 3967).Prime) ∨ 3968*(2*n.factorization 3967+1) ≤ d := by
  obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,no31,_,_,el,_,_,_,gap,_⟩ := hc
  have zR : z ≠ 3967 := by rintro rfl; norm_num at zm
  have zl := (gap z ((sup z).mpr ⟨zp,z2,zsq⟩) zR).1
  obtain ⟨rs,qr,_⟩ := trace_cofactors qs cert.path
  have qlo := donor_above_3968 zl cert.initial_ge cert.initial_eq
  exact R_terminal_gap oddR el no31 (Nat.prime_of_mem_primeFactors (mem_simple rs).1)
    (qlo.trans_le qr) cert.terminal_eq

end Erdos1052H2Path

#print axioms Erdos1052H2Path.R_geometric_cofactor
#print axioms Erdos1052H2Path.R_cofactor_order
#print axioms Erdos1052H2Path.R_terminal_gap

#print axioms Erdos1052H2Path.ActualCoefficients.R_terminal_quotient_gap
