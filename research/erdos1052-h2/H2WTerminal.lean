import H2SeedForest
import H2SquarefreeShift

/-! Squarefreeness and exclusive ownership of odd factors of an even-exponent w row. -/
namespace Erdos1052H2WTerminal
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest

private theorem residue_of_even_row {p w f : ℕ} (hp : p.Prime) (p2 : p ≠ 2)
    (hf : Even f) (hd : p ∣ 1+w^f) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hf
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  rw [pow_add] at zero
  have square : ((w : ZMod p)^k)^2 = -1 := by
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_right zero
  have ne := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two p2
  omega

private theorem row_mod_four {w f : ℕ} (hw : Odd w) (hf : Even f) : (1+w^f)%4=2 := by
  obtain ⟨k, rfl⟩ := hf
  obtain ⟨u, hu⟩ := hw.pow (n := k)
  rw [pow_add,hu]
  ring_nf
  omega

private theorem triple_member {n w z : ℕ}
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hn : n ≠ 0) {p : ℕ} (hp : p ∈ ({3967,w,z} : Finset ℕ)) :
    p ∈ n.primeFactors := by
  obtain ⟨pp, _, ps⟩ := (hs p).mp hp
  exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans ps,hn⟩

/-- Every odd prime dividing the w row occurs simply in n and is 1 modulo 4. -/
theorem odd_divisor_simple {n w z p : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (hp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ 1+w^n.factorization w) :
    p ∈ simple n ∧ p % 4 = 1 := by
  have perf := (candidate_data hc).1
  have wm : w ∈ n.primeFactors := triple_member hs perf.2.ne' (by simp)
  have row := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) wm
  rw [perf.1] at row
  have dn := (hp.coprime_iff_not_dvd.mpr (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).dvd_of_dvd_mul_left (hd.trans row)
  have res := residue_of_even_row hp p2 evenf hd
  refine ⟨simple_of_dvd perf.2.ne' hs hp p2 dn ?_,res⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl|rfl)
  · norm_num at res
  · have wp := (Nat.mem_primeFactors.mp wm).1
    have wf := wp.factorization_pos_of_dvd perf.2.ne' (Nat.dvd_of_mem_primeFactors wm)
    have self := dvd_pow_self p wf.ne'
    have one := (Nat.dvd_add_left self).mp hd
    exact wp.not_dvd_one one
  · exact noz hd

/-- The entire even-exponent w row is squarefree. -/
theorem row_squarefree {n w z : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w)) :
    Squarefree (1+w^n.factorization w) := by
  have perf := (candidate_data hc).1
  have wm : w ∈ n.primeFactors := triple_member hs perf.2.ne' (by simp)
  obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  by_cases p2 : p=2
  · subst p
    have h := row_mod_four (wp.odd_of_ne_two w2) evenf
    change 4 ∣ 1+w^n.factorization w at hpp
    exact (by omega : ¬4 ∣ 1+w^n.factorization w) hpp
  have hd := (dvd_mul_right p p).trans hpp
  have ps := (odd_divisor_simple hc hs noz evenf hp p2 hd).1
  have bound := Erdos1052SeedFactors.valuation_sum perf p2
  rw [(mem_simple ps).2.2] at bound
  have low := (hp.pow_dvd_iff_le_factorization (by positivity : 1+w^n.factorization w ≠ 0)).mp
    (by simpa [pow_two] using hpp : p^2 ∣ 1+w^n.factorization w)
  have le := Finset.single_le_sum (f := fun t => (1+t^n.factorization t).factorization p)
    (fun t _ => Nat.zero_le _) wm
  omega

/-- Any different odd prime row in the same candidate intersects the w row in exactly 2. -/
theorem gcd_other_row {n w z t : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (tm : t ∈ n.primeFactors) (t2 : t ≠ 2) (tw : t ≠ w) :
    Nat.gcd (1+w^n.factorization w) (1+t^n.factorization t) = 2 := by
  have perf := (candidate_data hc).1
  have wm : w ∈ n.primeFactors := triple_member hs perf.2.ne' (by simp)
  obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
  have sq := (row_squarefree hc hs noz evenf).squarefree_of_dvd (Nat.gcd_dvd_left _ (1+t^n.factorization t))
  apply (Nat.Squarefree.ext_iff sq Nat.prime_two.squarefree).mpr
  intro p hp
  constructor
  · intro hd
    by_cases p2 : p=2
    · simp [p2]
    have hw := hd.trans (Nat.gcd_dvd_left _ (1+t^n.factorization t))
    have ht := hd.trans (Nat.gcd_dvd_right _ _)
    have ps := (odd_divisor_simple hc hs noz evenf hp p2 hw).1
    exact (tw (Erdos1052SeedFactors.unique_owner perf ps tm wm ht hw)).elim
  · intro h
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    apply Nat.dvd_gcd
    · have h := row_mod_four (wp.odd_of_ne_two w2) evenf
      omega
    · obtain ⟨j,hj⟩ := ((Nat.prime_of_mem_primeFactors tm).odd_of_ne_two t2).pow (n := n.factorization t)
      exact ⟨j+1,by omega⟩

/-- The R and w rows have exactly their obligatory factor 2 in common. -/
theorem gcd_3967_row {n w z : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w)) :
    Nat.gcd (1+w^n.factorization w) (1+3967^n.factorization 3967) = 2 := by
  have perf := (candidate_data hc).1
  have rmem : 3967 ∈ n.primeFactors := triple_member hs perf.2.ne' (by simp)
  apply gcd_other_row hc hs noz evenf rmem (by decide)
  intro eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_⟩ := hc
  rw [←eq] at evenf
  exact (Nat.not_even_iff_odd.mpr oddR) evenf

/-- The odd part of the w row is coprime to *every* different row, including t = 2. -/
theorem odd_part_coprime {n w z t : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (tm : t ∈ n.primeFactors) (tw : t ≠ w) :
    Nat.Coprime ((1+w^n.factorization w)/2) (1+t^n.factorization t) := by
  have perf := (candidate_data hc).1
  have wm : w ∈ n.primeFactors := triple_member hs perf.2.ne' (by simp)
  obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
  have mod4 := row_mod_four (wp.odd_of_ne_two w2) evenf
  apply Nat.coprime_of_dvd
  intro p hp pd other
  have p2 : p ≠ 2 := by rintro rfl; omega
  have double : (1+w^n.factorization w)/2 ∣ 1+w^n.factorization w := ⟨2,by omega⟩
  have dw := pd.trans double
  have ps := (odd_divisor_simple hc hs noz evenf hp p2 dw).1
  exact tw (Erdos1052SeedFactors.unique_owner perf ps tm wm other dw)

/-- The exponent shares only the factor 2 with its shifted power. -/
theorem gcd_exponent {n w z : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w)) :
    Nat.gcd (n.factorization w) (1+w^n.factorization w) = 2 := by
  obtain ⟨wp,w2,_⟩ := (hs w).mp (by simp)
  exact squarefree_shift_gcd (wp.odd_of_ne_two w2) evenf (row_squarefree hc hs noz evenf)

private theorem low_sieve {p : ℕ} (small : p < 152 →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31) (m12 : p%12=1) : 157 ≤ p := by
  by_contra! low
  have lt : p < 152 := by omega
  rcases small lt with h|h|h|h|h|h <;> subst p <;> norm_num at m12

/-- The simple support and the unique owner of 5 sharpen the w-row congruence. -/
theorem odd_divisor_sieve {n w z p : ℕ} (hc : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (hp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ 1+w^n.factorization w) :
    157 ≤ p ∧ p % 12 = 1 := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data hc
  have wm : w ∈ n.primeFactors := triple_member hs perf.2.ne' (by simp)
  obtain ⟨ps,mod4⟩ := odd_divisor_simple hc hs noz evenf hp p2 hd
  have s19 := sevenIn (by decide : 19 ∈ seven)
  have exp19 := (mem_simple s19).2.2
  have p5 : p ≠ 5 := by
    rintro rfl
    have d19 : 5 ∣ 1+19^n.factorization 19 := by rw [exp19]; decide
    have eq := Erdos1052SeedFactors.unique_owner perf ps wm (mem_simple s19).1 hd d19
    rw [eq,exp19] at evenf
    exact (by decide : ¬ Even (1:ℕ)) evenf
  have m3 := simple_mod_three perf sevenIn ps (by rintro rfl; omega) p5
  have m12 : p%12=1 := (Nat.modEq_and_modEq_iff_modEq_mul (a := p) (b := 1)
    (by decide : Nat.Coprime 3 4)).mp ⟨m3,mod4⟩
  refine ⟨?_,m12⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,small,_⟩ := hc
  exact low_sieve (small p hp (Nat.dvd_of_mem_primeFactors (mem_simple ps).1)) m12

end Erdos1052H2WTerminal

#print axioms Erdos1052H2WTerminal.odd_divisor_simple
#print axioms Erdos1052H2WTerminal.row_squarefree
#print axioms Erdos1052H2WTerminal.gcd_other_row

#print axioms Erdos1052H2WTerminal.gcd_3967_row
#print axioms Erdos1052H2WTerminal.odd_part_coprime
#print axioms Erdos1052H2WTerminal.odd_divisor_sieve

#print axioms Erdos1052H2WTerminal.gcd_exponent
