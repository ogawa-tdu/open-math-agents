import Erdos1052_H2_Pair21031

/-! A divisor equal to 2 modulo 3 must contain a prime of that class.
Apply this to fixed divisors of the binary and 21031 terms. -/
namespace Erdos1052H2PairModThree
open Erdos1052H2Supply Erdos1052H2Supply.Support

theorem witness_prime {m : ℕ} (hm : m%3=2) :
    ∃ p, p.Prime ∧ p∣m ∧ p%3=2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have two : 2≤m := by omega
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
    obtain ⟨t,eq⟩ := d
    by_cases h : p%3=2
    · exact ⟨p,hp,⟨t,eq⟩,h⟩
    have km : (p%3)*(t%3)%3=2 := by rwa [eq, Nat.mul_mod] at hm
    have rp := Nat.mod_lt p (by decide : 0<3)
    have rt := Nat.mod_lt t (by decide : 0<3)
    have mt : t%3=2 := by
      rcases (show p%3=0 ∨ p%3=1 by omega) with b|b <;> rw [b] at km <;> simp_all
    have lt : t<m := by nlinarith only [eq,two,hp.two_le, (show 0<t by omega)]
    obtain ⟨v,vp,vd,vm⟩ := ih t lt mt
    exact ⟨v,vp,vd.trans (eq ▸ dvd_mul_left t p),vm⟩

/-- If only z can occur as a prime factor two modulo three, its square is
exactly the obstruction to every divisor of u being one modulo three. -/
theorem all_divisors_one_iff_not_sq_dvd {u z : ℕ} (hu : u%3=1) (hz : z%3=2)
    (unique : ∀ q, q.Prime → q ∣ u → q%3=2 → q=z) :
    (∀ d, d ∣ u → d%3=1) ↔ ¬ z^2 ∣ u := by
  constructor
  · intro all sq
    have zd : z ∣ z^2 := by rw [pow_two]; exact dvd_mul_right _ _
    have := all z (zd.trans sq)
    omega
  intro no_sq
  have forces (d : ℕ) (dv : d ∣ u) (dm : d%3=2) : z ∣ d := by
    obtain ⟨q,qp,qd,qm⟩ := witness_prime dm
    exact unique q qp (qd.trans dv) qm ▸ qd
  intro d dv
  obtain ⟨e,he⟩ := dv
  have eqm : (d%3)*(e%3)%3 = 1 := by rw [← Nat.mul_mod, ← he, hu]
  by_contra h
  have residues : ∀ x y : Fin 3, x.val*y.val%3 = 1 → x.val ≠ 1 →
      x.val = 2 ∧ y.val = 2 := by decide
  have split := residues ⟨d%3, Nat.mod_lt _ (by decide)⟩ ⟨e%3, Nat.mod_lt _ (by decide)⟩ eqm h
  have zd := forces d ⟨e,he⟩ split.1
  have ze := forces e (he ▸ dvd_mul_left e d) split.2
  apply no_sq
  rw [he,pow_two]
  exact Nat.mul_dvd_mul zd ze

/-- In a mixed H2 support, the only odd prime divisor of n greater than
five and congruent to two modulo three is the seed. -/
theorem only_seed {n z w p : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (he : S={3967,w,z}) (wm : w%3=1) (hs : seven ⊆ simple n)
    (pp : p.Prime) (pn : p∣n) (p2 : p≠2) (p5 : p≠5) (pm : p%3=2) : p=z := by
  by_contra ne
  have ns : p∉S := by
    rw [he]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl) <;> omega
  have ps := simple_of_dvd perf.2.ne' hS pp p2 pn ns
  have one := simple_mod_three perf hs ps (by intro eq; subst p; norm_num at pm) p5
  omega

private theorem cofactor_obstruction {n C d : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (he : S={3967,21031,65537}) (hs : seven ⊆ simple n)
    (inprod : C∣2*n) (dv : d∣C) (dr : d%3=1) (cr : C%3=2)
    (no2 : ¬2*d∣C) (no5 : ¬5∣C) (noz : ¬65537*d∣C) : False := by
  obtain ⟨b,hb⟩ := dv
  have bm : b%3=2 := by simpa [hb,Nat.mul_mod,dr] using cr
  obtain ⟨p,pp,pb,pm⟩ := witness_prime bm
  have pc : p ∣ C := pb.trans (hb ▸ dvd_mul_left b d)
  have pdc : p*d ∣ C := by simpa [hb, Nat.mul_comm d b] using Nat.mul_dvd_mul pb (dvd_refl d)
  have p2 : p≠2 := fun e => no2 (e ▸ pdc)
  have p5 : p≠5 := fun e => no5 (e ▸ pc)
  have pn := (pp.dvd_mul.mp (pc.trans inprod)).resolve_left
    (fun hd => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hd))
  exact noz (only_seed perf hS he (by decide) hs pp pn p2 p5 pm ▸ pdc)

private theorem residue_fixed {b e q : ℕ} [NeZero q]
    (h : (b:ZMod q)^e+1=0) : q∣b^e+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact h

private theorem not_fixed {b e q : ℕ} [NeZero q]
    (h : (b:ZMod q)^e+1≠0) : ¬q∣b^e+1 := by
  intro h'
  have t := (ZMod.natCast_eq_zero_iff _ _).mpr h'
  push_cast at t
  exact h t

private theorem mod_three_fixed (b e : ℕ) (h : (b:ZMod 3)^e + 1 = 2) : (b^e+1)%3=2 := by
  have t : ((b^e+1:ℕ):ZMod 3)=(2:ℕ) := by push_cast; exact h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp t

theorem no_binary_test {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (he : S={3967,21031,65537}) (hs : seven ⊆ simple n) :
    ¬ 2^(16*65537)+1 ∣ 2*n := by
  intro D
  apply cofactor_obstruction (d:=65537^2) perf hS he hs D
  · exact residue_fixed (by reduce_mod_char)
  · decide
  · exact mod_three_fixed _ _ (by reduce_mod_char)
  · exact not_fixed (by reduce_mod_char; decide)
  · exact not_fixed (by reduce_mod_char; decide)
  · exact not_fixed (by reduce_mod_char; decide)

theorem no_w_test {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (he : S={3967,21031,65537}) (hs : seven ⊆ simple n) :
    ¬ 21031^16384+1 ∣ 2*n := by
  intro D
  apply cofactor_obstruction (d:=2*65537) perf hS he hs D
  · exact residue_fixed (by reduce_mod_char)
  · decide
  · exact mod_three_fixed _ _ (by reduce_mod_char)
  · exact not_fixed (by reduce_mod_char; decide)
  · exact not_fixed (by reduce_mod_char; decide)
  · exact not_fixed (by reduce_mod_char; decide)

private theorem subexponent {p e t k : ℕ} (hk : Odd k) (he : e=t*k) :
    p^t+1 ∣ 1+p^e := by
  have v := hk.nat_add_dvd_pow_add_pow (p^t) 1
  simpa only [one_pow,←pow_mul,←he, Nat.add_comm 1] using v

theorem binary_coprime {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (he : S={3967,21031,65537}) (hs : seven ⊆ simple n) (ha : padicValNat 2 n%32=16) :
    ¬ 65537 ∣ padicValNat 2 n := by
  intro hd
  have dk : 16*65537 ∣ padicValNat 2 n := by omega
  obtain ⟨k,eq⟩ := dk
  have ok : Odd k := Nat.odd_iff.mpr (by omega)
  have h2n : 2 ∣ n := by
    by_contra h
    have h0 := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def n Nat.prime_two] at h0
    omega
  have term := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2n,perf.2.ne'⟩)
  rw [perf.1, Nat.factorization_def n Nat.prime_two] at term
  exact no_binary_test perf hS he hs ((subexponent ok eq).trans term)

theorem w_residue_excluded {n : ℕ} {S : Finset ℕ}
    (perf : ByUnitaryProduct n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (he : S={3967,21031,65537}) (hs : seven ⊆ simple n) :
    n.factorization 21031%32768 ≠ 16384 := by
  intro h
  have dk : 16384 ∣ n.factorization 21031 := by omega
  obtain ⟨k,eq⟩ := dk
  have ok : Odd k := Nat.odd_iff.mpr (by omega)
  obtain ⟨pr,_,sq⟩ := (hS 21031).mp (he ▸ (by decide))
  have din := (dvd_pow_self 21031 (by decide : 2≠0)).trans sq
  have term := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p)
    (Nat.mem_primeFactors.mpr ⟨pr,din,perf.2.ne'⟩)
  rw [perf.1] at term
  exact no_w_test perf hS he hs ((subexponent ok eq).trans term)

end Erdos1052H2PairModThree
#print axioms Erdos1052H2PairModThree.binary_coprime
#print axioms Erdos1052H2PairModThree.w_residue_excluded
