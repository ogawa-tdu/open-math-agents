import PairModThree
import Mathlib.NumberTheory.Fermat

/-! When the binary shift is a Fermat prime, its exponent in n
is divisible by the full binary exponent. -/
namespace Erdos1052FermatPrimeGrowth
open Erdos1052H2Supply Erdos1052H2Supply.Support
open Erdos1052H2PairModThree

private lemma earlierLayer {h t z p : ℕ} (ht : h<t) (hz : z=2^(2^t)+1)
    (d : p ∣ 2^(2^h)+1) :
    (z:ZMod p) = 2 := by
  have neg := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at neg
  have neg' : (2:ZMod p)^(2^h : ℕ) = -1 := eq_neg_of_add_eq_zero_left neg
  obtain ⟨k,hk⟩ : ∃ k, t=h+1+k := ⟨t-(h+1),by omega⟩
  rw [hz,hk]
  push_cast
  rw [pow_add (2:ℕ) (h+1) k, pow_succ (2:ℕ) h,pow_mul,pow_mul,neg']
  norm_num

theorem layer_le {n z w h t m : ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (hs : seven ⊆ simple n)
    (large : 19<z) (hz : z=2^(2^t)+1)
    (hh : 1≤h) (odd : Odd m) (expo : n.factorization z=2^h*m) : t≤h := by
  by_contra! lt
  obtain ⟨j,hj⟩ : ∃ j,h=j+1 := ⟨h-1,by omega⟩
  have mod3 : (2^(2^h)+1)%3=2 := by
    rw [hj,pow_succ (2:ℕ) j,Nat.mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p,pp,d,pm⟩ := witness_prime mod3
  have p2 : p≠2 := by
    rintro rfl
    have dv : 2 ∣ 2^(2^h) := dvd_pow_self _ (by positivity)
    omega
  have zsmall : 2^(2^h)+1<z := by
    rw [hz]
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) lt)) _
  have pz : p≠z := by
    have := Nat.le_of_dvd (by positivity) d
    omega
  have c := earlierLayer lt hz d
  have neg := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at neg
  have mv : p∣1+z^(n.factorization z) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [expo,pow_mul,c,eq_neg_of_add_eq_zero_left neg,odd.neg_one_pow]
    simp
  obtain ⟨zp,_,zs⟩ := (hS z).mp (by simp)
  have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zs,perf.2.ne'⟩
  have term := Finset.dvd_prod_of_mem (fun b=>1+b^n.factorization b) zm
  rw [perf.1] at term
  have pn := (pp.dvd_mul.mp (mv.trans term)).resolve_left
    (fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv))
  by_cases p5 : p=5
  · subst p
    obtain ⟨nineteen,_,v19⟩ := mem_simple (hs (by decide : 19∈seven))
    obtain ⟨_,_,v5⟩ := mem_simple (hs (by decide : 5∈seven))
    have sub : ({19,z}:Finset ℕ)⊆n.primeFactors :=
      Finset.insert_subset nineteen (Finset.singleton_subset_iff.mpr zm)
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun q=>1+q^n.factorization q) sub
    rw [perf.1,Finset.prod_pair (by omega),v19,pow_one] at both
    have bad : 5^2∣2*n := (mul_dvd_mul (by decide : 5∣1+19) mv).trans both
    have co : Nat.Coprime (5^2) 2 := by decide
    have lim := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization perf.2.ne').mp
      (co.dvd_of_dvd_mul_left bad)
    omega
  · exact pz (only_seed perf hS rfl wm hs pp pn p2 p5 pm)

theorem binary_divides_seed_exponent {n z w h t m : ℕ}
    (perf : ByUnitaryProduct n)
    (hS : ∀ p, p∈({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (hs : seven ⊆ simple n)
    (large : 19<z) (hz : z=2^(2^t)+1)
    (hh : 1≤h) (odd : Odd m) (expo : n.factorization z=2^h*m) :
    2^t ∣ n.factorization z := by
  have bound := layer_le perf hS wm hs large hz hh odd expo
  rw [expo]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 bound) m

end Erdos1052FermatPrimeGrowth
#print axioms Erdos1052FermatPrimeGrowth.layer_le

#print axioms Erdos1052FermatPrimeGrowth.binary_divides_seed_exponent
