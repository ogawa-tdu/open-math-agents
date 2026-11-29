import H2MixedExponentDescent
import H2SeedOrder3967

/-! Two distinct simple roots accounting for the full odd part of the seed row
cannot have a common odd shifted factor other than the second repeated base. -/
namespace Erdos1052TwoDirectOwners
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest

/-- The full product identity at two roots passes common shifted factors to
the preceding power minus one. The statement also works for composite divisors. -/
theorem common_dvd_seed_sub_one {u v x m : ℕ} (hx : 0 < x)
    (row : 2*u*v = x+1) (du : m ∣ u+1) (dv : m ∣ v+1) : m ∣ x-1 := by
  have balance : (x-1)+2*(u+1) = 2*u*(v+1) := by
    calc
      (x-1)+2*(u+1) = (x+1)+2*u := by omega
      _ = 2*u*(v+1) := by rw [←row]; ring
  have total : m ∣ (x-1)+2*(u+1) := by
    rw [balance]
    exact dv.trans (dvd_mul_left _ _)
  exact (Nat.dvd_add_iff_left (du.trans (dvd_mul_left _ _))).mpr total

/-- Under the named regular hypotheses, if two distinct simple primes form the
entire odd part of the actual seed row, the only possible common odd prime in
their two successor rows is w. Existence of such a common prime is not assumed. -/
theorem two_direct_roots_common_odd_prime {n w z a u v p : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ q, q ∈ ({3967,w,z} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (ha : 0 < a) (hz : z = 2^a+1) (hg : ∃ h : ℕ, n.factorization z = 2^h)
    (us : u ∈ simple n) (vs : v ∈ simple n) (ne : u ≠ v)
    (row : 2*u*v = z^(n.factorization z)+1)
    (pp : p.Prime) (p2 : p ≠ 2) (du : p ∣ u+1) (dv : p ∣ v+1) : p = w := by
  obtain ⟨perf,_,_⟩ := candidate_data cand
  have zp := ((hs z).mp (by simp)).1
  have positive := pow_pos zp.pos (n.factorization z)
  have shared := common_dvd_seed_sub_one positive row du dv
  have notR : p ≠ 3967 := by
    rintro rfl
    exact Erdos1052SeedOrder3967.not_dvd_sub_one ha hz hg shared
  have notz : p ≠ z := by
    intro pz
    have sharedz : z ∣ z^(n.factorization z)-1 := pz ▸ shared
    obtain ⟨h,hh⟩ := hg
    have posg : n.factorization z ≠ 0 := by rw [hh]; exact pow_ne_zero _ (by decide)
    have pd := dvd_pow_self z posg
    have all : z ∣ 1+(z^(n.factorization z)-1) := by
      rwa [Nat.add_comm, Nat.sub_add_cancel (show 1 ≤ z^(n.factorization z) by omega)]
    exact zp.not_dvd_one ((Nat.dvd_add_iff_left sharedz).mpr all)
  have ur : p ∣ 1+u^n.factorization u := by
    rw [(mem_simple us).2.2,pow_one,Nat.add_comm]
    exact du
  have vr : p ∣ 1+v^n.factorization v := by
    rw [(mem_simple vs).2.2,pow_one,Nat.add_comm]
    exact dv
  have whole := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) (mem_simple us).1
  rw [perf.1] at whole
  have pdn := (pp.dvd_mul.mp (ur.trans whole)).resolve_left
    (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
  by_contra notw
  have out : p ∉ ({3967,w,z} : Finset ℕ) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
      And.intro notR (And.intro notw notz)
  have ps := simple_of_dvd perf.2.ne' hs pp p2 pdn out
  exact ne (Erdos1052SeedFactors.unique_owner perf ps (mem_simple us).1 (mem_simple vs).1 ur vr)

#print axioms two_direct_roots_common_odd_prime
end Erdos1052TwoDirectOwners
