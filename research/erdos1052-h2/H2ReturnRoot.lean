import H2RPrimitive
import H2DirectForestBudget

namespace Erdos1052DirectBudget

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedFactors Erdos1052SeedActual
open Erdos1052H2Path Erdos1052H2SeedForest

/-- Each positive power of w dividing the 3967 exponent requires its own
simple prime among the direct divisors of the shifted 3967 row. -/
theorem candidate_exponent_roots {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (seed : z=2^n.factorization 2+1) :
    (n.factorization 3967).factorization w ≤ (children n (3967^n.factorization 3967+1)).card := by
  classical
  let e := n.factorization 3967
  let T := children n (3967^e+1)
  have wp := ((sup w).mp (by simp)).1
  have odd := (mixed_R_parameters cand sup zm).1
  obtain ⟨π,inj,spec⟩ := Erdos1052H2RPrimitive.candidate_R_primitive_family cand sup zm seed
  have indices (i : ℕ) (hi : i ∈ Finset.range (e.factorization w)) :
      w^(i+1) ∈ e.divisors.erase 1 := by
    have le := Finset.mem_range.mp hi
    have pd := (wp.pow_dvd_iff_le_factorization odd.pos.ne').mpr (show i+1 ≤ e.factorization w by omega)
    exact Finset.mem_erase.mpr ⟨(Nat.one_lt_pow (Nat.succ_ne_zero i) wp.one_lt).ne',
      Nat.mem_divisors.mpr ⟨pd,odd.pos.ne'⟩⟩
  have card := Finset.card_le_card_of_injOn (s := Finset.range (e.factorization w)) (t := T)
    (fun i => π (w^(i+1))) (fun i hi => by
      obtain ⟨sp,_,dv,_,_⟩ := spec _ (indices i hi)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (mem_simple sp).1,dv,Nat.succ_ne_zero _⟩,sp⟩)
    (fun i hi j hj eq => Nat.succ.inj ((Nat.pow_right_inj wp.one_lt).mp
      (inj (indices i hi) (indices j hj) eq)))
  simpa only [Finset.card_range] using card

/-- At an admissible repeated base the root shift has w-valuation at most
one plus that of its exponent. For the nine possible orders the initial
w-adic valuation is exactly one, and odd-prime lifting accounts for the rest. -/
theorem candidate_root_lift {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) :
    (3967^n.factorization 3967+1).factorization w ≤ 1+(n.factorization 3967).factorization w := by
  let e := n.factorization 3967
  obtain ⟨odd,_,no31,no3,_,mem⟩ := mixed_R_parameters cand sup zm
  obtain ⟨wp,w2,_⟩ := (sup w).mp (by simp)
  let : Fact w.Prime := ⟨wp⟩
  have cop : e.Coprime 186 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).symm.mul_right
      (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr no3).symm.mul_right
        ((show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr no31).symm)
  by_cases row : w ∣ 3967^e+1
  · obtain ⟨⟨v,m⟩,listed,eq,dm⟩ := screened_mixed_R wp mem odd cop row
    change v=w at eq
    subst v
    have orders : mixedROrders.all (fun t => decide (0<t.2 ∧ t.2<t.1)) = true := by decide
    have range := of_decide_eq_true (List.all_eq_true.mp orders (w,m) listed)
    change 0<m ∧ m<w at range
    have mo := odd.of_dvd_nat dm
    have cm := Nat.Coprime.of_dvd_left dm cop
    have first : w ∣ 3967^m+1 := (screened_mixed_R_iff wp mem mo cm).mpr ⟨(w,m),listed,rfl,dvd_rfl⟩
    have few : (3967^m+1).factorization w ≤ 1 := by
      by_contra! h
      have sq := (wp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (3967^m))).mpr
        (show 2 ≤ (3967^m+1).factorization w by omega)
      exact range.2.not_ge (Nat.le_of_dvd range.1
        (mixed_R_square_forces_exponent wp w2 mem mo cm sq))
    have no : ¬w ∣ 3967^m := fun h => wp.not_dvd_one ((Nat.dvd_add_right h).mp first)
    change m ∣ e at dm
    obtain ⟨t,eqt⟩ := dm
    have dt : t ∣ e := eqt ▸ dvd_mul_left _ _
    have ot := odd.of_dvd_nat dt
    have lift := padicValNat.pow_add_pow (x := 3967^m) (y := 1) (wp.odd_of_ne_two w2) first no ot
    simp only [one_pow] at lift
    have cap := (Nat.factorization_le_iff_dvd ot.pos.ne' odd.pos.ne').mpr dt w
    change (3967^e+1).factorization w ≤ 1+e.factorization w
    have powerEq : (3967:ℕ)^e = (3967^m)^t := by rw [eqt,pow_mul]
    rw [powerEq,Nat.factorization_def _ wp,lift]
    rw [Nat.factorization_def _ wp] at few cap
    exact Nat.add_le_add few cap
  · change (3967^e+1).factorization w ≤ _
    rw [Nat.factorization_eq_zero_of_not_dvd row]
    omega

/-- The repeated root can account for at most one more unit of w than its
number of distinct simple prime factors, independently of the size of e. -/
theorem candidate_root_count_cap {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (zm : z%3=2) (seed : z=2^n.factorization 2+1) :
    (3967^n.factorization 3967+1).factorization w ≤
      1+(children n (3967^n.factorization 3967+1)).card :=
  (candidate_root_lift cand sup zm).trans (Nat.add_le_add_left (candidate_exponent_roots cand sup zm seed) 1)

end Erdos1052DirectBudget
