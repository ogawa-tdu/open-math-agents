import H2PrimeTerminal
import H2CofactorSieve

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2WTerminal

/-- A nonminimal terminal multiplier consumes an additional odd prime row
factor distinct from the terminal, at half its multiplier or below. -/
theorem ActualCoefficients.second_terminal_prime {n w z q r L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (dne : d ≠ 2) : ∃ p, p.Prime ∧ p ∈ simple n ∧ p ≠ r ∧ p % 12 = 1 ∧ p ∣ d ∧
      2*p ≤ d ∧ p ∣ 1 + w ^ n.factorization w := by
  have row := cert.terminal_eq
  have sq := Nat.squarefree_iff_prime_squarefree.mp (row_squarefree cand hs noz evenf)
  have hrow : 1 + w ^ n.factorization w = d*r := by rwa [Nat.add_comm 1]
  have two : 2 ∣ d := even_iff_two_dvd.mp cert.terminal_even
  obtain ⟨t, ht⟩ := two
  have nt : t ≠ 1 := by omega
  have tpos : 0 < t := by have h := cert.terminal_pos; omega
  let p := t.minFac
  have pp : p.Prime := Nat.minFac_prime nt
  have pt : p ∣ t := Nat.minFac_dvd t
  have pd : p ∣ d := by rw [ht]; exact dvd_mul_of_dvd_right pt _
  have pdrow : p ∣ 1 + w^n.factorization w := by rw [hrow]; exact dvd_mul_of_dvd_left pd _
  have p2 : p ≠ 2 := by
    intro pe
    obtain ⟨k,hk⟩ := pt
    apply sq 2 Nat.prime_two
    rw [hrow, ht, hk, pe]
    exact ⟨k * r, by ring⟩
  have pr : p ≠ r := by
    intro pe
    obtain ⟨k,hk⟩ := pd
    apply sq p pp
    rw [hrow, hk, ← pe]
    exact ⟨k, by ring⟩
  have ps := (odd_divisor_simple cand hs noz evenf pp p2 pdrow).1
  have m12 := (odd_divisor_sieve cand hs noz evenf pp p2 pdrow).2
  have sz := Nat.le_of_dvd tpos pt
  exact ⟨p, pp, ps, pr, m12, pd, by omega, pdrow⟩

#print axioms ActualCoefficients.second_terminal_prime

/-- Combines the simple-prime window with fourth-power exclusion. -/
private theorem d_lower_screen {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (dne : d ≠ 2)
    (screen : ∀ p, p ∈ simple n → p % 12 = 1 → p < 30582 → p = 7933 ∨ p = 16381) :
    15866 ≤ d ∧ (4 ∣ n.factorization w → 61202 ≤ d) := by
  obtain ⟨p, pp, ps, _, pm, _, low, prow⟩ := cert.second_terminal_prime cand hs noz evenf dne
  have cut := screen p ps pm
  constructor
  · by_cases le : p < 30582
    · rcases cut le with e | e <;> omega
    · omega
  · intro quad
    have not_five : p % 8 ≠ 5 := fun h => no_quartic_at_five pp h quad prow
    have high : 30582 ≤ p := by
      by_contra! le
      rcases cut le with rfl | rfl <;> exact not_five (by decide)
    omega


/-- Before the larger simple-prime window is used, the row congruences alone
already separate the terminal multiplier 2 from all other possibilities. -/
theorem ActualCoefficients.terminal_two_or_large {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (qs : q ∈ simple n) :
    (d = 2 ∧ ∃ j, n.factorization w = 2 ^ j) ∨ 4538 ≤ d := by
  by_cases h : d = 2
  · exact Or.inl ⟨h, cert.power_of_two_of_terminal_two hs qs h⟩
  obtain ⟨p, pp, ps, _, pm, _, low, _⟩ := cert.second_terminal_prime cand hs noz evenf h
  have nd : p ∉ seven := by
    intro mem
    simp only [seven, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h|h|h|h|h|h <;> subst p <;> norm_num at pm
  obtain ⟨perf, ss, _⟩ := Erdos1052H2SeedForest.candidate_data cand
  have large := simple_lower perf ss ps nd
  have s1 : p ≠ 2233 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 2233) pp
  have s2 : p ≠ 2245 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 2245) pp
  have s3 : p ≠ 2257 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 2257) pp
  exact Or.inr (by omega)

#print axioms ActualCoefficients.terminal_two_or_large

/-- With the certified 30582 simple-prime window, the two possible small
exception labels are 7933 and 16381, both 5 mod 8. -/
theorem ActualCoefficients.terminal_multiplier_gap {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (qs : q ∈ simple n) :
    (d = 2 ∧ ∃ j, n.factorization w = 2 ^ j) ∨
      (15866 ≤ d ∧ (4 ∣ n.factorization w → 61202 ≤ d)) := by
  by_cases dne : d = 2
  · exact Or.inl ⟨dne, cert.power_of_two_of_terminal_two hs qs dne⟩
  apply Or.inr
  apply d_lower_screen cert cand hs noz evenf dne
  intro p ps m12 low
  have mem := Erdos1052H2Sieve.simple_below cand p ps low
  simp only [Erdos1052H2Sieve.smallSimple, seven, Erdos1052H2Sieve.extra,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at mem
  omega

#print axioms ActualCoefficients.terminal_multiplier_gap
end Erdos1052H2Path
