import H2LargeCofactor
import H2ExceptionalPath

namespace Erdos1052H2Path
open Erdos1052H2Supply.Support Erdos1052H2SeedForest

/-- The actual initial row costs at least four seeds and the R terminal
at least 3968 endpoint units, even for a zero-length simple-prime trace. -/
theorem ActualCoefficients.R_binary_exponent_separation {n z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (qs : q ∈ simple n) (hz : z = 2^n.factorization 2+1) :
    2^(n.factorization 2 + 13) < 3967^(n.factorization 3967) ∧
    n.factorization 2 + 13 < 12*n.factorization 3967 := by
  have qr := (trace_cofactors qs cert.path).2.1
  have donor := Nat.mul_le_mul_right z cert.initial_ge
  rw [←cert.initial_eq] at donor
  have dl := Nat.le_of_dvd cert.terminal_pos cert.terminal_multiple
  have low := Nat.mul_le_mul_right r dl
  rw [←cert.terminal_eq] at low
  have size : 2^(n.factorization 2+13) < 3967^(n.factorization 3967) := by
    rw [pow_add]; rw [hz] at donor
    omega
  have cmp := Nat.pow_le_pow_left (by decide : 3967 ≤ 2^12) (n.factorization 3967)
  rw [←pow_mul] at cmp
  refine ⟨size, ?_⟩
  by_contra! bad
  have wrong := Nat.pow_le_pow_right (by decide : 0<2) bad
  exact (Nat.not_le_of_lt (size.trans_le cmp)) wrong

/-- In the large binary-exponent region the sole exceptional support entry
at exponent 4703 cannot occur, so the stronger support and linear bounds
hold together. The threshold also covers the Fermat regime a≥65536. -/
theorem ActualCoefficients.R_large_binary_alternatives {n w z q r c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1) (qs : q ∈ simple n)
    (large : 56423 ≤ n.factorization 2) :
    (d=3968 ∧ (n.factorization 3967).Prime) ∨
    (3968*max 30582 (6*n.factorization 3967+1) ≤ d ∧
      1984*(n.factorization 2+13)+3968 < d) := by
  have sep := (cert.R_binary_exponent_separation qs hz).2
  have ne : n.factorization 3967 ≠ 4703 := by omega
  rcases cert.R_full_gap cand hS wm zm hz qs with small | ⟨_,big⟩
  · exact Or.inl small
  have all := big (Or.inr ne)
  have order := Nat.mul_le_mul_left 3968 (le_max_right 30582 (6*n.factorization 3967+1))
  exact Or.inr ⟨all, by omega⟩

/-- If the indexed quadratic test fails and the cached top-valuation gate
holds, the exceptional value d=3968 is also eliminated. -/
theorem ActualCoefficients.R_large_binary_cross {n w z q r c₀ d A J t : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 3968 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (hz : z=2^n.factorization 2+1) (qs : q ∈ simple n)
    (large : 56423 ≤ n.factorization 2) (af : ¬z ∣ A)
    (F : z=2^(2^t)+1) (failed : exceptionalRIndex t = false)
    (small : (n.factorization 3967+1).factorization 2 < 7)
    (even : Even ((n.factorization 3967+1).factorization 2)) :
    3968*max 30582 (6*n.factorization 3967+1) ≤ d ∧
      1984*(n.factorization 2+13)+3968 < d := by
  rcases cert.R_large_binary_alternatives cand hS wm zm hz qs large with ⟨base,ep⟩ | done
  · have gap := cert.exceptional_R_cross_gap cand hS wm zm qs af F failed small even
    have epos := ep.two_le
    omega
  · exact done

#print axioms ActualCoefficients.R_binary_exponent_separation
#print axioms ActualCoefficients.R_large_binary_alternatives
#print axioms ActualCoefficients.R_large_binary_cross
end Erdos1052H2Path
