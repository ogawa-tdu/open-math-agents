import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace Erdos1052TerminalLayer

/-- A dyadic rational with odd numerator and even denominator cannot be
the abundance of a finite set of odd rows, whose denominator is odd. -/
theorem odd_target_gap {j d : ℕ} (hj : Odd j) (hd : Odd d) (k u : ℕ) :
    j * d ≠ 2 ^ (k+1) * u := by
  obtain ⟨t, ht⟩ := hj.mul hd
  intro heq
  rw [pow_succ] at heq
  have h : 2 ^ k * 2 * u = 2 * (2 ^ k * u) := by ac_rfl
  omega

private theorem period_eight (k : ℕ) : (2 : ℕ) ^ (10*k+8) % 11 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 10*(k+1)+8 = (10*k+8)+10 := by omega
    rw [he, pow_add, Nat.mul_mod, ih]
    decide

/-- If the multiplier of 16 is a square prime to five, one of the
two necessary primality tests on a purely dyadic layer fails. -/
theorem even_index_obstruction (v : ℕ) (hv : v % 5 ≠ 0) :
    (16*(v*v)+1) % 5 = 0 ∨ (2 : ℕ) ^ (16*(v*v)+2) % 11 = 3 := by
  have hr : v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
  have hs : (v*v) % 5 = 1 ∨ (v*v) % 5 = 4 := by
    rw [Nat.mul_mod v v 5]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  rcases hs with h | h
  · right
    have he : 16*(v*v)+2 = 10*((16*(v*v)+2)/10)+8 := by omega
    calc
      (2 : ℕ) ^ (16*(v*v)+2) % 11 = 2 ^ (10*((16*(v*v)+2)/10)+8) % 11 := congrArg (fun t : ℕ => (2 : ℕ)^t % 11) he
      _ = 3 := period_eight _
  · left
    omega

#print axioms odd_target_gap
#print axioms even_index_obstruction
end Erdos1052TerminalLayer
