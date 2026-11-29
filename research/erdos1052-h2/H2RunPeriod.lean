import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.ZMod.Basic

/-! A repeated block of invertible quotient steps acts by a permutation modulo the
first simple prime. A longer prime run would revisit zero in that residue field. -/
namespace Erdos1052RunPeriod

theorem bounded_return {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Injective f) (x : α) :
    ∃ j, 0 < j ∧ j ≤ Fintype.card α ∧ (f^[j]) x = x :=
  ⟨Function.minimalPeriod f x,
   Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x),
   Function.minimalPeriod_le_card, Function.isPeriodicPt_minimalPeriod f x⟩

/-- On a genuine run the vertices at positive block indices are larger primes,
so their residues at the starting prime are nonzero. -/
theorem prime_run_bound {p l m : ℕ} (hp : p.Prime)
    (row : ℕ → ℕ) (larger : ∀ i, 0 < i → i < m → p < row i)
    (prime : ∀ i, i < m → (row i).Prime)
    (hl : 0 < l) {f : ZMod p → ZMod p} (hf : Function.Injective f)
    (block : ∀ j, j*l < m → (row (j*l) : ZMod p) = (f^[j]) 0) :
    m ≤ l * p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! h
  obtain ⟨j, hj, hle, hr⟩ := bounded_return hf 0
  rw [ZMod.card] at hle
  have hidx : j*l < m := (Nat.mul_le_mul_right l hle).trans_lt (by simpa [Nat.mul_comm] using h)
  have hd : p ∣ row (j*l) := (ZMod.natCast_eq_zero_iff _ _).mp ((block j hidx).trans hr)
  have eqp := (Nat.prime_dvd_prime_iff_eq hp (prime _ hidx)).mp hd
  exact (Nat.ne_of_lt (larger _ (Nat.mul_pos hj hl) hidx)) eqp

#print axioms prime_run_bound
end Erdos1052RunPeriod
