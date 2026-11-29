import Erdos1052_H2_FiniteStatement

namespace Erdos1052H2Path

private def fastPow {M : Type*} [Monoid M] : ℕ → M → ℕ → M
  | 0, _, _ => 1
  | f+1, x, e =>
    let y := fastPow f (x*x) (e/2)
    if e%2=0 then y else y*x

private theorem fastPow_eq {M : Type*} [Monoid M] (f : ℕ) (x : M) (e : ℕ)
    (bound : e < 2^f) : fastPow f x e = x^e := by
  induction f generalizing x e with
  | zero =>
    have zero : e=0 := by simpa using bound
    simp [zero,fastPow]
  | succ f ih =>
    rw [pow_succ] at bound
    have smaller : e/2 < 2^f := by omega
    rw [fastPow, ih _ _ smaller, ←pow_two, ←pow_mul]
    split_ifs with h
    · congr 1; omega
    · rw [←pow_succ]; congr 1; omega

private def pairTest (b c : ℕ) : Bool :=
  !(fastPow 16 (c : ZMod (b^2)) (b-1) == 1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
private theorem table : Erdos1052MixedCandidates.survivors.all
    (fun w => pairTest 3967 w && pairTest w 3967 && decide (w<65536 ∧
      (w+1)%512≠0)) = true := by decide +kernel

/-- Both ordered pairs of repeated bases pass the fixed prime-square test.
The w-row at odd exponent also has binary part at most 256. -/
theorem regular_row_table {w : ℕ} (hw : w ∈ Erdos1052MixedCandidates.survivors) :
    (w : ZMod (3967^2))^(3967-1 : ℕ) ≠ 1 ∧
    (3967 : ZMod (w^2))^(w-1) ≠ 1 ∧ ¬512 ∣ w+1 := by
  have h := (List.all_eq_true.mp table) w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hR,hw'⟩,small,modw⟩ := h
  have form (b c : ℕ) (val : b-1<2^16) (hit : pairTest b c = true) :
      (c : ZMod (b^2))^(b-1) ≠ 1 := by
    change (!(fastPow 16 _ _ == 1)) = true at hit
    rw [fastPow_eq 16 _ _ val] at hit
    simpa using hit
  exact ⟨form 3967 w (by decide) hR, form w 3967 (by omega) hw',
    fun d => modw (Nat.mod_eq_zero_of_dvd d)⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.regular_row_table
