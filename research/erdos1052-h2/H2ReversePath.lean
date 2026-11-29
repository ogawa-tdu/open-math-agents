import H2ActualPath
import Mathlib.Tactic.Ring

namespace Erdos1052H2Path

/-- Sum of the products of all proper initial segments, including the empty
product for a nonempty list. Quotients are read from the terminal towards z. -/
def prefixCorrection : List ℕ → ℕ
  | [] => 0
  | c :: cs => 1 + c * prefixCorrection cs

theorem prefixCorrection_append (xs ys : List ℕ) :
    prefixCorrection (xs ++ ys) = prefixCorrection xs + xs.prod * prefixCorrection ys := by
  induction xs with
  | nil => simp [prefixCorrection]
  | cons c cs ih => simp only [List.cons_append, prefixCorrection, List.prod_cons, ih]; ring

theorem prefixCorrection_below {xs : List ℕ} (hc : ∀ c ∈ xs, 2 ≤ c) :
    prefixCorrection xs < xs.prod := by
  induction xs with
  | nil => decide
  | cons c cs ih =>
    have bound := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    have big : 2 ≤ c := hc c (by simp)
    simp only [prefixCorrection, List.prod_cons]
    nlinarith only [Nat.mul_le_mul_left c (show prefixCorrection cs + 1 ≤ cs.prod from bound), big]

theorem prefixCorrection_final (cs : List ℕ) (c₀ : ℕ) :
    prefixCorrection (cs ++ [c₀]) = defect cs := by
  induction cs with
  | nil => simp [prefixCorrection, defect]
  | cons c cs ih => simp [prefixCorrection, defect, ih, Nat.add_comm]

/-- For each cut in the actual path, the accumulated quotient divides the
terminal power after adding precisely the accumulated correction. -/
theorem ActualCoefficients.reverse_prefix {n z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    {xs ys : List ℕ} (cut : d :: (cs ++ [c₀]) = xs ++ ys) :
    xs.prod ∣ A ∧ xs.prod ∣ b ^ n.factorization b + prefixCorrection xs ∧
      prefixCorrection xs < xs.prod := by
  have prodEq : xs.prod * ys.prod = A := by
    rw [←List.prod_append, ←cut, List.prod_cons, List.prod_append, cert.product, prodCoeff_eq]
    simp
  have corrEq : prefixCorrection xs + xs.prod * prefixCorrection ys = 1 + J := by
    rw [←prefixCorrection_append, ←cut, prefixCorrection, prefixCorrection_final, cert.correction]
  have all : xs.prod ∣ b ^ n.factorization b + prefixCorrection xs + xs.prod * prefixCorrection ys := by
    rw [Nat.add_assoc, corrEq, ←Nat.add_assoc, cert.additive, ←prodEq, Nat.mul_assoc]
    exact dvd_mul_right _ _
  have two : 2 ≤ d := by
    obtain ⟨k, hk⟩ := cert.terminal_even
    have := cert.terminal_pos
    omega
  have members (x : ℕ) (hx : x ∈ xs) : 2 ≤ x := by
    have hin : x ∈ xs ++ ys := List.mem_append_left ys hx
    rw [←cut, List.mem_cons, List.mem_append, List.mem_singleton] at hin
    rcases hin with rfl | hm | rfl
    · exact two
    · exact (cert.members x hm).2.1
    · exact le_trans (by decide : 2 ≤ 4) cert.initial_ge
  exact ⟨⟨ys.prod, prodEq.symm⟩, (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr all,
    prefixCorrection_below members⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.reverse_prefix
