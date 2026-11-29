import Mathlib.Tactic.Ring

/-! Arithmetic at a two-minimum cut. The normalized cut congruence and
divisibility of higher contributions are inputs. No candidate or forest
construction is asserted by this module. -/
namespace Erdos1052FirstDefect

/-- In the sibling case twice the product of two odd units is 2 modulo 4. -/
theorem sibling_cross_mod_four (r s : Int) :
    (2 * (2*r+1) * (2*s+1)) % 4 = 2 := by
  have h : 2 * (2*r+1) * (2*s+1) = 4 * (2*r*s + r + s) + 2 := by ring
  rw [h]
  omega

/-- Normalized digit (3). The cross term is 2 modulo 4 for siblings and
zero modulo 4 when its weight is at least two above the minimum. -/
theorem two_minimum_digit (x y cross shell epsilon : Int)
    (units : (x+y) % 2 = 0)
    (interaction : cross % 4 = 2 * epsilon)
    (cut : (x+y+cross+2*shell) % 4 = 0) :
    shell % 2 = ((x+y)/2 + epsilon) % 2 := by
  omega

private theorem sum_multiples (q : Int) (xs : List (Nat × Int))
    (h : ∀ s ∈ xs, q ∣ s.2) : q ∣ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons s rest ih =>
    obtain ⟨u, hu⟩ := h s (by simp)
    obtain ⟨v, hv⟩ := ih (fun t ht => h t (by simp [ht]))
    refine ⟨u+v, ?_⟩
    simp only [List.map_cons, List.sum_cons] at *
    rw [hu, hv]
    ring

/-- Each remaining term is assigned to a new source at the indicated
weight. If all contributions above B vanish at the next modulus while
the pair subtotal fails to vanish, some new source has weight at most B. -/
theorem forced_next_source (q pair : Int) (B : Nat) (extra : List (Nat × Int))
    (pairDigit : ¬ q ∣ pair) (total : q ∣ pair + (extra.map Prod.snd).sum)
    (higher : ∀ s ∈ extra, B < s.1 → q ∣ s.2) :
    ∃ s ∈ extra, s.1 ≤ B := by
  by_cases found : ∃ s ∈ extra, s.1 ≤ B
  · exact found
  · have all : ∀ s ∈ extra, q ∣ s.2 := by
      intro s hs
      apply higher s hs
      have hn : ¬ s.1 ≤ B := fun le => found ⟨s, hs, le⟩
      omega
    obtain ⟨u, hu⟩ := total
    obtain ⟨v, hv⟩ := sum_multiples q extra all
    apply False.elim
    apply pairDigit
    refine ⟨u-v, ?_⟩
    calc
      pair = (pair + (extra.map Prod.snd).sum) - (extra.map Prod.snd).sum := by omega
      _ = q * (u-v) := by rw [hu, hv]; ring

#print axioms sibling_cross_mod_four
#print axioms two_minimum_digit
#print axioms forced_next_source

end Erdos1052FirstDefect
