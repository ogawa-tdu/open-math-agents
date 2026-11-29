import Std

/-! Two substitutions with their shared affine correction. -/
namespace Erdos1052DoubleCut

def pairValue (l d a b c t x y : Int) : Int :=
  l * (a*x-b) * (c*y-t) - d

/-- At two disjoint marked subtrees, every factor above their join is retained. -/
theorem pair_minor (l d a b c t u v : Int) :
    pairValue l d a b c t (-1) v * pairValue l d a b c t u (-1) -
    pairValue l d a b c t u v * pairValue l d a b c t (-1) (-1) =
    l*d*a*c*(u+1)*(v+1) := by
  unfold pairValue
  grind

/-- The product of both donor powers divides the new two-vertex residue. -/
theorem two_vertex_divisibility (l d a b c t u v z : Int) (g k j : Nat)
    (row : 2 * pairValue l d a b c t u v = z^g+1)
    (budget : k+j ≤ g) (du : z^k ∣ u+1) (dv : z^j ∣ v+1) :
    z^(k+j) ∣
      2 * (pairValue l d a b c t (-1) v * pairValue l d a b c t u (-1))
        - pairValue l d a b c t (-1) (-1) := by
  obtain ⟨e,he⟩ := du
  obtain ⟨f,hf⟩ := dv
  have zm : z^g = z^(k+j) * z^(g-(k+j)) := by
    rw [←Int.pow_add]; congr 1; omega
  have dk : z^(k+j)=z^k*z^j := Int.pow_add ..
  have hm := pair_minor l d a b c t u v
  refine ⟨z^(g-(k+j)) * pairValue l d a b c t (-1) (-1) + 2*l*d*a*c*e*f, ?_⟩
  calc
    _ = (2 * pairValue l d a b c t u v - 1) * pairValue l d a b c t (-1) (-1) +
          2*(l*d*a*c*(u+1)*(v+1)) := by rw [←hm]; grind
    _ = _ := by rw [row, he, hf, zm, dk]; grind

#print axioms pair_minor
#print axioms two_vertex_divisibility
end Erdos1052DoubleCut
