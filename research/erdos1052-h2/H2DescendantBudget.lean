import H2CofactorBudget
import H2CofactorDescendants

/-! Charge every simple descendant of every simple prime factor of A.
The seven fixed primes are removed once, after taking the union. -/
namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest Erdos1052SeedActual

noncomputable def sideForest (n A : ℕ) : Finset ℕ := by
  classical
  exact (simple n \ seven).filter (fun t => ∃ p ∈ simple n, p ∣ A ∧ Ascends n t p)

private theorem sideForest_spec {n A t : ℕ} (ht : t ∈ sideForest n A) :
    t ∈ simple n ∧ t ∉ seven ∧ ∃ p ∈ simple n, p ∣ A ∧ Ascends n t p := by
  classical
  obtain ⟨hs,sep⟩ := Finset.mem_filter.mp ht
  obtain ⟨ts,nseven⟩ := Finset.mem_sdiff.mp hs
  exact ⟨ts,nseven,sep⟩

private theorem ascent_preserves {n x y : ℕ} {T : Finset ℕ}
    (closed : ∀ u v, u ∈ T → upstream n u v → v ∈ T)
    (hx : x ∈ T) (asc : Ascends n x y) : y ∈ T := by
  induction asc with
  | refl => exact hx
  | tail _ e ih => exact closed _ _ ih e

/-- One real trace witnesses both the integral divisibility statement and the
valuation inequality for the complete simple side forest (with seven removed).
In particular the set includes descendants whose root is in seven, if they
themselves are outside seven. -/
theorem ActualCoefficients.descendant_binary_budget {n w z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧
      (2^22 * 3 * 5 * 7 * 19) * A * z^2 * (∏ x ∈ V, x) *
        (∏ s ∈ sideForest n A, (s+1)) ∣ n ∧
      A.factorization 2 + (∑ p ∈ sideForest n A, (p+1).factorization 2) + 22 ≤
        n.factorization 2 := by
  have bm : b ∈ ({3967,w,z} : Finset ℕ) := by
    rcases choice with h|h <;> simp [h.1]
  obtain ⟨bp,_,bsq⟩ := (hS b).mp bm
  have nn := (candidate_data cand).1.2.ne'
  have bn := Nat.mem_primeFactors.mpr
    ⟨bp,(dvd_pow_self b (by decide : 2 ≠ 0)).trans bsq,nn⟩
  obtain ⟨T,vt,_,sim,off,next⟩ := cert.cofactor_ascent_closed cand qs bn
    ((bp.pow_dvd_iff_le_factorization nn).mp bsq)
  have disjoint (V : Finset ℕ) (v : PathVertices n q r cs V)
      (t : ℕ) (ht : t ∈ sideForest n A) : t ∉ V := by
    rw [v.set_unique vt]
    obtain ⟨p, _, pa, asc⟩ := (sideForest_spec ht).2.2
    intro tm
    have pm := ascent_preserves (fun x y h e => next x y (sim h) (Or.inl h) e) tm asc
    exact off p pm pa
  obtain ⟨V,v,dv⟩ := cert.off_path_row_divisor cand hS zm hz qs choice (sideForest n A)
    (fun s hs => ⟨(sideForest_spec hs).1,(sideForest_spec hs).2.1⟩) disjoint
  exact ⟨V,v,dv,binary_budget_of_row_divisor nn dv⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.descendant_binary_budget
