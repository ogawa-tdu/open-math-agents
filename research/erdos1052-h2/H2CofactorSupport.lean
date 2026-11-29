import H2PathPacking
import H2ExteriorBudget

/-! Actual supplier rows for the coefficient product and the path primes. -/

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052H2SeedForest

/-- In the candidate, 3 occurs simply, so its row 4 divides 2n. -/
private theorem candidate_even {n : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates) : 2 ∣ n := by
  obtain ⟨perf, sevenIn, _⟩ := candidate_data cand
  have four := Erdos1052SeedFactors.simple_shift_dvd perf (sevenIn (by decide : 3 ∈ seven))
  change 4 ∣ 2*n at four
  obtain ⟨m, eq⟩ := four
  exact ⟨m, by omega⟩

private def shift (n p : ℕ) := 1 + p ^ n.factorization p

/-- Selecting the distinct real rows at b and at the simple path primes
gives exactly A*z times the vertex product. A prime in A therefore divides n
and has a supplier row among these; no path vertex can occur again in A. -/
theorem ActualCoefficients.supplier_rows {n q r z b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (brep : 2 ≤ n.factorization b) :
    ∃ T : Finset ℕ, PathVertices n q r cs T ∧ q ∈ T ∧ r ∈ T ∧ T ⊆ simple n ∧ b ∉ T ∧
      (∏ x ∈ insert b T, (1 + x ^ n.factorization x)) = A * z * ∏ x ∈ T, x ∧
      (A * z * ∏ x ∈ T, x) ∣ 2*n ∧
      (∀ p ∈ T, ¬ p ∣ A) ∧
      (∀ p, p.Prime → p ∣ A → p ∣ n ∧ ∃ u ∈ insert b T, p ∣ 1 + u ^ n.factorization u) := by
  classical
  have perf := (candidate_data cand).1
  have bns : b ∉ simple n := by
    intro h
    have one := (mem_simple h).2.2
    omega
  obtain ⟨T, verts, sim, _, qm, rm, rows, budget⟩ := cert.row_packing perf qs bm bns
  have bn : b ∉ T := fun h => bns (sim h)
  have totalDiv : (A * z * ∏ p ∈ T, p) ∣ 2 * n := ⟨_, budget.symm⟩
  have rowsDiv : (∏ p ∈ insert b T, shift n p) ∣ 2 * n := rows.symm ▸ totalDiv
  refine ⟨T, verts, qm, rm, sim, bn, rows, totalDiv, ?_, ?_⟩
  · intro p hpT hpA
    have info := mem_simple (sim hpT)
    have pp := Nat.prime_of_mem_primeFactors info.1
    have pv : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem id hpT
    have p2 : p^2 ∣ 2*n := dvd_trans
      (show p^2 ∣ A*z*∏ x ∈ T, x from by
        rw [pow_two]
        exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left hpA z) pv) totalDiv
    have nz : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) perf.2.ne'
    have two := (pp.pow_dvd_iff_le_factorization nz).mp p2
    rw [Nat.factorization_mul (by decide) perf.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne info.2.1, zero_add, info.2.2] at two
    omega
  · intro p pp hpA
    have pRows : p ∣ ∏ x ∈ insert b T, shift n x := by
      change p ∣ ∏ x ∈ insert b T, (1 + x ^ n.factorization x)
      rw [rows]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA z) _
    have pn : p ∣ n := by
      rcases pp.dvd_mul.mp (pRows.trans rowsDiv) with h | h
      · have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h
        exact eq ▸ candidate_even cand
      · exact h
    exact ⟨pn, (pp.prime.dvd_finsetProd_iff _).mp pRows⟩

open Erdos1052SeedFactors Erdos1052SeedRecursion

private theorem PathVertices.exterior {n z q r : ℕ} {cs : List ℕ} {T : Finset ℕ}
    (v : PathVertices n q r cs T) (qs : q ∈ simple n) (outside : q ∉ inside n z) :
    r ∈ simple n ∧ r ∉ inside n z ∧ ∀ x ∈ T, x ∉ inside n z := by
  induction v with
  | start => exact ⟨qs, outside, by simpa using outside⟩
  | extend _ edge ih =>
    obtain ⟨xs, xout, all⟩ := ih
    have yout : _ := fun hy => xout (visit_child hy (show _ ∈ kids n _ from
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (mem_simple xs).1, edge.2.2, by omega⟩, xs⟩))
    refine ⟨edge.1, yout, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · exact h ▸ yout
    · exact all k h

/-- Each simple prime reached from the seed has an actual supplier either at
the seed itself or at another visited simple prime. -/
theorem inside_owner {n z p : ℕ} (zm : z ∈ n.primeFactors) (pin : p ∈ inside n z) :
    ∃ u ∈ n.primeFactors, (u = z ∨ u ∈ inside n z) ∧ p ∣ 1 + u ^ n.factorization u := by
  let owners := fun p : ℕ =>
    ∃ u ∈ n.primeFactors, (u = z ∨ u ∈ inside n z) ∧ p ∣ 1 + u ^ n.factorization u
  have walk (fuel t : ℕ) (ts : t ∈ simple n) (tin : t ∈ inside n z) (root : owners t) :
      ∀ x ∈ occurrences (kids n) fuel t, owners x := by
    induction fuel generalizing t with
    | zero => simp [occurrences]
    | succ k ih =>
      intro x hx
      simp only [occurrences, List.mem_cons, List.mem_flatMap, Finset.mem_toList] at hx
      rcases hx with eq | ⟨y, hy, hx⟩
      · exact eq ▸ root
      · have d := child_dvd hy
        have owned : owners y :=
          ⟨t, (mem_simple ts).1, Or.inr tin, by
            simpa only [(mem_simple ts).2.2, pow_one, Nat.add_comm 1 t] using d⟩
        exact ih y (child_simple hy) (visit_child tin hy) owned x hx
  change p ∈ (simpleVisits n z).toFinset at pin
  simp only [simpleVisits, visits, List.mem_toFinset, List.mem_flatMap, Finset.mem_toList] at pin
  obtain ⟨r, root, pr⟩ := pin
  have rin : r ∈ inside n z := by
    change r ∈ (simpleVisits n z).toFinset
    simp only [simpleVisits, visits, List.mem_toFinset, List.mem_flatMap, Finset.mem_toList]
    exact ⟨r, root, by simp [occurrences]⟩
  exact walk (r + 1) r (child_simple root) rin
    ⟨z, zm, Or.inl rfl, by simpa only [Nat.add_comm 1] using child_dvd root⟩ p pr

/-- Every simple divisor of A is off the selected path and outside the whole
seed tree. Its unique global supplying prime belongs to the selected rows. -/
theorem ActualCoefficients.exterior_simple_owners {n q r z b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n) (qout : q ∉ inside n z)
    (bm : b ∈ n.primeFactors) (brep : 2 ≤ n.factorization b) (bz : b ≠ z)
    (zm : z ∈ n.primeFactors) (zrep : 2 ≤ n.factorization z) :
    ∃ T : Finset ℕ, PathVertices n q r cs T ∧
      ∀ p ∈ simple n, p ∣ A → p ∉ T ∧ p ∉ inside n z ∧
        ∃ u ∈ insert b T, p ∣ 1 + u ^ n.factorization u ∧
          ∀ v ∈ n.primeFactors, p ∣ 1 + v ^ n.factorization v → v = u := by
  obtain ⟨T, verts, _, _, sim, _, _, _, noVertex, attr⟩ := cert.supplier_rows cand qs bm brep
  obtain ⟨_, _, exterior⟩ := verts.exterior qs qout
  refine ⟨T, verts, ?_⟩
  intro p ps div
  obtain ⟨_, u, um, ud⟩ := attr p (Nat.prime_of_mem_primeFactors (mem_simple ps).1) div
  have us : u ∈ n.primeFactors := (Finset.insert_subset bm
    (fun x hx => (mem_simple (sim hx)).1)) um
  have unique : ∀ v ∈ n.primeFactors, p ∣ 1 + v ^ n.factorization v → v = u :=
    fun v vm vd => unique_owner (candidate_data cand).1 ps vm us vd ud
  refine ⟨fun h => noVertex p h div, ?_, u, um, ud, unique⟩
  intro pin
  obtain ⟨v, vm, kind, vd⟩ := inside_owner zm pin
  have vu := unique v vm vd
  subst v
  rcases Finset.mem_insert.mp um with eb | ut
  · subst u
    rcases kind with eq | bi
    · exact bz eq
    · have bs := simpleVisits_subset n z bi
      have one := (mem_simple bs).2.2
      omega
  · rcases kind with uz | ui
    · subst u
      have zs := sim ut
      have one := (mem_simple zs).2.2
      omega
    · exact exterior u ut ui

/-- At minimum exterior weight, a simple prime factor of A occurs once and
has label zero: it is an additional exterior vertex, not another exterior donor. -/
theorem ActualCoefficients.weight_two_simple_cofactor {n w q r z b L c₀ d A J p : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ x, x ∈ ({3967,w,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (zm3 : z%3 = 2) (hz : z = 2^(n.factorization 2)+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (bmem : b ∈ ({3967,w,z} : Finset ℕ)) (bz : b ≠ z)
    (ps : p ∈ simple n) (pa : p ∣ A) :
    p ≠ q ∧ p ∉ inside n z ∧ A.factorization p = 1 ∧ (p+1).factorization z = 0 := by
  have perf := (candidate_data cand).1
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  obtain ⟨bp,_,bsq⟩ := (hS b).mp bmem
  have zm := Nat.mem_primeFactors.mpr
    ⟨zp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans zsq, perf.2.ne'⟩
  have bm := Nat.mem_primeFactors.mpr
    ⟨bp, (dvd_pow_self b (by decide : 2 ≠ 0)).trans bsq, perf.2.ne'⟩
  have rep := (zp.pow_dvd_iff_le_factorization perf.2.ne').mp zsq
  have brep := (bp.pow_dvd_iff_le_factorization perf.2.ne').mp bsq
  obtain ⟨T, _, attributed⟩ := cert.exterior_simple_owners cand qs qo bm brep bz zm rep
  have po := (attributed p ps pa).2.1
  obtain ⟨V, _, qv, _, _, _, _, total, nov, _⟩ := cert.supplier_rows cand qs bm brep
  have pq : p ≠ q := by
    intro eq
    exact nov p (eq ▸ qv) pa
  have sqdiv : A ∣ 2*n := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl A) z) _).trans total
  have nz : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) perf.2.ne'
  have an : A ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos sqdiv (Nat.pos_of_ne_zero nz))
  have info := mem_simple ps
  have pp := Nat.prime_of_mem_primeFactors info.1
  have upper := (Nat.factorization_le_iff_dvd an nz).mpr sqdiv p
  rw [Nat.factorization_mul (by decide) perf.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne info.2.1, zero_add, info.2.2] at upper
  have lower := pp.factorization_pos_of_dvd an pa
  have zd : z ∣ q+1 := ⟨c₀, cert.initial_eq.trans (Nat.mul_comm _ _)⟩
  have rest := (Erdos1052H2Exterior.external_rows cand zp z2 zsq zm3 hz qs qo zd H).2 p
    (Finset.mem_sdiff.mpr ⟨info.1, po⟩) info.2.1 pq
  rw [info.2.2, pow_one, Nat.add_comm 1 p] at rest
  exact ⟨pq, po, by omega, Nat.factorization_eq_zero_of_not_dvd rest⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.supplier_rows

#print axioms Erdos1052H2Path.ActualCoefficients.exterior_simple_owners

#print axioms Erdos1052H2Path.ActualCoefficients.weight_two_simple_cofactor
