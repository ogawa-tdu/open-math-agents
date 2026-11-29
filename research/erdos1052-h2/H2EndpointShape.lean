import H2ExteriorBudget

/-! At weight two, a path to an even power at w has at least one
simple-parent edge: its donor and its terminal have different residues. -/

namespace Erdos1052H2Exterior

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052H2SeedForest Erdos1052H2Path

private theorem seed_large {n z : ℕ} (candidate : n ∈ Erdos1052H2Audit.candidates)
    (zp : z.Prime) (z2 : z ≠ 2) (zsq : z ^ 2 ∣ n) (zm : z % 3 = 2) : 7756 ≤ z := by
  obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_hR,_,_,_,_,_,_,_,gap,_⟩ :=
    candidate
  have ne : z ≠ 3967 := by rintro rfl; norm_num at zm
  exact (gap z ((sup z).mpr ⟨zp, z2, zsq⟩) ne).1

private theorem terminal_residue {r w f : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (even_f : Even f) (dv : r ∣ 1 + w ^ f) : r % 4 = 1 := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨k, rfl⟩ := even_f
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at zero
  rw [pow_add] at zero
  have square : ((w : ZMod r) ^ k) ^ 2 = -1 := by
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_right zero
  have ne := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  obtain ⟨j, hj⟩ := rp.odd_of_ne_two r2
  omega

/-- The actual shifted-power terminal in this record is w. At external weight
two its donor is 3 mod 4, while any terminal on an even w-power is 1 mod 4.
The quotient list therefore cannot be empty. -/
theorem w_terminal_shape {n w z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (candidate : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (wm : w % 3 = 1) (zm : z % 3 = 2) (hz : z = 2 ^ (n.factorization 2) + 1)
    (total : ∑ p ∈ n.primeFactors \ inside n z, shiftWeight n z p = 2)
    (qs : q ∈ simple n) (qout : q ∉ inside n z)
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (even_f : Even (n.factorization w)) :
    q % 4 = 3 ∧ r % 4 = 1 ∧ q ≠ r ∧ cs ≠ [] := by
  obtain ⟨zp, z2, zsq⟩ := (hS z).mp (by simp)
  have lo := seed_large candidate zp z2 zsq zm
  have qlo : 607 < q := by
    have h := Nat.mul_le_mul_right z cert.initial_ge
    have eq := cert.initial_eq
    omega
  have qseven : q ∉ seven := by
    intro h
    simp [seven] at h
    omega
  have zd : z ∣ q + 1 := ⟨c₀, cert.initial_eq.trans (Nat.mul_comm _ _)⟩
  have single := (external_rows candidate zp z2 zsq zm hz qs qout zd total).1
  have data := candidate_data candidate
  have cost := Erdos1052FermatShallow.single_cost data.1 hS wm zm data.2.1
    (Finset.mem_sdiff.mpr ⟨qs, qseven⟩) (by simpa only [Nat.add_comm 1 q] using single)
  have four : 2 ^ 2 ∣ 1 + q :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mpr cost
  obtain ⟨j, hj⟩ := four
  change 1 + q = 4 * j at hj
  have qm : q % 4 = 3 := by omega
  have rs := (trace_cofactors qs cert.path).1
  have rp := Nat.prime_of_mem_primeFactors (mem_simple rs).1
  have rd : r ∣ 1 + w ^ n.factorization w := by
    refine ⟨d, ?_⟩
    rw [Nat.add_comm 1, cert.terminal_eq, Nat.mul_comm d r]
  have rm := terminal_residue rp (mem_simple rs).2.1 even_f rd
  have distinct : q ≠ r := by rintro rfl; omega
  refine ⟨qm, rm, distinct, ?_⟩
  intro empty
  have path := cert.path
  subst cs
  cases path
  exact distinct rfl

end Erdos1052H2Exterior

#print axioms Erdos1052H2Exterior.w_terminal_shape
