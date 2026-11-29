import H2DescendantBudget
import FermatPrimeSeedGrowth

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest Erdos1052SeedActual

private theorem path_outside {n z q r : ℕ} {cs : List ℕ} {V : Finset ℕ}
    (qs : q ∈ simple n) (qo : q ∉ inside n z) (v : PathVertices n q r cs V) :
    r ∈ simple n ∧ r ∉ inside n z ∧ ∀ s ∈ V, s ∉ inside n z := by
  induction v with
  | start => exact ⟨qs, qo, by simpa using qo⟩
  | @extend x y cs T prev step ih =>
    have yo : y ∉ inside n z := by
      intro hy
      have kd : x ∈ kids n y := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_simple ih.1).1,
          step.2.2, by omega⟩, ih.1⟩
      exact ih.2.1 (visit_child hy kd)
    exact ⟨step.1, yo, fun s hs => (Finset.mem_insert.mp hs).elim (fun eq => eq ▸ yo) (ih.2.2 s)⟩

private theorem forest_mem {n A s : ℕ} (hs : s ∈ sideForest n A) :
    s ∈ simple n ∧ s ∉ seven ∧ ∃ p ∈ simple n, p ∣ A ∧ Ascends n s p := by
  classical
  obtain ⟨h,k⟩ := Finset.mem_filter.mp hs
  exact ⟨(Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2,k⟩

theorem ActualCoefficients.joint_forest_binary_budget {n w z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (wm : w%3 = 1) (zm : z%3 = 2) (hz : z = 2^n.factorization 2+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (choice : (b=3967 ∧ L=3968) ∨ (b=w ∧ L=2)) :
    A.factorization 2 + (∑ p ∈ sideForest n A, (p+1).factorization 2) +
      (∑ p ∈ inside n z \ seven, (p+1).factorization 2) + 22 ≤ n.factorization 2 := by
  classical
  have bm : b ∈ ({3967,w,z} : Finset ℕ) := by
    rcases choice with h|h <;> simp [h.1]
  have bz : b ≠ z := by
    rcases choice with h|h
    · rintro rfl; rw [h.1] at zm; norm_num at zm
    · omega
  obtain ⟨T, vt, _, desc⟩ := cert.weight_two_descendant_zero cand hS zm hz H qs qo bm bz
  have outside (s : ℕ) (hs : s ∈ sideForest n A) : s ∉ T ∧ s ∉ inside n z := by
    obtain ⟨ss,_,p,ps,pa,asc⟩ := forest_mem hs
    have info := desc p ps pa s ss asc
    exact ⟨info.1,info.2.1⟩
  let I := inside n z \ seven
  have sub (s : ℕ) (hs : s ∈ I) := (Finset.mem_sdiff.mp hs)
  have dis : Disjoint (sideForest n A) I := Finset.disjoint_left.mpr
    (fun {s} hs hi => (outside s hs).2 (sub s hi).1)
  obtain ⟨V,_,dv⟩ := cert.off_path_row_divisor cand hS zm hz qs choice (sideForest n A ∪ I)
    (fun s hs => (Finset.mem_union.mp hs).elim
      (fun h => ⟨(forest_mem h).1,(forest_mem h).2.1⟩)
      (fun h => ⟨simpleVisits_subset n z (sub s h).1,(sub s h).2⟩))
    (by
      intro V v s hs
      rcases Finset.mem_union.mp hs with hu|hi
      · rw [v.set_unique vt]
        exact (outside s hu).1
      · exact fun hs => (path_outside qs qo v).2.2 s hs (sub s hi).1)
  have wt := binary_budget_of_row_divisor (candidate_data cand).1.2.ne' dv
  rw [Finset.sum_union dis] at wt
  dsimp only [I] at wt
  omega

theorem ActualCoefficients.shallow_joint_forest_budget {n w z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (wm : w%3 = 1) (zm : z%3 = 2) (hz : z = 2^n.factorization 2+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (choice : (b=3967 ∧ L=3968) ∨ (b=w ∧ L=2))
    (sh : ∀ p ∈ inside n z, (p+1).factorization z ≤ 2)
    (ag : n.factorization 2 ≤ n.factorization z) :
    2*A.factorization 2 + 2*(∑ p ∈ sideForest n A, (p+1).factorization 2) + 42
      ≤ n.factorization 2 := by
  classical
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  have zlarge : 7756 ≤ z := by
    obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gap,_⟩ := cand
    exact (gap z ((sup z).mpr ⟨zp,z2,zsq⟩) (by rintro rfl; norm_num at zm)).1
  have sub : inside n z ⊆ n.primeFactors :=
    fun p h => (mem_simple (simpleVisits_subset n z h)).1
  have split := Finset.sum_sdiff sub (f:=shiftWeight n z)
  rw [H,show (∑ p∈n.primeFactors,shiftWeight n z p)=n.factorization z from
    Erdos1052SeedFactors.valuation_sum (candidate_data cand).1 z2] at split
  have sumsame : (∑ p ∈ inside n z, shiftWeight n z p) =
      ∑ p ∈ inside n z \ seven, (p+1).factorization z := by
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.sdiff_subset)
    · intro p hp
      obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hp
      have small : p ∈ seven := by
        by_contra hh
        exact hout (Finset.mem_sdiff.mpr ⟨hin,hh⟩)
      have hp607 : p ≤ 607 := by simp [seven] at small; omega
      simp only [shiftWeight,(mem_simple (simpleVisits_subset n z hin)).2.2,pow_one]
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun dv => (by omega : ¬ z ≤ 1+p) (Nat.le_of_dvd (by omega) dv))
    · intro p hp
      have hin := (Finset.mem_sdiff.mp hp).1
      simp [shiftWeight,(mem_simple (simpleVisits_subset n z hin)).2.2,Nat.add_comm]
  rw [sumsame] at split
  have sumcost : (∑ p ∈ inside n z \ seven, (p+1).factorization z) ≤
      2*(∑ p ∈ inside n z \ seven, (p+1).factorization 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hin := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hm,h2,_⟩ := mem_simple (simpleVisits_subset n z hin)
    have odd := (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two h2
    have cost := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1 ≠ 0)
      (even_iff_two_dvd.mp (Odd.add_odd odd (by decide : Odd 1)))
    have lim := sh p hin
    omega
  have wt := cert.joint_forest_binary_budget cand hS wm zm hz H qs qo choice
  omega

/-- For a prime Fermat seed the comparison of binary and seed exponents
follows from the layer theorem; no comparison assumption is needed. -/
theorem ActualCoefficients.candidate_shallow_joint_forest_budget {n w z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (wm : w%3 = 1) (zm : z%3 = 2) (hz : z = 2^n.factorization 2+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (choice : (b=3967 ∧ L=3968) ∨ (b=w ∧ L=2))
    (sh : ∀ p ∈ inside n z, (p+1).factorization z ≤ 2) :
    2*A.factorization 2 + 2*(∑ p ∈ sideForest n A, (p+1).factorization 2) + 42
      ≤ n.factorization 2 := by
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  obtain ⟨perf,sevenIn,_,data⟩ := candidate_data cand
  obtain ⟨_,glo,ge⟩ := data z zp z2 zsq zm
  have an : n.factorization 2 ≠ 0 := by
    intro az
    rw [az] at hz
    norm_num at hz
    exact z2 hz
  obtain ⟨t,atpow⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) an (hz ▸ zp)
  obtain ⟨h,m,mo,expo⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization z ≠ 0)
  have hh : 1 ≤ h := by
    by_contra! h0
    have : h = 0 := by omega
    rw [this,pow_zero,one_mul] at expo
    obtain ⟨u, hu⟩ := mo
    obtain ⟨j, hj⟩ := ge
    omega
  have zlarge : 7756 ≤ z := by
    obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gap,_⟩ := cand
    exact (gap z ((sup z).mpr ⟨zp,z2,zsq⟩) (by rintro rfl; norm_num at zm)).1
  have div := Erdos1052FermatPrimeGrowth.binary_divides_seed_exponent perf hS wm sevenIn
    (by omega : 19 < z) (hz.trans (by rw [atpow])) hh mo expo
  have ag : n.factorization 2 ≤ n.factorization z := atpow ▸ Nat.le_of_dvd (by omega) div
  exact cert.shallow_joint_forest_budget cand hS wm zm hz H qs qo choice sh ag

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.joint_forest_binary_budget
#print axioms Erdos1052H2Path.ActualCoefficients.shallow_joint_forest_budget

#print axioms Erdos1052H2Path.ActualCoefficients.candidate_shallow_joint_forest_budget
