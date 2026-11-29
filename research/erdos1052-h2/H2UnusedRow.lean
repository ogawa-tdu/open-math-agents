import H2JointForestBudget

namespace Erdos1052H2Path

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052SeedFactors Erdos1052H2SeedForest

private theorem up_supplies {n x y : ℕ} (h : upstream n x y) :
    x ∣ 1+y^n.factorization y := by
  simpa only [(mem_simple h.1).2.2,pow_one,Nat.add_comm 1 y] using h.2.2

private theorem simple_not_repeated {n p : ℕ} (rep : 2 ≤ n.factorization p) :
    p ∉ simple n := by
  intro ps
  have one := (mem_simple ps).2.2
  omega

/-- After removing all repeated and even prime factors, the remaining support
of the unused repeated-base row consists of primes simple in the candidate. -/
theorem unused_row_simple {n w z c p : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ x, x ∈ ({3967,w,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2∣n)
    (cm : c ∈ n.primeFactors) (pp : p.Prime) (p2 : p ≠ 2)
    (away : p ∉ ({3967,w,z} : Finset ℕ)) (pd : p ∣ 1+c^n.factorization c) :
    p ∈ simple n := by
  have perf := (candidate_data cand).1
  have row := Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) cm
  rw [perf.1] at row
  have dn := (pp.dvd_mul.mp (pd.trans row)).resolve_left
    (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  exact simple_of_dvd perf.2.ne' hS pp p2 dn away

private theorem upward_closed {n x y : ℕ} {U : Finset ℕ} (start : x ∈ U)
    (step : ∀ x y, x ∈ U → upstream n x y → y ∈ U) (h : Ascends n x y) : y ∈ U := by
  induction h with
  | refl => exact start
  | tail _ e ih => exact step _ _ ih e

private theorem inside_up {n z x y : ℕ} (perf : ByUnitaryProduct n) (zm : z ∈ n.primeFactors)
    (zr : 2 ≤ n.factorization z) (xi : x ∈ inside n z) (up : upstream n x y) : y ∈ inside n z := by
  obtain ⟨v,vm,vkind,dv⟩ := inside_owner zm xi
  have same := unique_owner perf (simpleVisits_subset _ _ xi) (mem_simple up.1).1 vm
    (up_supplies up) dv
  rcases vkind with eq | vin
  · exact False.elim ((simple_not_repeated zr) (same.trans eq ▸ up.1))
  · exact same ▸ vin

/-- The simple descendants of each simple divisor of an unused repeated row
are outside the selected trace, the seed tree and the entire cofactor forest.
The divisor itself cannot divide A. -/
theorem ActualCoefficients.unused_row_exterior {n z q r b c L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (br : 2 ≤ n.factorization b)
    (cm : c ∈ n.primeFactors) (cr : 2 ≤ n.factorization c) (cb : c ≠ b)
    (zm : z ∈ n.primeFactors) (zr : 2 ≤ n.factorization z) (cz : c ≠ z) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧
      ∀ p ∈ simple n, p ∣ 1+c^n.factorization c → ¬p ∣ A ∧
        ∀ t ∈ simple n, Ascends n t p → t ∉ V ∧ t ∉ inside n z ∧ t ∉ sideForest n A := by
  classical
  have perf := (candidate_data cand).1
  obtain ⟨V,path,_,_,simpleV,_,rows,_,_,_⟩ := cert.supplier_rows cand qs bm br
  obtain ⟨V',v',_,_,_,closed⟩ := cert.cofactor_ascent_closed cand qs bm br
  have vv := v'.set_unique path
  subst V'
  have keep (x y : ℕ) (xv : x ∈ V) (xy : upstream n x y) : y ∈ V :=
    closed x y (simpleV xv) (Or.inl xv) xy
  refine ⟨V,path,?_⟩
  intro p ps pd
  have prime := Nat.prime_of_mem_primeFactors (mem_simple ps).1
  have other (v : ℕ) (vm : v ∈ insert b V) (vd : p ∣ 1+v^n.factorization v) : False := by
    have vn : v ∈ n.primeFactors :=
      (Finset.insert_subset bm (fun u um => (mem_simple (simpleV um)).1)) vm
    have eq := unique_owner perf ps cm vn pd vd
    rcases Finset.mem_insert.mp vm with vb | vV
    · exact cb (eq.trans vb)
    · exact (simple_not_repeated cr) (eq ▸ simpleV vV)
  have impossible (div : p ∣ A*z*∏ v ∈ V, v) : False := by
    rw [←rows] at div
    obtain ⟨v,vm,vd⟩ := (prime.prime.dvd_finsetProd_iff _).mp div
    exact other v vm vd
  have noA : ¬p∣A := fun h => impossible (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have noV : p ∉ V := fun h => impossible (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id h) _)
  have noI : p ∉ inside n z := by
    intro pin
    obtain ⟨u,um,kind,ud⟩ := inside_owner zm pin
    have cu := unique_owner perf ps cm um pd ud
    rcases kind with uz | ui
    · exact cz (cu.trans uz)
    · exact (simple_not_repeated cr) (cu ▸ simpleVisits_subset n z ui)
  have noUp (x : ℕ) (up : upstream n p x) : False := by
    have cx := unique_owner perf ps cm (mem_simple up.1).1 pd (up_supplies up)
    exact (simple_not_repeated cr) (cx ▸ up.1)
  refine ⟨noA,?_⟩
  intro t ts tp
  refine ⟨fun tv => noV (upward_closed tv keep tp),
    fun ti => noI (upward_closed ti (fun _ _ h e => inside_up perf zm zr h e) tp),?_⟩
  intro tm
  obtain ⟨_,s,ss,sa,ts'⟩ := Finset.mem_filter.mp tm
  rcases simple_ancestors_comparable perf ts tp ts' with top | bottom
  · rcases top.cases_head with eq | ⟨x,px,_⟩
    · exact noA (eq ▸ sa)
    · exact noUp x px
  · rcases bottom.cases_head with eq | ⟨x,sx,xp⟩
    · exact noA (eq ▸ sa)
    · exact noV (upward_closed (closed _ _ ss (Or.inr sa) sx) keep xp)

end Erdos1052H2Path

#print axioms Erdos1052H2Path.unused_row_simple
#print axioms Erdos1052H2Path.ActualCoefficients.unused_row_exterior
