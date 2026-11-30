import SeedForestActual

/-! Locating a large outside donor on a shifted repeated prime other than z. -/
namespace Erdos1052SeedActual
open Erdos1052H2Supply Erdos1052H2Supply.Support
open Erdos1052SeedForest Erdos1052SeedFactors Erdos1052SeedRecursion

private theorem occurs_root {n p fuel : ℕ} (h : 0<fuel) :
    p∈occurrences (kids n) fuel p := by
  cases fuel with
  | zero => omega
  | succ f => simp [occurrences]

private theorem occurs_closed {n : ℕ} (fuel p : ℕ) (ps : p∈simple n) (enough : p<fuel)
    {u v : ℕ} (u_in : u∈occurrences (kids n) fuel p) (vu : v∈kids n u) :
    v∈occurrences (kids n) fuel p := by
  induction fuel generalizing p with
  | zero => omega
  | succ f ih =>
    simp only [occurrences,List.mem_cons,List.mem_flatMap,Finset.mem_toList] at u_in ⊢
    right
    rcases u_in with rfl | ⟨r,hr,hru⟩
    · have low := child_lt ps vu
      exact ⟨v,vu,occurs_root (by omega)⟩
    · have low := child_lt ps hr
      exact ⟨r,hr,ih r (child_simple hr) (by omega) hru⟩

/-- A full-depth traversal from any collection of simple roots contains the
children of each visited row. -/
theorem visits_closed {n p q : ℕ} {T : Finset ℕ} (simpleRoots : T ⊆ simple n)
    (hp : p ∈ (visits (kids n) T).toFinset) (hq : q ∈ kids n p) :
    q ∈ (visits (kids n) T).toFinset := by
  simp only [visits,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList] at hp ⊢
  obtain ⟨r,hr,pr⟩ := hp
  exact ⟨r,hr,occurs_closed (r+1) r (simpleRoots hr) (by omega) pr hq⟩

theorem roots_subset_visits (n : ℕ) (T : Finset ℕ) : T ⊆ (visits (kids n) T).toFinset := by
  intro p hp
  simp only [visits,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList]
  exact ⟨p,hp,occurs_root (by omega)⟩

theorem visit_child {n z p q : ℕ} (hp : p∈(simpleVisits n z).toFinset) (hq : q∈kids n p) :
    q∈(simpleVisits n z).toFinset :=
  visits_closed (fun _ h => child_simple h) hp hq

private theorem child_of_dvd {n m p : ℕ} (ps : p∈simple n) (m0 : m≠0) (d : p∣m) :
    p∈children n m :=
  Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_simple ps).1,d,m0⟩,ps⟩

private theorem visit_start {n z p : ℕ} (hp : p∈children n (z^(n.factorization z)+1)) :
    p∈(simpleVisits n z).toFinset := by
  simp only [simpleVisits,visits,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList]
  exact ⟨p,hp,occurs_root (by omega)⟩

/-- One step upward through simple-prime shifts. -/
def upstream (n p b : ℕ) : Prop := b∈simple n ∧ p<b ∧ p∣b+1

/-- An exterior simple prime ascends to a simple divisor of a shifted repeated
odd prime other than z when the binary shift is z. -/
theorem exterior_terminal {n z R w p : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ b, b∈({R,w,z}:Finset ℕ) ↔ b.Prime ∧ b≠2 ∧ b^2∣n)
    (seed : z=2^(n.factorization 2)+1) (zp : z.Prime) (rep : 2≤n.factorization z)
    (ps : p∈simple n) (pout : p∉(simpleVisits n z).toFinset) :
    ∃ t∈simple n, t∉(simpleVisits n z).toFinset ∧ p≤t ∧ Relation.ReflTransGen (upstream n) p t ∧
      (t∣R^(n.factorization R)+1 ∨ t∣w^(n.factorization w)+1) := by
  classical
  let A := (simple n \ (simpleVisits n z).toFinset).filter (fun b => p≤b ∧ Relation.ReflTransGen (upstream n) p b)
  have pa : p∈A := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ps,pout⟩,le_rfl,Relation.ReflTransGen.refl⟩
  let t := A.max' ⟨p,pa⟩
  have tm : t∈A := Finset.max'_mem _ _
  obtain ⟨tset,pt,path⟩ := Finset.mem_filter.mp tm
  obtain ⟨ts,tout⟩ := Finset.mem_sdiff.mp tset
  have info := mem_simple ts
  have tp := Nat.prime_of_mem_primeFactors info.1
  have d : t∣∏ b∈n.primeFactors,(1+b^(n.factorization b)) := by
    rw [perf.1]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors info.1) 2
  obtain ⟨b,hb,sup⟩ := (tp.prime.dvd_finsetProd_iff _).mp d
  rw [Nat.add_comm] at sup
  refine ⟨t,ts,tout,pt,path,?_⟩
  by_cases b2 : b=2
  · subst b
    rw [←seed] at sup
    have same := (Nat.prime_dvd_prime_iff_eq tp zp).mp sup
    rw [same] at info
    omega
  by_cases br : b=R
  · exact Or.inl (br ▸ sup)
  by_cases bw : b=w
  · exact Or.inr (bw ▸ sup)
  by_cases bz : b=z
  · rw [bz] at sup
    exact (tout (visit_start (child_of_dvd ts (by omega) sup))).elim
  have ns : b∉({R,w,z}:Finset ℕ) := by simp [br,bw,bz]
  have bp := Nat.prime_of_mem_primeFactors hb
  have bs := simple_of_dvd perf.2.ne' hS bp b2 (Nat.dvd_of_mem_primeFactors hb) ns
  rw [(mem_simple bs).2.2,pow_one] at sup
  have tb := child_of_dvd ts (by omega) sup
  have lt := child_lt bs tb
  have out : b∉(simpleVisits n z).toFinset := fun h => tout (visit_child h tb)
  have ba : b∈A := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨bs,out⟩,pt.trans lt.le,path.tail (show upstream n t b from ⟨bs,lt,sup⟩)⟩
  exact (lt.not_ge (Finset.le_max' A b ba)).elim

end Erdos1052SeedActual
#print axioms Erdos1052SeedActual.visit_child
#print axioms Erdos1052SeedActual.exterior_terminal
