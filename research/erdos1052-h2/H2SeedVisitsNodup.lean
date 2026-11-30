import H2CofactorDescendants
import Mathlib.Data.List.Nodup

namespace Erdos1052SeedCut
open Erdos1052H2Path Erdos1052H2Supply Erdos1052H2Supply.Support
open Erdos1052H2SeedForest Erdos1052SeedFactors Erdos1052SeedActual Erdos1052SeedRecursion

private theorem route_of_occurrence {n p x fuel : ℕ} (ps : p ∈ simple n)
    (hx : x ∈ occurrences (kids n) fuel p) : x ∈ simple n ∧ Ascends n x p := by
  induction fuel generalizing p with
  | zero => simp [occurrences] at hx
  | succ f ih =>
    simp only [occurrences, List.mem_cons, List.mem_flatMap, Finset.mem_toList] at hx
    rcases hx with rfl | ⟨q, hq, hx⟩
    · exact ⟨ps,.refl⟩
    · obtain ⟨xs, route⟩ := ih (child_simple hq) hx
      exact ⟨xs,route.tail ⟨ps,child_lt ps hq,child_dvd hq⟩⟩

private theorem route_le {n x y : ℕ} (h : Ascends n x y) : x ≤ y := by
  induction h with
  | refl => rfl
  | tail _ edge ih => exact ih.trans edge.2.1.le

private theorem unique_family {α β : Type*} (l : List α) (f : α → List β)
    (nd : l.Nodup) (all : ∀ x ∈ l, (f x).Nodup)
    (sep : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → List.Disjoint (f x) (f y)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append']
    refine ⟨all _ (by simp),ih ha.2 (fun x hx => all x (by simp [hx]))
      (fun x hx y hy h => sep x (by simp [hx]) y (by simp [hy]) h),?_⟩
    intro t ht htl
    obtain ⟨y,yl,ty⟩ := List.mem_flatMap.mp htl
    exact sep a (by simp) y (by simp [yl]) (fun e => ha.1 (e ▸ yl)) ht ty

/-- Different children of one actual row have disjoint descending subtrees. -/
private theorem siblings_separate {n b m : ℕ} (perf : ByUnitaryProduct n)
    (bm : b ∈ n.primeFactors) (row : m = 1+b^(n.factorization b))
    (escape : ∀ q ∈ children n m, b ∈ simple n → q < b)
    {p q : ℕ} (hp : p ∈ children n m) (hq : q ∈ children n m)
    (ne : p ≠ q) (i j : ℕ) :
    List.Disjoint (occurrences (kids n) i p) (occurrences (kids n) j q) := by
  intro x xp xq
  obtain ⟨xs,toP⟩ := route_of_occurrence (child_simple hp) xp
  obtain ⟨_,toQ⟩ := route_of_occurrence (child_simple hq) xq
  have stop {v w : ℕ} (hv : v ∈ children n m) (hw : w ∈ children n m) (h : Ascends n v w) : v=w := by
    rcases h.cases_head with eq | ⟨y,edge,endpath⟩
    · exact eq
    · have dv : v ∣ 1+b^n.factorization b := row ▸ child_dvd hv
      have dy : v ∣ 1+y^n.factorization y := by
        simpa [(mem_simple edge.1).2.2,Nat.add_comm] using edge.2.2
      have eq := unique_owner perf (child_simple hv) (mem_simple edge.1).1 bm dy dv
      subst y
      exact False.elim ((Nat.not_lt_of_ge (route_le endpath)) (escape w hw edge.1))
  exact (simple_ancestors_comparable perf xs toP toQ).elim
    (fun h => ne (stop hp hq h)) (fun h => ne (stop hq hp h).symm)

private theorem occurrence_nodup {n : ℕ} (perf : ByUnitaryProduct n)
    (fuel p : ℕ) (ps : p ∈ simple n) : (occurrences (kids n) fuel p).Nodup := by
  induction fuel generalizing p with
  | zero => simp [occurrences]
  | succ f ih =>
    simp only [occurrences, List.nodup_cons]
    refine ⟨?_,?_⟩
    · intro mem
      obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp mem
      have qc := Finset.mem_toList.mp hq
      exact (Nat.not_le_of_lt (child_lt ps qc)) (route_le (route_of_occurrence (child_simple qc) h).2)
    · apply unique_family _ _ (Finset.nodup_toList _)
      · exact fun x hx => ih x (child_simple (Finset.mem_toList.mp hx))
      · intro x hx y hy ne
        exact siblings_separate perf (mem_simple ps).1
          (by simp [(mem_simple ps).2.2,Nat.add_comm] : p+1=1+p^n.factorization p)
          (fun v hv _ => child_lt ps hv) (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) ne f f

/-- Any selection of roots from a repeated row gives a traversal without repeats. -/
theorem visits_nodup_of_roots {n z : ℕ} (perf : ByUnitaryProduct n) (zm : z ∈ n.primeFactors)
    (zr : 2 ≤ n.factorization z) {T : Finset ℕ}
    (sub : T ⊆ children n (z^n.factorization z+1)) : (visits (kids n) T).Nodup := by
  unfold visits
  apply unique_family _ _ (Finset.nodup_toList _)
  · exact fun x hx => occurrence_nodup perf _ x (child_simple (sub (Finset.mem_toList.mp hx)))
  · intro x hx y hy ne
    exact siblings_separate perf zm (Nat.add_comm _ _)
      (fun _ _ zs => by have := (mem_simple zs).2.2; omega)
      (sub (Finset.mem_toList.mp hx)) (sub (Finset.mem_toList.mp hy)) ne _ _

theorem simpleVisits_nodup {n z : ℕ} (perf : ByUnitaryProduct n) (zm : z ∈ n.primeFactors)
    (zr : 2 ≤ n.factorization z) : (simpleVisits n z).Nodup :=
  visits_nodup_of_roots perf zm zr (Finset.Subset.refl _)

private theorem owner_at_end {n b c p q : ℕ} (perf : ByUnitaryProduct n)
    (bm : b ∈ n.primeFactors) (cm : c ∈ n.primeFactors) (br : 2 ≤ n.factorization b)
    (hp : p ∈ children n (b^n.factorization b+1)) (hq : q ∈ children n (c^n.factorization c+1))
    (h : Ascends n p q) : b = c := by
  have dp : p ∣ 1+b^n.factorization b := by simpa only [Nat.add_comm 1] using child_dvd hp
  rcases h.cases_head with rfl | ⟨s, edge, _⟩
  · exact unique_owner perf (child_simple hp) bm cm dp
      (by simpa only [Nat.add_comm 1] using child_dvd hq)
  · have ds : p ∣ 1+s^n.factorization s := by
      simpa only [(mem_simple edge.1).2.2, pow_one, Nat.add_comm 1] using edge.2.2
    have eq := unique_owner perf (child_simple hp) bm (mem_simple edge.1).1 dp ds
    have one := (mem_simple edge.1).2.2
    rw [← eq] at one
    omega

/-- Different repeated owners have disjoint traversals, including all descendants. -/
theorem simpleVisits_disjoint {n b c : ℕ} (perf : ByUnitaryProduct n)
    (bm : b ∈ n.primeFactors) (cm : c ∈ n.primeFactors)
    (br : 2 ≤ n.factorization b) (cr : 2 ≤ n.factorization c) (bc : b ≠ c) :
    List.Disjoint (simpleVisits n b) (simpleVisits n c) := by
  intro x xb xc
  obtain ⟨p, hp, xp⟩ := List.mem_flatMap.mp xb
  obtain ⟨q, hq, xq⟩ := List.mem_flatMap.mp xc
  have pb := Finset.mem_toList.mp hp
  have qc := Finset.mem_toList.mp hq
  obtain ⟨xs, pathP⟩ := route_of_occurrence (child_simple pb) xp
  obtain ⟨_, pathQ⟩ := route_of_occurrence (child_simple qc) xq
  rcases simple_ancestors_comparable perf xs pathP pathQ with h | h
  · exact bc (owner_at_end perf bm cm br pb qc h)
  · exact bc (owner_at_end perf cm bm cr qc pb h).symm

#print axioms simpleVisits_nodup
end Erdos1052SeedCut
