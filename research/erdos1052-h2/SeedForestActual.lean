import SeedForestRecursion
import SeedForestFactors

/-! The degree bound for the actual traversal of all simple children below
the distinguished prime's shifted power, with multiplicity v_z(p+1) at p. -/
namespace Erdos1052SeedActual
open Erdos1052H2Supply Erdos1052H2Supply.Support
open Erdos1052SeedForest Erdos1052SeedFactors Erdos1052SeedRecursion

def k (z p : ℕ) : ℕ := (p+1).factorization z
def kids (n p : ℕ) : Finset ℕ := children n (p+1)
noncomputable def coef (n z m : ℕ) : ℕ :=
  m / (z^(m.factorization z) * ∏ q∈children n m,q)

theorem coef_spec {n m z : ℕ} (hn : n≠0) (hm : m≠0) (he : 2∣m)
    (div : m∣2*n) (zp : z.Prime) (z2 : z≠2) (zs : z∉simple n) :
    2 ≤ coef n z m ∧ m=coef n z m*z^(m.factorization z)*∏ q∈children n m,q := by
  obtain ⟨d,lo,eq⟩ := split hn hm he div zp z2 zs
  have positive : 0 < ∏ q∈children n m,q :=
    Finset.prod_pos (fun q h => (Nat.mem_primeFactors.mp (mem_simple (child_simple h)).1).1.pos)
  have hd : coef n z m=d := by
    unfold coef
    nth_rw 1 [eq]
    rw [Nat.mul_assoc,Nat.mul_div_cancel d (Nat.mul_pos (pow_pos zp.pos _) positive)]
  exact hd ▸ ⟨lo,eq⟩

noncomputable def whole (n z : ℕ) : Forest :=
  roots (fun p => coef n z (p+1)) (k z) (kids n)
    (children n (z^(n.factorization z)+1))

noncomputable def simpleVisits (n z : ℕ) : List ℕ :=
  visits (kids n) (children n (z^(n.factorization z)+1))

theorem actual_eqn_even {n z : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (hz : 6<z) (zp : z.Prime) (hg : 2≤n.factorization z) :
    2 ∣ coef n z (z^(n.factorization z)+1) ∧
    2 ≤ coef n z (z^(n.factorization z)+1) ∧ (whole n z).compatible z ∧
    coef n z (z^(n.factorization z)+1)*(whole n z).value z=z^(n.factorization z)+1 := by
  have z2 : z≠2 := by omega
  have zs : z∉simple n := by intro h; have := (mem_simple h).2.2; omega
  have splitS (p : ℕ) (hp : p∈simple n) :=
    coef_spec perf.2.ne' (by omega : p+1≠0) (simple_shift_even hp) (simple_shift_dvd perf hp) zp z2 zs
  have childS (p : ℕ) (hp : p∈simple n) (q : ℕ) (hq : q∈kids n p) :=
    And.intro (child_simple hq) (child_lt hp hq)
  have nOK (p : ℕ) (hp : p∈simple n) (s : Forest) (actual : s.value z=p) (one : s.value 1=1) :=
    node_mod perf hs hp hz s actual one
  have inside : children n (z^(n.factorization z)+1) ⊆ simple n :=
    fun _ h => child_simple h
  have valid := roots_valid (c:=fun p => coef n z (p+1)) (k:=k z) (kids:=kids n)
    splitS childS nOK (children n (z^(n.factorization z)+1)) inside
  have zsq := (zp.pow_dvd_iff_le_factorization perf.2.ne').mpr hg
  have zm := Nat.mem_primeFactors.mpr
    ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zsq,perf.2.ne'⟩
  have shift := Finset.dvd_prod_of_mem (fun b => 1+b^(n.factorization b)) zm
  rw [perf.1] at shift
  have evenShift : 2 ∣ z^(n.factorization z)+1 := by
    have oddPow : Odd (z^(n.factorization z)) := (zp.odd_of_ne_two z2).pow
    obtain ⟨u,hu⟩ := oddPow.add_one
    exact ⟨u,by omega⟩
  have root := coef_spec perf.2.ne' (by omega : z^(n.factorization z)+1≠0) evenShift
    (by simpa [Nat.add_comm] using shift) zp z2 zs
  have nondiv : ¬ z ∣ z^(n.factorization z)+1 := by
    intro bad
    have := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_pow_self z (by omega : n.factorization z≠0))).mp bad)
    omega
  have noexp := Nat.factorization_eq_zero_of_not_dvd nondiv
  obtain ⟨lo,eq⟩ := root
  rw [noexp,pow_zero,mul_one] at eq
  have coeven : 2 ∣ coef n z (z^(n.factorization z)+1) := by
    rw [eq] at evenShift
    apply (Nat.prime_two.dvd_mul.mp evenShift).resolve_right
    intro h
    obtain ⟨p,hp,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    have ps := mem_simple (child_simple hp)
    exact ps.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors ps.1)).mp d).symm
  exact ⟨coeven,lo,valid.2, (congrArg (coef n z (z^(n.factorization z)+1) * ·) valid.1).trans eq.symm⟩

theorem actual_eqn {n z : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (hz : 6<z) (zp : z.Prime) (hg : 2≤n.factorization z) :
    2 ≤ coef n z (z^(n.factorization z)+1) ∧ (whole n z).compatible z ∧
    coef n z (z^(n.factorization z)+1)*(whole n z).value z=z^(n.factorization z)+1 :=
  (actual_eqn_even perf hs hz zp hg).2

theorem actual_outside_two {n z : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (hz : 6<z) (zp : z.Prime) (zg : z%3=2)
    (hg : 2≤n.factorization z) (eg : Even (n.factorization z)) :
    ((simpleVisits n z).map (k z)).sum+2≤n.factorization z := by
  have ⟨hd,hc,eq⟩ := actual_eqn perf hs hz zp hg
  have bound := (whole n z).outside_two_of_value z _ _ (by omega) zg hg eg hd hc eq
  have actual : (whole n z).degree=((simpleVisits n z).map (k z)).sum :=
    roots_degree _ _ _ _
  simpa only [actual] using bound

private theorem distinct_mass_le (l : List ℕ) (f : ℕ → ℕ) :
    ∑ p∈l.toFinset,f p ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hp : p∈l.toFinset
    · rw [Finset.insert_eq_of_mem hp]
      omega
    · rw [Finset.sum_insert hp]
      omega

theorem simpleVisits_subset (n z : ℕ) : (simpleVisits n z).toFinset ⊆ simple n := by
  have inside (fuel p : ℕ) (hp : p∈simple n) (q : ℕ) (hq : q∈occurrences (kids n) fuel p) :
      q∈simple n := by
    induction fuel generalizing p with
    | zero => simp [occurrences] at hq
    | succ fuel ih =>
      simp only [occurrences,List.mem_cons,List.mem_flatMap,Finset.mem_toList] at hq
      obtain rfl | ⟨r,hr,hqr⟩ := hq
      · exact hp
      · exact ih r (child_simple hr) hqr
  intro q hq
  simp only [simpleVisits,visits,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList] at hq
  obtain ⟨p,hp,hq⟩ := hq
  exact inside (p+1) p (child_simple hp) q hq

theorem actual_set_outside_two {n z : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (hz : 6<z) (zp : z.Prime) (zg : z%3=2)
    (hg : 2≤n.factorization z) (eg : Even (n.factorization z)) :
    (∑ q∈(simpleVisits n z).toFinset,k z q)+2≤n.factorization z := by
  have a := distinct_mass_le (simpleVisits n z) (k z)
  have b := actual_outside_two perf hs hz zp zg hg eg
  omega

theorem exists_simple_outside {n z : ℕ} (perf : ByUnitaryProduct n) (hs : seven⊆simple n)
    (hz : 6<z) (zp : z.Prime) (zg : z%3=2)
    (hg : 2≤n.factorization z) (eg : Even (n.factorization z))
    (bal : n.factorization z ≤ 1+∑ q∈simple n,k z q) :
    ∃ q∈simple n, q∉(simpleVisits n z).toFinset ∧ z∣q+1 := by
  have small := actual_set_outside_two perf hs hz zp zg hg eg
  have eq := Finset.sum_sdiff (f:=k z) (simpleVisits_subset n z)
  by_contra! bad
  have vanish : (∑ q∈simple n \ (simpleVisits n z).toFinset,k z q)=0 := by
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hq
    exact Nat.factorization_eq_zero_of_not_dvd (bad q a b)
  omega

end Erdos1052SeedActual
#print axioms Erdos1052SeedActual.coef_spec
#print axioms Erdos1052SeedActual.actual_eqn
#print axioms Erdos1052SeedActual.actual_outside_two

#print axioms Erdos1052SeedActual.simpleVisits_subset
#print axioms Erdos1052SeedActual.actual_set_outside_two
#print axioms Erdos1052SeedActual.exists_simple_outside
