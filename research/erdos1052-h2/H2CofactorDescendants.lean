import H2CofactorSupport

/-! Descendants are always actual simple primes. An upward step goes from
a child to its unique supplying simple parent. -/
namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052SeedFactors Erdos1052H2SeedForest

abbrev Ascends (n x y : ℕ) := Relation.ReflTransGen (upstream n) x y

private theorem supplied {n x y : ℕ} (step : upstream n x y) :
    x ∣ 1 + y^n.factorization y := by
  simpa only [(mem_simple step.1).2.2, pow_one, Nat.add_comm 1 y] using step.2.2

/-- Two simple-parent ascents from the same simple prime are comparable. -/
theorem simple_ancestors_comparable {n t p s : ℕ} (perf : ByUnitaryProduct n)
    (ts : t ∈ simple n) (hp : Ascends n t p) (hs : Ascends n t s) :
    Ascends n p s ∨ Ascends n s p := by
  let E := fun x y => x ∈ simple n ∧ upstream n x y
  have deterministic : Relator.RightUnique E := by
    intro x y v xy xv
    exact unique_owner perf xy.1 (mem_simple xy.2.1).1 (mem_simple xv.2.1).1
      (supplied xy.2) (supplied xv.2)
  have lift {u} (h : Ascends n t u) : u ∈ simple n ∧ Relation.ReflTransGen E t u := by
    induction h with
    | refl => exact ⟨ts, .refl⟩
    | tail _ e ih => exact ⟨e.1, ih.2.tail ⟨ih.1,e⟩⟩
  have cmp := Relation.ReflTransGen.total_of_right_unique deterministic (lift hp).2 (lift hs).2
  have forget : E ≤ upstream n := fun _ _ h => h.2
  exact cmp.imp (Relation.ReflTransGen.mono forget _ _) (Relation.ReflTransGen.mono forget _ _)

/-- Every simple upward step from a path vertex or any simple factor of A
ends at another path vertex. The terminal row b is a repeated prime, and
therefore cannot be the endpoint of a simple-parent step. -/
theorem ActualCoefficients.cofactor_ascent_closed {n z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (brep : 2 ≤ n.factorization b) :
    ∃ T : Finset ℕ, PathVertices n q r cs T ∧ q ∈ T ∧ T ⊆ simple n ∧
      (∀ x ∈ T, ¬ x ∣ A) ∧
      ∀ x y, x ∈ simple n → (x ∈ T ∨ x ∣ A) → upstream n x y → y ∈ T := by
  obtain ⟨T, verts, qm, _, sim, _, rows, _, noVertex, _⟩ :=
    cert.supplier_rows cand qs bm brep
  refine ⟨T,verts,qm,sim,noVertex,?_⟩
  intro x y xs start step
  have xp := Nat.prime_of_mem_primeFactors (mem_simple xs).1
  have into : x ∣ ∏ p ∈ insert b T, (1 + p ^ n.factorization p) := by
    rw [rows]
    rcases start with xt | xa
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id xt) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xa _) _
  obtain ⟨u,um,ud⟩ := (xp.prime.dvd_finsetProd_iff _).mp into
  have un : u ∈ n.primeFactors := (Finset.insert_subset bm
    (fun v hv => (mem_simple (sim hv)).1)) um
  have yu := unique_owner (candidate_data cand).1 xs (mem_simple step.1).1 un
    (supplied step) ud
  rcases Finset.mem_insert.mp um with ub | ut
  · have yb := yu.trans ub
    have one := (mem_simple step.1).2.2
    rw [yb] at one
    omega
  · exact yu ▸ ut

private theorem stays {n t p : ℕ} {T : Finset ℕ} (closed : ∀ x y, x ∈ T → upstream n x y → y ∈ T)
    (ht : t ∈ T) (h : Ascends n t p) : p ∈ T := by
  induction h with
  | refl => exact ht
  | tail _ e ih => exact closed _ _ ih e

/-- Distinct simple factors of A form an antichain under the full simple
prime ancestor relation, and their sets of simple descendants are disjoint. -/
theorem ActualCoefficients.simple_descendants_separate {n z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (brep : 2 ≤ n.factorization b) :
    (∀ p ∈ simple n, p ∣ A → ∀ s ∈ simple n, s ∣ A → Ascends n p s → p=s) ∧
    (∀ p ∈ simple n, p ∣ A → ∀ s ∈ simple n, s ∣ A →
      ∀ t ∈ simple n, Ascends n t p → Ascends n t s → p=s) := by
  obtain ⟨T, _, _, sim, noVertex, step⟩ := cert.cofactor_ascent_closed cand qs bm brep
  have anti (p : ℕ) (ps : p ∈ simple n) (pa : p ∣ A) (s : ℕ) (sa : s ∣ A)
      (h : Ascends n p s) : p = s := by
    rcases h.cases_head with eq | ⟨x,px,xs⟩
    · exact eq
    · have xm := step _ _ ps (Or.inr pa) px
      have sm := stays (fun a c at' ac => step a c (sim at') (Or.inl at') ac) xm xs
      exact False.elim (noVertex s sm sa)
  refine ⟨fun p ps pa s _ sa h => anti p ps pa s sa h, ?_⟩
  intro p ps pa s ss sa t ts tp ts'
  rcases simple_ancestors_comparable (candidate_data cand).1 ts tp ts' with hp | hs
  · exact anti p ps pa s sa hp
  · exact (anti s ss sa p pa hs).symm

/-- A simple parent of an interior simple vertex is interior. A root's true
supplier is the repeated seed itself, which excludes a simple parent there. -/
private theorem inside_simple_parent {n z x y : ℕ} (perf : ByUnitaryProduct n)
    (zm : z ∈ n.primeFactors) (zrep : 2 ≤ n.factorization z)
    (xin : x ∈ inside n z) (step : upstream n x y) : y ∈ inside n z := by
  have xs := simpleVisits_subset n z xin
  obtain ⟨v,vm,kind,vd⟩ := inside_owner zm xin
  have yv := unique_owner perf xs (mem_simple step.1).1 vm (supplied step) vd
  rcases kind with vz | vi
  · have yz := yv.trans vz
    have one := (mem_simple step.1).2.2
    rw [yz] at one
    omega
  · exact yv ▸ vi

private theorem inside_ascends {n z t p : ℕ} (perf : ByUnitaryProduct n)
    (zm : z ∈ n.primeFactors) (zrep : 2 ≤ n.factorization z)
    (tin : t ∈ inside n z) (reach : Ascends n t p) : p ∈ inside n z := by
  induction reach with
  | refl => exact tin
  | tail _ e ih => exact inside_simple_parent perf zm zrep ih e

/-- At external weight two the *whole* simple-descendant subtree of a simple
factor of A is exterior, off the actual trace, and has seed label zero. -/
theorem ActualCoefficients.weight_two_descendant_zero {n w q r z b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ x, x ∈ ({3967,w,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (zm3 : z%3 = 2) (hz : z = 2^(n.factorization 2)+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (bmem : b ∈ ({3967,w,z} : Finset ℕ)) (bz : b ≠ z) :
    ∃ T : Finset ℕ, PathVertices n q r cs T ∧ q ∈ T ∧
      ∀ p ∈ simple n, p ∣ A → ∀ t ∈ simple n, Ascends n t p →
        t ∉ T ∧ t ∉ inside n z ∧ (t+1).factorization z = 0 := by
  have perf := (candidate_data cand).1
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  obtain ⟨bp,_,bsq⟩ := (hS b).mp bmem
  have zm := Nat.mem_primeFactors.mpr
    ⟨zp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans zsq, perf.2.ne'⟩
  have bm := Nat.mem_primeFactors.mpr
    ⟨bp, (dvd_pow_self b (by decide : 2 ≠ 0)).trans bsq, perf.2.ne'⟩
  have rep := (zp.pow_dvd_iff_le_factorization perf.2.ne').mp zsq
  have brep := (bp.pow_dvd_iff_le_factorization perf.2.ne').mp bsq
  obtain ⟨T, verts, qm, sim, noVertex, step⟩ := cert.cofactor_ascent_closed cand qs bm brep
  refine ⟨T, verts, qm, ?_⟩
  intro p ps pa t ts reach
  have po := (cert.weight_two_simple_cofactor cand hS zm3 hz H qs qo bmem bz ps pa).2.1
  have off : t ∉ T := fun ht =>
    noVertex p (stays (fun x y xm xy => step x y (sim xm) (Or.inl xm) xy) ht reach) pa
  have ext : t ∉ inside n z := fun tin => po (inside_ascends perf zm rep tin reach)
  have zd : z ∣ q+1 := ⟨c₀, cert.initial_eq.trans (Nat.mul_comm _ _)⟩
  have info := mem_simple ts
  have ne : t ≠ q := fun eq => off (eq ▸ qm)
  have rest := (Erdos1052H2Exterior.external_rows cand zp z2 zsq zm3 hz qs qo zd H).2 t
    (Finset.mem_sdiff.mpr ⟨info.1,ext⟩) info.2.1 ne
  rw [info.2.2, pow_one, Nat.add_comm 1 t] at rest
  exact ⟨off,ext,Nat.factorization_eq_zero_of_not_dvd rest⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.simple_ancestors_comparable
#print axioms Erdos1052H2Path.ActualCoefficients.simple_descendants_separate
#print axioms Erdos1052H2Path.ActualCoefficients.weight_two_descendant_zero
