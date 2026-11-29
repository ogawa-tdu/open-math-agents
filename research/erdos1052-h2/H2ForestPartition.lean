import H2UnusedRow

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052SeedFactors Erdos1052H2SeedForest

private theorem end_simple {n x y : ℕ} (xs : x ∈ simple n) (h : Ascends n x y) :
    y ∈ simple n := by
  induction h with
  | refl => exact xs
  | tail _ e _ => exact e.1

theorem forest_member_iff {n A t : ℕ} : t ∈ sideForest n A ↔
    t ∈ simple n ∧ t ∉ seven ∧ ∃ p ∈ simple n, p ∣ A ∧ Ascends n t p := by
  classical
  exact Finset.mem_filter.trans (and_congr_left (fun _ => Finset.mem_sdiff) |>.trans and_assoc)

theorem path_inside_disjoint {n z q r : ℕ} {cs : List ℕ} {V : Finset ℕ}
    (qs : q ∈ simple n) (qo : q ∉ inside n z) (v : PathVertices n q r cs V) :
    r ∈ simple n ∧ r ∉ inside n z ∧ ∀ s ∈ V, s ∉ inside n z := by
  induction v with
  | start => exact ⟨qs,qo,by simpa using qo⟩
  | @extend x y tail T pre step ih =>
    have yo : y ∉ inside n z := by
      intro hi
      have ch : x ∈ kids n y := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_simple ih.1).1,
          step.2.2,by omega⟩,ih.1⟩
      exact ih.2.1 (visit_child hi ch)
    exact ⟨step.1,yo,fun s h => (Finset.mem_insert.mp h).elim (fun e => e ▸ yo) (ih.2.2 s)⟩

/-- Every simple prime outside the seven lies on the actual trace, in the
seed tree, in the cofactor forest, or in the forest supplied by c. -/
theorem ActualCoefficients.forest_cover {n z q r b c L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ x, x ∈ ({b,c,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2∣n)
    (hz : z=2^n.factorization 2+1) (qs : q ∈ simple n) {V : Finset ℕ}
    (v : PathVertices n q r cs V) :
    simple n \ seven = (V \ seven) ∪ (inside n z \ seven) ∪
      sideForest n A ∪ sideForest n (1+c^n.factorization c) := by
  classical
  have perf := (candidate_data cand).1
  obtain ⟨bp,b2,bsq⟩ := (sup b).mp (by simp)
  obtain ⟨zp,z2,zsq⟩ := (sup z).mp (by simp)
  have zr := (zp.pow_dvd_iff_le_factorization perf.2.ne').mp zsq
  have bn := Nat.mem_primeFactors.mpr
    ⟨bp,(dvd_pow_self b (by decide : 2 ≠ 0)).trans bsq,perf.2.ne'⟩
  obtain ⟨T,tr,_,_,Vsimple,_,rows,_,_,_⟩ := cert.supplier_rows cand qs bn
    ((bp.pow_dvd_iff_le_factorization perf.2.ne').mp bsq)
  have eVT := tr.set_unique v
  subst T
  let covered := fun t => t ∈ V ∨ ∃ s ∈ simple n, s ∣ A ∧ Ascends n t s
  have locate {p : ℕ} (ps : p ∈ simple n) {x : ℕ} (xm : x ∈ insert b V)
      (pd : p ∣ 1+x^n.factorization x) : covered p := by
    have pp := Nat.prime_of_mem_primeFactors (mem_simple ps).1
    have dv := pd.trans (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) xm)
    rw [rows] at dv
    rcases pp.dvd_mul.mp dv with az | pro
    · rcases pp.dvd_mul.mp az with pa | pz
      · exact Or.inr ⟨p,ps,pa,.refl⟩
      · have eq := (Nat.prime_dvd_prime_iff_eq pp zp).mp pz
        have one := (mem_simple ps).2.2
        rw [eq] at one
        omega
    · obtain ⟨s,sm,sp⟩ := (pp.prime.dvd_finsetProd_iff _).mp pro
      exact Or.inl (((Nat.prime_dvd_prime_iff_eq pp
        (Nat.prime_of_mem_primeFactors (mem_simple (Vsimple sm)).1)).mp sp) ▸ sm)
  have downward {x y : ℕ} (xs : x ∈ simple n) (edge : upstream n x y) (hy : covered y) :
      covered x := by
    rcases hy with hy|⟨s,ss,sd,ys⟩
    · exact locate xs (Finset.mem_insert_of_mem hy)
        (by simpa only [(mem_simple edge.1).2.2,pow_one,Nat.add_comm 1 y] using edge.2.2)
    · exact Or.inr ⟨s,ss,sd,(Relation.ReflTransGen.single edge).trans ys⟩
  have descend {x y : ℕ} (xs : x ∈ simple n) (asc : Ascends n x y) :
      covered y → covered x := by
    induction asc with
    | refl => exact id
    | tail h step ih => exact fun hy => ih (downward (end_simple xs h) step hy)
  ext p
  simp only [Finset.mem_union,Finset.mem_sdiff,forest_member_iff]
  constructor
  · rintro ⟨ps,p7⟩
    by_cases pi : p ∈ inside n z
    · exact Or.inl (Or.inl (Or.inr ⟨pi,p7⟩))
    obtain ⟨t,ts,_,_,reach,div⟩ := exterior_terminal perf sup hz zp zr ps pi
    rw [Nat.add_comm _ 1,Nat.add_comm _ 1] at div
    rcases div with tb | tc
    · rcases descend ps reach (locate ts (Finset.mem_insert_self _ _) tb) with pv | desc
      · exact Or.inl (Or.inl (Or.inl ⟨pv,p7⟩))
      · exact Or.inl (Or.inr ⟨ps,p7,desc⟩)
    · exact Or.inr ⟨ps,p7,t,ts,tc,reach⟩
  · rintro (((⟨pv,p7⟩|⟨pi,p7⟩)|⟨ps,p7,_⟩)|⟨ps,p7,_⟩)
    · exact ⟨Vsimple pv,p7⟩
    · exact ⟨simpleVisits_subset n z pi,p7⟩
    · exact ⟨ps,p7⟩
    · exact ⟨ps,p7⟩

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.forest_cover
