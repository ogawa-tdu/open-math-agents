import H2ForestPartition
namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual Erdos1052SeedFactors Erdos1052H2SeedForest

private theorem used_binary {n z q r b L c₀ d A J : ℕ} {cs : List ℕ} {V : Finset ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (br : 2 ≤ n.factorization b)
    (zp : z.Prime) (z2 : z ≠ 2) (v : PathVertices n q r cs V) :
    (1+b^n.factorization b).factorization 2 +
      (∑ x ∈ V,(x+1).factorization 2) = A.factorization 2 := by
  obtain ⟨T,tr,_,_,sim,no,rows,_,_,_⟩ := cert.supplier_rows cand qs bm br
  have vt := tr.set_unique v
  subst T
  have pos (x : ℕ) (xm : x ∈ V) := (Nat.prime_of_mem_primeFactors (mem_simple (sim xm)).1).pos
  have zero (x : ℕ) (xm : x ∈ V) : x.factorization 2 = 0 := by
    rw [(Nat.prime_of_mem_primeFactors (mem_simple (sim xm)).1).factorization]
    exact Finsupp.single_eq_of_ne (mem_simple (sim xm)).2.1.symm
  have Apos : A ≠ 0 := by
    intro az
    rw [az,zero_mul,zero_mul] at rows
    exact (Finset.prod_pos (fun p _ => by omega) |>.ne') rows
  have nz := Finset.prod_ne_zero_iff.mpr (fun x xm => (pos x xm).ne')
  have s1 := congrArg (fun i : ℕ => i.factorization 2) rows
  rw [Nat.factorization_prod (fun _ _ => by omega),Finsupp.finsetSum_apply,
    Nat.factorization_mul (mul_ne_zero Apos zp.ne_zero) nz,Finsupp.add_apply,
    Nat.factorization_mul Apos zp.ne_zero,Finsupp.add_apply,zp.factorization,
    Finsupp.single_eq_of_ne z2.symm,add_zero,
    Nat.factorization_prod (fun x h => (pos x h).ne'),Finsupp.finsetSum_apply] at s1
  rw [Finset.sum_eq_zero zero,add_zero,Finset.sum_insert no] at s1
  convert s1 using 2
  apply Finset.sum_congr rfl
  intro x xm
  rw [(mem_simple (sim xm)).2.2,pow_one,Nat.add_comm]

private theorem whole_binary {n b c z : ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ x, x ∈ ({b,c,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2∣n)
    (bc : b ≠ c) (bz : b ≠ z) (cz : c ≠ z) (td : 2∣n) :
    (∑ p ∈ simple n,(p+1).factorization 2) +
      (1+b^n.factorization b).factorization 2 + (1+c^n.factorization c).factorization 2 +
      (1+z^n.factorization z).factorization 2 = n.factorization 2+1 := by
  classical
  have incl (x : ℕ) (xm : x ∈ ({b,c,z} : Finset ℕ)) : x ∈ n.primeFactors := by
    obtain ⟨xp,_,sq⟩ := (sup x).mp xm
    exact Nat.mem_primeFactors.mpr ⟨xp,(dvd_pow_self x (by decide : 2 ≠ 0)).trans sq,perf.2.ne'⟩
  have all : n.primeFactors = (({2,b,c,z} : Finset ℕ) ∪ simple n) := by
    ext p
    constructor
    · intro pm
      by_cases p2 : p=2
      · simp [p2]
      by_cases pr : p ∈ ({b,c,z} : Finset ℕ)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem pr)
      · exact Finset.mem_union_right _ (simple_of_dvd perf.2.ne' sup (Nat.prime_of_mem_primeFactors pm)
          p2 (Nat.dvd_of_mem_primeFactors pm) pr)
    · rintro h
      rcases Finset.mem_union.mp h with p4|ps
      · rcases Finset.mem_insert.mp p4 with rfl|p3
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,td,perf.2.ne'⟩
        · exact incl _ p3
      · exact (mem_simple ps).1
  have dis : Disjoint ({2,b,c,z} : Finset ℕ) (simple n) := Finset.disjoint_left.mpr (by
    intro p h ps
    obtain ⟨pm,p2,one⟩ := mem_simple ps
    rcases Finset.mem_insert.mp h with eq|pr
    · exact p2 eq
    obtain ⟨pp,_,sq⟩ := (sup p).mp pr
    have hi := (pp.pow_dvd_iff_le_factorization perf.2.ne').mp sq
    omega)
  obtain ⟨_,b2,_⟩ := (sup b).mp (by simp)
  obtain ⟨_,c2,_⟩ := (sup c).mp (by simp)
  obtain ⟨_,z2,_⟩ := (sup z).mp (by simp)
  have s1 := congrArg (fun i : ℕ => i.factorization 2) perf.1
  change (∏ p ∈ n.primeFactors,(1+p^n.factorization p)).factorization 2 = _ at s1
  rw [Nat.factorization_prod (fun _ _ => by omega),Finsupp.finsetSum_apply,all,Finset.sum_union dis,
    Nat.factorization_mul (by decide) perf.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_same] at s1
  have hzpow : (1+2^n.factorization 2).factorization 2 = 0 := by
    have hpos := Nat.prime_two.factorization_pos_of_dvd perf.2.ne' td
    have even := dvd_pow_self 2 hpos.ne'
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬2∣1) ((Nat.dvd_add_left even).mp h))
  have sums : (∑ p ∈ simple n,(1+p^n.factorization p).factorization 2) =
      ∑ p ∈ simple n,(p+1).factorization 2 := by
    apply Finset.sum_congr rfl
    intro x xm
    rw [(mem_simple xm).2.2,pow_one,Nat.add_comm]
  simp [Ne.symm b2,Ne.symm c2,Ne.symm z2,bc,bz,cz,hzpow,sums] at s1
  omega

/-- Exact two-adic accounting for the two disjoint exterior forests, the
seed tree, and the selected actual trace. The factor at z is retained. -/
theorem ActualCoefficients.binary_forest_identity {n w z q r b c L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ x, x ∈ ({3967,w,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2∣n)
    (pair : (b=3967 ∧ c=w) ∨ (b=w ∧ c=3967)) (bc : b ≠ c) (bz : b ≠ z) (cz : c ≠ z)
    (zm3 : z%3=2) (hz : z=2^n.factorization 2+1) (qs : q ∈ simple n)
    (qo : q ∉ inside n z) (large : 607<q)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2) :
    n.factorization 2+1 = 23 + A.factorization 2 +
      (1+c^n.factorization c).factorization 2 + (1+z^n.factorization z).factorization 2 +
      (∑ p ∈ inside n z \ seven,(p+1).factorization 2) +
      (∑ p ∈ sideForest n A,(p+1).factorization 2) +
      (∑ p ∈ sideForest n (1+c^n.factorization c),(p+1).factorization 2) := by
  classical
  obtain ⟨perf,ss7,_⟩ := candidate_data cand
  have eqset : ({b,c,z} : Finset ℕ) = {3967,w,z} := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Finset.insert_comm _ _ _
  have sup : ∀ x, x ∈ ({b,c,z} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2∣n := eqset ▸ hS
  have mem (x : ℕ) (xm : x∈({b,c,z} : Finset ℕ)) :
      x ∈ n.primeFactors ∧ 2 ≤ n.factorization x := by
    obtain ⟨xp,_,sq⟩ := (sup x).mp xm
    exact ⟨Nat.mem_primeFactors.mpr ⟨xp,(dvd_pow_self x (by decide : 2≠0)).trans sq,perf.2.ne'⟩,
      (xp.pow_dvd_iff_le_factorization perf.2.ne').mp sq⟩
  obtain ⟨bm,br⟩ := mem b (by simp)
  obtain ⟨cm,cr⟩ := mem c (by simp)
  obtain ⟨zm,zr⟩ := mem z (by simp)
  obtain ⟨zp,z2,_⟩ := (sup z).mp (by simp)
  have bmS : b∈({3967,w,z} : Finset ℕ) := eqset ▸ Finset.mem_insert_self _ _
  obtain ⟨V,v,_,offA⟩ := cert.weight_two_descendant_zero cand hS zm3 hz H qs qo bmS bz
  obtain ⟨T,tr,offC⟩ := cert.unused_row_exterior cand qs bm br cm cr bc.symm zm zr cz
  have vt := tr.set_unique v
  subst T
  let I := inside n z \ seven
  let U := sideForest n A
  let D := sideForest n (1+c^n.factorization c)
  let B := fun p : ℕ => (p+1).factorization 2
  have vi := (path_inside_disjoint qs qo v).2.2
  have va (t : ℕ) (ht : t∈U) : t ∉ V ∧ t ∉ I := by
    obtain ⟨ts,_,p,ps,pa,asc⟩ := forest_member_iff.mp ht
    have hh := offA p ps pa t ts asc
    exact ⟨hh.1,fun hi => hh.2.1 (Finset.mem_sdiff.mp hi).1⟩
  have vd (t : ℕ) (ht : t∈D) : t ∉ V ∧ t ∉ I ∧ t ∉ U := by
    obtain ⟨ts,_,p,ps,pd,asc⟩ := forest_member_iff.mp ht
    have hh := (offC p ps pd).2 t ts asc
    exact ⟨hh.1,fun hi => hh.2.1 (Finset.mem_sdiff.mp hi).1,hh.2.2⟩
  have sepI : Disjoint V I := Finset.disjoint_left.mpr
    (fun {t} tv ti => vi t tv (Finset.mem_sdiff.mp ti).1)
  have sepU : Disjoint (V∪I) U := Finset.disjoint_left.mpr
    (fun {t} h ht => (Finset.mem_union.mp h).elim (va t ht).1 (va t ht).2)
  have sepD : Disjoint (V∪I∪U) D := Finset.disjoint_left.mpr (by
    intro t h ht
    rcases Finset.mem_union.mp h with h|hu
    · exact (Finset.mem_union.mp h).elim (vd t ht).1 (vd t ht).2.1
    · exact (vd t ht).2.2 hu)
  have dis7 : Disjoint V seven := Finset.disjoint_left.mpr (by
    intro t tv t7
    have low := v.lower.2 t tv
    simp [seven] at t7
    omega)
  have cover := cert.forest_cover cand sup hz qs v
  have vcut : V \ seven = V := by
    ext t
    exact ⟨fun ht => (Finset.mem_sdiff.mp ht).1, fun ht => Finset.mem_sdiff.mpr ⟨ht,Finset.disjoint_left.mp dis7 ht⟩⟩
  rw [vcut] at cover
  change simple n \ seven = V∪I∪U∪D at cover
  have charges := Finset.sum_sdiff ss7 (f:=B)
  rw [cover,Finset.sum_union sepD,Finset.sum_union sepU,Finset.sum_union sepI] at charges
  have seven23 : (∑ p ∈ seven, B p)=23 := by decide +kernel
  rw [seven23] at charges
  have four := simple_shift_dvd perf (ss7 (by decide : 3∈seven))
  change 4 ∣ 2*n at four
  obtain ⟨m,hm⟩ := four
  have td : 2∣n := ⟨m,by omega⟩
  have whole := whole_binary perf sup bc bz cz td
  have used := used_binary cert cand qs bm br zp z2 v
  change (∑ p ∈ simple n,B p) + _ + _ + _ = _ at whole
  change _ + (∑ p ∈ V,B p) = _ at used
  change _ = 23 + _ + _ + _ + (∑ p ∈ I,B p) + (∑ p ∈ U,B p) + (∑ p ∈ D,B p)
  omega

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.binary_forest_identity
