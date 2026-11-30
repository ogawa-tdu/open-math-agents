import HodgeSegreCWModel

namespace OMA.SegreSkeleton

open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.ProjectorCells
open Topology

/-- Sum of the row and column indices in the homogeneous Segre coordinates. -/
def coordinateWeight (t : Fin 9) : ℕ := t.val / 3 + t.val % 3

private theorem weight_entry : ∀ i j : Fin 3,
    coordinateWeight (entry i j) = i.val + j.val := by decide

private theorem entries_cover : ∀ t : Fin 9, ∃ i j : Fin 3, entry i j = t := by decide

/-- The rank-one projective locus whose entries of weight greater than k vanish. -/
def flagSupport (k : ℕ) : Set (HSpace 8) :=
  segreCarrier (Finset.univ.filter fun t => coordinateWeight t ≤ k)

theorem flagSupport_subset (k : ℕ) : flagSupport k ⊆ segreFourfold := segreCarrier_subset _

private theorem last_nonzero {u : Fin 3 → ℂ} (hu : ∃ i, u i ≠ 0) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → j ≤ i := by
  classical
  let S := Finset.univ.filter fun i => u i ≠ 0
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using hu
  exact ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2,
    fun j hj => Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

/-- At the last nonzero row and column of an outer product, the antidiagonal
sum has just one nonzero summand. The first k+1 such sums give the required
hyperplanes on the truncated locus. -/
theorem flagSupport_smallSupport (k : ℕ) : SmallSupport 8 k (flagSupport k) := by
  classical
  let L (d : Fin (k+1)) (t : Fin 9) : ℂ := if coordinateWeight t = d.val then 1 else 0
  refine ⟨segreCarrier_projAlg _, L, ?_⟩
  intro z hz hzS
  obtain ⟨w, hw, he, hm, ht⟩ := hzS
  obtain ⟨r, hr⟩ := OMA.HodgeFourCycles.scalar_multiple_of_projPt_eq hw he.symm
  have hr0 : r ≠ 0 := by rintro rfl; simp_all
  obtain ⟨u,v, huv⟩ := (minors_iff_outer_product w hw).mp hm
  obtain ⟨t,ht0⟩ : ∃ t, w t ≠ 0 := by by_contra! h; exact hw (funext h)
  obtain ⟨i₀,j₀,rfl⟩ := entries_cover t
  rw [huv] at ht0
  obtain ⟨i,hi,hub⟩ := last_nonzero ⟨i₀,left_ne_zero_of_mul ht0⟩
  obtain ⟨j,hj,hvb⟩ := last_nonzero ⟨j₀,right_ne_zero_of_mul ht0⟩
  have hn : w (entry i j) ≠ 0 := (huv i j).symm ▸ mul_ne_zero hi hj
  have hk : i.val + j.val ≤ k := by
    by_contra h
    exact hn (ht _ (by simpa [weight_entry] using h))
  let d : Fin (k+1) := ⟨i.val + j.val, by omega⟩
  refine ⟨d, ?_⟩
  rw [Finset.sum_eq_single (entry i j)]
  · simpa [L,d,weight_entry,hr] using mul_ne_zero hr0 hn
  · intro s _ hs
    obtain ⟨a,b,rfl⟩ := entries_cover s
    by_cases hd : a.val + b.val = i.val + j.val
    · have hzero : w (entry a b) = 0 := by
        rw [huv]
        by_contra h
        have ha : a.val ≤ i.val := hub a (left_ne_zero_of_mul h)
        have hb : b.val ≤ j.val := hvb b (right_ne_zero_of_mul h)
        exact hs (congrArg₂ entry (Fin.ext (by omega)) (Fin.ext (by omega)))
      simp [hr, hzero]
    · simp [L,d,weight_entry,hd]
  · simp

private theorem append_zero {n : ℕ} (u : Fin (n+1) → ℂ) (hu : u ≠ 0) :
    projPt (Fin.snoc u 0) =
      (hyperplaneHomeomorph n (⟨projPt u,u,hu,rfl⟩ : points n)).val := by
  funext ij
  obtain ⟨i,j⟩ := ij
  change _ = Fin.lastCases (motive := fun _ => ℂ) 0
    (fun a => Fin.lastCases (motive := fun _ => ℂ) 0 (fun b => projPt u (a,b)) j) i
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [projPt, Fin.sum_univ_castSucc]

private theorem snoc_ne_zero {n : ℕ} {u : Fin n → ℂ} (hu : u ≠ 0) :
    (Fin.snoc u 0 : Fin (n+1) → ℂ) ≠ 0 := by
  intro h
  apply hu
  funext i
  simpa using congrFun h i.castSucc

private theorem flag_coordinates (i : Fin 3) (x : points i.val) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ projPt u = (flagMap i x).val ∧ ∀ a, i < a → u a = 0 := by
  fin_cases i
  · obtain ⟨u,hu,he⟩ := x.property
    have h₁ := append_zero u hu
    have h₂ := append_zero (Fin.snoc u 0) (snoc_ne_zero hu)
    refine ⟨Fin.snoc (Fin.snoc u 0) 0, snoc_ne_zero (snoc_ne_zero hu), ?_, ?_⟩
    · rw [h₂]
      apply congrArg (fun p : points 1 => (hyperplaneHomeomorph 1 p).val)
      exact Subtype.ext (h₁.trans (congrArg (fun p : points 0 => (hyperplaneHomeomorph 0 p).val)
        (Subtype.ext he)))
    · intro a ha
      fin_cases a <;> first | rfl | contradiction
  · obtain ⟨u,hu,he⟩ := x.property
    refine ⟨Fin.snoc u 0, snoc_ne_zero hu, (append_zero u hu).trans ?_, ?_⟩
    · exact congrArg (fun p : points 1 => (hyperplaneHomeomorph 1 p).val) (Subtype.ext he)
    · intro a ha
      fin_cases a <;> first | rfl | contradiction
  · obtain ⟨u,hu,he⟩ := x.property
    exact ⟨u,hu,he,fun a h => False.elim ((not_lt_of_ge (Fin.le_last a)) h)⟩

private theorem disk_in_support (k : ℕ) (ij : Fin 3 × Fin 3)
    (hd : ij.1.val + ij.2.val ≤ k) : Set.range (productDiskMap ij) ⊆ flagSupport k := by
  rintro _ ⟨⟨s,t⟩,rfl⟩
  obtain ⟨u,hu,eu,zu⟩ := flag_coordinates ij.1 (characteristic _ s)
  obtain ⟨v,hv,ev,zv⟩ := flag_coordinates ij.2 (characteristic _ t)
  refine ⟨segreVector u v, segreVector_ne_zero hu hv, ?_,
    (minors_iff_outer_product _ (segreVector_ne_zero hu hv)).mpr ⟨u,v,segreVector_entry u v⟩, ?_⟩
  · rw [projPt_segreVector,eu,ev]
    rfl
  · intro e he
    obtain ⟨a,b,rfl⟩ := entries_cover e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,weight_entry,not_le] at he
    rw [segreVector_entry]
    by_cases ha : ij.1 < a
    · rw [zu a ha,zero_mul]
    · have hb : ij.2 < b := by
        change ¬ ij.1.val < a.val at ha
        change ij.2.val < b.val
        omega
      rw [zv b hb,mul_zero]

theorem skeleton_subset_flagSupport (k : ℕ) :
    letI := segreCW
    (CWComplex.skeleton segreFourfold ((2*k : ℕ) : ℕ∞) : Set (HSpace 8)) ⊆ flagSupport k := by
  let _ := segreCW
  intro x hx
  obtain ⟨m,hm,i,hx⟩ := (CWComplex.mem_skeletonLT_iff (C := segreFourfold)).mp hx
  have hc := RelCWComplex.openCell_subset_closedCell (C := segreFourfold) m i hx
  rw [segreCW_closedCell] at hc
  have hdeg : ((m : ℕ∞) < ((2*k+1 : ℕ) : ℕ∞)) := by simpa using hm
  have hnat : m < 2*k+1 := by exact_mod_cast hdeg
  have hcell : 2*(i.val.1.val+i.val.2.val) = m := i.property
  exact disk_in_support k i.val (by omega) hc

end OMA.SegreSkeleton
