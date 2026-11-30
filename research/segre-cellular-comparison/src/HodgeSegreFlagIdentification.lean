import HodgeSegreGeneralCase

namespace OMA.RectangularSegre

open OMA.S_wp_hodge_conjecture OMA.ProjectorCells OMA.ProjectiveCW OMA.ProjectiveProduct Topology

private theorem flags_mem_skeleton {m n k : ℕ} (i : Fin (m+1)) (j : Fin (n+1))
    (hk : i.val+j.val ≤ k) (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (zu : ∀ a, i < a → u a = 0) (zv : ∀ b, j < b → v b = 0) :
    letI := projectiveProductCW m n
    (projPt u,projPt v) ∈ (CWComplex.skeleton (space m n) ((2*k : ℕ) : ℕ∞) : Set _) := by
  let _ := projectiveCW m
  let _ := projectiveCW n
  let _ := projectiveCW_finite m
  let _ := projectiveCW_finite n
  let _ := projectiveProductCW m n
  let I : cellIndices m (2*i.val) := ⟨i,rfl⟩
  let J : cellIndices n (2*j.val) := ⟨j,rfl⟩
  let r := 2*i.val+2*j.val
  let p : OMA.FiniteCWProduct.Cell (points m) (points n) r :=
    ⟨(⟨2*i.val,I⟩,⟨2*j.val,J⟩),rfl⟩
  have hin : (projPt u,projPt v) ∈ RelCWComplex.closedCell (C := space m n) r p := by
    rw [show RelCWComplex.closedCell (C := space m n) r p = _ from
      OMA.FiniteCWProduct.product_closedCell (points m) (points n) r p]
    exact ⟨(closedCell_iff m _ I _).mpr ⟨u,hu,rfl,zu⟩,
      (closedCell_iff n _ J _).mpr ⟨v,hv,rfl,zv⟩⟩
  have hsk : (projPt u,projPt v) ∈ (CWComplex.skeleton (space m n) (r : ℕ∞) : Set _) :=
    RelCWComplex.closedCell_subset_skeletonLT (C := space m n) r p hin
  have hr : r ≤ 2*k := by dsimp [r]; omega
  exact CWComplex.skeleton_mono (C := space m n) (Nat.cast_le.mpr hr) hsk

/-- The homogeneous equations cutting off the entries above weight k define
precisely the image of the standard real 2k-dimensional product skeleton. -/
theorem tensor_skeleton_eq_flagSupport (m n k : ℕ) :
    letI := projectiveProductCW m n
    tensor '' (CWComplex.skeleton (space m n) ((2*k : ℕ) : ℕ∞) : Set _) = flagSupport m n k := by
  let _ := projectiveProductCW m n
  apply Set.Subset.antisymm
  · exact Set.image_subset_iff.mpr (product_skeleton_mapsTo_flagSupport m n k)
  · intro x hx
    obtain ⟨i,j,u,v,hk,hu,hv,he,zu,zv⟩ := flagSupport_coordinates x hx
    exact ⟨(projPt u,projPt v),flags_mem_skeleton i j hk u v hu hv zu zv,
      (projPt_segreVector u v).symm.trans he⟩

/-- In the given projective embedding the real 2k-skeleton itself is
the algebraic support cut out by the Segre minors and the weight cutoff. -/
theorem embedded_skeleton_eq_flagSupport (m n k : ℕ) :
    letI := embeddedCW m n
    (CWComplex.skeleton (carrier m n) ((2*k : ℕ) : ℕ∞) : Set _) = flagSupport m n k :=
  (embedded_skeleton_image m n (2*k)).trans (tensor_skeleton_eq_flagSupport m n k)

private theorem product_skeleton_even (m n d : ℕ) :
    letI := projectiveProductCW m n
    (CWComplex.skeleton (space m n) (d : ℕ∞) : Set (HSpace m × HSpace n)) =
      (CWComplex.skeleton (space m n) ((2*(d/2) : ℕ) : ℕ∞) : Set (HSpace m × HSpace n)) := by
  let _ := projectiveCW m
  let _ := projectiveCW n
  let _ := projectiveProductCW m n
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨r,hr,p,hp⟩ := (CWComplex.mem_skeletonLT_iff (C := space m n)).mp hx
    let q : OMA.FiniteCWProduct.Cell (points m) (points n) r := p
    let i : cellIndices m q.val.1.1 := q.val.1.2
    let j : cellIndices n q.val.2.1 := q.val.2.2
    have hd : (r : ℕ∞) < ((d+1 : ℕ) : ℕ∞) := by simpa using hr
    have hn : r < d+1 := by exact_mod_cast hd
    have hle : r ≤ 2*(d/2) := by
      have hi := i.property
      have hj := j.property
      have hsum := q.property
      omega
    exact CWComplex.skeleton_mono (C := space m n) (Nat.cast_le.mpr hle)
      (CWComplex.openCell_subset_skeleton (C := space m n) r p hp)
  · exact CWComplex.skeleton_mono (C := space m n) (Nat.cast_le.mpr (show 2*(d/2) ≤ d by omega))

/-- Odd-dimensional skeleta coincide with the preceding even-dimensional
skeleton, so the coordinate equations describe every real skeleton. -/
theorem embedded_skeleton_eq_flagSupport_half (m n d : ℕ) :
    letI := embeddedCW m n
    (CWComplex.skeleton (carrier m n) (d : ℕ∞) : Set _) = flagSupport m n (d/2) :=
  (embedded_skeleton_image m n d).trans
    ((congrArg (fun S => tensor (m := m) (n := n) '' S) (product_skeleton_even m n d)).trans
      (tensor_skeleton_eq_flagSupport m n (d/2)))

/-- Above the complex dimension of the product every coordinate is allowed. -/
theorem flagSupport_eq_carrier_of_le {m n k : ℕ} (h : m+n ≤ k) :
    flagSupport m n k = carrier m n := by
  apply Set.Subset.antisymm (flagSupport_subset m n k)
  rintro x ⟨z,hz,he,hm,_⟩
  refine ⟨z,hz,he,hm,?_⟩
  intro t ht
  obtain ⟨i,j,rfl⟩ := entries_cover (m := m) (n := n) t
  have hi := i.isLt
  have hj := j.isLt
  exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [weight_entry]; omega⟩)).elim

end OMA.RectangularSegre
