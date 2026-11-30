import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Normed.Group.Constructions
import HodgeProjectiveCW

namespace OMA.FiniteCWProduct
open Topology Set Metric Filter
noncomputable section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (A : Set E) (B : Set F) [CWComplex A] [CWComplex B]

abbrev Cell (d : ℕ) :=
  {p : (Σ r, RelCWComplex.cell A r) × (Σ s, RelCWComplex.cell B s) // p.1.1 + p.2.1 = d}

private def splitCube (r s : ℕ) :
    (Fin (r+s) → ℝ) ≃ᵢ (Fin r → ℝ) × (Fin s → ℝ) :=
  (IsometryEquiv.piCongrLeft' (Y := fun _ => ℝ) finSumFinEquiv.symm).trans
    IsometryEquiv.sumArrowIsometryEquivProdArrow

private def cellCoords {d : ℕ} (p : Cell A B d) :
    (Fin d → ℝ) ≃ᵢ (Fin p.val.1.1 → ℝ) × (Fin p.val.2.1 → ℝ) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := p
  exact splitCube a.1 b.1

private theorem cellCoords_zero {d : ℕ} (p : Cell A B d) : cellCoords A B p 0 = (0,0) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := p
  rfl

private def cellMap (d : ℕ) (p : Cell A B d) : PartialEquiv (Fin d → ℝ) (E × F) :=
  (cellCoords A B p).toEquiv.transPartialEquiv
    ((RelCWComplex.map (C := A) p.val.1.1 p.val.1.2).prod (RelCWComplex.map (C := B) p.val.2.1 p.val.2.2))

private theorem cellMap_source (d : ℕ) (p : Cell A B d) :
    (cellMap A B d p).source = ball 0 1 := by
  change (cellCoords A B p) ⁻¹' (_ ×ˢ _) = _
  rw [RelCWComplex.source_eq,RelCWComplex.source_eq,ball_prod_same]
  simpa only [cellCoords_zero] using (cellCoords A B p).isometry.preimage_ball 0 1

private theorem cellMap_open (d : ℕ) (p : Cell A B d) :
    cellMap A B d p '' ball 0 1 =
      CWComplex.openCell (C := A) p.val.1.1 p.val.1.2 ×ˢ CWComplex.openCell (C := B) p.val.2.1 p.val.2.2 := by
  change (Prod.map _ _ ∘ cellCoords A B p) '' ball 0 1 = _
  rw [Set.image_comp, (cellCoords A B p).image_ball,cellCoords_zero,
    ← ball_prod_same (0 : Fin p.val.1.1 → ℝ) (0 : Fin p.val.2.1 → ℝ),prodMap_image_prod]
  rfl

private theorem cellMap_closed (d : ℕ) (p : Cell A B d) :
    cellMap A B d p '' closedBall 0 1 =
      CWComplex.closedCell (C := A) p.val.1.1 p.val.1.2 ×ˢ CWComplex.closedCell (C := B) p.val.2.1 p.val.2.2 := by
  change (Prod.map _ _ ∘ cellCoords A B p) '' closedBall 0 1 = _
  rw [Set.image_comp, (cellCoords A B p).image_closedBall,cellCoords_zero,
    ← closedBall_prod_same (0 : Fin p.val.1.1 → ℝ) (0 : Fin p.val.2.1 → ℝ),prodMap_image_prod]
  rfl

private theorem cellMap_continuous (d : ℕ) (p : Cell A B d) :
    ContinuousOn (cellMap A B d p) (closedBall 0 1) := by
  apply ContinuousOn.comp ((RelCWComplex.continuousOn p.val.1.1 p.val.1.2).prodMap
    (RelCWComplex.continuousOn p.val.2.1 p.val.2.2)) (cellCoords A B p).continuous.continuousOn
  rw [closedBall_prod_same]
  exact fun x hx => by simpa only [cellCoords_zero] using (cellCoords A B p).isometry.mapsTo_closedBall 0 1 hx

private theorem cellMap_continuous_symm (d : ℕ) (p : Cell A B d) :
    ContinuousOn (cellMap A B d p).symm (cellMap A B d p).target :=
  (cellCoords A B p).symm.continuous.comp_continuousOn
    ((RelCWComplex.continuousOn_symm p.val.1.1 p.val.1.2).prodMap
      (RelCWComplex.continuousOn_symm p.val.2.1 p.val.2.2))

private theorem unique_factor {U : Type} [TopologicalSpace U] {C : Set U} [CWComplex C]
    {i j : Σ n, RelCWComplex.cell C n} {x : U}
    (hi : x ∈ CWComplex.openCell i.1 i.2) (hj : x ∈ CWComplex.openCell j.1 j.2) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp ((CWComplex.pairwiseDisjoint (C := C)) (mem_univ _) (mem_univ _) h) hi hj

private theorem disjoint_cells :
    (univ : Set (Σ d, Cell A B d)).PairwiseDisjoint (fun z => cellMap A B z.1 z.2 '' ball 0 1) := by
  rintro ⟨_,⟨⟨a,b⟩,rfl⟩⟩ _ ⟨_,⟨⟨a',b'⟩,rfl⟩⟩ _ hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  dsimp only at hx hy
  rw [cellMap_open] at hx hy
  obtain rfl := unique_factor (i := a) (j := a') hx.1 hy.1
  obtain rfl := unique_factor (i := b) (j := b') hx.2 hy.2
  exact hne rfl

private theorem lower_cell {U : Type} [TopologicalSpace U] {C : Set U} [CWComplex C]
    {n : ℕ} (i : RelCWComplex.cell C n) {z : Fin n → ℝ} (hz : z ∈ sphere 0 1) :
    ∃ j : Σ m, RelCWComplex.cell C m, j.1 < n ∧ RelCWComplex.map n i z ∈ CWComplex.closedCell j.1 j.2 := by
  obtain ⟨I,hI⟩ := CWComplex.mapsTo n i
  obtain ⟨m,hm,j,_,hj⟩ := by simpa only [mem_iUnion] using hI hz
  exact ⟨⟨m,j⟩,hm,hj⟩

private theorem attaches (d : ℕ) (p : Cell A B d) :
    MapsTo (cellMap A B d p) (sphere 0 1)
      (⋃ (m < d) (q : Cell A B m), cellMap A B m q '' closedBall 0 1) := by
  intro x hx
  let y := cellCoords A B p x
  have hnorm : max ‖y.1‖ ‖y.2‖ = 1 := by
    change ‖cellCoords A B p x‖ = 1
    have he : cellCoords A B p 0 = 0 := cellCoords_zero A B p
    simpa [dist_zero_right,he] using
      ((cellCoords A B p).isometry.dist_eq x 0).trans (mem_sphere.mp hx)
  have ha : RelCWComplex.map p.val.1.1 p.val.1.2 y.1 ∈ CWComplex.closedCell p.val.1.1 p.val.1.2 :=
    ⟨_,mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hnorm.le),rfl⟩
  have hb : RelCWComplex.map p.val.2.1 p.val.2.2 y.2 ∈ CWComplex.closedCell p.val.2.1 p.val.2.2 :=
    ⟨_,mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hnorm.le),rfl⟩
  rw [mem_iUnion]
  rcases le_total ‖y.2‖ ‖y.1‖ with h | h
  · obtain ⟨a,lt,mem⟩ := lower_cell p.val.1.2 (mem_sphere_zero_iff_norm.mpr ((max_eq_left h).symm.trans hnorm))
    let q : Cell A B (a.1 + p.val.2.1) := ⟨(a,p.val.2),rfl⟩
    refine ⟨_,mem_iUnion.mpr ⟨lt_of_lt_of_eq (Nat.add_lt_add_right lt _) p.property,
      mem_iUnion.mpr ⟨q,?_⟩⟩⟩
    rw [cellMap_closed]
    exact ⟨mem,hb⟩
  · obtain ⟨b,lt,mem⟩ := lower_cell p.val.2.2 (mem_sphere_zero_iff_norm.mpr ((max_eq_right h).symm.trans hnorm))
    let q : Cell A B (p.val.1.1 + b.1) := ⟨(p.val.1,b),rfl⟩
    refine ⟨_,mem_iUnion.mpr ⟨lt_of_lt_of_eq (Nat.add_lt_add_left lt _) p.property,
      mem_iUnion.mpr ⟨q,?_⟩⟩⟩
    rw [cellMap_closed]
    exact ⟨ha,mem⟩

private theorem cells_cover :
    ⋃ (d : ℕ) (p : Cell A B d), cellMap A B d p '' closedBall 0 1 = A ×ˢ B := by
  ext x
  simp only [mem_iUnion,cellMap_closed,mem_prod]
  constructor
  · rintro ⟨_,p,h,g⟩
    exact ⟨CWComplex.closedCell_subset_complex _ _ h,CWComplex.closedCell_subset_complex _ _ g⟩
  · rintro ⟨h,g⟩
    rw [← CWComplex.union (C := A)] at h
    rw [← CWComplex.union (C := B)] at g
    obtain ⟨r,i,hi⟩ := by simpa only [mem_iUnion] using h
    obtain ⟨s,j,hj⟩ := by simpa only [mem_iUnion] using g
    exact ⟨r+s,⟨(⟨r,i⟩,⟨s,j⟩),rfl⟩,hi,hj⟩

variable [CWComplex.Finite A] [CWComplex.Finite B]

private theorem cells_bounded : ∀ᶠ d in atTop, IsEmpty (Cell A B d) := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((inferInstance : CWComplex.Finite A).eventually_isEmpty_cell)
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((inferInstance : CWComplex.Finite B).eventually_isEmpty_cell)
  refine eventually_atTop.mpr ⟨r+s,fun d hd => ⟨fun ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,e⟩ => ?_⟩⟩
  change a + b = d at e
  by_cases h : r ≤ a
  · exact (hr _ h).false i
  · exact (hs _ (by omega)).false j

/-- The product CW structure of two finite CW complexes in their given ambient spaces. -/
@[instance_reducible] def productCW : CWComplex (A ×ˢ B) := by
  let _ := RelCWComplex.finite_cells_of_finite (C := A)
  let _ := RelCWComplex.finite_cells_of_finite (C := B)
  exact CWComplex.mkFinite _ (Cell A B) (cellMap A B) (cells_bounded A B) (fun _ => inferInstance)
    (cellMap_source A B) (cellMap_continuous A B) (cellMap_continuous_symm A B)
    (disjoint_cells A B) (attaches A B) (cells_cover A B)

theorem productCW_finite :
    letI := productCW A B
    CWComplex.Finite (A ×ˢ B) := by
  let _ := productCW A B
  let _ := RelCWComplex.finite_cells_of_finite (C := A)
  let _ := RelCWComplex.finite_cells_of_finite (C := B)
  exact { eventually_isEmpty_cell := cells_bounded A B
          finite_cell d := (inferInstance : Finite (Cell A B d)) }

theorem product_closedCell (d : ℕ) (p : Cell A B d) :
    letI := productCW A B
    CWComplex.closedCell (C := A ×ˢ B) d p = CWComplex.closedCell p.val.1.1 p.val.1.2 ×ˢ
      CWComplex.closedCell p.val.2.1 p.val.2.2 := cellMap_closed A B d p

end
end OMA.FiniteCWProduct

namespace OMA.ProjectiveProduct
open OMA.ProjectorCells OMA.ProjectiveCW OMA.S_wp_hodge_conjecture Topology
noncomputable section

abbrev space (m n : ℕ) := (points m ×ˢ points n : Set (HSpace m × HSpace n))

/-- A CW structure on the embedded product of projective spaces. -/
@[instance_reducible] def projectiveProductCW (m n : ℕ) : CWComplex (space m n) := by
  let _ := projectiveCW m
  let _ := projectiveCW n
  let _ := projectiveCW_finite m
  let _ := projectiveCW_finite n
  exact OMA.FiniteCWProduct.productCW (points m) (points n)

theorem projectiveProductCW_finite (m n : ℕ) :
    letI := projectiveProductCW m n
    CWComplex.Finite (space m n) := by
  let _ := projectiveCW m
  let _ := projectiveCW n
  let _ := projectiveCW_finite m
  let _ := projectiveCW_finite n
  exact OMA.FiniteCWProduct.productCW_finite (points m) (points n)

/-- Homogeneous lifts of a point on the real 2k-skeleton are supported in a
pair of coordinate flags whose complex dimensions add up to at most k. -/
theorem skeleton_coordinates (m n k : ℕ) {x : HSpace m × HSpace n} :
    letI := projectiveProductCW m n
    x ∈ (CWComplex.skeleton (space m n) ((2*k : ℕ) : ℕ∞) : Set _) →
      ∃ (i : Fin (m+1)) (j : Fin (n+1)), i.val + j.val ≤ k ∧
        (∃ u : Fin (m+1) → ℂ, u ≠ 0 ∧ projPt u = x.1 ∧ ∀ a, i < a → u a = 0) ∧
        (∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = x.2 ∧ ∀ b, j < b → v b = 0) := by
  let _ := projectiveCW m
  let _ := projectiveCW n
  let _ := projectiveCW_finite m
  let _ := projectiveCW_finite n
  let _ := projectiveProductCW m n
  intro hx
  obtain ⟨r,hr,p,ho⟩ := (CWComplex.mem_skeletonLT_iff (C := space m n)).mp hx
  have hp := RelCWComplex.openCell_subset_closedCell (C := space m n) r p ho
  let q : OMA.FiniteCWProduct.Cell (points m) (points n) r := p
  rw [show RelCWComplex.closedCell (C := space m n) r p = _ from
    OMA.FiniteCWProduct.product_closedCell (points m) (points n) r q] at hp
  let i : cellIndices m q.val.1.1 := q.val.1.2
  let j : cellIndices n q.val.2.1 := q.val.2.2
  have hr' : (r : ℕ∞) < ((2*k+1 : ℕ) : ℕ∞) := by simpa using hr
  have hnat : r < 2*k+1 := by exact_mod_cast hr'
  have hi := i.property
  have hj := j.property
  have hsum := q.property
  exact ⟨i.val,j.val,by omega, closedCell_coordinates m _ i hp.1,closedCell_coordinates n _ j hp.2⟩

end
end OMA.ProjectiveProduct
