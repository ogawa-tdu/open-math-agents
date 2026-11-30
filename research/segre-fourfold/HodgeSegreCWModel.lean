import HodgeCellularCube
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.LocalAtTarget

namespace OMA.SegreSkeleton
open OMA.ProjectorCells OMA.SegreGeometry OMA.S_wp_hodge_conjecture
open Metric Topology Filter Set
noncomputable section

private def chartCoord (n : ℕ) (i : productCellIndices n) :
    (Fin n → ℝ) ≃ₜ V i.val.1.val × V i.val.2.val := by
  obtain ⟨ij,rfl⟩ := i
  exact OMA.CellularDisks.cubeCoordinates _ _

private theorem chartCoord_norm (n : ℕ) (i : productCellIndices n) (x : Fin n → ℝ) :
    ‖chartCoord n i x‖ = ‖x‖ := by
  obtain ⟨ij,rfl⟩ := i
  exact OMA.CellularDisks.cubeCoordinates_norm _ _ _

private def parameters (n : ℕ) (i : productCellIndices n) (x : ↥(closedBall (0 : Fin n → ℝ) 1)) :
    disk i.val.1.val × disk i.val.2.val :=
  let y := chartCoord n i x.val
  have h : ‖y‖ ≤ 1 := (chartCoord_norm n i _).le.trans (mem_closedBall_zero_iff.mp x.property)
  (⟨y.1, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans h)⟩,
   ⟨y.2, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans h)⟩)

private theorem parameters_cont (n : ℕ) (i : productCellIndices n) : Continuous (parameters n i) :=
  let h := (chartCoord n i).continuous.comp
    (continuous_subtype_val (p := fun x : Fin n → ℝ => x ∈ closedBall 0 1))
  (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

private theorem parameters_surj (n : ℕ) (i : productCellIndices n) : Function.Surjective (parameters n i) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := (chartCoord n i).surjective (a.val,b.val)
  have h : ‖x‖ ≤ 1 := by
    rw [← chartCoord_norm n i, hx]
    exact max_le (mem_closedBall_zero_iff.mp a.property) (mem_closedBall_zero_iff.mp b.property)
  exact ⟨⟨x,mem_closedBall_zero_iff.mpr h⟩,Prod.ext (Subtype.ext (congrArg Prod.fst hx))
    (Subtype.ext (congrArg Prod.snd hx))⟩

private theorem parameters_inj (n : ℕ) (i : productCellIndices n) : Function.Injective (parameters n i) := by
  intro x y h
  apply Subtype.ext
  apply (chartCoord n i).injective
  exact congrArg (fun z : disk i.val.1.val × disk i.val.2.val => (z.1.val,z.2.val)) h

private def closedMap (n : ℕ) (i : productCellIndices n) : ↥(closedBall (0 : Fin n → ℝ) 1) → HSpace 8 :=
  productDiskMap i.val ∘ parameters n i

private def cellMap (n : ℕ) (i : productCellIndices n) (x : Fin n → ℝ) : HSpace 8 := by
  classical
  exact if hx : x ∈ closedBall 0 1 then closedMap n i ⟨x,hx⟩ else 0

private theorem cellMap_closed {n : ℕ} (i : productCellIndices n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) : cellMap n i x = closedMap n i ⟨x,hx⟩ := by
  simp [cellMap,hx]

private theorem closed_image (n : ℕ) (i : productCellIndices n) :
    cellMap n i '' closedBall 0 1 = Set.range (productDiskMap i.val) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, (cellMap_closed i hx).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := parameters_surj n i z
    exact ⟨x.val,x.property,(cellMap_closed i x.property).trans (congrArg (productDiskMap i.val) hx)⟩

private theorem open_unique (n : ℕ) (i : productCellIndices n) {x y : Fin n → ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1) (he : cellMap n i x = cellMap n i y) : x = y := by
  let z := parameters n i ⟨x,ball_subset_closedBall hx⟩
  have h : ‖chartCoord n i x‖ < 1 := (chartCoord_norm n i x).trans_lt (mem_ball_zero_iff.mp hx)
  have ha : ‖z.1.val‖ < 1 := (le_max_left _ _).trans_lt h
  have hb : ‖z.2.val‖ < 1 := (le_max_right _ _).trans_lt h
  rw [cellMap_closed i (ball_subset_closedBall hx),cellMap_closed i hy] at he
  have hp := productDiskMap_interior_unique i.val z (parameters n i ⟨y,hy⟩) ha.ne hb.ne he
  exact congrArg Subtype.val (parameters_inj n i hp)

private def partialCell (n : ℕ) (i : productCellIndices n) : PartialEquiv (Fin n → ℝ) (HSpace 8) :=
  Set.InjOn.toPartialEquiv (cellMap n i) (ball 0 1) fun _ hx _ hy =>
    open_unique n i hx (ball_subset_closedBall hy)

private theorem cell_cont (n : ℕ) (i : productCellIndices n) :
    ContinuousOn (cellMap n i) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact ((productDiskMap_continuous _).comp (parameters_cont n i)).congr
    (fun x => (cellMap_closed i x.property).symm)

private theorem cell_inv_cont (n : ℕ) (i : productCellIndices n) :
    ContinuousOn (partialCell n i).symm (partialCell n i).target := by
  let f := closedMap n i
  let P := partialCell n i
  let g := P.target.restrictPreimage f
  have hf : Continuous f := (productDiskMap_continuous _).comp (parameters_cont n i)
  have hg : IsQuotientMap g := by
    apply ((hf.isClosedMap).restrictPreimage _).isQuotientMap hf.restrictPreimage
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,he⟩ : ∃ x ∈ ball 0 1, cellMap n i x = y := hy
    let z : ↥(closedBall (0 : Fin n → ℝ) 1) := ⟨x, ball_subset_closedBall hx⟩
    have hz : f z = y := (cellMap_closed i z.property).symm.trans he
    exact ⟨⟨z,show f z ∈ P.target by rw [hz]; exact ⟨x,hx,he⟩⟩,Subtype.ext hz⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hg.continuous_iff.mpr
  apply (continuous_subtype_val.comp continuous_subtype_val).congr
  intro x
  have hx := x.property
  obtain ⟨a,ha,hea⟩ : ∃ a ∈ ball 0 1, cellMap n i a = f x.val := hx
  have eqx : a = x.val.val := open_unique n i ha x.val.property
    (hea.trans (cellMap_closed i x.val.property).symm)
  subst a
  exact (P.left_inv ha).symm.trans (congrArg P.symm hea)

private theorem interior_index (ij : Fin 3 × Fin 3) (z : disk ij.1.val × disk ij.2.val)
    (ha : ‖z.1.val‖ < 1) (hb : ‖z.2.val‖ < 1) :
    ∃ hx : productDiskMap ij z ∈ segreFourfold, segreCellIndex ⟨_,hx⟩ = ij := by
  obtain ⟨hx,h₁,h₂⟩ := (productDiskMap_range ij _).mp ⟨z,rfl⟩
  refine ⟨hx,?_⟩
  let p := segreCellIndex ⟨productDiskMap ij z,hx⟩
  change p.1.val ≤ ij.1.val at h₁
  change p.2.val ≤ ij.2.val at h₂
  change p = ij
  by_contra hn
  have hs : p.1.val + p.2.val < ij.1.val + ij.2.val := by
    by_contra! h
    exact hn (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  let k := realCellDimension ij - 2
  have hd : realCellDimension ij = k+2 := by dsimp [k,realCellDimension]; omega
  have old : productDiskMap ij z ∈ skeleton k :=
    ⟨hx,show realCellDimension p ≤ k by dsimp only [k,realCellDimension]; omega⟩
  rcases (productDiskMap_boundary_iff ij k hd z).mp old with h | h
  · exact ha.ne h
  · exact hb.ne h

private theorem open_index (n : ℕ) (i : productCellIndices n) {x : Fin n → ℝ} (hx : x ∈ ball 0 1) :
    ∃ hy : cellMap n i x ∈ segreFourfold, segreCellIndex ⟨_,hy⟩ = i.val := by
  rw [cellMap_closed i (ball_subset_closedBall hx)]
  let z := parameters n i ⟨x,ball_subset_closedBall hx⟩
  have h : ‖chartCoord n i x‖ < 1 := (chartCoord_norm n i x).trans_lt (mem_ball_zero_iff.mp hx)
  exact interior_index i.val z ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)

private theorem disjoint_open :
    (univ : Set (Σ n, productCellIndices n)).PairwiseDisjoint
      (fun ni => cellMap ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n,⟨i,hi⟩⟩ _ ⟨m,⟨j,hj⟩⟩ _ hne
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,ex⟩ ⟨w,hw,ew⟩
  obtain ⟨hp,ep⟩ := open_index n ⟨i,hi⟩ hx
  obtain ⟨hq,eq⟩ := open_index m ⟨j,hj⟩ hw
  have hu : (⟨_,hp⟩ : segreFourfold) = ⟨_,hq⟩ := Subtype.ext (ex.trans ew.symm)
  have hij : i = j := ep.symm.trans ((congrArg segreCellIndex hu).trans eq)
  subst j
  subst n
  subst m
  exact hne rfl

private theorem cell_attaches (n : ℕ) (i : productCellIndices n) :
    MapsTo (cellMap n i) (sphere 0 1)
      (⋃ (m < n) (j : productCellIndices m), cellMap m j '' closedBall 0 1) := by
  intro x hx
  have hc : x ∈ closedBall 0 1 := sphere_subset_closedBall hx
  let z := parameters n i ⟨x,hc⟩
  have hm : max ‖z.1.val‖ ‖z.2.val‖ = 1 :=
    (chartCoord_norm n i x).trans (mem_sphere_zero_iff_norm.mp hx)
  have hz : ‖z.1.val‖ = 1 ∨ ‖z.2.val‖ = 1 := by
    rcases le_total ‖z.1.val‖ ‖z.2.val‖ with h | h
    · exact Or.inr ((max_eq_right h).symm.trans hm)
    · exact Or.inl ((max_eq_left h).symm.trans hm)
  have hn : 2 ≤ n := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      have ex : x = 0 := Subsingleton.elim _ _
      have hnorm := mem_sphere_zero_iff_norm.mp hx
      rw [ex,norm_zero] at hnorm
      exact zero_ne_one hnorm
    have he := i.property
    unfold realCellDimension at he
    omega
  have hd : realCellDimension i.val = (n-2)+2 := i.property.trans (by omega)
  have ho := (productDiskMap_boundary_iff i.val (n-2) hd z).mpr hz
  rw [skeleton_disk_cover] at ho
  obtain ⟨⟨j,hj⟩,hp⟩ := Set.mem_iUnion.mp ho
  rw [cellMap_closed i hc]
  exact Set.mem_iUnion.mpr ⟨realCellDimension j,Set.mem_iUnion.mpr ⟨by omega,
    Set.mem_iUnion.mpr ⟨⟨j,rfl⟩,(closed_image _ _).symm ▸ hp⟩⟩⟩

private theorem cells_cover :
    ⋃ (n : ℕ) (j : productCellIndices n), cellMap n j '' closedBall 0 1 = segreFourfold := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n,j,hy⟩
    rw [closed_image] at hy
    exact ((productDiskMap_range j.val y).mp hy).choose
  · intro hy
    let j := segreCellIndex ⟨y,hy⟩
    refine ⟨realCellDimension j,⟨j,rfl⟩,?_⟩
    rw [closed_image]
    exact (productDiskMap_range j y).mpr ⟨hy,le_rfl,le_rfl⟩

private theorem cells_bounded : ∀ᶠ n in Filter.atTop, IsEmpty (productCellIndices n) :=
  Filter.eventually_atTop.mpr ⟨9,fun n hn => ⟨fun ⟨⟨i,j⟩,he⟩ => by
    have h₁ := i.isLt
    have h₂ := j.isLt
    change 2*(i.val+j.val) = n at he
    omega⟩⟩

/-- The actual nine-cell CW structure on the Segre fourfold in the official
projector embedding, using Mathlib's sup-norm characteristic cubes. -/
@[instance_reducible] def segreCW : CWComplex segreFourfold := CWComplex.mkFinite _ productCellIndices partialCell
  cells_bounded (fun _ => inferInstance) (fun _ _ => rfl) cell_cont cell_inv_cont
  disjoint_open cell_attaches cells_cover

theorem segreCW_finite :
    letI := segreCW
    CWComplex.Finite segreFourfold := by
  let _ := segreCW
  exact { eventually_isEmpty_cell := cells_bounded
          finite_cell := fun n => (inferInstance : Finite (productCellIndices n)) }

theorem segreCW_cells (n : ℕ) :
    letI := segreCW
    RelCWComplex.cell segreFourfold n = productCellIndices n := rfl

theorem segreCW_sparse :
    letI := segreCW
    ∀ n : ℕ, ¬ (Nonempty (RelCWComplex.cell segreFourfold n) ∧
      Nonempty (RelCWComplex.cell segreFourfold (n+1))) := by
  change ∀ n, ¬ (Nonempty (productCellIndices n) ∧ Nonempty (productCellIndices (n+1)))
  rintro n ⟨⟨⟨i,hi⟩⟩,⟨⟨j,hj⟩⟩⟩
  unfold realCellDimension at hi hj
  omega

theorem segreCW_closedCell (n : ℕ) (i : productCellIndices n) :
    letI := segreCW
    RelCWComplex.closedCell (C := segreFourfold) n i = Set.range (productDiskMap i.val) :=
  closed_image n i

end
end OMA.SegreSkeleton
