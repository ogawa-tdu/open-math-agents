import HodgeFermatPlaneClasses
import HodgeProjectiveCW
import HodgeSegreAllDegrees
import HodgeSkeletalSupport

/-! # The standard projective plane as a normalized generator in projective five-space -/

namespace OMA.ProjectiveDegreeFour

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreQuadratic
open OMA.FermatFourfold OMA.ProjectorCells OMA.ProjectiveCW OMA.SegreAllDegrees
open Topology CategoryTheory
noncomputable section

def padVector (u : Fin 3 → ℂ) (i : Fin 6) : ℂ :=
  if h : i.val < 3 then u ⟨i.val,h⟩ else 0

def padMatrix (x : HSpace 2) : HSpace 5 := fun ij =>
  if hi : ij.1.val < 3 then
    if hj : ij.2.val < 3 then x (⟨ij.1.val,hi⟩,⟨ij.2.val,hj⟩) else 0
  else 0

def cutMatrix (x : HSpace 5) : HSpace 2 := fun ij =>
  x (ij.1.castLE (by decide),ij.2.castLE (by decide))

theorem cut_pad (x : HSpace 2) : cutMatrix (padMatrix x) = x := by
  funext ⟨i,j⟩
  simp [cutMatrix, padMatrix]

theorem pad_projPt (u : Fin 3 → ℂ) : padMatrix (projPt u) = projPt (padVector u) := by
  have hd : (∑ j, padVector u j * star (padVector u j)) = ∑ j, u j * star (u j) := by
    simp [Fin.sum_univ_succ, padVector]
  funext ⟨i,j⟩
  unfold projPt
  rw [hd]
  simp only [padMatrix, padVector]
  split <;> split <;> simp_all

theorem padVector_ne_zero {u : Fin 3 → ℂ} (hu : u ≠ 0) : padVector u ≠ 0 := by
  intro hz
  apply hu
  funext i
  simpa [padVector] using congrFun hz (i.castLE (by decide))

def standardInclusion : C(projectorPlane, points 5) where
  toFun x := ⟨padMatrix x.val, by
    obtain ⟨u,hu,he⟩ := x.property
    exact ⟨_, padVector_ne_zero hu, (pad_projPt u).symm.trans (congrArg padMatrix he)⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro ⟨i,j⟩
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;>
      simp [padMatrix,hi,hj] <;> (first | exact continuous_const | exact (continuous_apply _).comp continuous_subtype_val)

theorem standardInclusion_projPt (u : Fin 3 → ℂ) (hu : u ≠ 0) :
    (standardInclusion ⟨projPt u,u,hu,rfl⟩).val = projPt (padVector u) := pad_projPt u

private def fourSkeleton : Set (HSpace 5) :=
  letI := projectiveCW 5
  (CWComplex.skeleton (points 5) (4 : ℕ∞) : Set _)

private theorem skeleton_vectors {x : HSpace 5} (hx : x ∈ fourSkeleton) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ padMatrix (projPt u) = x := by
  let _ := projectiveCW 5
  obtain ⟨r,hr,p,hp⟩ := (CWComplex.mem_skeletonLT_iff (C := points 5)).mp hx
  let i : cellIndices 5 r := p
  have hr' : (r : ℕ∞) < ((4+1 : ℕ) : ℕ∞) := hr
  have hr'' : r < 5 := by exact_mod_cast hr'
  obtain ⟨w,hw,he,hzero⟩ := (closedCell_iff 5 r i x).mp
    (RelCWComplex.openCell_subset_closedCell (C := points 5) r p hp)
  let u (j : Fin 3) := w (j.castLE (by decide) : Fin 6)
  have hpad : padVector u = w := by
    funext j
    by_cases hj : j.val < 3
    · simp [padVector,hj,u]
    · have hn := i.property
      have hlt : i.val < j := by change i.val.val < j.val; omega
      simp [padVector,hj,hzero j hlt]
  have hu : u ≠ 0 := by
    intro hz
    apply hw
    rw [← hpad,hz]
    funext j
    simp [padVector]
  exact ⟨u,hu,(pad_projPt u).trans ((congrArg projPt hpad).trans he)⟩

private def restriction : C(fourSkeleton, projectorPlane) where
  toFun x := ⟨cutMatrix x.val, by
    obtain ⟨u,hu,he⟩ := skeleton_vectors x.property
    exact ⟨u,hu,(cut_pad _).symm.trans (congrArg cutMatrix he)⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val

private theorem skeleton_subset : fourSkeleton ⊆ points 5 := by
  let _ := projectiveCW 5
  exact (CWComplex.skeleton (points 5) (4 : ℕ∞)).subset_complex

private theorem skeleton_factor :
    standardInclusion.comp restriction = ContinuousMap.inclusion skeleton_subset := by
  ext t : 1
  obtain ⟨u,hu,e⟩ := skeleton_vectors t.property
  apply Subtype.ext
  change padMatrix (cutMatrix t.val) = t.val
  rw [← e,cut_pad]

/-- The coordinate plane carries the whole fourth integral homology of projective five-space. -/
theorem standardInclusion_integral_surjective : Function.Surjective
    (HomologicalComplex.homologyMap (SkeletalSupport.chainMapZ standardInclusion) 4) := by
  let _ := projectiveCW 5
  intro x
  obtain ⟨y,hy⟩ := (Hatcher.ClassicalCW.skeletonToSpaceHomologyStability (points 5) 4 4).1 le_rfl x
  refine ⟨HomologicalComplex.homologyMap (SkeletalSupport.chainMapZ restriction) 4 y,?_⟩
  let F := ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj IntegralSingular.Zcoeff) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) 4
  change F.map (TopCat.ofHom standardInclusion) (F.map (TopCat.ofHom restriction) y) = x
  refine (ConcreteCategory.congr_hom (F.map_comp (TopCat.ofHom restriction)
    (TopCat.ofHom standardInclusion)) y).symm.trans ?_
  change F.map (TopCat.ofHom (standardInclusion.comp restriction)) y = x
  rw [skeleton_factor]
  exact hy

/-- The four-skeleton supports representatives for fourth homology, and its points
factor through the standard coordinate inclusion. -/
theorem standardInclusion_surjective : Function.Surjective (moveFourHomology standardInclusion) := by
  let _ := projectiveCW 5
  intro x
  obtain ⟨c,rfl⟩ := (fourBoundaries (points 5)).mkQ_surjective x
  have h := SkeletalSupport.skeleton_support (points 5) 4 c.val c.property.1 c.property.2
  obtain ⟨y,hy⟩ := (mem_supportedRepresentatives_iff_class_in_range skeleton_subset c).mp h
  refine ⟨moveFourHomology restriction y, ?_⟩
  rw [moveFourHomology_comp]
  rw [skeleton_factor]
  exact (moveFourHomology_inclusion skeleton_subset y).trans hy

private def cellsFour := cellIndices 5 4

private def cellCoordinateEquiv : (cellsFour →₀ ℚ) ≃ₗ[ℚ] FourHomology (points 5) := by
  letI := projectiveCW 5
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (points 5) n) ∧
      Nonempty (RelCWComplex.cell (points 5) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 5 n from i).property
    have hj := (show cellIndices 5 (n+1) from j).property
    omega
  let ei : (cellsFour →₀ ℤ) ≃+ ZHomology (points 5) 4 := by
    apply Classical.choice
    obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (points 5) sparse 4
    exact ⟨e.addCommGroupIsoToAddEquiv.trans (standardIntegralEquiv (points 5) 4).symm⟩
  exact (rationalBasisOfIntegral _ 4 ei).trans (SegreAllDegrees.supportedHomologyEquiv (points 5) 4).symm

def standardClass : FourHomology (points 5) :=
  moveFourHomology standardInclusion (fourCycleClass projectorPlane namedPlaneCycle)

theorem standardClass_generates (x : FourHomology (points 5)) : ∃ t : ℚ, x = t • standardClass := by
  obtain ⟨y,rfl⟩ := standardInclusion_surjective x
  obtain ⟨t,ht⟩ := standardPlaneCycle_generates y
  exact ⟨t, by rw [ht,map_smul]; rfl⟩

theorem standardClass_ne_zero : standardClass ≠ 0 := by
  intro h
  let i : cellsFour := ⟨2,rfl⟩
  let v : cellsFour →₀ ℚ := Finsupp.single i 1
  obtain ⟨t,ht⟩ := standardClass_generates (cellCoordinateEquiv v)
  have hz := cellCoordinateEquiv.injective (show cellCoordinateEquiv v = cellCoordinateEquiv 0 by simpa [h] using ht)
  have impossible := DFunLike.congr_fun hz i
  simp [v] at impossible

/-- Fourth homology in the orientation determined by the normalized projective plane. -/
def ambientDegreeEquiv : FourHomology (points 5) ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ standardClass) (by
    constructor
    · intro a b h
      apply sub_eq_zero.mp
      exact (smul_eq_zero.mp (show (a-b) • standardClass = 0 by
        rw [sub_smul,sub_eq_zero]; exact h)).resolve_right standardClass_ne_zero
    · intro x
      obtain ⟨t,ht⟩ := standardClass_generates x
      exact ⟨t,ht.symm⟩)).symm

def ambientDegree : FourHomology (points 5) →ₗ[ℚ] ℚ := ambientDegreeEquiv.toLinearMap

theorem ambientDegree_standard : ambientDegree
    (moveFourHomology standardInclusion (fourCycleClass projectorPlane namedPlaneCycle)) = 1 := by
  change ambientDegreeEquiv standardClass = 1
  apply ambientDegreeEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change standardClass = (1 : ℚ) • standardClass
  rw [one_smul]

end
end OMA.ProjectiveDegreeFour
