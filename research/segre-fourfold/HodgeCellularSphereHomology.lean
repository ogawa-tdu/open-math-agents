import HodgeCellularBoundarySphere
import HodgeCircleHomology
import Mathlib.Topology.Category.TopCat.Sphere

namespace OMA.CellularDisks
open CategoryTheory OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison OMA.SegreSkeleton
open OMA.ProjectorCells
noncomputable section

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {A : Set T} {B : Set U}

private def moveThreeCycles (f : C(A,B)) : cyclesThree A →ₗ[ℚ] cyclesThree B :=
  ((moveChain f 3).comp (cyclesThree A).subtype).codRestrict _ fun c => by
    refine ⟨chainIn_moveChain f c.val c.property.1,?_⟩
    change boundary 2 (moveChain f 3 c.val) = 0
    rw [← moveChain_boundary f c.val c.property.1,show boundary 2 c.val = 0 from c.property.2,map_zero]

private def moveThree (f : C(A,B)) : H₃ A →ₗ[ℚ] H₃ B :=
  (LinearMap.range (boundaryThree A)).mapQ _ (moveThreeCycles f) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨moveChain f 4 a.val,chainIn_moveChain f a.val a.property⟩,
      Subtype.ext (moveChain_boundary f a.val a.property).symm⟩)

private theorem moveThree_inverse (e : A ≃ₜ B) (x : H₃ A) :
    moveThree (⟨e.symm,e.symm.continuous⟩ : C(B,A)) (moveThree (⟨e,e.continuous⟩ : C(A,B)) x) = x := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (boundaryThree A)).mkQ_surjective x
  apply congrArg ((LinearMap.range (boundaryThree A)).mkQ)
  apply Subtype.ext
  change moveChain (⟨e.symm,e.symm.continuous⟩ : C(B,A)) 3 (moveChain (⟨e,e.continuous⟩ : C(A,B)) 3 c.val) = c.val
  rw [moveChain_comp _ _ _ c.property.1]
  classical
  have decomp : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
  rw [← decomp,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hA := c.property.1 s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on _ s hA]
  apply congrArg (fun z => Finsupp.single z (c.val s))
  exact ContinuousMap.ext fun t => congrArg Subtype.val (e.symm_apply_apply ⟨s t,hA t⟩)

/-- A carrier homeomorphism transports the official supported third homology. -/
def threeHomologyOfHomeomorph (e : A ≃ₜ B) : H₃ A ≃ₗ[ℚ] H₃ B :=
  { moveThree (⟨e,e.continuous⟩ : C(A,B)) with
    invFun := moveThree (⟨e.symm,e.symm.continuous⟩ : C(B,A))
    left_inv := moveThree_inverse e
    right_inv := moveThree_inverse e.symm }

private abbrev degreeThree (T : Type) [TopologicalSpace T] := (standard T).sc' 4 3 2

private def threeCycleEquiv (T : Type) [TopologicalSpace T] :
    cyclesThree (Set.univ : Set T) ≃ₗ[ℚ] LinearMap.ker (degreeThree T).g.hom where
  toFun c := ⟨chainEquiv T 3 c.val, by
    change (standard T).d 3 2 (chainEquiv T 3 c.val) = 0
    rw [← chainEquiv_boundary,show boundary 2 c.val = 0 from c.property.2,map_zero]⟩
  invFun c := ⟨(chainEquiv T 3).symm c.val,fun _ _ _ => Set.mem_univ _,by
    apply (chainEquiv T 2).injective
    rw [chainEquiv_boundary,map_zero]
    exact (congrArg (fun a => (standard T).d 3 2 a) ((chainEquiv T 3).apply_symm_apply c.val)).trans c.property⟩
  left_inv c := Subtype.ext ((chainEquiv T 3).symm_apply_apply _)
  right_inv c := Subtype.ext ((chainEquiv T 3).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem threeCycleEquiv_boundaries (T : Type) [TopologicalSpace T] :
    Submodule.map (threeCycleEquiv T).toLinearMap (LinearMap.range (boundaryThree (Set.univ : Set T))) =
      LinearMap.range (degreeThree T).moduleCatToCycles := by
  ext z
  constructor
  · rintro ⟨c,⟨b,rfl⟩,rfl⟩
    exact ⟨chainEquiv T 4 b.val,Subtype.ext (chainEquiv_boundary T 3 b.val).symm⟩
  · rintro ⟨b,rfl⟩
    let c : chainsIn Set.univ 4 := ⟨(chainEquiv T 4).symm b,fun _ _ _ => Set.mem_univ _⟩
    refine ⟨boundaryThree _ c,⟨c,rfl⟩,Subtype.ext ?_⟩
    change chainEquiv T 3 (boundary 3 ((chainEquiv T 4).symm b)) = _
    rw [chainEquiv_boundary]
    exact congrArg (fun a => (standard T).d 4 3 a) ((chainEquiv T 4).apply_symm_apply b)

/-- Compare the supported chain quotient directly to Mathlib's ordinary
rational singular H₃ of any homeomorphic space. -/
def supportedThreeEquiv (e : A ≃ₜ U) : H₃ A ≃ₗ[ℚ] (standard U).homology 3 :=
  (threeHomologyOfHomeomorph (e.trans (Homeomorph.Set.univ U).symm)).trans
    ((Submodule.Quotient.equiv _ _ (threeCycleEquiv U) (threeCycleEquiv_boundaries U)).trans
      (((standard U).homologyIsoSc' 4 3 2 (by simp) (by simp) ≪≫
        (degreeThree U).moduleCatHomologyIso).symm.toLinearEquiv))

/-- The positive-dimensional local attachment reduces to ordinary H₃ of the
public Mathlib sphere. Its index is one less than the real cell dimension. -/
def relativeToSphereH3 (i j n : ℕ) (hn : 2*(i+j) = n+1) :
    RelH4 (Set.subset_univ (productBoundary i j)) ≃ₗ[ℚ]
      (standard (TopCat.sphere.{0} n)).homology 3 :=
  (product_disk_boundary_iso i j).trans (supportedThreeEquiv ((productBoundarySphere i j).trans
    ((show realSphere (2*(i+j)) ≃ₜ realSphere (n+1) from hn ▸ Homeomorph.refl _).trans
      (Homeomorph.ulift : (TopCat.sphere.{0} n) ≃ₜ realSphere (n+1)).symm)))

/-- The real plane's unit sphere maps to the norm-one complex numbers. -/
def realSphereTwoCircle : realSphere 2 ≃ₜ Circle :=
  radialSphereEquiv (((EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans Complex.equivRealProdCLM.symm)

/-- A two-cell disk contributes no relative class in degree four. -/
theorem relative_two_cell_zero (i j : ℕ) (h : i+j=1) :
    Subsingleton (RelH4 (Set.subset_univ (productBoundary i j))) := by
  let e : realSphere (2*(i+j)) ≃ₜ realSphere 2 := by rw [h]; exact Homeomorph.refl _
  let _ := OMA.CircleCover.circle_H3_subsingleton (((productBoundarySphere i j).trans e).trans realSphereTwoCircle)
  exact (product_disk_boundary_iso i j).injective.subsingleton

end
end OMA.CellularDisks
