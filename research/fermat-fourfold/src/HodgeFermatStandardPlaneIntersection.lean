import HodgeFermatResidualExcision
import HodgeFermatCubicLinePurity
import HodgeFermatRelativeComparison

/-! The normalized supported intersection test on all official four-classes of
the Fermat cubic. Extension from the projection domain preserves all of its
numerical evaluations. -/

namespace OMA.FermatFourfold.StandardPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreSkeleton
open AlgebraicTopology CategoryTheory CategoryTheory.Limits

noncomputable section

private def localizedInclusion := standard.localize.comp
  (includeFourHomology (Set.sdiff_subset : projectionDomain ⊆ cubic))

private theorem projection_respects_kernel :
    LinearMap.ker localizedInclusion ≤ LinearMap.ker projectionIntersection := by
  intro x hx
  have h₅ : IsZero ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 5).obj
      (TopPair.ofSubsets (X := TopCat.of (HSpace 5))
        (Set.sdiff_subset : cubic \ (standard.carrier ∩ residual) ⊆ cubic))) := by
    rw [residual_meets_standard]
    exact CubicLinePurity.removedLine_degreeFive
  have hz : toRel (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain) x = 0 := by
    by_contra hn
    exact IntersectionComparison.retain_localized_class cubic standard.carrier residual
      (planeCarrier_closed _) residual_closed h₅ x hn hx
  have hm : x ∈ LinearMap.ker (toRel (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)) := hz
  rw [← range_inclusion_eq_ker] at hm
  obtain ⟨a,rfl⟩ := hm
  exact projectionIntersection_away a

/-- Extend a linear functional through a linear map when all relations in
its image have already been checked. -/
private def extendThrough {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (L : V →ₗ[ℚ] ℚ) (h : LinearMap.ker f ≤ LinearMap.ker L) : W →ₗ[ℚ] ℚ :=
  (((LinearMap.ker f).liftQ L h).comp f.quotKerEquivRange.symm.toLinearMap).comp
    (LinearMap.range f).subtype.leftInverse

private theorem extendThrough_apply {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (L : V →ₗ[ℚ] ℚ) (h : LinearMap.ker f ≤ LinearMap.ker L) (x : V) :
    extendThrough f L h (f x) = L x := by
  let y : LinearMap.range f := ⟨f x,x,rfl⟩
  have he := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (LinearMap.range f).subtype_injective) y
  change (LinearMap.ker f).liftQ L h (f.quotKerEquivRange.symm ((LinearMap.range f).subtype.leftInverse (f x))) = _
  change (LinearMap.range f).subtype.leftInverse (f x) = y at he
  rw [he]
  exact congrArg ((LinearMap.ker f).liftQ L h) (f.quotKerEquivRange_symm_apply_image x y.property)

/-- Intersection with the standard plane on the official rational homology of the cubic. -/
def intersection : FourHomology cubic →ₗ[ℚ] ℚ :=
  (extendThrough localizedInclusion projectionIntersection projection_respects_kernel).comp standard.localize

theorem intersection_on_domain (x : FourHomology projectionDomain) :
    intersection (includeFourHomology Set.sdiff_subset x) = projectionIntersection x :=
  extendThrough_apply localizedInclusion projectionIntersection projection_respects_kernel x

/-- Vanishing for every class supported away from the standard plane, including
classes whose support meets the discarded residual planes. -/
theorem intersection_disjoint {S : Set (HSpace 5)} (hS : S ⊆ cubic) (h : Disjoint S standard.carrier)
    (x : FourHomology S) : intersection (includeFourHomology hS x) = 0 := by
  change (extendThrough localizedInclusion projectionIntersection projection_respects_kernel)
    (standard.localize (includeFourHomology hS x)) = 0
  rw [standard.localize_disjoint hS h x,map_zero]

theorem intersection_disjoint_plane (P : PlaneData) (h : Disjoint P.carrier standard.carrier) :
    intersection P.cubicClass = 0 := intersection_disjoint P.carrier_subset_cubic h _

theorem intersection_rotated : intersection rotated.cubicClass = 0 :=
  intersection_disjoint_plane _ disjoint_rotated.symm

theorem intersection_last : intersection (yangYuClass 20) = 1 := by
  have e : yangYuClass 20 = includeFourHomology (Set.sdiff_subset : projectionDomain ⊆ cubic)
      (includeFourHomology last_subset_projectionDomain (fourCycleClass _ (yangYuPlane 20).planeCycle)) := rfl
  rw [e,intersection_on_domain,projectionIntersection_last]

/-- The official cubic distinguishes these two normalized algebraic four-cycles. -/
theorem last_ne_rotated : yangYuClass 20 ≠ rotated.cubicClass := by
  intro e
  exact one_ne_zero (intersection_last.symm.trans ((congrArg intersection e).trans intersection_rotated))

end
end OMA.FermatFourfold.StandardPlane
