import HodgeFermatGeometricDegree
import HodgeCellularDisks

/-! # Degree of cycles in the affine Fermat chart -/
namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells
open OMA.ProjectiveDegreeFour OMA.SingularComparison

noncomputable section

/-- In the official projector model, the affine part of ambient projective
space is an open ball. Its fourth homology vanishes. -/
theorem affineAmbient_fourHomology_subsingleton (n : ℕ) :
    Subsingleton (FourHomology (points n \ hyperplane n)) := by
  let A := points n \ hyperplane n
  let e : A ≃ₜ {x : points n // x.val ∉ hyperplane n} := {
    toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
    invFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let : ContractibleSpace ↥(Metric.ball (0 : V n) 1) :=
    (convex_ball (0 : V n) 1).contractibleSpace ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let : ContractibleSpace A := (e.trans (openCellHomeomorph n).symm).contractibleSpace
  have : Subsingleton ((standard A).homology 4) :=
    ModuleCat.isZero_iff_subsingleton.mp (CellularDisks.contractible_singular_isZero A (by decide))
  exact (supportedHomologyEquiv A).injective.subsingleton

/-- A cycle contained in the affine chart of the cubic has zero projective
degree, even if its homology class survives in the projective cubic. -/
theorem geometricDegree_zero_of_affine (c : fourCycles cubic)
    (ha : ChainIn (points 5 \ hyperplane 5) c.val) :
    geometricDegree (fourCycleClass cubic c) = 0 := by
  let a : fourCycles (points 5 \ hyperplane 5) := ⟨c.val, ha, c.property.2⟩
  have := affineAmbient_fourHomology_subsingleton 5
  have hz : fourCycleClass _ a = 0 := Subsingleton.elim _ _
  change ambientDegree (includeFourHomology (Set.sdiff_subset : points 5 \ hyperplane 5 ⊆ points 5)
    (fourCycleClass _ a)) = 0
  rw [hz, map_zero, map_zero]

end
end OMA.FermatFourfold
