import HodgeFermatSmoothLine
import HodgeProjectiveCW
import HodgeSegreAllDegrees

/-! # Comparing fundamental cycles on the standard projective line

The coordinate line is exactly the two-skeleton of the projective plane.
Its single two-cell and the normalized hyperplane cocycle identify the
homology class of any supported two-cycle of degree one.
-/

namespace OMA.FermatFourfold.SmoothLine

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreChains
open OMA.ProjectorCells OMA.ProjectiveCW OMA.SegreAllDegrees OMA.ProjectiveLineCycle OMA.Chern
open Topology

noncomputable section

private theorem coordinate_line_eq_skeleton :
    letI := projectiveCW 2
    planeCoordinates {0,1} = (CWComplex.skeleton (points 2) (2 : ℕ∞) : Set (HSpace 2)) := by
  let _ := projectiveCW 2
  ext x
  constructor
  · rintro ⟨u,hu,eq,hzero⟩
    let i : cellIndices 2 2 := ⟨1,rfl⟩
    apply RelCWComplex.closedCell_subset_skeletonLT (C := points 2) 2 i
    apply (closedCell_iff 2 2 i _).mpr
    exact ⟨u,hu,eq,fun j hj => hzero j (by fin_cases j <;> simp_all [i])⟩
  · intro hx
    obtain ⟨r,hr,p,hp⟩ := (CWComplex.mem_skeletonLT_iff (C := points 2)).mp hx
    have hr' : (r : ℕ∞) < ((3 : ℕ) : ℕ∞) := hr
    have hr'' : r < 3 := by exact_mod_cast hr'
    let i : cellIndices 2 r := p
    obtain ⟨u,hu,eq,hzero⟩ := (closedCell_iff 2 r i x).mp
      (RelCWComplex.openCell_subset_closedCell (C := points 2) r p hp)
    refine ⟨u,hu,eq,fun j hj => hzero j ?_⟩
    have hi := i.property
    have he : j = 2 := by fin_cases j <;> simp_all
    change i.val.val < j.val
    rw [he]
    omega

theorem standardLine_second_betti : Module.finrank ℚ (TwoHomology (planeCoordinates {0,1})) = 1 := by
  let _ := projectiveCW 2
  let B := CWComplex.skeleton (points 2) (2 : ℕ∞)
  let _ : CWComplex (B : Set (HSpace 2)) := CWComplex.Subcomplex.instCWComplex B
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (B : Set (HSpace 2)) n) ∧
      Nonempty (RelCWComplex.cell (B : Set (HSpace 2)) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 2 n from (show B.I n from i).val).property
    have hj := (show cellIndices 2 (n+1) from (show B.I (n+1) from j).val).property
    omega
  have allTwo (a : cellIndices 2 2) : a ∈ B.I 2 := by
    dsimp only [B]
    unfold _root_.Topology.RelCWComplex.skeleton _root_.Topology.RelCWComplex.skeletonLT
    change (2 : ℕ∞) < 2 + 1
    norm_num
  let e : (B.I 2) ≃ cellIndices 2 2 :=
    { toFun := Subtype.val, invFun := fun a => ⟨a,allTwo a⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  let ei : (B.I 2 →₀ ℤ) ≃+ ZHomology (B : Set (HSpace 2)) 2 := by
    apply Classical.choice
    obtain ⟨_,_,iso,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (B : Set (HSpace 2)) sparse 2
    exact ⟨iso.addCommGroupIsoToAddEquiv.trans (standardIntegralEquiv _ 2).symm⟩
  let basis : (B.I 2 →₀ ℚ) ≃ₗ[ℚ] TwoHomology (B : Set (HSpace 2)) :=
    (rationalBasisOfIntegral _ 2 ei).trans (supportedHomologyEquiv (B : Set (HSpace 2)) 2).symm
  rw [coordinate_line_eq_skeleton]
  change Module.finrank ℚ (TwoHomology (B : Set (HSpace 2))) = 1
  let _ : Fintype (B.I 2) := Fintype.ofEquiv _ e.symm
  rw [← basis.finrank_eq, Module.finrank_finsupp_self, Fintype.card_congr e]
  decide

theorem standardLine_closed : IsTwoCocycleOn (planeCoordinates {0,1}) hyperplaneCochain :=
  restrictTwoCocycle (OMA.SegreProducts.planeCoordinates_subset _) hyperplaneCochain_closed

theorem standardLine_degree_injective : Function.Injective (curveEvaluation standardLine_closed) := by
  let : FiniteDimensional ℚ (TwoHomology (planeCoordinates {0,1})) :=
    FiniteDimensional.of_finrank_pos (by rw [standardLine_second_betti]; decide)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [standardLine_second_betti, Module.finrank_self])).mpr
  have he : curveEvaluation standardLine_closed (twoCycleClass _ explicitLineCycle) = 1 :=
    chern_value_line planeFrameSystem
  exact fun q => ⟨q • twoCycleClass _ explicitLineCycle, by rw [map_smul,he]; simp⟩

theorem class_eq_explicit_of_degree_one (c : twoCycles (planeCoordinates {0,1}))
    (h : chainValue hyperplaneCochain c.val = 1) :
    twoCycleClass _ c = twoCycleClass _ explicitLineCycle := by
  apply standardLine_degree_injective
  exact h.trans (chern_value_line planeFrameSystem).symm

/-- The polynomial-lift cycle represents the same oriented line as the original triangle. -/
theorem cycle_class_eq_explicit : twoCycleClass _ cycle = twoCycleClass _ explicitLineCycle :=
  class_eq_explicit_of_degree_one cycle cycle_degree

theorem cycle_difference_bounds_on_line :
    ∃ b : Chain 3 (HSpace 2), ChainIn (planeCoordinates {0,1}) b ∧
      boundary 2 b = cycle.val - explicitLineCycle.val :=
  (twoCycleClass_eq_iff cycle explicitLineCycle).mp cycle_class_eq_explicit

end
end OMA.FermatFourfold.SmoothLine
