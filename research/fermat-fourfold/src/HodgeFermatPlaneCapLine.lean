import HodgeFermatSharedLine

/-! # Hyperplane sections of incident planes

The cellular computation identifies the second Betti number of each plane.
Evaluating the hyperplane class therefore detects curve classes on the plane.
This identifies its cap generator using any shared curve of nonzero degree.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreQuadratic
open OMA.ProjectorCells OMA.ProjectiveCW OMA.SegreAllDegrees OMA.ProjectiveDegreeFour
open OMA.SegreChains OMA.SegreTransport OMA.ProjectivePlaneDegree
open Topology

noncomputable section

private def planeTwoCellEquiv : (cellIndices 2 2 →₀ ℚ) ≃ₗ[ℚ] TwoHomology projectorPlane := by
  letI := projectiveCW 2
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (points 2) n) ∧
      Nonempty (RelCWComplex.cell (points 2) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 2 n from i).property
    have hj := (show cellIndices 2 (n+1) from j).property
    omega
  let ei : (cellIndices 2 2 →₀ ℤ) ≃+ ZHomology (points 2) 2 := by
    apply Classical.choice
    obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (points 2) sparse 2
    exact ⟨e.addCommGroupIsoToAddEquiv.trans (standardIntegralEquiv (points 2) 2).symm⟩
  exact (rationalBasisOfIntegral _ 2 ei).trans (supportedHomologyEquiv (points 2) 2).symm

theorem standardPlane_second_betti : Module.finrank ℚ (TwoHomology projectorPlane) = 1 := by
  rw [← planeTwoCellEquiv.finrank_eq, Module.finrank_finsupp_self]
  decide

private theorem normalized_degree_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    (dim : Module.finrank ℚ V = 1) (degree : V →ₗ[ℚ] ℚ) (v : V) (hv : degree v = 1) :
    Function.Injective degree := by
  let : FiniteDimensional ℚ V := FiniteDimensional.of_finrank_pos (by rw [dim]; decide)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim, Module.finrank_self])).mpr
  intro q
  exact ⟨q • v, by rw [map_smul, hv]; simp⟩

theorem standardPlane_curveDegree_injective :
    Function.Injective (curveEvaluation OMA.Chern.hyperplaneCochain_closed) :=
  normalized_degree_injective standardPlane_second_betti _
    (capFourHomology projectorPlane OMA.Chern.hyperplaneCochain OMA.Chern.hyperplaneCochain_closed
      (fourCycleClass _ namedPlaneCycle)) hyperplaneSquareDegree_named

private def PlaneData.twoHomeoEquiv (P : PlaneData) :
    TwoHomology projectorPlane ≃ₗ[ℚ] TwoHomology P.carrier := by
  let f : C(projectorPlane, P.carrier) := ⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩
  let g : C(P.carrier, projectorPlane) := ⟨P.projectiveHomeomorph.symm, P.projectiveHomeomorph.symm.continuous⟩
  exact {
    moveTwoHomology f with
    invFun := moveTwoHomology g
    left_inv := fun x => by
      change moveTwoHomology g (moveTwoHomology f x) = x
      rw [moveTwoHomology_comp, show g.comp f = ContinuousMap.id _ by
        ext y : 1; exact P.projectiveHomeomorph.symm_apply_apply y, moveTwoHomology_id]
    right_inv := fun x => by
      change moveTwoHomology f (moveTwoHomology g x) = x
      rw [moveTwoHomology_comp, show f.comp g = ContinuousMap.id _ by
        ext y : 1; exact P.projectiveHomeomorph.apply_symm_apply y, moveTwoHomology_id] }

theorem PlaneData.second_betti (P : PlaneData) : Module.finrank ℚ (TwoHomology P.carrier) = 1 :=
  P.twoHomeoEquiv.finrank_eq.symm.trans standardPlane_second_betti

theorem hyperplane_closed_on {L : Set (HSpace 5)} (hL : L ⊆ points 5) :
    IsTwoCocycleOn L geometricHyperplane :=
  restrictTwoCocycle hL geometricHyperplane_closed

def PlaneData.planeCap (P : PlaneData) : TwoHomology P.carrier :=
  capFourHomology P.carrier geometricHyperplane
    (hyperplane_closed_on (P.carrier_subset_cubic.trans cubic_subset_projective))
    (fourCycleClass _ P.planeCycle)

theorem PlaneData.planeCap_degree_one (P : PlaneData) :
    curveEvaluation (hyperplane_closed_on (P.carrier_subset_cubic.trans cubic_subset_projective))
      P.planeCap = 1 := by
  calc
    _ = cupSquareDegree cubicHyperplane_closed P.cubicClass := rfl
    _ = 1 := by rw [cubicHyperplane_square, P.geometricDegree_one]

theorem PlaneData.curveDegree_injective (P : PlaneData) :
    Function.Injective (curveEvaluation (hyperplane_closed_on
      (P.carrier_subset_cubic.trans cubic_subset_projective))) :=
  normalized_degree_injective P.second_betti _ P.planeCap P.planeCap_degree_one

theorem curveEvaluation_include {E : Type*} [TopologicalSpace E] {X Y : Set E}
    (hYX : Y ⊆ X) {φ : Simplex 2 E → ℚ} (hφ : IsTwoCocycleOn X φ) (u : TwoHomology Y) :
    curveEvaluation hφ (includeTwoHomology hYX u) = curveEvaluation (restrictTwoCocycle hYX hφ) u := by
  obtain ⟨c,rfl⟩ := (twoBoundaries Y).mkQ_surjective u
  rfl

private theorem includeTwo_trans {E : Type*} [TopologicalSpace E] {L X Y : Set E}
    (hLX : L ⊆ X) (hXY : X ⊆ Y) (u : TwoHomology L) :
    includeTwoHomology hXY (includeTwoHomology hLX u) = includeTwoHomology (hLX.trans hXY) u := by
  obtain ⟨c,rfl⟩ := (twoBoundaries L).mkQ_surjective u
  rfl

/-- The hyperplane degree is the exact coefficient of a curve on the plane's cap generator. -/
theorem PlaneData.curve_eq_degree_smul_cap (P : PlaneData) {L : Set (HSpace 5)}
    (hLP : L ⊆ P.carrier) (u : TwoHomology L) :
    includeTwoHomology hLP u =
      curveEvaluation (hyperplane_closed_on
        (hLP.trans (P.carrier_subset_cubic.trans cubic_subset_projective))) u • P.planeCap := by
  apply P.curveDegree_injective
  rw [curveEvaluation_include, map_smul, P.planeCap_degree_one]
  simp

/-- Every embedded projective line in the plane represents its hyperplane section. -/
theorem PlaneData.lineClass_eq_planeCap (P : PlaneData)
    (A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) (hA : Function.Injective A)
    (hAP : A.range ≤ P.embedding.toLinearMap.range) :
    includeTwoHomology (SharedLine.lineCarrier_subset_plane A P hAP)
      (twoCycleClass _ (SharedLine.lineCycle A hA)) = P.planeCap := by
  rw [P.curve_eq_degree_smul_cap, SharedLine.lineCycle_degree, one_smul]

/-- Compare caps inside any common carrier. In particular, this applies to the union of the planes. -/
theorem PlaneData.cap_eq_of_shared_curve_on (P Q : PlaneData)
    {Y : Set (HSpace 5)} (hY : Y ⊆ points 5) (hPY : P.carrier ⊆ Y) (hQY : Q.carrier ⊆ Y)
    (L : Set (HSpace 5)) (hLP : L ⊆ P.carrier) (hLQ : L ⊆ Q.carrier) (u : TwoHomology L)
    (hu : curveEvaluation (hyperplane_closed_on (hLP.trans (hPY.trans hY))) u ≠ 0) :
    capFourHomology Y geometricHyperplane (hyperplane_closed_on hY)
        (includeFourHomology hPY (fourCycleClass _ P.planeCycle)) =
      capFourHomology Y geometricHyperplane (hyperplane_closed_on hY)
        (includeFourHomology hQY (fourCycleClass _ Q.planeCycle)) := by
  let d := curveEvaluation (hyperplane_closed_on (hLP.trans (hPY.trans hY))) u
  have common (R : PlaneData) (hLR : L ⊆ R.carrier) (hRY : R.carrier ⊆ Y) :
      d • includeTwoHomology hRY R.planeCap = includeTwoHomology (hLR.trans hRY) u := by
    rw [← map_smul]
    exact (congrArg (includeTwoHomology hRY) (R.curve_eq_degree_smul_cap hLR u).symm).trans
      (includeTwo_trans hLR hRY u)
  rw [capFourHomology_natural, capFourHomology_natural]
  change includeTwoHomology hPY P.planeCap = includeTwoHomology hQY Q.planeCap
  apply sub_eq_zero.mp
  have hz : d • (includeTwoHomology hPY P.planeCap - includeTwoHomology hQY Q.planeCap) = 0 := by
    rw [smul_sub, common P hLP hPY, common Q hLQ hQY, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left hu

theorem PlaneData.cap_eq_of_shared_curve (P Q : PlaneData)
    (L : Set (HSpace 5)) (hLP : L ⊆ P.carrier) (hLQ : L ⊆ Q.carrier) (u : TwoHomology L)
    (hu : curveEvaluation (hyperplane_closed_on
      (hLP.trans (P.carrier_subset_cubic.trans cubic_subset_projective))) u ≠ 0) :
    capFourHomology cubic geometricHyperplane cubicHyperplane_closed P.cubicClass =
      capFourHomology cubic geometricHyperplane cubicHyperplane_closed Q.cubicClass :=
  P.cap_eq_of_shared_curve_on Q cubic_subset_projective P.carrier_subset_cubic
    Q.carrier_subset_cubic L hLP hLQ u hu

end
end OMA.FermatFourfold
