import HodgeFermatCriterion
import HodgeProjectiveCoordinateHomotopy
import HodgeProjectiveDegreeFour
import HodgeProjectiveHyperplaneSquare
import HodgeSupportedHomotopy

/-! # Geometric degrees on the Fermat cubic fourfold

The cubic inclusion sends every paired-coordinate plane generator to the same
normalized standard plane in projective five-space. Its degree and nonvanishing
in the cubic follow before comparing intersection functionals to the Gram table.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreQuadratic OMA.ProjectorCells OMA.ProjectiveDegreeFour

noncomputable section

theorem cubic_subset_projective : cubic ⊆ points 5 := by
  rintro _ ⟨u, hu, rfl, _⟩
  exact ⟨u, hu, rfl⟩

/-- Projective degree, computed by pushing a four-cycle into the ambient space. -/
def geometricDegree : FourHomology cubic →ₗ[ℚ] ℚ :=
  ambientDegree.comp (includeFourHomology cubic_subset_projective)

/-- Restriction of the ambient hyperplane cocycle to chains supported on the cubic. -/
theorem cubicHyperplane_closed : IsTwoCocycleOn cubic geometricHyperplane :=
  fun s hs => geometricHyperplane_closed s (fun t => cubic_subset_projective (hs t))

/-- The ambient pushforward degree evaluates the hyperplane cup square on the cubic itself. -/
theorem cubicHyperplane_square :
    OMA.ProjectivePlaneDegree.cupSquareDegree cubicHyperplane_closed = geometricDegree := by
  apply LinearMap.ext
  intro x
  change _ = ambientDegree (includeFourHomology cubic_subset_projective x)
  rw [← geometricHyperplane_square]
  obtain ⟨c, rfl⟩ := (fourBoundaries cubic).mkQ_surjective x
  rfl

theorem PlaneData.ambient_class (P : PlaneData) :
    includeFourHomology cubic_subset_projective P.cubicClass = standardClass := by
  let planeMap : C(projectorPlane, P.carrier) :=
    ⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩
  let intoX := ContinuousMap.inclusion P.carrier_subset_cubic
  let intoAmbient := ContinuousMap.inclusion cubic_subset_projective
  let γ := fourCycleClass projectorPlane namedPlaneCycle
  have he : intoAmbient.comp (intoX.comp planeMap) =
      projectiveMapOfInjection P.embedding.toLinearMap P.embedding_injective := by
    ext x : 1
    obtain ⟨_, u, hu, rfl⟩ := x
    apply Subtype.ext
    exact (P.projectiveHomeomorph_rep u hu).trans
      (projectiveMapOfInjection_rep _ _ _ hu rfl).symm
  change includeFourHomology _ (includeFourHomology _ (moveFourHomology planeMap γ)) = _
  rw [← moveFourHomology_inclusion, ← moveFourHomology_inclusion P.carrier_subset_cubic]
  change moveFourHomology intoAmbient (moveFourHomology intoX (moveFourHomology planeMap γ)) = _
  rw [moveFourHomology_comp intoX, moveFourHomology_comp intoAmbient, he]
  obtain ⟨H⟩ := coordinateEmbedding_homotopic_standard P standardInclusion standardInclusion_projPt
  exact LinearMap.congr_fun (moveFourHomology_homotopy (P.homotopyToCoordinate.trans H)) γ

@[simp] theorem PlaneData.geometricDegree_one (P : PlaneData) : geometricDegree P.cubicClass = 1 := by
  change ambientDegree (includeFourHomology _ P.cubicClass) = 1
  rw [P.ambient_class]
  exact ambientDegree_standard

theorem PlaneData.cubicClass_ne_zero (P : PlaneData) : P.cubicClass ≠ 0 := by
  intro h
  simpa [h] using P.geometricDegree_one

/-- Inclusion of a plane into the cubic loses no rational fourth homology. -/
theorem PlaneData.inclusion_injective (P : PlaneData) :
    Function.Injective (includeFourHomology P.carrier_subset_cubic) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨q, rfl⟩ := P.planeCycle_generates x
  change includeFourHomology _ (q • fourCycleClass _ P.planeCycle) = 0 at hx
  rw [map_smul] at hx
  have hq := (smul_eq_zero.mp hx).resolve_right P.cubicClass_ne_zero
  simp [hq]

theorem geometricDegree_surjective : Function.Surjective geometricDegree := by
  intro q
  exact ⟨q • yangYuClass 0, by simp [yangYuClass]⟩

theorem ker_geometricDegree :
    LinearMap.ker geometricDegree = LinearMap.ker (includeFourHomology cubic_subset_projective) := by
  ext x
  change ambientDegreeEquiv (includeFourHomology _ x) = 0 ↔ includeFourHomology _ x = 0
  exact ambientDegreeEquiv.map_eq_zero_iff

@[simp] theorem geometricDegree_yangYu (i : Fin 21) : geometricDegree (yangYuClass i) = 1 :=
  (yangYuPlane i).geometricDegree_one

theorem yangYuClass_ne_zero (i : Fin 21) : yangYuClass i ≠ 0 := (yangYuPlane i).cubicClass_ne_zero

theorem geometricDegree_combination (q : Fin 21 → ℚ) :
    geometricDegree (∑ i, q i • yangYuClass i) = ∑ i, q i := by simp

theorem yangYu_difference_degree_zero (i : Fin 20) :
    geometricDegree (yangYuClass i.castSucc - yangYuClass (Fin.last 20)) = 0 := by simp

/-- This span equality does not require independence of the plane classes. -/
theorem yangYu_difference_span :
    Submodule.span ℚ (Set.range fun i : Fin 20 => yangYuClass i.castSucc - yangYuClass (Fin.last 20)) =
      Submodule.span ℚ (Set.range yangYuClass) ⊓ LinearMap.ker geometricDegree :=
  FermatPeriod.span_plane_differences yangYuClass geometricDegree geometricDegree_yangYu

/-- Any future intersection realization of the published table must give the same
degree as ambient pushforward on the full span of the planes. -/
theorem tableDegree_eq_geometricDegree_on_planes
    (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ))
    {x : FourHomology cubic} (hx : x ∈ Submodule.span ℚ (Set.range yangYuClass)) :
    tableDegree pairWith x = geometricDegree x := by
  have hle : Submodule.span ℚ (Set.range yangYuClass) ≤ LinearMap.ker (tableDegree pairWith - geometricDegree) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp [LinearMap.mem_ker, tableDegree_plane pairWith gram]
  exact sub_eq_zero.mp (hle hx)

end
end OMA.FermatFourfold
