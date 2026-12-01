import HodgeFermatAuxiliaryGeometry
import HodgeFermatPlaneTransport
import HodgeFermatPrimitiveHodge

/-! # Independence of the Yang–Yu classes in the Fermat cubic

Rows correspond to auxiliary planes and columns to the published plane classes.
The entries are evaluations on the absolute rational fourth homology of the cubic.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

noncomputable section

/-- Pair with the auxiliary plane indexing the row. -/
def auxiliaryEvaluation (r : Fin 21) : FourHomology cubic →ₗ[ℚ] ℚ :=
  (auxiliaryPlane r).intersectionFunctional

theorem auxiliaryEvaluation_yangYu (r i : Fin 21) :
    auxiliaryEvaluation r (yangYuClass i) = (auxiliaryIncidence r i : ℚ) := by
  rcases auxiliaryIncidence_zero_or_one r i with h | h
  · rw [h, Int.cast_zero]
    exact (auxiliaryPlane r).intersectionFunctional_disjoint _ (auxiliary_disjoint_of_zero r i h)
  · obtain ⟨p, hp⟩ := auxiliary_singleton_of_one r i h
    rw [h, Int.cast_one]
    exact (auxiliaryPlane r).intersectionFunctional_singleton _ hp

/-- The determinant of the geometric evaluation matrix, in the specified row and column order. -/
theorem auxiliaryEvaluation_det :
    Matrix.det (fun r i : Fin 21 => auxiliaryEvaluation r (yangYuClass i)) = -27 := by
  have he : (fun r i : Fin 21 => auxiliaryEvaluation r (yangYuClass i)) =
      auxiliaryIncidence.map (fun z : ℤ => (z : ℚ)) := by
    funext r i
    exact auxiliaryEvaluation_yangYu r i
  rw [he, ← Int.cast_det, auxiliaryIncidence_det]
  norm_num

/-- Independence in the official absolute homology. The evaluated class vectors
are the columns of the incidence matrix. -/
theorem yangYu_linearIndependent : LinearIndependent ℚ yangYuClass := by
  let A : Matrix (Fin 21) (Fin 21) ℚ := fun r i => auxiliaryEvaluation r (yangYuClass i)
  have hdet : A.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, show A.det = -27 from auxiliaryEvaluation_det]
    norm_num
  apply LinearIndependent.of_comp (LinearMap.pi auxiliaryEvaluation)
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

theorem yangYu_span_finrank : Module.finrank ℚ ↥(Submodule.span ℚ (Set.range yangYuClass)) = 21 := by
  rw [finrank_span_eq_card yangYu_linearIndependent, Fintype.card_fin]

/-- Subtract the final plane from each of the other twenty in the published order. -/
theorem yangYu_differences_linearIndependent :
    LinearIndependent ℚ (fun i : Fin 20 => yangYuClass i.castSucc - yangYuClass (Fin.last 20)) :=
  FermatPeriod.independent_plane_differences yangYuClass yangYu_linearIndependent

theorem yangYu_primitive_span_finrank :
    Module.finrank ℚ ↥(primitiveFourClasses cubic hyperplaneCap ⊓
      Submodule.span ℚ (Set.range yangYuClass)) = 20 := by
  rw [yangYu_primitiveHodge_span, finrank_span_eq_card yangYu_differences_linearIndependent,
    Fintype.card_fin]

/-- An explicit basis of the primitive Hodge subspace inside the plane span. -/
def yangYuPrimitiveBasis : Module.Basis (Fin 20) ℚ
    ↥(primitiveFourClasses cubic hyperplaneCap ⊓ Submodule.span ℚ (Set.range yangYuClass)) :=
  (Module.Basis.span yangYu_differences_linearIndependent).map
    (LinearEquiv.ofEq _ _ yangYu_primitiveHodge_span.symm)

@[simp] theorem yangYuPrimitiveBasis_apply (i : Fin 20) :
    (yangYuPrimitiveBasis i : FourHomology cubic) =
      yangYuClass i.castSucc - yangYuClass (Fin.last 20) := by
  simp [yangYuPrimitiveBasis]

/-- With independence and smooth representatives established, only the Betti
number and a nonzero off-diagonal eigenperiod are required by the period criterion. -/
theorem diagonal_eq_plane_span_of_eigenperiod [FiniteDimensional ℚ (FourHomology cubic)]
    (hdim : Module.finrank ℚ (FourHomology cubic) = 23)
    (ω : AmbientForm (HSpace 5) 4) (hω : OffDiagonalTest cubic 4 2 ω)
    (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (compare : ∀ c : fourCycles cubic, IsSmoothChain c.val → P (fourCycleClass cubic c) = period ω c.val)
    (eigenform : Set.EqOn (linearPullback rotateAmbient ω) (cubicRoot • ω) cubic)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val) (nonzero : period ω c.val ≠ 0) :
    diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) := by
  apply le_antisymm _ yangYu_plane_span_diagonal
  rw [← period_kernel_of_independence hdim (fun i => ⟨_, (yangYuPlane i).smoothCycle_isSmooth,
    (yangYuPlane i).smoothCycle_class⟩) yangYu_linearIndependent ω hω P compare eigenform c hc nonzero]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨_, hs, _, hv⟩ := mem_fourfoldHodgeCycles.mp hz
  exact (compare z hs).trans (hv ω hω)

end
end OMA.FermatFourfold
