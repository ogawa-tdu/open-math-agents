import HodgeProductAssembly

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreChains OMA.SegreTransport

private theorem projected_independent {V A : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup A] [Module ℚ A] (P : V →ₗ[ℚ] A × A)
    (u v w : V) (c : A) (hc : c ≠ 0) (hv : v ≠ 0)
    (huP : P u = (c,0)) (hvP : P v = 0) (hwP : P w = (0,c)) :
    LinearIndependent ℚ ![u,v,w] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have he : a 0 • u + (a 1 • v + a 2 • w) = 0 := by
    simpa [Fin.sum_univ_succ] using ha
  have hP := congrArg P he
  simp only [map_add, map_smul, huP,hvP,hwP, map_zero,smul_zero,zero_add] at hP
  have h0 : a 0 • c = 0 := by simpa using congrArg Prod.fst hP
  have h2 : a 2 • c = 0 := by simpa using congrArg Prod.snd hP
  have ha0 : a 0 = 0 := (smul_eq_zero.mp h0).resolve_right hc
  have ha2 : a 2 = 0 := (smul_eq_zero.mp h2).resolve_right hc
  have h1 : a 1 • v = 0 := by simpa [ha0,ha2] using he
  have ha1 : a 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv
  intro i
  fin_cases i <;> assumption

/-- The two fiber projections and the middle cap distinguish the three actual
surface classes without any upper bound on the fourth Betti number. -/
theorem three_surface_independent {φ : Simplex 2 (HSpace 2) → ℚ}
    (hφ : IsTwoCocycleOn projectorPlane φ) (c : fourCycles projectorPlane)
    (l : twoCycles (planeCoordinates {0,1}))
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) = twoCycleClass _ (widenLine l))
    (hdegree : chainValue φ l.val = 1) : LinearIndependent ℚ ![rowClass c,middleClass l,columnClass c] := by
  let C := fourCycleClass _ c
  have row : rowClass c = moveFourHomology rowInsertion C := by
    have e : rowEmbedding = rowParam := by ext x : 1; rfl
    change includeFourHomology _ (moveFourHomology rowEmbedding C) = _
    rw [e]
    exact row_class_has_carrier _
  have col : columnClass c = moveFourHomology columnInsertion C := by
    have e : columnEmbedding = columnParam := by ext x : 1; rfl
    change includeFourHomology _ (moveFourHomology columnEmbedding C) = _
    rw [e]
    exact column_class_has_carrier _
  obtain ⟨hrow,hm,_⟩ := embedded_cap_three hφ c l hcut hdegree
  have ind := ruling_independent hφ l hdegree
  have hC : C ≠ 0 := by
    intro e
    have hz : leftCurve l = 0 := by simpa [row,e] using hrow.symm
    exact ind.ne_zero (0 : Fin 2) hz
  have hm' : middleClass l ≠ 0 := by
    intro e
    have hz : leftCurve l + rightCurve l = 0 := by simpa [e] using hm.symm
    have hn := Fintype.linearIndependent_iff.mp ind ![1,1]
      (by simpa [Fin.sum_univ_succ] using hz) 0
    exact one_ne_zero (show (1:ℚ) = 0 from hn)
  exact projected_independent fiberProjections _ _ _ C hC hm'
    (by rw [row]; exact fiberProjections_row C) (middleSurfaceClass_in_joint_kernel l l)
    (by rw [col]; exact fiberProjections_column C)

theorem three_surface_span_rank {φ : Simplex 2 (HSpace 2) → ℚ}
    (hφ : IsTwoCocycleOn projectorPlane φ) (c : fourCycles projectorPlane)
    (l : twoCycles (planeCoordinates {0,1}))
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) = twoCycleClass _ (widenLine l))
    (hdegree : chainValue φ l.val = 1) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range ![rowClass c,middleClass l,columnClass c])) = 3 :=
  (finrank_span_eq_card (three_surface_independent hφ c l hcut hdegree)).trans (by decide)

theorem three_surface_span_of_rank_le_three [FiniteDimensional ℚ (FourHomology segreFourfold)]
    {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ) (c : fourCycles projectorPlane)
    (l : twoCycles (planeCoordinates {0,1}))
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) = twoCycleClass _ (widenLine l))
    (hdegree : chainValue φ l.val = 1) (hupper : Module.finrank ℚ (FourHomology segreFourfold) ≤ 3) :
    Submodule.span ℚ (Set.range ![rowClass c,middleClass l,columnClass c]) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (hupper.trans (three_surface_span_rank hφ c l hcut hdegree).symm.le)

end OMA.SegreAssembly
