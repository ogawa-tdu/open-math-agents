import HodgeFermatPlanes
import HodgeSurfaceLift
import HodgeSegreBasis

/-! # The twenty-one plane cycles in the official cubic homology

We transfer the hyperplane-normalized cycle of the standard projective plane
along its projective parametrization. Projection of the known Segre basis proves
that this cycle generates the rational fourth homology of its own plane.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreAssembly OMA.SegreQuadratic OMA.ProjectiveLineCycle
open OMA.ProjectorCells OMA.HolomorphicSurface
open scoped Topology

/-- The existing plane cycle generates the fourth homology of the standard plane. -/
theorem standardPlaneCycle_generates (x : FourHomology projectorPlane) :
    ∃ t : ℚ, x = t • fourCycleClass _ namedPlaneCycle := by
  let C := fourCycleClass _ namedPlaneCycle
  have hr : rowClass namedPlaneCycle = moveFourHomology rowInsertion C := by
    have e : rowEmbedding = rowParam := by ext y : 1; rfl
    change includeFourHomology _ (moveFourHomology rowEmbedding C) = _
    rw [e]
    exact row_class_has_carrier _
  have hc : columnClass namedPlaneCycle = moveFourHomology columnInsertion C := by
    have e : columnEmbedding = columnParam := by ext y : 1; rfl
    change includeFourHomology _ (moveFourHomology columnEmbedding C) = _
    rw [e]
    exact column_class_has_carrier _
  have hm : fiberProjections (middleClass explicitLineCycle) = 0 :=
    middleSurfaceClass_in_joint_kernel _ _
  obtain ⟨a, ha, _⟩ := unique_surface_coordinates (moveFourHomology rowInsertion x)
  have eq := congrArg fiberProjections ha
  change fiberProjections (moveFourHomology rowInsertion x) =
    fiberProjections (a 0 • rowClass namedPlaneCycle + a 1 • middleClass explicitLineCycle
      + a 2 • columnClass namedPlaneCycle) at eq
  rw [map_add, map_add, map_smul, map_smul, map_smul, hr, hc, hm, fiberProjections_row,
    fiberProjections_row, fiberProjections_column] at eq
  exact ⟨a 0, by simpa [C] using congrArg Prod.fst eq⟩

theorem standardPlaneCycle_ne_zero : fourCycleClass _ namedPlaneCycle ≠ 0 := by
  intro h
  apply named_surface_independent.ne_zero (0 : Fin 3)
  change includeFourHomology _ (moveFourHomology rowEmbedding (fourCycleClass _ namedPlaneCycle)) = 0
  rw [h, map_zero, map_zero]

namespace PlaneData

private noncomputable def projectiveMap (P : PlaneData) (x : projectorPlane) : P.carrier := by
  let u := x.property.choose
  have hu := x.property.choose_spec.1
  exact ⟨projPt (P.embedding u), _, ⟨u, rfl⟩,
    fun h => hu (P.embedding_injective (h.trans P.embedding.map_zero.symm)), rfl⟩

private theorem projectiveMap_rep (P : PlaneData) (x : projectorPlane) {u : Fin 3 → ℂ}
    (hu : u ≠ 0) (he : projPt u = x.val) :
    (P.projectiveMap x).val = projPt (P.embedding u) := by
  obtain ⟨r, hr⟩ := scalar_multiple_of_projPt_eq hu (x.property.choose_spec.2.trans he.symm)
  have hn : r ≠ 0 := by
    intro h
    exact x.property.choose_spec.1 (by simp [hr, h])
  change projPt (P.embedding x.property.choose) = _
  rw [hr, map_smul, projector_scale _ hn]

private theorem projectiveMap_continuous (P : PlaneData) : Continuous P.projectiveMap := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨j, hj⟩ := OMA.HodgeLineBundle.charts_cover x.property
  let f (y : projectorPlane) := OMA.HodgeLineBundle.frame y.val j
  have hf : ContinuousAt f x := ((OMA.HodgeLineBundle.frame_continuousOn j).continuousAt
    ((OMA.HodgeLineBundle.chart_open j).mem_nhds hj)).comp continuous_subtype_val.continuousAt
  have hne (y : projectorPlane) (hy : y.val ∈ OMA.HodgeLineBundle.chart j) : f y ≠ 0 :=
    fun h => one_ne_zero ((OMA.HodgeLineBundle.frame_self hy).symm.trans (congrFun h j))
  have hproj (y : projectorPlane) (hy : y.val ∈ OMA.HodgeLineBundle.chart j) : projPt (f y) = y.val := by
    obtain ⟨u,hu,he⟩ := y.property
    change projPt (OMA.HodgeLineBundle.frame y.val j) = y.val
    rw [← he] at hy ⊢
    have hj' := (OMA.HodgeLineBundle.chart_projPt hu j).mp hy
    rw [OMA.HodgeLineBundle.frame_projPt hu hj', projector_scale _ (inv_ne_zero hj')]
  have hemb : ContinuousAt (fun y => P.embedding (f y)) x :=
    P.embedding.continuous.continuousAt.comp (f := f) hf
  have hcont : ContinuousAt (fun y => projPt (P.embedding (f y))) x :=
    (differentiableAt_projPt (fun h =>
      hne x hj (P.embedding_injective (h.trans P.embedding.map_zero.symm)))).continuousAt.comp
      (f := fun y => P.embedding (f y)) hemb
  apply hcont.congr_of_eventuallyEq
  filter_upwards [(continuous_subtype_val.continuousAt :
    ContinuousAt Subtype.val x).preimage_mem_nhds ((OMA.HodgeLineBundle.chart_open j).mem_nhds hj)]
    with y hy
  exact P.projectiveMap_rep y (hne y hy) (hproj y hy)

/-- The homeomorphism sends every homogeneous vector to its embedded line projector. -/
noncomputable def projectiveHomeomorph (P : PlaneData) : projectorPlane ≃ₜ P.carrier := by
  haveI : CompactSpace projectorPlane := (characteristic_surjective 2).compactSpace
    (characteristic_continuous 2)
  apply Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective P.projectiveMap ⟨?_, ?_⟩) P.projectiveMap_continuous
  · intro x y he
    obtain ⟨u, hu, eu⟩ := x.property
    obtain ⟨v, hv, ev⟩ := y.property
    have e := congrArg Subtype.val he
    rw [P.projectiveMap_rep x hu eu, P.projectiveMap_rep y hv ev] at e
    have hnev : P.embedding v ≠ 0 := fun h => hv (P.embedding_injective (h.trans P.embedding.map_zero.symm))
    obtain ⟨r, hr⟩ := scalar_multiple_of_projPt_eq hnev e
    have hru : u = r • v := by simpa using congrArg P.retraction hr
    have hn : r ≠ 0 := fun h => hu (by simp [hru, h])
    exact Subtype.ext (eu.symm.trans ((congrArg (projPt (n := 2)) hru).trans
      ((projector_scale _ hn _).trans ev)))
  · rintro ⟨_, _, ⟨u, rfl⟩, hu, rfl⟩
    have hnu : u ≠ 0 := fun h => hu (by rw [h, map_zero])
    exact ⟨⟨projPt u, u, hnu, rfl⟩, Subtype.ext (P.projectiveMap_rep _ hnu rfl)⟩

@[simp] theorem projectiveHomeomorph_rep (P : PlaneData) (u : Fin 3 → ℂ) (hu : u ≠ 0) :
    (P.projectiveHomeomorph ⟨projPt u, u, hu, rfl⟩).val = projPt (P.embedding u) :=
  P.projectiveMap_rep _ hu rfl

private noncomputable def parametrization (P : PlaneData) : C(projectorPlane, P.carrier) :=
  ⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩

private noncomputable def inverseParametrization (P : PlaneData) : C(P.carrier, projectorPlane) :=
  ⟨P.projectiveHomeomorph.symm, P.projectiveHomeomorph.symm.continuous⟩

/-- Push the normalized rational four-cycle forward through the parametrization. -/
noncomputable def planeCycle (P : PlaneData) : fourCycles P.carrier :=
  moveFourCycles P.parametrization namedPlaneCycle

private theorem pull_push (P : PlaneData) (x : FourHomology projectorPlane) :
    moveFourHomology P.inverseParametrization
      (moveFourHomology P.parametrization x) = x := by
  rw [moveFourHomology_comp, show P.inverseParametrization.comp
    P.parametrization = ContinuousMap.id _ by
      ext y : 1; exact P.projectiveHomeomorph.symm_apply_apply y,
    moveFourHomology_id]

theorem planeCycle_ne_zero (P : PlaneData) : fourCycleClass _ P.planeCycle ≠ 0 := by
  intro h
  change moveFourHomology P.parametrization (fourCycleClass _ namedPlaneCycle) = 0 at h
  have hh := P.pull_push (fourCycleClass _ namedPlaneCycle)
  rw [h, map_zero] at hh
  exact standardPlaneCycle_ne_zero hh.symm

theorem planeCycle_generates (P : PlaneData) (x : FourHomology P.carrier) :
    ∃ r : ℚ, x = r • fourCycleClass _ P.planeCycle := by
  obtain ⟨r, hr⟩ := standardPlaneCycle_generates
    (moveFourHomology P.inverseParametrization x)
  have he := congrArg (moveFourHomology P.parametrization) hr
  rw [moveFourHomology_comp, show P.parametrization.comp
    P.inverseParametrization = ContinuousMap.id _ by
      ext y : 1; exact P.projectiveHomeomorph.apply_symm_apply y,
    moveFourHomology_id, map_smul] at he
  exact ⟨r, he⟩

/-- The actual class in the official fourth homology of the Fermat fourfold. -/
noncomputable def cubicClass (P : PlaneData) : FourHomology cubic :=
  includeFourHomology P.carrier_subset_cubic (fourCycleClass _ P.planeCycle)

theorem range_include_eq_span (P : PlaneData) :
    LinearMap.range (includeFourHomology P.carrier_subset_cubic) =
      Submodule.span ℚ {P.cubicClass} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := P.planeCycle_generates x
    rw [map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact ⟨_, rfl⟩

end PlaneData

/-- The twenty-one normalized plane classes in the order of the intersection matrix. -/
noncomputable def yangYuClass (i : Fin 21) : FourHomology cubic := (yangYuPlane i).cubicClass

end OMA.FermatFourfold
