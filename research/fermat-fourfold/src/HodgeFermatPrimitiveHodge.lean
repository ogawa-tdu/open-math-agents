import HodgeFermatPrimitiveCap
import HodgeFermatSmoothPlane
import HodgeFermatLineCycleComparison

/-! # Smooth representatives of the Fermat plane classes and the official period tests -/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.ProjectiveLineCycle OMA.SegreProducts OMA.SegreQuadratic

noncomputable section

/-- The normalized symmetric square only depends on the input line class.
The comparison takes place on the plane carrier before it is included into the cubic. -/
theorem PlaneData.symmetricSquare_class (P : PlaneData) (a : twoCycles (planeCoordinates {0,1}))
    (ha : twoCycleClass _ a = twoCycleClass _ explicitLineCycle) :
    let f : C(projectorPlane, P.carrier) := ⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩
    fourCycleClass _ ((1/2 : ℚ) • moveFourCycles (f.comp quadraticMap) (shuffleCycles _ _ a a)) =
      fourCycleClass _ P.planeCycle := by
  let f : C(projectorPlane, P.carrier) := ⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩
  have hs : fourCycleClass _ (shuffleCycles _ _ a a) = fourCycleClass _ SegreQuadratic.lineSquareCycle := by
    change _ = fourCycleClass _ (shuffleCycles _ _ explicitLineCycle explicitLineCycle)
    rw [← twoByTwoHomology_class, ← twoByTwoHomology_class, ha]
  change fourCycleClass _ ((1/2 : ℚ) • _) = moveFourHomology f (fourCycleClass _ namedPlaneCycle)
  rw [map_smul, namedPlaneCycle, map_smul, map_smul]
  change (1/2 : ℚ) • moveFourHomology (f.comp quadraticMap) (fourCycleClass _ (shuffleCycles _ _ a a)) =
    (1/2 : ℚ) • moveFourHomology f (moveFourHomology quadraticMap (fourCycleClass _ SegreQuadratic.lineSquareCycle))
  rw [moveFourHomology_comp, hs]

/-- A smooth normalized four-cycle on the plane itself. -/
def PlaneData.smoothCycle (P : PlaneData) : fourCycles P.carrier :=
  SmoothPlane.cycle P SmoothLine.cycle

theorem PlaneData.smoothCycle_isSmooth (P : PlaneData) : IsSmoothChain P.smoothCycle.val :=
  SmoothPlane.smoothLine_cycle_isSmooth P

theorem PlaneData.smoothCycle_class (P : PlaneData) :
    fourCycleClass _ P.smoothCycle = fourCycleClass _ P.planeCycle :=
  P.symmetricSquare_class _ SmoothLine.cycle_class_eq_explicit

/-- The change of representative bounds a five-chain on the very same plane. -/
theorem PlaneData.smoothCycle_bounds (P : PlaneData) :
    ∃ b : Chain 5 (HSpace 5), ChainIn P.carrier b ∧ boundary 4 b = P.smoothCycle.val - P.planeCycle.val :=
  (fourCycleClass_eq_iff _ _).mp P.smoothCycle_class

theorem PlaneData.smoothCycle_hodge (P : PlaneData) : P.smoothCycle.val ∈ fourfoldHodgeCycles cubic :=
  P.cycle_mem_hodge P.smoothCycle_isSmooth P.smoothCycle.property.1 P.smoothCycle.property.2

/-- The capped difference of two smooth representatives still bounds on the tree of planes. -/
theorem smooth_difference_bounds_on_tree (i j : Fin 21) :
    ∃ b : Chain 3 (HSpace 5), ChainIn treeSupport b ∧ boundary 2 b =
      capTwo 2 OMA.ProjectiveDegreeFour.geometricHyperplane
        ((yangYuPlane i).smoothCycle.val - (yangYuPlane j).smoothCycle.val) := by
  have inc (k : Fin 21) : (yangYuPlane k).carrier ⊆ treeSupport :=
    (congrArg (fun P : PlaneData => P.carrier ⊆ treeSupport) (treePlane_castAdd k)).mp
      (treePlane_subset_support (k.castAdd 2))
  let d (s : ∀ P : PlaneData, fourCycles P.carrier) : fourCycles treeSupport :=
    includeFourCycles (inc i) (s (yangYuPlane i)) - includeFourCycles (inc j) (s (yangYuPlane j))
  let hY := hyperplane_closed_on (treeSupport_subset_cubic.trans cubic_subset_projective)
  have he (k : Fin 21) : fourCycleClass _ (includeFourCycles (inc k) (yangYuPlane k).smoothCycle) =
      fourCycleClass _ (includeFourCycles (inc k) (yangYuPlane k).planeCycle) :=
    congrArg (includeFourHomology (inc k)) (yangYuPlane k).smoothCycle_class
  have hd : fourCycleClass _ (d PlaneData.smoothCycle) = fourCycleClass _ (d PlaneData.planeCycle) := by
    simp only [d, map_sub, he]
  apply (capFourHomology_class_eq_zero_iff treeSupport _ hY (d PlaneData.smoothCycle)).mp
  rw [hd]
  exact (capFourHomology_class_eq_zero_iff treeSupport _ hY (d PlaneData.planeCycle)).mpr
    (yangYu_difference_bounds_on_tree i j)

/-- Every paired-coordinate plane class admits a representative passing the official period tests. -/
theorem PlaneData.cubicClass_diagonal (P : PlaneData) : P.cubicClass ∈ diagonalFourClasses cubic := by
  exact ⟨includeFourCycles P.carrier_subset_cubic P.smoothCycle, P.smoothCycle_hodge,
    congrArg (includeFourHomology P.carrier_subset_cubic) P.smoothCycle_class⟩

theorem yangYu_plane_span_diagonal :
    Submodule.span ℚ (Set.range yangYuClass) ≤ diagonalFourClasses cubic := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (yangYuPlane i).cubicClass_diagonal

/-- The differences from the final plane are primitive rational (2,2) classes
with the smooth period condition and the geometric hyperplane cap. -/
theorem yangYu_difference_primitive (i j : Fin 21) :
    yangYuClass i - yangYuClass j ∈ primitiveFourClasses cubic hyperplaneCap := by
  refine ⟨(diagonalFourClasses cubic).sub_mem (yangYuPlane i).cubicClass_diagonal
    (yangYuPlane j).cubicClass_diagonal, ?_⟩
  change hyperplaneCap (_ - _) = 0
  rw [map_sub, hyperplaneCap_yangYu, hyperplaneCap_yangYu, sub_self]

/-- The primitive Hodge classes in the plane span are exactly the span of the twenty differences. -/
theorem yangYu_primitiveHodge_span :
    primitiveFourClasses cubic hyperplaneCap ⊓ Submodule.span ℚ (Set.range yangYuClass) =
      Submodule.span ℚ (Set.range fun i : Fin 20 => yangYuClass i.castSucc - yangYuClass (Fin.last 20)) := by
  rw [primitiveHodge_plane_span]
  apply inf_eq_right.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (yangYu_difference_primitive i.castSucc (Fin.last 20)).1

/-- Realizing the checked intersection matrix on homology suffices for rank
twenty in the plane span, independently of the Betti and residue comparisons. -/
theorem primitive_plane_span_finrank_of_pairing (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ)) :
    Module.finrank ℚ ↥(primitiveFourClasses cubic hyperplaneCap ⊓ Submodule.span ℚ (Set.range yangYuClass)) = 20 := by
  rw [yangYu_primitiveHodge_span, finrank_span_eq_card (FermatPeriod.independent_plane_differences
    yangYuClass (linearIndependent_of_planeGram _ pairWith gram)), Fintype.card_fin]

theorem yangYu_combination_primitive_iff (q : Fin 21 → ℚ) :
    (∑ i, q i • yangYuClass i) ∈ primitiveFourClasses cubic hyperplaneCap ↔ ∑ i, q i = 0 := by
  have hs : (∑ i, q i • yangYuClass i) ∈ Submodule.span ℚ (Set.range yangYuClass) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  change (_ ∧ hyperplaneCap _ = 0) ↔ _
  rw [hyperplaneCap_eq_zero_iff hs, geometricDegree_combination]
  exact and_iff_right (yangYu_plane_span_diagonal hs)

/-- A representative on the 21-plane algebraic union can be chosen to be a
smooth Hodge cycle, homologous to the given cycle inside the cubic. -/
theorem smooth_support_of_plane_span (c : fourCycles cubic)
    (hc : fourCycleClass _ c ∈ Submodule.span ℚ (Set.range yangYuClass)) :
    ∃ a : fourCycles cubic, ChainIn yangYuSupport a.val ∧ a.val ∈ fourfoldHodgeCycles cubic ∧
      ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c.val - a.val := by
  let M := ((chainsIn yangYuSupport 4 ⊓ fourfoldHodgeCycles cubic).comap
    (fourCycles cubic).subtype).map (fourCycleClass cubic)
  have h : Submodule.span ℚ (Set.range yangYuClass) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let P := yangYuPlane i
    refine ⟨includeFourCycles P.carrier_subset_cubic P.smoothCycle, ⟨?_, P.smoothCycle_hodge⟩,
      congrArg (includeFourHomology P.carrier_subset_cubic) P.smoothCycle_class⟩
    exact fun t ht z => Set.mem_iUnion.mpr ⟨i, P.smoothCycle.property.1 t ht z⟩
  obtain ⟨a, ha, he⟩ := h hc
  exact ⟨a, ha.1, ha.2, (fourCycleClass_eq_iff c a).mp he.symm⟩

/-- With the remaining topological and residue comparisons, the plane classes
exhaust the official diagonal submodule of the cubic. -/
theorem diagonal_eq_plane_span_of_comparisons [FiniteDimensional ℚ (FourHomology cubic)]
    (hdim : Module.finrank ℚ (FourHomology cubic) = 23)
    (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ))
    (ω : AmbientForm (HSpace 5) 4) (hω : OffDiagonalTest cubic 4 2 ω)
    (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (compare : ∀ c : fourCycles cubic, IsSmoothChain c.val → P (fourCycleClass cubic c) = period ω c.val)
    (eigenform : Set.EqOn (linearPullback rotateAmbient ω) (cubicRoot • ω) cubic)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val) (nonzero : period ω c.val ≠ 0) :
    diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) := by
  apply le_antisymm _ yangYu_plane_span_diagonal
  rw [← period_kernel_of_comparisons hdim (fun i => ⟨_, (yangYuPlane i).smoothCycle_isSmooth,
    (yangYuPlane i).smoothCycle_class⟩) pairWith gram
    ω hω P compare eigenform c hc nonzero]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨_, hs, _, hv⟩ := mem_fourfoldHodgeCycles.mp hz
  exact (compare z hs).trans (hv ω hω)

end
end OMA.FermatFourfold
