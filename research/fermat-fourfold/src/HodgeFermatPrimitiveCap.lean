import HodgeFermatGeometricDegree
import HodgeFermatLineTree
import HodgeFermatPlaneCapLine
import HodgeFermatSharedLine

/-! # The hyperplane cap on the span of the Fermat planes -/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.ProjectiveDegreeFour OMA.ProjectivePlaneDegree

noncomputable section

/-- Hyperplane section as a homology class of curves on the Fermat cubic. -/
def hyperplaneCap : FourHomology cubic →ₗ[ℚ] TwoHomology cubic :=
  capFourHomology cubic geometricHyperplane cubicHyperplane_closed

/-- Hyperplane degree of a curve on the cubic. -/
def curveDegree : TwoHomology cubic →ₗ[ℚ] ℚ := curveEvaluation cubicHyperplane_closed

theorem curveDegree_cap (x : FourHomology cubic) :
    curveDegree (hyperplaneCap x) = geometricDegree x := by
  rw [← cubicHyperplane_square]
  exact (kronecker_cup_eq_cap cubicHyperplane_closed cubicHyperplane_closed x).symm

/-- Reference hyperplane section of the last plane in the Yang–Yu list. -/
def yangYuLineClass : TwoHomology cubic := hyperplaneCap (yangYuClass (Fin.last 20))

@[simp] theorem curveDegree_yangYuLineClass : curveDegree yangYuLineClass = 1 :=
  (curveDegree_cap _).trans (geometricDegree_yangYu _)

theorem yangYuLineClass_ne_zero : yangYuLineClass ≠ 0 := by
  intro hz
  simpa [hz] using curveDegree_yangYuLineClass

/-- Every projective line on a paired-coordinate plane represents its section in the cubic. -/
theorem PlaneData.cubicCap_eq_line (P : PlaneData) (A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
    (hA : Function.Injective A) (hAP : A.range ≤ P.embedding.toLinearMap.range) :
    hyperplaneCap P.cubicClass = includeTwoHomology
      ((SharedLine.lineCarrier_subset_plane A P hAP).trans P.carrier_subset_cubic)
      (twoCycleClass _ (SharedLine.lineCycle A hA)) := by
  unfold hyperplaneCap PlaneData.cubicClass
  rw [capFourHomology_natural]
  change includeTwoHomology _ P.planeCap = _
  rw [← P.lineClass_eq_planeCap A hA hAP]
  rfl

/-- Compare the sections in any projective carrier containing the entire tree. -/
theorem treePlane_cap_eq_on {Y : Set (HSpace 5)} (hY : Y ⊆ OMA.ProjectorCells.points 5)
    (incl : ∀ i, (treePlane i).carrier ⊆ Y) (i j : Fin 23) :
    capFourHomology Y geometricHyperplane (hyperplane_closed_on hY)
        (includeFourHomology (incl i) (fourCycleClass _ (treePlane i).planeCycle)) =
      capFourHomology Y geometricHyperplane (hyperplane_closed_on hY)
        (includeFourHomology (incl j) (fourCycleClass _ (treePlane j).planeCycle)) := by
  let v (k : Fin 23) := capFourHomology Y geometricHyperplane (hyperplane_closed_on hY)
    (includeFourHomology (incl k) (fourCycleClass _ (treePlane k).planeCycle))
  have step (e : Fin 22) : v (treeEdge e).1 = v (treeEdge e).2 := by
    obtain ⟨A, hi, hp, hq⟩ := treeEdge_has_line e
    let P := treePlane (treeEdge e).1
    let Q := treePlane (treeEdge e).2
    exact P.cap_eq_of_shared_curve_on Q hY (incl _) (incl _) _
      (SharedLine.lineCarrier_subset_plane A P hp) (SharedLine.lineCarrier_subset_plane A Q hq)
      (twoCycleClass _ (SharedLine.lineCycle A hi)) (by rw [SharedLine.lineCycle_degree]; exact one_ne_zero)
  exact (tree_constant_of_edges v step i).trans (tree_constant_of_edges v step j).symm

@[simp] theorem hyperplaneCap_yangYu (i : Fin 21) :
    hyperplaneCap (yangYuClass i) = yangYuLineClass := by
  have h := treePlane_cap_eq_on cubic_subset_projective
    (fun k => (treePlane k).carrier_subset_cubic) (i.castAdd 2) ((Fin.last 20).castAdd 2)
  let sectionOf (P : PlaneData) := hyperplaneCap P.cubicClass
  exact (congrArg sectionOf (treePlane_castAdd i)).symm.trans
    (h.trans (congrArg sectionOf (treePlane_castAdd (Fin.last 20))))

/-- An algebraic surface support containing all of the bounding chains obtained along the tree. -/
def treeSupport : Set (HSpace 5) := ⋃ i, (treePlane i).carrier

theorem treePlane_subset_support (i : Fin 23) : (treePlane i).carrier ⊆ treeSupport :=
  Set.subset_iUnion (fun k => (treePlane k).carrier) i

theorem treeSupport_subset_cubic : treeSupport ⊆ cubic :=
  Set.iUnion_subset fun i => (treePlane i).carrier_subset_cubic

theorem treeSupport_small : SmallSupport 5 2 treeSupport := by
  simpa [treeSupport, PlaneData.carrier] using smallSupport_plane_union Finset.univ
    (fun i => (treePlane i).embedding.toLinearMap) (fun i _ => (treePlane i).embedding_injective)

/-- The concrete capped difference bounds on the union of the 23 planes. -/
theorem tree_cap_difference_bounds (i j : Fin 23) :
    ∃ b : Chain 3 (HSpace 5), ChainIn treeSupport b ∧
      boundary 2 b = capTwo 2 geometricHyperplane ((treePlane i).planeCycle.val - (treePlane j).planeCycle.val) := by
  let c := includeFourCycles (treePlane_subset_support i) (treePlane i).planeCycle -
    includeFourCycles (treePlane_subset_support j) (treePlane j).planeCycle
  let hY := treeSupport_subset_cubic.trans cubic_subset_projective
  apply (capFourHomology_class_eq_zero_iff treeSupport _ (hyperplane_closed_on hY) c).mp
  change capFourHomology _ _ _ (fourCycleClass treeSupport (_ - _)) = 0
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr (treePlane_cap_eq_on hY treePlane_subset_support i j)

theorem yangYu_difference_bounds_on_tree (i j : Fin 21) :
    ∃ b : Chain 3 (HSpace 5), ChainIn treeSupport b ∧
      boundary 2 b = capTwo 2 geometricHyperplane ((yangYuPlane i).planeCycle.val - (yangYuPlane j).planeCycle.val) := by
  let bounds (P Q : PlaneData) := ∃ b : Chain 3 (HSpace 5), ChainIn treeSupport b ∧
    boundary 2 b = capTwo 2 geometricHyperplane (P.planeCycle.val - Q.planeCycle.val)
  exact (congrArg₂ bounds (treePlane_castAdd i) (treePlane_castAdd j)).mp
    (tree_cap_difference_bounds (i.castAdd 2) (j.castAdd 2))


/-- The curve class of a hyperplane section of any combination of the planes. -/
theorem hyperplaneCap_combination (q : Fin 21 → ℚ) :
    hyperplaneCap (∑ i, q i • yangYuClass i) = (∑ i, q i) • yangYuLineClass := by
  simp only [map_sum, map_smul, hyperplaneCap_yangYu, Finset.sum_smul]

/-- On the plane span, capping with the hyperplane is degree times a single curve. -/
theorem hyperplaneCap_on_plane_span {x : FourHomology cubic}
    (hx : x ∈ Submodule.span ℚ (Set.range yangYuClass)) :
    hyperplaneCap x = geometricDegree x • yangYuLineClass := by
  let D := hyperplaneCap - geometricDegree.smulRight yangYuLineClass
  have h : Submodule.span ℚ (Set.range yangYuClass) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp [D, LinearMap.mem_ker]
  exact sub_eq_zero.mp (h hx)

/-- In the plane span, cap-primitivity is equivalent to vanishing of the degree. -/
theorem hyperplaneCap_eq_zero_iff {x : FourHomology cubic}
    (hx : x ∈ Submodule.span ℚ (Set.range yangYuClass)) :
    hyperplaneCap x = 0 ↔ geometricDegree x = 0 := by
  rw [hyperplaneCap_on_plane_span hx, smul_eq_zero]
  simp [yangYuLineClass_ne_zero]

theorem yangYu_difference_cap_zero (i : Fin 20) :
    hyperplaneCap (yangYuClass i.castSucc - yangYuClass (Fin.last 20)) = 0 := by
  rw [map_sub, hyperplaneCap_yangYu, hyperplaneCap_yangYu, sub_self]

theorem yangYu_difference_cap_span :
    Submodule.span ℚ (Set.range fun i : Fin 20 => yangYuClass i.castSucc - yangYuClass (Fin.last 20)) =
      Submodule.span ℚ (Set.range yangYuClass) ⊓ LinearMap.ker hyperplaneCap := by
  rw [yangYu_difference_span]
  ext x
  change (_ ∧ geometricDegree x = 0) ↔ (_ ∧ hyperplaneCap x = 0)
  exact ⟨fun ⟨hs, hz⟩ => ⟨hs, (hyperplaneCap_eq_zero_iff hs).mpr hz⟩,
    fun ⟨hs, hz⟩ => ⟨hs, (hyperplaneCap_eq_zero_iff hs).mp hz⟩⟩

/-- The image of the plane span under hyperplane section is the line generated by the common curve. -/
theorem hyperplaneCap_plane_span_image :
    (Submodule.span ℚ (Set.range yangYuClass)).map hyperplaneCap = ℚ ∙ yangYuLineClass := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (hyperplaneCap_on_plane_span hx).symm⟩
  · apply Submodule.span_le.mpr
    rintro y (rfl : y = yangYuLineClass)
    exact ⟨yangYuClass (Fin.last 20), Submodule.subset_span ⟨_, rfl⟩, rfl⟩

/-- Intersecting with the official diagonal condition selects the Hodge classes
among the cap-primitive plane combinations. -/
theorem primitiveHodge_plane_span :
    primitiveFourClasses cubic hyperplaneCap ⊓ Submodule.span ℚ (Set.range yangYuClass) =
      diagonalFourClasses cubic ⊓ Submodule.span ℚ
        (Set.range fun i : Fin 20 => yangYuClass i.castSucc - yangYuClass (Fin.last 20)) := by
  rw [yangYu_difference_cap_span, primitiveFourClasses]
  ac_rfl

/-- For every cycle representing a degree-zero plane combination, its actual
capped two-chain bounds inside the cubic. -/
theorem capped_plane_span_bounds (c : fourCycles cubic)
    (hc : fourCycleClass cubic c ∈ Submodule.span ℚ (Set.range yangYuClass))
    (hd : geometricDegree (fourCycleClass cubic c) = 0) :
    ∃ b : Chain 3 (HSpace 5), ChainIn cubic b ∧ boundary 2 b = capTwo 2 geometricHyperplane c.val :=
  (capFourHomology_class_eq_zero_iff cubic _ cubicHyperplane_closed c).mp
    ((hyperplaneCap_eq_zero_iff hc).mpr hd)

end
end OMA.FermatFourfold
