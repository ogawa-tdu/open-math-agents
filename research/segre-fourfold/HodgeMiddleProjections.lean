import HodgeSegreSpanning
import HodgeSurfaceCarriers

namespace OMA.SegreProducts
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

noncomputable def totalCoefficient (k : ℕ) : Chain k E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => 1)

theorem totalCoefficient_single {k : ℕ} (s : Simplex k E) (a : ℚ) :
    totalCoefficient k (Finsupp.single s a) = a := by simp [totalCoefficient]

theorem totalCoefficient_boundary_two (c : Chain 2 E) :
    totalCoefficient 1 (boundary 1 c) = totalCoefficient 2 c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s r =>
    simp only [boundary_single, map_sum, totalCoefficient_single]
    simp [Fin.sum_univ_succ]

theorem twoCycle_coefficients_sum_zero (c : Chain 2 E) (h : IsCycle c) :
    (∑ s ∈ c.support, c s) = 0 := by
  classical
  have hm : totalCoefficient 2 c = 0 := by
    rw [← totalCoefficient_boundary_two, (show boundary 1 c = 0 from h), map_zero]
  simpa [totalCoefficient, Finsupp.linearCombination_apply, Finsupp.sum] using hm

private def projectFirst {A X : Set E} (h : A ⊆ X) (B : Set F) :
    C(↥(A ×ˢ B), X) :=
  ⟨fun z => ⟨z.val.1, h z.property.1⟩, continuous_subtype_val.fst.subtype_mk _⟩

private def projectSecond (A : Set E) {B Y : Set F} (h : B ⊆ Y) :
    C(↥(A ×ˢ B), Y) :=
  ⟨fun z => ⟨z.val.2, h z.property.2⟩, continuous_subtype_val.snd.subtype_mk _⟩

private noncomputable def projectedStairs (s : Simplex 2 E) : Chain 4 E :=
  unitChain (vertexPull s ![0,1,2,2,2]) - unitChain (vertexPull s ![0,1,1,2,2]) +
  unitChain (vertexPull s ![0,1,1,1,2]) + unitChain (vertexPull s ![0,0,1,2,2]) -
  unitChain (vertexPull s ![0,0,1,1,2]) + unitChain (vertexPull s ![0,0,0,1,2])

private theorem projectFirst_simplex {A X : Set E} {B : Set F} (h : A ⊆ X)
    (s : Simplex 2 E) (t : Simplex 2 F) (hs : ∀ u, s u ∈ A) (ht : ∀ u, t u ∈ B) :
    moveChain (projectFirst h B) 4 (shuffle22Simplex s t) = projectedStairs s := by
  have hst (f g : Fin 5 → Fin 3) :
      moveChain (projectFirst h B) 4 (unitChain (stair s t f g)) = unitChain (vertexPull s f) :=
    moveChain_single_on (projectFirst h B) (stair s t f g) (fun _ => ⟨hs _, ht _⟩) 1
  simp only [shuffle22Simplex, projectedStairs, map_add, map_sub, hst]

private theorem projectSecond_simplex {A : Set E} {B Y : Set F} (h : B ⊆ Y)
    (s : Simplex 2 E) (t : Simplex 2 F) (hs : ∀ u, s u ∈ A) (ht : ∀ u, t u ∈ B) :
    moveChain (projectSecond A h) 4 (shuffle22Simplex s t) = projectedStairs t := by
  have hst (f g : Fin 5 → Fin 3) :
      moveChain (projectSecond A h) 4 (unitChain (stair s t f g)) = unitChain (vertexPull t g) :=
    moveChain_single_on (projectSecond A h) (stair s t f g) (fun _ => ⟨hs _, ht _⟩) 1
  simp only [shuffle22Simplex, projectedStairs, map_add, map_sub, hst]
  abel

/-- The first projection of a (2,2)-shuffle vanishes as an unnormalized chain
when the second factor is a cycle. -/
theorem projectFirst_shuffle_cycle {A X : Set E} {B : Set F} (h : A ⊆ X)
    (c : Chain 2 E) (d : Chain 2 F) (hc : ChainIn A c) (hd : ChainIn B d) (hz : IsCycle d) :
    moveChain (projectFirst h B) 4 (shuffle22 c d) = 0 := by
  classical
  have ec : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  have ed : (∑ t ∈ d.support, Finsupp.single t (d t)) = d := Finsupp.sum_single _
  rw [← ec, map_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [← ed, map_sum, map_sum]
  calc
    _ = ∑ t ∈ d.support, (c s * d t) • projectedStairs s := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [shuffle22_single, map_smul, projectFirst_simplex h s t
        (hc s (Finsupp.mem_support_iff.mp hs)) (hd t (Finsupp.mem_support_iff.mp ht))]
    _ = 0 := by rw [← Finset.sum_smul, ← Finset.mul_sum, twoCycle_coefficients_sum_zero d hz,
                  mul_zero, zero_smul]

theorem projectSecond_shuffle_cycle {A : Set E} {B Y : Set F} (h : B ⊆ Y)
    (c : Chain 2 E) (d : Chain 2 F) (hc : ChainIn A c) (hd : ChainIn B d) (hz : IsCycle c) :
    moveChain (projectSecond A h) 4 (shuffle22 c d) = 0 := by
  classical
  have ec : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  have ed : (∑ t ∈ d.support, Finsupp.single t (d t)) = d := Finsupp.sum_single _
  rw [← ed, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [← ec, map_sum, LinearMap.sum_apply, map_sum]
  calc
    _ = ∑ s ∈ c.support, (c s * d t) • projectedStairs t := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [shuffle22_single, map_smul, projectSecond_simplex h s t
        (hc s (Finsupp.mem_support_iff.mp hs)) (hd t (Finsupp.mem_support_iff.mp ht))]
    _ = 0 := by rw [← Finset.sum_smul, ← Finset.sum_mul, twoCycle_coefficients_sum_zero c hz,
                  zero_mul, zero_smul]

private abbrev L := planeCoordinates ({0,1} : Finset (Fin 3))
private abbrev quadricIncl : C(middleQuadric, segreFourfold) :=
  ⟨Set.inclusion (segreCarrier_subset _), continuous_inclusion _⟩

private theorem rowProjection_middle :
    rowProjection.comp (quadricIncl.comp middleEmbedding) =
      projectSecond L (planeCoordinates_subset ({0,1} : Finset (Fin 3))) := by
  ext z : 1
  apply Subtype.ext
  exact partialTraceRight_tensor (planeCoordinates_subset _ z.property.1) z.val.2

private theorem columnProjection_middle :
    columnProjection.comp (quadricIncl.comp middleEmbedding) =
      projectFirst (planeCoordinates_subset ({0,1} : Finset (Fin 3))) L := by
  ext z : 1
  apply Subtype.ext
  exact partialTraceLeft_tensor z.val.1 (planeCoordinates_subset _ z.property.2)

/-- The actual class obtained from the product of the two supplied line cycles
belongs to the residual summand of the Segre splitting, before computing its rank. -/
theorem middleSurfaceClass_in_joint_kernel (c d : twoCycles (planeCoordinates {0,1})) :
    includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (middleSurfaceCycle c d)) ∈
      LinearMap.ker fiberProjections := by
  let z : fourCycles (L ×ˢ L) := ⟨shuffle22 c.val d.val, chainIn_shuffle22 c.property.1 d.property.1,
    isCycle_shuffle22 c.property.2 d.property.2⟩
  let u := fourCycleClass _ z
  have hclass : includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (middleSurfaceCycle c d)) =
      moveFourHomology (quadricIncl.comp middleEmbedding) u :=
    (moveFourHomology_inclusion (A := middleQuadric) (X := segreFourfold) (segreCarrier_subset _)
      (moveFourHomology middleEmbedding u)).symm.trans (moveFourHomology_comp quadricIncl middleEmbedding u)
  rw [hclass]
  apply Prod.ext
  · change moveFourHomology rowProjection (moveFourHomology (quadricIncl.comp middleEmbedding) u) = 0
    rw [moveFourHomology_comp, rowProjection_middle]
    change fourCycleClass _ (moveFourCycles _ z) = 0
    have hz : moveFourCycles (projectSecond L (planeCoordinates_subset _)) z = 0 :=
      Subtype.ext (projectSecond_shuffle_cycle (planeCoordinates_subset _) _ _
        c.property.1 d.property.1 c.property.2)
    rw [hz, map_zero]
  · change moveFourHomology columnProjection (moveFourHomology (quadricIncl.comp middleEmbedding) u) = 0
    rw [moveFourHomology_comp, columnProjection_middle]
    change fourCycleClass _ (moveFourCycles _ z) = 0
    have hz : moveFourCycles (projectFirst (planeCoordinates_subset _) L) z = 0 :=
      Subtype.ext (projectFirst_shuffle_cycle (planeCoordinates_subset _) _ _
        c.property.1 d.property.1 d.property.2)
    rw [hz, map_zero]

/-- The three actual supported chains span precisely when their middle product
generates the joint kernel, once a plane cycle generates the plane's top homology. -/
theorem threeSurfaceClasses_span_iff (a : fourCycles projectorPlane)
    (c d : twoCycles (planeCoordinates {0,1}))
    (ha : ∀ x : FourHomology projectorPlane, ∃ t : ℚ, x = t • fourCycleClass _ a) :
    Submodule.span ℚ (Set.range ![
      includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (rowSurfaceCycle a)),
      includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (middleSurfaceCycle c d)),
      includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (columnSurfaceCycle a))]) = ⊤ ↔
    ∀ z : LinearMap.ker fiberProjections, ∃ t : ℚ, z = t •
      (⟨includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (middleSurfaceCycle c d)),
        middleSurfaceClass_in_joint_kernel c d⟩ : LinearMap.ker fiberProjections) := by
  let m := includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (middleSurfaceCycle c d))
  let z : LinearMap.ker fiberProjections := ⟨m,middleSurfaceClass_in_joint_kernel c d⟩
  have hr : includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (rowSurfaceCycle a)) =
      moveFourHomology rowInsertion (fourCycleClass _ a) :=
    by
      have e : rowEmbedding = rowParam := by ext x : 1; rfl
      change includeFourHomology _ (moveFourHomology rowEmbedding (fourCycleClass _ a)) = _
      rw [e]
      exact row_class_has_carrier _
  have hc : includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (columnSurfaceCycle a)) =
      moveFourHomology columnInsertion (fourCycleClass _ a) :=
    by
      have e : columnEmbedding = columnParam := by ext x : 1; rfl
      change includeFourHomology _ (moveFourHomology columnEmbedding (fourCycleClass _ a)) = _
      rw [e]
      exact column_class_has_carrier _
  rw [hr,hc]
  apply (segre_span_iff_mixed_cyclic (fourCycleClass _ a) (fourCycleClass middleQuadric (middleSurfaceCycle c d)) ha).trans
  change (∀ k, ∃ t : ℚ, k = t • mixedFourComponent z.val) ↔ _
  rw [mixedFourComponent_on_kernel]

end OMA.SegreProducts
