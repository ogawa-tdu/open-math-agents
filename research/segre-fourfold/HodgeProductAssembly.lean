import HodgeMiddleProjections
import HodgeProductCapClasses
import HodgeEmbeddedCaps

namespace OMA.SegreAssembly
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreChains OMA.SegreTransport

noncomputable def rowClass (c : fourCycles projectorPlane) : FourHomology segreFourfold :=
  includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (rowSurfaceCycle c))
noncomputable def columnClass (c : fourCycles projectorPlane) : FourHomology segreFourfold :=
  includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (columnSurfaceCycle c))
noncomputable def middleClass (l : twoCycles (planeCoordinates {0,1})) : FourHomology segreFourfold :=
  includeFourHomology (segreCarrier_subset _) (fourCycleClass _ (middleSurfaceCycle l l))

noncomputable def leftCurve (l : twoCycles (planeCoordinates {0,1})) : TwoHomology segreFourfold :=
  moveTwoHomology productToSegre (leftRulingClass l)
noncomputable def rightCurve (l : twoCycles (planeCoordinates {0,1})) : TwoHomology segreFourfold :=
  moveTwoHomology productToSegre (rightRulingClass l)

private theorem push_then_move {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] {A : Set E} {B : Set F} {U V : Set G}
    (i : C(E,F)) (hi : Set.MapsTo i A B) (f : C(B,U)) (g : C(A,V))
    (h : ∀ x : A, (f ⟨i x.val, hi x.property⟩).val = (g x).val)
    (k : ℕ) (c : Chain k E) (hc : ChainIn A c) :
    moveChain f k (pushAlong i k c) = moveChain g k c := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hA := hc s (Finsupp.mem_support_iff.mp hs)
  rw [pushAlong_single, moveChain_single_on g s hA,
    moveChain_single_on f (i.comp s) (fun t => hi (hA t))]
  apply congrArg (fun w => Finsupp.single w _)
  apply ContinuousMap.ext
  intro t
  exact h ⟨s t,hA t⟩

theorem transport_row (c : fourCycles projectorPlane) :
    moveFourHomology productToSegre (fourCycleClass _ (productLeftFour c)) = rowClass c := by
  apply congrArg (fourCycleClass segreFourfold)
  apply Subtype.ext
  exact push_then_move (A := projectorPlane) (B := projectorPlane ×ˢ projectorPlane) (atLeft coordinatePoint)
    (fun _ h => ⟨planeCoordinates_subset _ coordinatePoint_mem,h⟩)
    productToSegre rowEmbedding (fun _ => rfl) 4 c.val c.property.1

theorem transport_column (c : fourCycles projectorPlane) :
    moveFourHomology productToSegre (fourCycleClass _ (productRightFour c)) = columnClass c := by
  apply congrArg (fourCycleClass segreFourfold)
  apply Subtype.ext
  exact push_then_move (A := projectorPlane) (B := projectorPlane ×ˢ projectorPlane) (atRight coordinatePoint)
    (fun _ h => ⟨h,planeCoordinates_subset _ coordinatePoint_mem⟩)
    productToSegre columnEmbedding (fun _ => rfl) 4 c.val c.property.1

theorem transport_middle (l : twoCycles (planeCoordinates {0,1})) :
    moveFourHomology productToSegre (fourCycleClass _ (productMiddleFour l l)) = middleClass l := by
  classical
  apply congrArg (fourCycleClass segreFourfold)
  apply Subtype.ext
  let c := shuffle22 l.val l.val
  have hc := chainIn_shuffle22 l.property.1 l.property.1
  change moveChain productToSegre 4 c = moveChain middleEmbedding 4 c
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hline := hc s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on middleEmbedding s hline,
    moveChain_single_on productToSegre s (fun t => ⟨planeCoordinates_subset _ (hline t).1,
      planeCoordinates_subset _ (hline t).2⟩)]
  rfl

theorem ruling_independent {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (l : twoCycles (planeCoordinates {0,1})) (hdegree : chainValue φ l.val = 1) :
    LinearIndependent ℚ ![leftCurve l, rightCurve l] := by
  have he : readTwo (normalizeTwo φ) l.val = 1 :=
    (normalization_on_cycle φ l.val l.property.2).trans hdegree
  have h := independent_rulings coordinatePoint coordinatePoint l.val l.val
    (leftRulingCycle l) (rightRulingCycle l) rfl rfl hφ hφ he he
  have hm := h.map' (moveTwoHomology productToSegre)
    (LinearMap.ker_eq_bot.mpr segre_rulings_injective)
  have ef : ![leftCurve l,rightCurve l] = (moveTwoHomology productToSegre) ∘
      ![twoCycleClass _ (leftRulingCycle l),twoCycleClass _ (rightRulingCycle l)] := by
    funext j
    fin_cases j <;> rfl
  rw [ef]
  exact hm

/-- The embedded cap table follows from two single-plane evaluations. -/
theorem embedded_cap_three {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (c : fourCycles projectorPlane) (l : twoCycles (planeCoordinates {0,1}))
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) = twoCycleClass _ (widenLine l))
    (hdegree : chainValue φ l.val = 1) :
    let L := capFourHomology _ (embeddedCochain φ φ) (embedded_closed hφ hφ)
    L (rowClass c) = leftCurve l ∧ L (middleClass l) = leftCurve l + rightCurve l ∧
      L (columnClass c) = rightCurve l := by
  obtain ⟨a,b,d⟩ := product_cap_three hφ c l hcut hdegree
  dsimp only
  rw [← transport_row, ← transport_middle, ← transport_column]
  rw [segre_cap_transport hφ hφ, segre_cap_transport hφ hφ, segre_cap_transport hφ hφ]
  change capFourHomology _ (productCochain φ φ) (product_closed hφ hφ) _ = _ at a b d
  rw [a,b,d,map_add]
  exact ⟨rfl,rfl,rfl⟩

/-- The old fourfold witness now needs the single-factor and mixed generation
inputs; the three cap equations and the independence of the rulings are proved. -/
theorem segre_primitive_from_factors {φ : Simplex 2 (HSpace 2) → ℚ}
    (hφ : IsTwoCocycleOn projectorPlane φ) (c : fourCycles projectorPlane)
    (l : twoCycles (planeCoordinates {0,1}))
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) = twoCycleClass _ (widenLine l))
    (hdegree : chainValue φ l.val = 1)
    (hplane : ∀ x : FourHomology projectorPlane, ∃ t : ℚ, x = t • fourCycleClass _ c)
    (hmix : ∀ z : LinearMap.ker fiberProjections, ∃ t : ℚ, z = t •
      (⟨middleClass l, middleSurfaceClass_in_joint_kernel l l⟩ : LinearMap.ker fiberProjections))
    (v : fourCycles segreFourfold)
    (hv : capFourHomology _ (embeddedCochain φ φ) (embedded_closed hφ hφ) (fourCycleClass _ v) = 0) :
    (∃ t : ℚ, fourCycleClass _ v = t • (rowClass c - middleClass l + columnClass c)) ∧
    SmallSupport 8 2 surfaceUnion ∧ surfaceUnion ⊆ segreFourfold ∧
    ∃ z : Chain 4 (HSpace 8), ChainIn surfaceUnion z ∧ IsCycle z ∧
      ∃ b : Chain 5 (HSpace 8), ChainIn segreFourfold b ∧ boundary 4 b = v.val - z := by
  obtain ⟨hr,hm,hc⟩ := embedded_cap_three hφ c l hcut hdegree
  exact primitive_segre_witness _ _ _ _ _ _ _ ((threeSurfaceClasses_span_iff c l l hplane).mpr hmix)
    (ruling_independent hφ l hdegree) hr hm hc v hv

end OMA.SegreAssembly
