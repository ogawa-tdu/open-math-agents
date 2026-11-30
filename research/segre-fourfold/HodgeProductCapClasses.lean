import HodgeRulingClasses
import HodgeShufflePaths

namespace OMA.SegreChains

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreProducts OMA.SegreGeometry
open scoped BigOperators

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

theorem pushAlong_boundary (f : C(E,F)) {k : ℕ} (a : Chain (k+1) E) :
    boundary k (pushAlong f (k+1) a) = pushAlong f k (boundary k a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s r =>
    rw [pushAlong_single, boundary_single, boundary_single, map_sum]
    simp only [pushAlong_single]
    rfl

theorem pushAlong_supported {X : Set E} {Y : Set F} (f : C(E,F)) (hf : Set.MapsTo f X Y)
    {k : ℕ} (a : Chain k E) (ha : ChainIn X a) : ChainIn Y (pushAlong f k a) := by
  classical
  change pushAlong f k a ∈ chainsIn Y k
  rw [pushAlong, Finsupp.linearCombination_apply]
  apply (chainsIn Y k).sum_mem
  intro s hs
  exact (chainsIn Y k).smul_mem _ (unitChain_in (f.comp s)
    (fun u => hf (ha s (Finsupp.mem_support_iff.mp hs) u)))

private theorem leftMapsPlane : Set.MapsTo (atLeft coordinatePoint) projectorPlane
    (projectorPlane ×ˢ projectorPlane) :=
  fun _ hx => ⟨planeCoordinates_subset _ coordinatePoint_mem, hx⟩

private theorem rightMapsPlane : Set.MapsTo (atRight coordinatePoint) projectorPlane
    (projectorPlane ×ˢ projectorPlane) :=
  fun _ hx => ⟨hx, planeCoordinates_subset _ coordinatePoint_mem⟩

noncomputable def widenLine (l : twoCycles (planeCoordinates {0,1})) : twoCycles projectorPlane :=
  includeTwoCycles (planeCoordinates_subset _) l

noncomputable def productLeftFour (c : fourCycles projectorPlane) : fourCycles (projectorPlane ×ˢ projectorPlane) :=
  ⟨pushAlong (atLeft coordinatePoint) 4 c.val,
    pushAlong_supported _ leftMapsPlane _ c.property.1, by
      change boundary 3 (pushAlong _ 4 c.val) = 0
      rw [pushAlong_boundary, (show boundary 3 c.val = 0 from c.property.2), map_zero]⟩

noncomputable def productRightFour (c : fourCycles projectorPlane) : fourCycles (projectorPlane ×ˢ projectorPlane) :=
  ⟨pushAlong (atRight coordinatePoint) 4 c.val,
    pushAlong_supported _ rightMapsPlane _ c.property.1, by
      change boundary 3 (pushAlong _ 4 c.val) = 0
      rw [pushAlong_boundary, (show boundary 3 c.val = 0 from c.property.2), map_zero]⟩

noncomputable def productMiddleFour (a b : twoCycles (planeCoordinates {0,1})) :
    fourCycles (projectorPlane ×ˢ projectorPlane) :=
  ⟨shuffle22 a.val b.val, chainIn_shuffle22 (widenLine a).property.1 (widenLine b).property.1,
    isCycle_shuffle22 a.property.2 b.property.2⟩

noncomputable def leftRulingCycle (l : twoCycles (planeCoordinates {0,1})) :
    twoCycles (projectorPlane ×ˢ projectorPlane) :=
  ⟨pushAlong (atLeft coordinatePoint) 2 l.val,
    pushAlong_supported _ leftMapsPlane _ (widenLine l).property.1, by
      change boundary 1 (pushAlong _ 2 l.val) = 0
      rw [pushAlong_boundary, (show boundary 1 l.val = 0 from l.property.2), map_zero]⟩

noncomputable def rightRulingCycle (l : twoCycles (planeCoordinates {0,1})) :
    twoCycles (projectorPlane ×ˢ projectorPlane) :=
  ⟨pushAlong (atRight coordinatePoint) 2 l.val,
    pushAlong_supported _ rightMapsPlane _ (widenLine l).property.1, by
      change boundary 1 (pushAlong _ 2 l.val) = 0
      rw [pushAlong_boundary, (show boundary 1 l.val = 0 from l.property.2), map_zero]⟩

noncomputable def leftRulingClass (l : twoCycles (planeCoordinates {0,1})) :=
  twoCycleClass _ (leftRulingCycle l)
noncomputable def rightRulingClass (l : twoCycles (planeCoordinates {0,1})) :=
  twoCycleClass _ (rightRulingCycle l)

/-- Cap on the product of any two line cycles; the two coefficients are the
ordinary factor evaluations. All bounding prisms stay in the product of planes. -/
theorem product_cap_middle {α β : Simplex 2 (HSpace 2) → ℚ}
    (hα : IsTwoCocycleOn projectorPlane α) (hβ : IsTwoCocycleOn projectorPlane β)
    (a b : twoCycles (planeCoordinates {0,1})) :
    capFourHomology _ (productTwo α β) (productTwo_closed hα hβ)
      (fourCycleClass _ (productMiddleFour a b)) =
      chainValue α a.val • leftRulingClass b + chainValue β b.val • rightRulingClass a := by
  rw [product_normalization_cap hα hβ, capFourHomology_class]
  unfold leftRulingClass rightRulingClass
  rw [← map_smul, ← map_smul, ← map_add, twoCycleClass_eq_iff]
  apply cap_shuffle22_rulings (restrictTwoCocycle (planeCoordinates_subset _) hα)
    (restrictTwoCocycle (planeCoordinates_subset _) hβ) a b coordinatePoint coordinatePoint
    (projectorPlane ×ˢ projectorPlane)
  · intro s hs
    obtain ⟨d,hd,e⟩ := left_ruling_bounds (a.property.1 s (Finsupp.mem_support_iff.mp hs)
      (_root_.stdSimplex.vertex (2 : Fin 3))) b
    refine ⟨-d,(chainsIn _ 3).neg_mem hd,?_⟩
    rw [map_neg,e,neg_sub]
    rfl
  · intro t ht
    obtain ⟨d,hd,e⟩ := right_ruling_bounds (b.property.1 t (Finsupp.mem_support_iff.mp ht)
      (_root_.stdSimplex.vertex (2 : Fin 3))) a
    refine ⟨-d,(chainsIn _ 3).neg_mem hd,?_⟩
    rw [map_neg,e,neg_sub]
    rfl

/-- Two factor-level checks give the three requested cap values in the
official product homology. The same plane and line cycles may be used in
both copies of the projective plane. -/
theorem product_cap_three {φ : Simplex 2 (HSpace 2) → ℚ} (hφ : IsTwoCocycleOn projectorPlane φ)
    (c : fourCycles projectorPlane) (l : twoCycles (planeCoordinates {0,1}))
    (hcut : capFourHomology _ φ hφ (fourCycleClass _ c) = twoCycleClass _ (widenLine l))
    (hdegree : chainValue φ l.val = 1) :
    (capFourHomology _ (productTwo φ φ) (productTwo_closed hφ hφ)
      (fourCycleClass _ (productLeftFour c)) = leftRulingClass l) ∧
    (capFourHomology _ (productTwo φ φ) (productTwo_closed hφ hφ)
      (fourCycleClass _ (productMiddleFour l l)) = leftRulingClass l + rightRulingClass l) ∧
    (capFourHomology _ (productTwo φ φ) (productTwo_closed hφ hφ)
      (fourCycleClass _ (productRightFour c)) = rightRulingClass l) := by
  have cut := hcut
  rw [normalizeTwo_cap hφ, capFourHomology_class, twoCycleClass_eq_iff] at cut
  obtain ⟨d,hd,e⟩ := cut
  change boundary 2 d = capTwo 2 (normalizeTwo φ) c.val - l.val at e
  refine ⟨?_, ?_, ?_⟩
  · rw [product_normalization_cap hφ hφ, capFourHomology_class, leftRulingClass, twoCycleClass_eq_iff]
    refine ⟨pushAlong (atLeft coordinatePoint) 3 d,
      pushAlong_supported _ leftMapsPlane _ hd, ?_⟩
    change boundary 2 (pushAlong _ 3 d) =
      capTwo 2 (productTwo (normalizeTwo φ) (normalizeTwo φ)) (pushAlong (atLeft coordinatePoint) 4 c.val) -
        pushAlong (atLeft coordinatePoint) 2 l.val
    rw [cap_left_fiber, pushAlong_boundary,e,map_sub]
  · rw [product_cap_middle hφ hφ, hdegree,one_smul,one_smul]
  · rw [product_normalization_cap hφ hφ, capFourHomology_class, rightRulingClass, twoCycleClass_eq_iff]
    refine ⟨pushAlong (atRight coordinatePoint) 3 d,
      pushAlong_supported _ rightMapsPlane _ hd, ?_⟩
    change boundary 2 (pushAlong _ 3 d) =
      capTwo 2 (productTwo (normalizeTwo φ) (normalizeTwo φ)) (pushAlong (atRight coordinatePoint) 4 c.val) -
        pushAlong (atRight coordinatePoint) 2 l.val
    rw [cap_right_fiber, pushAlong_boundary,e,map_sub]

end OMA.SegreChains
