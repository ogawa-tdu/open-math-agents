import HodgeFermatPlaneClasses
import HodgeChernGauge

/-! # Hyperplane square on the standard projective plane

The Alexander–Whitney product of two degree-two cochains evaluates them on
the front and back triangles of a four-simplex. The cap boundary identity
proves that this product is a cocycle for the official supported chains.
-/

namespace OMA.ProjectivePlaneDegree

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains OMA.Chern
open OMA.SegreGeometry OMA.SegreQuadratic OMA.ProjectiveLineCycle OMA.SegreAssembly
open OMA.FermatFourfold
open OMA.SegreTransport

variable {E : Type*} [TopologicalSpace E] {X : Set E}

/-- The Alexander–Whitney front/back formula and the cap formula agree on arbitrary chains. -/
theorem read_cap_eq_cup (α β : Simplex 2 E → ℚ) (c : Chain 4 E) :
    readTwo β (capTwo 2 α c) = chainValue (fun s => α (frontTwo s) * β (backTwo s)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s q => rw [capTwo_single, readTwo_single, chainValue_single, mul_assoc]

/-- Cup of two closed degree-two cochains in the supported degree-four complex. -/
noncomputable def cupTwoCocycle {α β : Simplex 2 E → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn X β) : closedFourCochains X :=
  ⟨((readTwo β).comp (capTwo 2 α)).comp (chainsIn X 4).subtype, by
    apply LinearMap.ext
    intro b
    change readTwo β (capTwo 2 α (boundary 4 b.val)) = 0
    rw [capTwo_boundary hα b.val b.property]
    exact readTwo_boundary hβ _ (chainIn_capTwo α b.property)⟩

theorem cupTwoCocycle_apply {α β : Simplex 2 E → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn X β) (c : chainsIn X 4) :
    (cupTwoCocycle hα hβ).val c = chainValue (fun s => α (frontTwo s) * β (backTwo s)) c.val :=
  read_cap_eq_cup α β c.val

theorem kronecker_cup_eq_cap {α β : Simplex 2 E → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn X β) (x : FourHomology X) :
    kroneckerFour X ((fourCoboundaries X).mkQ (cupTwoCocycle hα hβ)) x =
      curveEvaluation hβ (capFourHomology X α hα x) := by
  obtain ⟨c,rfl⟩ := (fourBoundaries X).mkQ_surjective x
  rfl

/-- The square of a closed two-cochain evaluates on the supported fourth homology. -/
noncomputable def cupSquareDegree {α : Simplex 2 E → ℚ} (hα : IsTwoCocycleOn X α) :
    FourHomology X →ₗ[ℚ] ℚ := kroneckerFour X ((fourCoboundaries X).mkQ (cupTwoCocycle hα hα))

/-- Naturality only requires pullback agreement on triangles lying in the carrier. -/
theorem cupSquareDegree_move {F : Type*} [TopologicalSpace F] {Y : Set F}
    {α : Simplex 2 E → ℚ} {β : Simplex 2 F → ℚ} (f : C(X,Y))
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn Y β)
    (h : ∀ (s : Simplex 2 E) (hs : ∀ t, s t ∈ X), β (imageSimplexOn f s hs) = α s)
    (x : FourHomology X) :
    cupSquareDegree hβ (moveFourHomology f x) = cupSquareDegree hα x := by
  classical
  unfold cupSquareDegree
  rw [kronecker_cup_eq_cap, kronecker_cup_eq_cap, move_cap_class f hα hβ h]
  obtain ⟨c,he⟩ := (twoBoundaries X).mkQ_surjective (capFourHomology X α hα x)
  rw [← he]
  change readTwo β (moveChain f 2 c.val) = readTwo α c.val
  have hsum : (∑ s ∈ c.val.support, Finsupp.single s (c.val s)) = c.val := Finsupp.sum_single _
  rw [← hsum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hsX := c.property.1 s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on f s hsX, readTwo_single, readTwo_single, h s hsX]

private theorem readTwo_diff_coboundary {α β : Simplex 2 E → ℚ} (ψ : Simplex 1 E → ℚ)
    (hab : ∀ s : Simplex 2 E, (∀ t, s t ∈ X) → α s - β s = coboundaryOne ψ s)
    (c : Chain 2 E) (hc : ChainIn X c) :
    readTwo α c - readTwo β c = chainValue ψ (boundary 1 c) := by
  classical
  have hsum : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← hsum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have h := hab s (hc s (Finsupp.mem_support_iff.mp hs))
  rw [readTwo_single, readTwo_single, boundary_single, map_sum]
  simp only [chainValue_single, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  change c s * α s - c s * β s = c s * (-1 : ℚ)^0 * ψ (simplexFace s 0) +
    (c s * (-1 : ℚ)^1 * ψ (simplexFace s 1) + (c s * (-1 : ℚ)^2 * ψ (simplexFace s 2) + 0))
  unfold coboundaryOne at h
  linear_combination c s * h

/-- Cohomologous two-cocycles give the same cup-square degree on all four-classes. -/
theorem cupSquareDegree_eq_of_coboundary {α β : Simplex 2 E → ℚ}
    (hα : IsTwoCocycleOn X α) (hβ : IsTwoCocycleOn X β) (ψ : Simplex 1 E → ℚ)
    (hab : ∀ s : Simplex 2 E, (∀ t, s t ∈ X) → α s - β s = coboundaryOne ψ s) :
    cupSquareDegree hα = cupSquareDegree hβ := by
  apply LinearMap.ext
  intro x
  unfold cupSquareDegree
  rw [kronecker_cup_eq_cap, kronecker_cup_eq_cap, capFourHomology_eq_of_coboundary X α β hα hβ ψ hab]
  obtain ⟨c,he⟩ := (twoBoundaries X).mkQ_surjective (capFourHomology X β hβ x)
  rw [← he]
  change readTwo α c.val = readTwo β c.val
  apply sub_eq_zero.mp
  rw [readTwo_diff_coboundary ψ hab c.val c.property.1,
    show boundary 1 c.val = 0 from c.property.2, map_zero]

/-- The hyperplane-square degree is independent of all chosen lifts of the simplices. -/
theorem chernSquareDegree_independent {n : ℕ} {Y : Set (HSpace n)} (F G : FrameSystem Y) :
    cupSquareDegree (chernCochain_closed F) = cupSquareDegree (chernCochain_closed G) :=
  cupSquareDegree_eq_of_coboundary _ _ (changeFrameOne G F) (fun _ hs => chernCochain_change _ _ hs)

/-- Kronecker evaluation against the square of the dual tautological line's cocycle. -/
noncomputable def hyperplaneSquareDegree : FourHomology projectorPlane →ₗ[ℚ] ℚ :=
  cupSquareDegree hyperplaneCochain_closed

theorem hyperplaneSquareDegree_named :
    hyperplaneSquareDegree (fourCycleClass _ namedPlaneCycle) = 1 := by
  unfold hyperplaneSquareDegree cupSquareDegree
  rw [kronecker_cup_eq_cap, hyperplane_plane_cap]
  exact chern_value_line planeFrameSystem

/-- Normalization on the geometric generator uniquely specifies the functional. -/
theorem eq_hyperplaneSquareDegree (L : FourHomology projectorPlane →ₗ[ℚ] ℚ)
    (hL : L (fourCycleClass _ namedPlaneCycle) = 1) : L = hyperplaneSquareDegree := by
  apply LinearMap.ext
  intro x
  obtain ⟨r,rfl⟩ := standardPlaneCycle_generates x
  rw [map_smul, map_smul, hL, hyperplaneSquareDegree_named]

end OMA.ProjectivePlaneDegree
