import HodgeFermatSurfacePeriods
import HodgeFermatPeriodAction
import HodgeFermatPlaneClasses
import HodgeFermatPlaneGram
import HodgeFermatPeriodRank

/-! # A geometric criterion for the Fermat period kernel

The plane carriers, their vanishing periods, the Gram determinant and the rotation
on the official homology are concrete. The hypotheses below expose the remaining
comparisons with topology, intersection numbers and the residue period.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

/-- A single smooth cycle with a nonzero eigenperiod suffices for the upper bound
on the kernel. Its concrete rotated image supplies the second rational period value. -/
theorem period_kernel_of_independence [FiniteDimensional ℚ (FourHomology cubic)]
    (hdim : Module.finrank ℚ (FourHomology cubic) = 23)
    (smoothReps : ∀ i, ∃ s : fourCycles (yangYuPlane i).carrier, IsSmoothChain s.val ∧
      fourCycleClass _ s = fourCycleClass _ (yangYuPlane i).planeCycle)
    (independent : LinearIndependent ℚ yangYuClass)
    (ω : AmbientForm (HSpace 5) 4) (hω : OffDiagonalTest cubic 4 2 ω)
    (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (compare : ∀ c : fourCycles cubic, IsSmoothChain c.val → P (fourCycleClass cubic c) = period ω c.val)
    (eigenform : Set.EqOn (linearPullback rotateAmbient ω) (cubicRoot • ω) cubic)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val) (nonzero : period ω c.val ≠ 0) :
    LinearMap.ker P = Submodule.span ℚ (Set.range yangYuClass) := by
  let c' := moveFourCycles rotateCubic c
  have hc' : IsSmoothChain c'.val := isSmoothChain_move_rotate _ hc c.property.1
  have hpair : P (fourCycleClass cubic c') = cubicRoot * P (fourCycleClass cubic c) := by
    rw [compare _ hc', compare _ hc]
    exact period_rotate_of_eigenform ω cubicRoot eigenform _ hc c.property.1
  have hr := FermatPeriod.two_le_finrank_range_of_pair P cubicRoot cubicRoot_character _ _
    (by rwa [compare _ hc]) hpair
  apply FermatPeriod.ker_eq_span_planes_of_two_le hdim P hr _ independent
  intro i
  obtain ⟨s,hs,he⟩ := smoothReps i
  change P (includeFourHomology _ (fourCycleClass _ (yangYuPlane i).planeCycle)) = 0
  rw [← he]
  change P (fourCycleClass cubic (includeFourCycles _ s)) = 0
  rw [compare _ hs]
  exact HolomorphicSurface.period_eq_zero (r := 2) (yangYuPlane i).hasSurfaceCharts hω hs s.property.1

/-- A realization of the published Gram matrix also gives the independence input. -/
theorem period_kernel_of_comparisons [FiniteDimensional ℚ (FourHomology cubic)]
    (hdim : Module.finrank ℚ (FourHomology cubic) = 23)
    (smoothReps : ∀ i, ∃ s : fourCycles (yangYuPlane i).carrier, IsSmoothChain s.val ∧
      fourCycleClass _ s = fourCycleClass _ (yangYuPlane i).planeCycle)
    (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ))
    (ω : AmbientForm (HSpace 5) 4) (hω : OffDiagonalTest cubic 4 2 ω)
    (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (compare : ∀ c : fourCycles cubic, IsSmoothChain c.val → P (fourCycleClass cubic c) = period ω c.val)
    (eigenform : Set.EqOn (linearPullback rotateAmbient ω) (cubicRoot • ω) cubic)
    (c : fourCycles cubic) (hc : IsSmoothChain c.val) (nonzero : period ω c.val ≠ 0) :
    LinearMap.ker P = Submodule.span ℚ (Set.range yangYuClass) :=
  period_kernel_of_independence hdim smoothReps (linearIndependent_of_planeGram _ pairWith gram)
    ω hω P compare eigenform c hc nonzero

/-- In the official chain model, every class in this plane span has a representative
on the fixed algebraic union and a bounding five-chain in the Fermat cubic. -/
theorem support_of_plane_span (c : fourCycles cubic)
    (hc : fourCycleClass cubic c ∈ Submodule.span ℚ (Set.range yangYuClass)) :
    ∃ a : Chain 4 (HSpace 5), ChainIn yangYuSupport a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c.val - a := by
  apply mem_supportedRepresentatives.mp
  apply supported_on_plane_union_of_span cubic (fun i => (yangYuPlane i).embedding.toLinearMap)
    (fun i => (yangYuPlane i).carrier_subset_cubic) c
  refine Submodule.span_mono ?_ hc
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, fourCycleClass _ (yangYuPlane i).planeCycle, rfl⟩

/-- The official degree-four Hodge-cycle hypothesis then gives a representative on
the fixed 21-plane union and a bounding chain entirely inside the cubic. -/
theorem hodge_cycle_support_of_kernel (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (kernel : LinearMap.ker P = Submodule.span ℚ (Set.range yangYuClass))
    (ω : AmbientForm (HSpace 5) 4) (hω : OffDiagonalTest cubic 4 2 ω)
    (compare : ∀ c : fourCycles cubic, IsSmoothChain c.val → P (fourCycleClass cubic c) = period ω c.val)
    (c : fourCycles cubic) (hc : c.val ∈ fourfoldHodgeCycles cubic) :
    SmallSupport 5 2 yangYuSupport ∧ yangYuSupport ⊆ cubic ∧
      ∃ a : Chain 4 (HSpace 5), ChainIn yangYuSupport a ∧ IsCycle a ∧
        ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c.val - a := by
  obtain ⟨_, hs, _, hz⟩ := mem_fourfoldHodgeCycles.mp hc
  refine ⟨smallSupport_yangYu, yangYuSupport_subset, support_of_plane_span c ?_⟩
  rw [← kernel, LinearMap.mem_ker, compare c hs]
  exact hz ω hω

/-- The linear functional given by Yang–Yu's coefficients for the hyperplane square.
Identifying it with geometric hyperplane degree requires the intersection comparison. -/
noncomputable def tableDegree (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ) :
    FourHomology cubic →ₗ[ℚ] ℚ := ∑ j, (hyperplaneSquareCoefficients j : ℚ) • pairWith j

theorem tableDegree_plane (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ)) (i : Fin 21) :
    tableDegree pairWith (yangYuClass i) = 1 := by
  have h := congrFun planeGram_mulVec_hyperplaneSquare i
  change ∑ j, planeGram i j * hyperplaneSquareCoefficients j = 1 at h
  simpa [tableDegree, LinearMap.sum_apply, gram, mul_comm] using
    (show (∑ j, (planeGram i j : ℚ) * (hyperplaneSquareCoefficients j : ℚ)) = 1 by exact_mod_cast h)

/-- The twenty explicit differences give a basis of the simultaneous kernel under the
two stated comparisons. -/
noncomputable def yangYuDifferenceBasis (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (kernel : LinearMap.ker P = Submodule.span ℚ (Set.range yangYuClass))
    (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ)) :
    Module.Basis (Fin 20) ℚ ↥(LinearMap.ker P ⊓ LinearMap.ker (tableDegree pairWith)) :=
  FermatPeriod.primitivePlaneBasis yangYuClass (linearIndependent_of_planeGram _ pairWith gram)
    _ (tableDegree_plane pairWith gram) P kernel

@[simp] theorem yangYuDifferenceBasis_apply (P : FourHomology cubic →ₗ[ℚ] ℂ)
    (kernel : LinearMap.ker P = Submodule.span ℚ (Set.range yangYuClass))
    (pairWith : Fin 21 → FourHomology cubic →ₗ[ℚ] ℚ)
    (gram : ∀ i j, pairWith j (yangYuClass i) = (planeGram i j : ℚ)) (i : Fin 20) :
    (yangYuDifferenceBasis P kernel pairWith gram i : FourHomology cubic) =
      yangYuClass i.castSucc - yangYuClass (Fin.last 20) :=
  FermatPeriod.primitivePlaneBasis_apply ..

end OMA.FermatFourfold
