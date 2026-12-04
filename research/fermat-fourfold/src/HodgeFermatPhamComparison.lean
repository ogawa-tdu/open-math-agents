import HodgeFermatBettiCycles
import HodgeFermatEigenperiodForms
import HodgeFermatPhamRotation

/-! # Combining an upper bound from Pham cycles with a lower bound from a period -/
namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- The two explicit periods span two rational directions already at the
level of smooth chains. -/
theorem affine_period_pair_independent :
    LinearIndependent ℚ (![period affineForm (moveChain rotateCubic 4 cycle.val),
      period affineForm cycle.val] : Fin 2 → ℂ) := by
  apply linearIndependent_fin2.mpr
  refine ⟨cycle_affineForm_period_ne_zero, ?_⟩
  intro q h
  have he : (q : ℂ) * period affineForm cycle.val = cubicRoot * period affineForm cycle.val := by
    rw [← rotate_cycle_affineForm_period]
    simpa [Rat.smul_def] using h
  have hroot := cubicRoot_character
  rw [← mul_right_cancel₀ cycle_affineForm_period_ne_zero he] at hroot
  have hq : q ^ 2 + q + 1 = 0 := by exact_mod_cast hroot
  nlinarith [sq_nonneg (2 * q + 1)]

/-- Spanning and vanishing of the diagonal norm give an upper bound. Equality
of the kernel with the norm relations is unnecessary for this bound. -/
theorem betti_upper_of_generators (covers : Function.Surjective cycleMap)
    (kills : normRelations ≤ LinearMap.ker cycleMap) :
    FiniteDimensional ℚ (FourHomology cubic) ∧ Module.finrank ℚ (FourHomology cubic) ≤ 23 := by
  let f : ProjectiveModule →ₗ[ℚ] LinearMap.ker geometricDegree := normRelations.liftQ cycleMap kills
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := covers x
    exact ⟨normRelations.mkQ y, hy⟩
  let : FiniteDimensional ℚ (LinearMap.ker geometricDegree) := Module.Finite.of_surjective f surj
  have hb := LinearMap.finrank_le_finrank_of_surjective surj
  refine ⟨splitDegree.symm.finiteDimensional, ?_⟩
  rw [projectiveModule_finrank] at hb
  rw [splitDegree.finrank_eq, Module.finrank_prod, Module.finrank_self]
  omega

/-- A nonzero cubic Fourier coefficient on the explicit smooth Pham cycle adds
two rational dimensions to the space already detected by the 21 plane classes. -/
theorem betti_lower_of_chamber [FiniteDimensional ℚ (FourHomology cubic)]
    {ω : AmbientForm (HSpace 5) 4} (ht : OffDiagonalTest cubic 4 2 ω)
    (hs : Eigenperiod.VanishesOnSmoothBoundaries cubic ω)
    (hn : Eigenperiod.project (Eigenperiod.descend hs) (fourCycleClass cubic cycle) ≠ 0) :
    23 ≤ Module.finrank ℚ (FourHomology cubic) := by
  let L := Eigenperiod.project (Eigenperiod.descend hs)
  let v := fourCycleClass cubic cycle
  have hr := FermatPeriod.two_le_finrank_range_of_pair L cubicRoot cubicRoot_character
    v _ hn (Eigenperiod.project_eigen _ v)
  have hk := Submodule.finrank_mono (yangYu_plane_span_diagonal.trans (Eigenperiod.diagonal_le_project_ker ht hs))
  rw [yangYu_span_finrank] at hk
  have hd := L.finrank_range_add_finrank_ker
  change 21 ≤ Module.finrank ℚ (LinearMap.ker L) at hk
  omega

/-- The two bounds meet on the official fourth homology. The analytic input
is a test on the explicit cycle, and the topological inputs use its 32 translates. -/
theorem betti_and_diagonal_of_chamber (covers : Function.Surjective cycleMap)
    (kills : normRelations ≤ LinearMap.ker cycleMap)
    {ω : AmbientForm (HSpace 5) 4} (ht : OffDiagonalTest cubic 4 2 ω)
    (hs : Eigenperiod.VanishesOnSmoothBoundaries cubic ω)
    (horbit : period ω cycle.val + cubicRoot ^ 2 * period (linearPullback rotateAmbient ω) cycle.val +
      cubicRoot * period (linearPullback rotateAmbient (linearPullback rotateAmbient ω)) cycle.val ≠ 0) :
    Module.finrank ℚ (FourHomology cubic) = 23 ∧
      diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) := by
  obtain ⟨hfinite, hu⟩ := betti_upper_of_generators covers kills
  let := hfinite
  have hn := div_ne_zero horbit (by norm_num : (3 : ℂ) ≠ 0)
  rw [← Eigenperiod.project_descend_orbit hs cycle cycle_smooth] at hn
  have hb := Nat.le_antisymm hu (betti_lower_of_chamber ht hs hn)
  exact ⟨hb, Eigenperiod.diagonal_eq_span_of_orbit hb ht hs cycle cycle_smooth horbit⟩

/-- A residue comparison on this one closed cycle suffices. The scalar allows
the normalization of the projective residue and the affine volume to differ. -/
theorem betti_and_diagonal_of_residue_comparison (covers : Function.Surjective cycleMap)
    (kills : normRelations ≤ LinearMap.ker cycleMap)
    {ω : AmbientForm (HSpace 5) 4} (ht : OffDiagonalTest cubic 4 2 ω)
    (hs : Eigenperiod.VanishesOnSmoothBoundaries cubic ω) {a : ℂ} (ha : a ≠ 0)
    (compare : period (Eigenperiod.characterForm ω) cycle.val = a * period affineForm cycle.val) :
    Module.finrank ℚ (FourHomology cubic) = 23 ∧
      diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) := by
  apply betti_and_diagonal_of_chamber covers kills ht hs
  rw [← Eigenperiod.period_characterForm ht cycle.val cycle_smooth, compare]
  exact mul_ne_zero ha cycle_affineForm_period_ne_zero

end
end OMA.FermatFourfold.Pham
