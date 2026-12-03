import HodgeFermatResiduePlaneSpan
import HodgeFermatGlobalResidueType

/-! The mixed residue and its rotation annihilate every plane. Restriction
to a complex surface kills its (3,1) and (4,0) parts individually. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface
noncomputable section
set_option maxRecDepth 4096
attribute [local irreducible] GlobalResidue.form GlobalResidue.correction

private def RestrictsToZero (ω : AmbientForm (HSpace 5) 4) : Prop :=
  ∀ (U : Set (HChartSpace 2)) (g : HChartSpace 2 → Fin 6 → ℂ), HolLiftInto cubic U g →
    ∀ u ∈ U, (ω (projPt (g u))).compContinuousLinearMap (fderiv ℝ (fun x => projPt (g x)) u) = 0

private theorem mixed_restricts : RestrictsToZero GlobalResidue.mixed := by
  intro U g hg u hu
  let p := projPt (g u)
  let D := fderiv ℝ (fun x => projPt (g x)) u
  have h₁ : (GlobalResidue.form p).compContinuousLinearMap D = 0 :=
    HodgeSurfaceTangent.eq_zero_of_offDiagonal (a := 3) (b := 1) (by decide) (by decide) _
      (fun z _ v => GlobalResidue.form_type hg hu z v)
  have h₂ : (GlobalResidue.correction p).compContinuousLinearMap D = 0 :=
    HodgeSurfaceTangent.eq_zero_of_offDiagonal (a := 4) (b := 0) (by decide) (by decide) _
      (fun z _ v => by
        change GlobalResidue.correction p (fun i => D (z • v i)) =
          (z^4 * star z^0) * GlobalResidue.correction p (fun i => D (v i))
        rw [pow_zero,mul_one]
        exact GlobalResidue.correction_type hg hu z v)
  ext v
  change GlobalResidue.form p (fun i => D (v i)) + GlobalResidue.correction p (fun i => D (v i)) = 0
  exact add_eq_zero_iff_eq_neg.mpr (by
    change ((GlobalResidue.form p).compContinuousLinearMap D) v =
      -(((GlobalResidue.correction p).compContinuousLinearMap D) v)
    rw [h₁,h₂]; simp)

private theorem rotate_restricts {ω : AmbientForm (HSpace 5) 4} (h : RestrictsToZero ω) :
    RestrictsToZero (linearPullback rotateAmbient ω) := by
  intro U g hg u hu
  let f := fun x => projPt (g x)
  have hf : (fun t => projPt ((rotateVector ∘ g) t)) = rotateAmbient ∘ f :=
    funext fun t => rotate_projPt (g t)
  have hD := (rotateAmbient.hasFDerivAt.comp u (differentiableAt_lift hg hu).hasFDerivAt).fderiv
  have he := h U _ (Eigenperiod.rotate_lift hg) u hu
  rw [hf,show projPt ((rotateVector ∘ g) u) = rotateAmbient (f u) from rotate_projPt _,hD] at he
  ext v
  exact congrArg (fun L : HChartSpace 2 [⋀^Fin 4]→L[ℝ] ℂ => L v) he

/-- On lifts of complex dimension two every five-form vanishes for rank
reasons. A smooth four-form vanishing on all these lifts satisfies the
surface-dimensional period test, even when it has several types on X. -/
private theorem surface_test {ω : AmbientForm (HSpace 5) 4} (h : RestrictsToZero ω)
    (hs : ∀ n : ℕ, ContDiff ℝ n ω) : OffDiagonalTest cubic 2 2 ω := by
  refine ⟨hs, 3,1,by decide,by decide,?_⟩
  intro U g hg u hu
  let D := fderiv ℝ (fun t => projPt (g t)) u
  constructor
  · intro v
    let L := (extDeriv ω (projPt (g u))).compContinuousLinearMap D
    exact L.toAlternatingMap.map_linearDependent v (fun hind => by
      have hdim := hind.fintype_card_le_finrank
      simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex] at hdim)
  · intro z _ v
    have he := h U g hg u hu
    change (((ω (projPt (g u))).compContinuousLinearMap D) (fun j => z • v j)) =
      _ * ((ω (projPt (g u))).compContinuousLinearMap D) v
    rw [he]; simp

theorem orbitPeriod_yangYu (i : Fin 21) : orbitPeriod (yangYuClass i) = 0 := by
  let P := yangYuPlane i
  let z := includeFourCycles P.carrier_subset_cubic P.smoothCycle
  have hz : fourCycleClass cubic z = yangYuClass i :=
    congrArg (includeFourHomology P.carrier_subset_cubic) P.smoothCycle_class
  have ht := surface_test mixed_restricts GlobalResidue.mixed_smooth
  have hr := surface_test (rotate_restricts mixed_restricts) (by
    let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 4) (F := ℂ) rotateAmbient
    exact fun r => C.contDiff.comp ((GlobalResidue.mixed_smooth r).comp rotateAmbient.contDiff))
  rw [← hz]
  apply Prod.ext
  · change mixedHomologyPeriod (fourCycleClass cubic z) = 0
    rw [mixedHomologyPeriod_apply z P.smoothCycle_isSmooth]
    exact period_eq_zero (r := 0) P.hasSurfaceCharts ht P.smoothCycle_isSmooth P.smoothCycle.property.1
  · let d := moveFourCycles rotateCubic z
    change mixedHomologyPeriod (fourCycleClass cubic d) = 0
    rw [mixedHomologyPeriod_apply d (isSmoothChain_move_rotate z.val P.smoothCycle_isSmooth z.property.1)]
    exact (period_rotate GlobalResidue.mixed z.val P.smoothCycle_isSmooth z.property.1).trans
      (period_eq_zero (r := 0) P.hasSurfaceCharts hr P.smoothCycle_isSmooth P.smoothCycle.property.1)

/-- The common kernel of the mixed period and its first rotation is exactly
the rational 21-plane span in the official fourth homology. -/
theorem orbitPeriod_kernel : LinearMap.ker orbitPeriod = Submodule.span ℚ (Set.range yangYuClass) := by
  let := official_pham_presentation.2.2.1
  symm
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact orbitPeriod_yangYu i))
  have h := orbitPeriod.finrank_range_add_finrank_ker
  rw [official_betti_four] at h
  rw [yangYu_span_finrank]
  have htwo := orbitPeriod_rank_lower
  omega

theorem orbitPeriod_rank : Module.finrank ℚ (LinearMap.range orbitPeriod) = 2 := by
  let := official_pham_presentation.2.2.1
  have h := orbitPeriod.finrank_range_add_finrank_ker
  rw [orbitPeriod_kernel, yangYu_span_finrank, official_betti_four] at h
  omega

/-- The named plane classes and two explicitly oriented Pham cycles form
a basis of the full rational fourth homology. -/
def planePhamBasis : Module.Basis (Fin 21 ⊕ Fin 2) ℚ (FourHomology cubic) := by
  let v : Fin 2 → FourHomology cubic := ![rotateFourHomology phamClass, phamClass]
  have hi : LinearIndependent ℚ (orbitPeriod.rangeRestrict ∘ v) := orbitPhamPair_independent
  have hd : Disjoint (Submodule.span ℚ (Set.range yangYuClass)) (Submodule.span ℚ (Set.range v)) := by
    rw [← orbitPeriod_kernel]
    apply Submodule.disjoint_def.mpr
    intro x hx hv
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
    have hz : orbitPeriod.rangeRestrict (∑ i, c i • v i) = 0 := Subtype.ext hx
    simp only [map_sum,map_smul] at hz
    have hc := Fintype.linearIndependent_iff.mp hi c hz
    simp [hc]
  apply basisOfLinearIndependentOfCardEqFinrank (yangYu_linearIndependent.sum_type
    (LinearIndependent.of_comp orbitPeriod.rangeRestrict hi) hd)
  simp [official_betti_four]

theorem planePhamBasis_apply (i : Fin 21 ⊕ Fin 2) :
    planePhamBasis i = Sum.elim yangYuClass ![rotateFourHomology phamClass,phamClass] i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ (by simp [official_betti_four])) i

end
end OMA.FermatFourfold.Pham
