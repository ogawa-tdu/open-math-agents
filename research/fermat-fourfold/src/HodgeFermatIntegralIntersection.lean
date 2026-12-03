import HodgeFermatIntegralIntersectionRelative
import HodgeFermatIntegralHyperplaneSquare
import HodgeFermatIntegralPuncturedPlane
import HodgeFermatYangYuIndependence

/-! Integral values of the official rational intersection functionals.
Modulo the complement of the standard plane, the transverse section
represents an arbitrary integral class. -/
namespace OMA.FermatFourfold.Pham
open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.S_wp_hodge_conjecture
open OMA.HodgeFourCycles OMA.IntegralSingular OMA.SegreGeometry StandardPlane
noncomputable section

/-- The standard plane functional, normalized to one at the transverse
plane, has integral values on every integral singular four-class. -/
theorem standardIntersection_integral (x : (standardZ cubic).homology 4) :
    ∃ n : ℤ, intersection (integralToOfficial x) = (n : ℚ) := by
  let A := cubic \ standard.carrier
  let P := TopPair.ofSubsets (X := TopCat.of (HSpace 5)) (Set.sdiff_subset : A ⊆ cubic)
  let i : C(A,cubic) := ContinuousMap.inclusion (Set.sdiff_subset : A ⊆ cubic)
  let j : C(projectionDomain,cubic) := ContinuousMap.inclusion (Set.sdiff_subset : projectionDomain ⊆ cubic)
  obtain ⟨(y : (standardZ projectorPlane).homology 4),hy⟩ := normal_section_lifts PlaneLocalClass.integral_point_projection_surjective x
  let t := integralFourMap normalSection y
  have hzero : toRelative P (x - integralFourMap j t) = 0 := by
    exact (map_sub (toRelative P).hom x _).trans (sub_eq_zero.mpr hy.symm)
  let exactP := pairSequence_exact P Zcoeff 4 3 rfl
  let S := (pairSequence P Zcoeff 4 3 rfl).sc exactP.toIsComplex 0
  obtain ⟨(w : (standardZ A).homology 4),hw⟩ := S.ab_exact_iff.mp (exactP.exact 0) _ hzero
  change integralFourMap i w = x - integralFourMap j t at hw
  have haway : intersection (integralToOfficial (integralFourMap i w)) = 0 := by
    have hi : integralToOfficial (integralFourMap i w) = includeFourHomology Set.sdiff_subset (integralToSupported A w) :=
      (integralToSupported_natural i w).trans (moveFourHomology_inclusion _ _)
    rw [hi]
    exact intersection_disjoint Set.sdiff_subset (Set.disjoint_left.mpr (fun _ h => h.2)) _
  have he : intersection (integralToOfficial x) = intersection (integralToOfficial (integralFourMap j t)) := by
    rw [hw,map_sub,map_sub,sub_eq_zero] at haway
    exact haway
  have hn : integralFourMap normalProjection t = y := integral_normalProjection_section y
  have hj : integralToOfficial (integralFourMap j t) = includeFourHomology Set.sdiff_subset (integralToSupported projectionDomain t) :=
    (integralToSupported_natural j t).trans (moveFourHomology_inclusion _ _)
  rw [he,hj,intersection_on_domain]
  change ∃ n : ℤ, OMA.ProjectivePlaneDegree.hyperplaneSquareDegree
    (moveFourHomology normalProjection (integralToSupported projectionDomain t)) = (n : ℚ)
  rw [← integralToSupported_natural normalProjection t,hn]
  exact integral_plane_square y

/-- All twenty-one auxiliary plane functionals are integral on the
integral image inside the official rational fourth homology. -/
theorem auxiliaryEvaluation_integral (r : Fin 21) (x : (standardZ cubic).homology 4) :
    ∃ n : ℤ, auxiliaryEvaluation r (integralToOfficial x) = (n : ℚ) := by
  let f := PlaneTransport.normalizeCubic (auxiliaryPlane r)
  change ∃ n : ℤ, intersection (moveFourHomology f (integralToOfficial x)) = (n : ℚ)
  rw [← integralToSupported_natural]
  exact standardIntersection_integral _

end
end OMA.FermatFourfold.Pham
