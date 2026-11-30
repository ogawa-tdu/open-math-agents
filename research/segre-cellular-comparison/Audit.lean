import HodgeSegreHodgeCase
import HodgeSegreCurveBasis

#print axioms Hatcher.Sphere.reducedHomology_sphere
#print axioms Hatcher.PointedWedge.reducedHomologyCoproductMap_isIso
#print axioms Hatcher.ClassicalCW.skeletonRelativeHomology
#print axioms Hatcher.ClassicalCW.skeletonToSpaceHomologyStability
#print axioms Hatcher.ClassicalCW.cellularHomologyComparison
#print axioms Hatcher.ClassicalCW.homologyCellBasisOfSparseCells
#print axioms OMA.SegreAssembly.integral_sparse_comparison
#print axioms OMA.SegreAssembly.integralSegreCellBasis
#print axioms OMA.SegreAssembly.hyperplane_surface_caps
#print axioms OMA.SegreAssembly.cellSurfaceMap_basis
#print axioms OMA.SegreAssembly.named_surface_independent
#print axioms OMA.SegreAssembly.cellSurfaceMap_surjective
#print axioms OMA.SegreAssembly.three_surfaces_span_all
#print axioms OMA.SegreAssembly.segre_four_cycle_support
#print axioms OMA.SegreAssembly.surfaceBasisEquiv
#print axioms OMA.SegreAssembly.fourth_betti_number
#print axioms OMA.SegreAssembly.unique_surface_coordinates
#print axioms OMA.SegreAssembly.full_primitive_kernel
#print axioms OMA.SkeletalSupport.rational_chain_preimage
#print axioms OMA.SkeletalSupport.skeleton_support
#print axioms OMA.SegreSkeleton.flagSupport_smallSupport
#print axioms OMA.SegreSkeleton.skeleton_subset_flagSupport
#print axioms OMA.SegreAssembly.cycle_support_of_algebraic_skeleton
#print axioms OMA.SegreAssembly.segre_all_even_cycle_support
#print axioms OMA.SegreAssembly.segre_hodge_case
#print axioms OMA.SegreAssembly.rulingUnion_smallSupport
#print axioms OMA.SegreAssembly.two_rulings_span_all
#print axioms OMA.SegreAssembly.rulingBasis
#print axioms OMA.SegreAssembly.hyperplaneCap_surjective
#print axioms OMA.SegreAssembly.hyperplaneCap_comp_section
#print axioms OMA.SegreAssembly.segre_two_cycle_support
#print axioms OMA.SegreAllDegrees.standardIntegralEquiv
#print axioms OMA.SegreAllDegrees.rationalBasisOfIntegral
#print axioms OMA.SegreAllDegrees.segreIntegralCellBasis
#print axioms OMA.SegreAllDegrees.segreRationalCellBasis
#print axioms OMA.SegreAllDegrees.segreBettiTable
#print axioms OMA.SegreAllDegrees.supportedHomologyEquiv
#print axioms OMA.SegreAllDegrees.supportedSegreCellBasis
#print axioms OMA.SegreAllDegrees.supportedSegreBettiTable
#print axioms OMA.SegreAllDegrees.segreSupportedBoundingChain

open Lean Meta Elab Command

run_cmd liftTermElabM do
  let target := (← getConstInfo ``OMA.S_wp_hodge_conjecture.main).type
  let args := #[mkNatLit 8, mkNatLit 4, mkConst ``OMA.SegreGeometry.segreFourfold]
  let specialized ← instantiateForall target args
  let proved := (← getConstInfo ``OMA.SegreAssembly.segre_hodge_case).type
  unless ← isDefEq specialized proved do
    throwError "The Segre theorem does not match the specialized official statement."
