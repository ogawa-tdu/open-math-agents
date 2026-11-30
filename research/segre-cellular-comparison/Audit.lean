import HodgeSegreGeneralCase
import HodgeSegreFlagIdentification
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

#print axioms OMA.ProjectiveCW.projectiveCW
#print axioms OMA.ProjectiveCW.projectiveCW_finite
#print axioms OMA.ProjectiveCW.closedCell_iff
#print axioms OMA.FiniteCWProduct.productCW
#print axioms OMA.FiniteCWProduct.productCW_finite
#print axioms OMA.FiniteCWProduct.product_closedCell
#print axioms OMA.ProjectiveProduct.projectiveProductCW
#print axioms OMA.ProjectiveProduct.skeleton_coordinates
#print axioms OMA.FiniteCWImage.imageCW
#print axioms OMA.FiniteCWImage.image_skeleton_eq
#print axioms OMA.RectangularSegre.minors_iff_outer_product
#print axioms OMA.RectangularSegre.coordinateCarrier_projAlg
#print axioms OMA.RectangularSegre.carrier_iff
#print axioms OMA.RectangularSegre.productHomeomorph
#print axioms OMA.RectangularSegre.flagSupport_coordinates
#print axioms OMA.RectangularSegre.flagSupport_smallSupport
#print axioms OMA.RectangularSegre.tensor_skeleton_eq_flagSupport
#print axioms OMA.RectangularSegre.embedded_skeleton_eq_flagSupport
#print axioms OMA.RectangularSegre.embedded_skeleton_eq_flagSupport_half
#print axioms OMA.RectangularSegre.flagSupport_eq_carrier_of_le
#print axioms OMA.RectangularSegre.embeddedCW
#print axioms OMA.RectangularSegre.embeddedCW_finite
#print axioms OMA.RectangularSegre.embedded_skeleton_image
#print axioms OMA.RectangularSegre.product_skeleton_mapsTo_flagSupport
#print axioms OMA.RectangularSegre.embedded_skeleton_subset
#print axioms OMA.RectangularSegre.all_even_cycle_support
#print axioms OMA.RectangularSegre.segre_hodge_case


open Lean Meta Elab Command

run_cmd liftTermElabM do
  let official := (← getConstInfo ``OMA.S_wp_hodge_conjecture.main).type
  let proved := (← getConstInfo ``OMA.RectangularSegre.segre_hodge_case).type
  withLocalDeclD `m (mkConst ``Nat) fun m =>
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let N := mkApp2 (mkConst ``OMA.RectangularSegre.ambient) m n
      let d := mkApp2 (mkConst ``Nat.add) m n
      let X := mkApp2 (mkConst ``OMA.RectangularSegre.carrier) m n
      let expected ← instantiateForall official #[N, d, X]
      let actual ← instantiateForall proved #[m, n]
      unless ← isDefEq actual expected do
        throwError "The general Segre theorem differs from the official specialization."
