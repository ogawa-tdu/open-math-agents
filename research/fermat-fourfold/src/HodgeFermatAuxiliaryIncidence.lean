import HodgeFermatAuxiliaryPlanes
import HodgeFermatIntersectionDimension

/-! # The auxiliary incidence table over the Eisenstein integers

Row `j` gives the three equations of the auxiliary plane, evaluated on the
three homogeneous basis vectors of Yang–Yu plane `i`. Its kernel parametrizes
the intersection of the two affine cones.
-/

namespace OMA.FermatFourfold

def auxiliaryRestriction {R : Type*} [CommRing R] (ζ : R) (j i : Fin 21) :
    Matrix (Fin 3) (Fin 3) R := Matrix.of fun r k ↦
  let (order, phase) := auxiliaryCoordinates j
  ζ ^ (phase r).val * planeBasisEntry ζ i (order (firstSlot r)) k +
    planeBasisEntry ζ i (order (secondSlot r)) k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The 441 entries are checked by reduction in the kernel. -/
theorem auxiliary_incidence_from_minors : ∀ j i : Fin 21,
    incidenceFromMinors (auxiliaryRestriction (QuadraticAlgebra.omega : EisensteinInteger) j i) =
      auxiliaryIncidence j i := by
  intro j
  fin_cases j <;> decide

/-- The integral table records the intersection dimensions over the complex numbers. -/
theorem auxiliary_kernel_dimension_incidence (j i : Fin 21) :
    incidenceFromDimension (Module.finrank ℂ (LinearMap.ker (auxiliaryRestriction cubicRoot j i).mulVecLin)) =
      auxiliaryIncidence j i := by
  rw [← incidenceFromMinors_eq_kernel_dimension]
  refine (incidenceFromMinors_specialize _ cubicRoot_character _ _ ?_).trans
    (auxiliary_incidence_from_minors j i)
  intro f hf
  ext r k
  simp [auxiliaryRestriction, planeBasisEntry, apply_ite f, hf]

end OMA.FermatFourfold
