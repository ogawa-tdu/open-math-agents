import HodgeFermatJoinContractionPoints
import HodgeFermatFlagFibresJoin

/-! # The punctured four-dimensional affine Pham join -/

namespace OMA.FermatFourfold.AffineSkeleton

/-- The 32-barycentre deletion specializes the general contraction to five coordinates. -/
theorem punctureComplement_contractible : ContractibleSpace (puncturesᶜ : Set (skeleton 5)) :=
  PuncturedJoin.punctureComplement_contractible 4

end OMA.FermatFourfold.AffineSkeleton
