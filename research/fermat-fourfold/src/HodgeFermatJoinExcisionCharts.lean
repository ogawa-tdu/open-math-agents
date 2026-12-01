import HodgeFermatFlagFibresCharts
import HodgeFermatJoinContractionPoints

/-! # Euclidean neighborhoods at the 32 distinguished barycentres -/

namespace OMA.FermatFourfold.AffineSkeleton
noncomputable section

abbrev PositiveWeights := PuncturedJoin.PositiveWeights 4
abbrev openChamber := PuncturedJoin.openChamber (m := 4)
abbrev positiveWeightsEquiv := PuncturedJoin.positiveWeightsEquiv (m := 4)
abbrev chamberCoordinates := PuncturedJoin.chamberCoordinates 4
abbrev chamberCoordinateEquiv := PuncturedJoin.chamberCoordinateEquiv (m := 4)

theorem glue_mem_openChamber (a b : Labels 5) (t : Weights 5) :
    glue (b,t) ∈ openChamber a ↔ b = a ∧ ∀ i, 0 < t.val i :=
  PuncturedJoin.glue_mem_openChamber a b t

theorem openChamber_open (a : Labels 5) : IsOpen (openChamber a) :=
  PuncturedJoin.openChamber_open a

theorem openChamber_disjoint {a b : Labels 5} (h : a ≠ b) : Disjoint (openChamber a) (openChamber b) :=
  PuncturedJoin.openChamber_disjoint h

theorem chamberCoordinates_open : IsOpen chamberCoordinates := PuncturedJoin.chamberCoordinates_open

theorem outerBarycentre_mem_openChamber (b : Fin 5 → Fin 2) :
    outerBarycentre b ∈ openChamber (outerLabels b) :=
  PuncturedJoin.outerBarycentre_mem_openChamber b

end
end OMA.FermatFourfold.AffineSkeleton
