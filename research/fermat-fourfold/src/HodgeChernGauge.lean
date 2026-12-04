import HodgeChernCocycle

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
variable {n : ℕ} {X : Set (HSpace n)}

noncomputable def changeFrameOne (F G : FrameSystem X) (s : Simplex 1 (HSpace n)) : ℚ := by
  classical
  exact if hs : Supported X s then periodCoefficient (logIncrement (frameRatio (F s hs) (G s hs)))
    else 0

/-- Changing any of the homogeneous lifts used by the construction changes the
rational representative by this explicit supported coboundary. -/
theorem chernCochain_change (F G : FrameSystem X) {s : Simplex 2 (HSpace n)}
    (hs : Supported X s) : chernCochain G s - chernCochain F s =
      coboundaryOne (changeFrameOne F G) s := by
  let u := F s hs
  let A (i : Fin 3) := F _ (face_supported hs i)
  let B (i : Fin 3) := G _ (face_supported hs i)
  have e (i : Fin 3) : changeFrameOne F G (simplexFace s i) =
      periodCoefficient (logIncrement (frameRatio (A i) (B i))) := by
    rw [changeFrameOne,dif_pos (face_supported hs i)]
  rw [chernCochain_eq G hs u,chernCochain_eq F hs u]
  change periodCoefficient (triangleValue u B) - periodCoefficient (triangleValue u A) = _
  rw [triangleValue_change_edges u A B]
  simp only [coboundaryOne,e,map_add,map_sub]
  ring

end OMA.Chern
