import HodgeFermatDolbeaultTop
import HodgeFermatKoppelmanSmoothTop

/-! Vanishing of the smooth Dolbeault cohomology of the Fermat cubic
fourfold in bidegree (0,4), using its projective Koppelman operator. -/
namespace OMA.FermatFourfold.Pham.FermatDolbeault
open KoppelmanOff
noncomputable section

/-- Every smooth global (0,4) form admits a smooth global (0,3)
primitive for the chartwise Dolbeault differential. -/
theorem dbar_surjective : Function.Surjective dbar :=
  dbar_surjective_of_smooth projectiveTopHomotopy_smooth

theorem dbar_range_eq_top : LinearMap.range dbar = ⊤ :=
  LinearMap.range_eq_top.mpr dbar_surjective

/-- The smooth quotient of closed (0,4) forms by smooth exact forms has
only the zero class. -/
theorem h04_subsingleton : Subsingleton H04 :=
  h04_subsingleton_of_surjective dbar_surjective

theorem h04_eq_zero (x : H04) : x = 0 := h04_subsingleton.elim x 0

theorem h04_finrank : Module.finrank ℂ H04 = 0 := by
  let := h04_subsingleton
  exact Module.finrank_zero_of_subsingleton

end
end OMA.FermatFourfold.Pham.FermatDolbeault
