import HodgeFermatKoppelmanTargetOverlapAlgebra
import HodgeFermatKoppelmanLiftTransition
import HodgeFermatKoppelmanProjective
import HodgeFermatKoppelmanLocalOverlap

/-! Covariance in the evaluation chart of the Fermat projective Leray
kernel. The proof uses the derivative of the transition at its moving point. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli ContinuousAlternatingMap
noncomputable section
set_option maxRecDepth 4096

/-- Pulling the kernel in the second target chart back along the holomorphic
transition gives the first representative. This holds even at the diagonal
with the totalized value used in the integral. -/
theorem lerayChartForm_target_overlap (A B C : ProjectiveChart) (a : V) {y : V}
    (hy : y ∈ (B.transition C).source) :
    B.pullThree C (lerayChartForm A C a) y = lerayChartForm A B a y := by
  let T := B.transition C
  let s := B.liftScale C y
  have hs : s ≠ 0 := inv_ne_zero (B.transition_pivot_ne C hy)
  have hB := ((B.hol.2.1 y hy.1).differentiableAt (B.hol.1.mem_nhds hy.1)).hasFDerivAt
  have hy' : T y ∈ C.target := (T.map_source hy).1
  have hC := ((C.hol.2.1 _ hy').differentiableAt (C.hol.1.mem_nhds hy')).hasFDerivAt
  have hT := (B.transition_hol C hy).hasFDerivAt
  apply ContinuousAlternatingMap.ext
  intro v
  let u (i : Fin 3) := star (fderiv ℂ B.lift y (v i))
  let q (i : Fin 3) := star (fderiv ℂ (B.liftScale C) y (v i))
  have hrows : (fun i : Fin 3 =>
      star (fderiv ℝ C.lift (T y) (fderiv ℝ T y (v i)))) =
      fun i => star s • u i + q i • star (B.lift y) := by
    funext i
    rw [(hC.restrictScalars ℝ).fderiv,(hT.restrictScalars ℝ).fderiv]
    change star (fderiv ℂ C.lift (T y) (fderiv ℂ T y (v i))) = _
    rw [B.lift_transition_deriv C hy, star_add, star_smul, star_smul]
  have hu : (fun i : Fin 3 => star (fderiv ℝ B.lift y (v i))) = u := by
    rw [(hB.restrictScalars ℝ).fderiv]
    rfl
  change (-6 * KoppelmanLeray.residueFactor A a) *
      polarizedKernel A.pivot (A.lift a) (C.lift (T y)) (star (C.lift (T y)))
        (fun i => star (fderiv ℝ C.lift (T y) (fderiv ℝ T y (v i)))) =
    (-6 * KoppelmanLeray.residueFactor A a) *
      polarizedKernel A.pivot (A.lift a) (B.lift y) (star (B.lift y))
        (fun i => star (fderiv ℝ B.lift y (v i)))
  rw [hu, hrows, B.lift_transition C hy, star_smul]
  exact congrArg ((-6 * KoppelmanLeray.residueFactor A a) * ·)
    (polarizedKernel_target_overlap A.pivot (A.lift a) (B.lift y) (star (B.lift y))
      hs (by simpa using hs) u q)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
