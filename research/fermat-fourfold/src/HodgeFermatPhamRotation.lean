import HodgeFermatPhamAffinePeriod
import HodgeFermatPeriodAction

/-! # Cubic rotation acts on the affine Pham form by its primitive character -/

namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

noncomputable section

private def firstWeight (i : Fin 5) : ℂ := if i = 0 then cubicRoot else 1

private theorem last_rotate (p : HSpace 5) :
    rotateAmbient p (Fin.last 5,Fin.last 5) = p (Fin.last 5,Fin.last 5) := by
  change ((1 : ℂ) * star 1) * _ = _
  simp

private theorem read_rotate (i : Fin 5) (p : HSpace 5) :
    readCoord i (rotateAmbient p) = firstWeight i * readCoord i p := by
  unfold readCoord
  rw [last_rotate]
  have hn : rotateAmbient p (i.castSucc, Fin.last 5) = firstWeight i * p (i.castSucc,Fin.last 5) := by
    change ((if i.castSucc = (0 : Fin 6) then cubicRoot else 1) * star (1 : ℂ)) * _ = _
    fin_cases i <;> simp [firstWeight]
  rw [hn]
  ring

private theorem tangent_rotate (i : Fin 5) (p v : HSpace 5) (hp : p (Fin.last 5,Fin.last 5) ≠ 0) :
    fderiv ℝ (readCoord i) (rotateAmbient p) (rotateAmbient v) =
      firstWeight i * fderiv ℝ (readCoord i) p v := by
  let B : ℂ →L[ℝ] ℂ := firstWeight i • ContinuousLinearMap.id ℝ ℂ
  have he : readCoord i ∘ rotateAmbient = B ∘ readCoord i := funext (read_rotate i)
  have hR := (readCoord_differentiableAt i _ (by rwa [last_rotate])).hasFDerivAt.comp p
    rotateAmbient.hasFDerivAt
  have hB := B.hasFDerivAt.comp p (readCoord_differentiableAt i p hp).hasFDerivAt
  rw [he] at hR
  exact congrArg (fun L : HSpace 5 →L[ℝ] ℂ => L v) (hR.fderiv.symm.trans hB.fderiv)

private theorem affineForm_zero_off_chart (p : HSpace 5) (hp : p (Fin.last 5, Fin.last 5) = 0)
    (v : Fin 4 → HSpace 5) : affineForm p v = 0 := by
  rw [affineForm_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  change readCoord j p = 0
  rw [readCoord,hp,div_zero]

/-- The totalized chart representative has the cubic character everywhere.
At the hyperplane at infinity its radial coordinate is zero. This identity is
pointwise and imposes no global smoothness assertion at the hyperplane. -/
theorem affineForm_eigen : linearPullback rotateAmbient affineForm = cubicRoot • affineForm := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [linearPullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Pi.smul_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  by_cases hp : p (Fin.last 5,Fin.last 5) = 0
  · rw [affineForm_zero_off_chart _ (by rwa [last_rotate]),affineForm_zero_off_chart p hp,mul_zero]
  let A : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vecCons (fun i => readCoord i p)
    (fun k i => fderiv ℝ (readCoord i) p (v k))
  rw [affineForm_apply,affineForm_apply]
  have he : Matrix.vecCons (fun i => readCoord i (rotateAmbient p))
      (fun k i => fderiv ℝ (readCoord i) (rotateAmbient p) (rotateAmbient (v k))) =
      Matrix.of (fun j i => firstWeight i * A j i) := by
    funext j i
    cases j using Fin.cases with
    | zero => exact read_rotate i p
    | succ k => exact tangent_rotate i p (v k) hp
  calc
    _ = Matrix.det (Matrix.of fun j i => firstWeight i * A j i) :=
      congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M.det) he
    _ = (∏ i, firstWeight i) * A.det := Matrix.det_mul_row _ _
    _ = _ := by simp [firstWeight,A]

/-- Rotation on the actual official smooth cycle supplies the second period value. -/
theorem rotate_cycle_affineForm_period :
    period affineForm (moveChain rotateCubic 4 cycle.val) = cubicRoot * period affineForm cycle.val :=
  period_rotate_of_eigenform affineForm cubicRoot (fun p _ => congrFun affineForm_eigen p) _
    cycle_smooth cycle.property.1

end
end OMA.FermatFourfold.Pham
