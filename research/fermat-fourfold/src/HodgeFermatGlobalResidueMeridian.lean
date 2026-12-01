import HodgeFermatGlobalResidueMixed
import HodgeFermatResidueComparison

/-! # The global mixed form is the normalized meridian coefficient -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture
noncomputable section
set_option maxRecDepth 4096

def normalized (z : V) : V := (mass z : ℂ)⁻¹ • normal z

theorem normalized_first (z : V) (hz : z ≠ 0) : MovingResidue.first z (normalized z) = 1 := by
  have hm : (mass z : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  have hs : ∑ i, z i^2 * star (z i)^2 = (mass z : ℂ) := by
    unfold mass
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_conj_mul_self]
    change _ = (star (z j) * z j)^2
    ring
  simp only [MovingResidue.first,normalized,Pi.smul_apply,smul_eq_mul,normal]
  trans (mass z : ℂ)⁻¹ * ∑ i, z i^2 * star (z i)^2
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [hs,inv_mul_cancel₀ hm]

theorem normalized_second (z : V) :
    MovingResidue.second z (normalized z) = (mass z : ℂ)⁻¹^2 * contraction z := by
  simp only [MovingResidue.second,normalized,normal,Pi.smul_apply,smul_eq_mul,mul_pow,contraction,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dnormal (z v : V) : fderiv ℝ normal z v = (2 : ℂ) • antiDirection z v := by
  funext i
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i
  let C := Complex.conjCLE.toContinuousLinearMap.comp P
  have hl := P.hasFDerivAt.comp z (((normal_smooth 1).differentiable (by simp) z).hasFDerivAt)
  have hr := (C.hasFDerivAt (x := z)).pow 2
  have he : P ∘ normal = fun x => (C x)^2 := rfl
  rw [he] at hl
  have H := congrArg (fun L : V →L[ℝ] ℂ => L v) (hl.fderiv.symm.trans hr.fderiv)
  change fderiv ℝ normal z v i = 2 * (antiDirection z v i)
  rw [antiDirection_apply]
  simpa [P,C,smul_eq_mul,mul_assoc] using H

theorem inverseMass_differentiable (z : V) (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun x : V => (mass x : ℂ)⁻¹) z := by
  have h : (mass z : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  exact (Complex.ofRealCLM.differentiableAt.comp z
    (((mass_smooth 1).differentiable (by simp) z))).inv h

theorem normalized_smoothAt (r : ℕ) (z : V) (hz : z ≠ 0) : ContDiffAt ℝ r normalized z := by
  have hm : (mass z : ℂ) ≠ 0 := by exact_mod_cast mt (mass_eq_zero_iff z).mp hz
  have hinv : ContDiffAt ℝ r (fun x : V => (mass x : ℂ)⁻¹) z :=
    ((Complex.ofRealCLM.contDiff.comp (mass_smooth r)).contDiffAt).fun_inv hm
  exact hinv.smul (normal_smooth r).contDiffAt

theorem normalized_differentiableAt (z : V) (hz : z ≠ 0) : DifferentiableAt ℝ normalized z :=
  (normalized_smoothAt 1 z hz).differentiableAt (by simp)

theorem normalized_derivative (z : V) (hz : z ≠ 0) (v : V) :
    fderiv ℝ normalized z v = ((2 : ℂ) / (mass z : ℂ)) • antiDirection z v +
      fderiv ℝ (fun x : V => (mass x : ℂ)⁻¹) z v • normal z := by
  have hn := ((normal_smooth 1).differentiable (by simp) z).hasFDerivAt
  have h := (inverseMass_differentiable z hz).hasFDerivAt.smul hn
  rw [show fderiv ℝ normalized z = _ from h.fderiv]
  change (mass z : ℂ)⁻¹ • (fderiv ℝ normal z v) + _ = _
  rw [dnormal,smul_smul,div_eq_mul_inv,mul_comm (mass z : ℂ)⁻¹]
  rfl

private theorem contraction_scale (z n : V) (c : ℂ) :
    MovingResidue.contraction z (c • n) = c • MovingResidue.contraction z n := by
  simp only [MovingResidue.contraction, map_smul]

private theorem insert_update (v : Fin 4 → V) (i : Fin 4) (w : V) :
    Function.update v i w = i.insertNth w (i.removeNth v) := (Fin.insertNth_removeNth ..).symm

theorem numerator_eq_update (z : V) (v : Fin 4 → V) :
    numerator z v = ∑ i, MovingResidue.contraction z (normal z)
      (Function.update v i (antiDirection z (v i))) := by
  rw [numerator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [insert_update,ContinuousAlternatingMap.map_insertNth,MovingResidue.contraction_apply]

private theorem zero_normal (z : V) (v : Fin 4 → V) (i : Fin 4) :
    MovingResidue.contraction z (normal z) (Function.update v i (normal z)) = 0 := by
  rw [insert_update,ContinuousAlternatingMap.map_insertNth,MovingResidue.contraction_apply]
  let M : Matrix (Fin 6) (Fin 6) ℂ := Matrix.vecCons z (Matrix.vecCons (normal z)
      (Matrix.vecCons (normal z) (i.removeNth v)))
  have hr : M.det = 0 := Matrix.det_zero_of_row_eq (by decide : (1 : Fin 6) ≠ 2)
    (show M 1 = M 2 from rfl)
  rw [hr,smul_zero]

theorem normalized_coefficient (z : V) (hz : z ≠ 0) (v : Fin 4 → V) :
    MovingResidue.coefficient z (normalized z) v (fun i => fderiv ℝ normalized z (v i)) =
      homogeneous z v + holomorphicComponent z v := by
  let s := (mass z : ℂ)
  have he (i : Fin 4) :
      MovingResidue.contraction z (normalized z) (Function.update v i (fderiv ℝ normalized z (v i))) =
        (s⁻¹ * (2/s)) * MovingResidue.contraction z (normal z) (Function.update v i (antiDirection z (v i))) := by
    rw [normalized_derivative _ hz]
    simp only [normalized,contraction_scale,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
      ContinuousAlternatingMap.map_update_add,ContinuousAlternatingMap.map_update_smul,zero_normal,
      mul_zero,add_zero]
    ring
  rw [MovingResidue.coefficient]
  simp only [he,← Finset.mul_sum,← numerator_eq_update,normalized_second]
  simp only [normalized,contraction_scale,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  simp only [homogeneous,holomorphicComponent,correctionNumerator,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,baseFour_apply,MovingResidue.contraction_apply,s]
  ring

/-- On the Fermat cone, the evaluation of the *global ambient mixed form*
on projected tangent lifts equals the positively oriented integral of the
projective double-pole form on the actual normalized normal meridian. -/
theorem mixed_meridian (z : V) (hz : z ≠ 0) (hF : fermatValue z = 0) (v : Fin 4 → V)
    {R : ℝ} (hr : 0 < R)
    (hp : ∀ t ∈ Metric.closedBall (0 : ℂ) R, MovingResidue.factor z (normalized z) t ≠ 0) :
    (circleIntegral (fun t : ℂ => doublePole (z + t • normalized z)
      (Matrix.vecCons (normalized z) (fun i => v i + t • fderiv ℝ normalized z (v i)))) 0 R) /
      (2 * Real.pi * Complex.I) = mixed (projPt z) (fun j => fderiv ℝ (@projPt 5) z (v j)) := by
  rw [MovingResidue.meridian_integral _ _ _ _ hF (normalized_first z hz) hr hp,normalized_coefficient _ hz]
  simp only [mixed,Pi.add_apply,ContinuousAlternatingMap.add_apply,form_projector _ hz,
    correction_projector _ hz]

end
end OMA.FermatFourfold.Pham.GlobalResidue
