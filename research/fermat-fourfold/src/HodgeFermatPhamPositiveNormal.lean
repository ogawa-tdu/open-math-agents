import HodgeFermatPhamPositiveVertex
import HodgeFermatPhamPositiveOrientation
import HodgeFermatPhamLocalRays

/-! The normal map in the actual homogeneous representative of a Pham chamber. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open StandardPlane
noncomputable section

def signedRadius (s : Finset (Fin 5)) (t : BarySimplex 4) (j : Fin 5) : ℝ :=
  (axisSign s j : ℝ) * realCoordinates (affine t) j

private theorem radius_nonneg (t : BarySimplex 4) (j : Fin 5) :
    0 ≤ realCoordinates (affine t) j :=
  mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos _) _).le) (sq_nonneg _)

theorem positiveCone_coordinate (s : Finset (Fin 5)) (t : BarySimplex 4) (j : Fin 5) :
    LocalRays.cone (signedRadius s t j) = 2 * positiveVector s t j.succ := by
  change _ = 2 * (positivePhase s j * (realCoordinates (affine t) j : ℂ))
  by_cases h : j ∈ s
  · simp only [signedRadius,axisSign,h,if_true,Int.cast_neg,Int.cast_one,neg_one_mul]
    rw [LocalRays.cone_nonpos (neg_nonpos.mpr (radius_nonneg t j)),
      Complex.real_smul, LocalRays.conj_eta_eq_phase]
    simp [positivePhase,h]
    ring
  · simp only [signedRadius,axisSign,h,if_false,Int.cast_one,one_mul]
    rw [LocalRays.cone_nonneg (radius_nonneg t j),Complex.real_smul,LocalRays.eta_eq_phase]
    simp [positivePhase,h]
    ring

def pairedRadii (s : Finset (Fin 5)) (t : BarySimplex 4) : Fin 2 → ℂ :=
  ![⟨signedRadius s t 0,signedRadius s t 2⟩,⟨signedRadius s t 1,signedRadius s t 4⟩]

theorem positiveNormal_components (s : Finset (Fin 5)) (t : BarySimplex 4) :
    LocalRays.normal (pairedRadii s t 0) =
        2 * (cubicRoot ^ 2 * positiveVector s t 1 + positiveVector s t 3) ∧
    LocalRays.normal (pairedRadii s t 1) =
        2 * (cubicRoot ^ 2 * positiveVector s t 2 + positiveVector s t 5) := by
  constructor
  · change LocalRays.cone (signedRadius s t 2) - LocalRays.eta * LocalRays.cone (signedRadius s t 0) = _
    rw [positiveCone_coordinate,positiveCone_coordinate,LocalRays.eta_eq_phase]
    change 2 * positiveVector s t 3 - -cubicRoot ^ 2 * (2 * positiveVector s t 1) = _
    ring
  · change LocalRays.cone (signedRadius s t 4) - LocalRays.eta * LocalRays.cone (signedRadius s t 1) = _
    rw [positiveCone_coordinate,positiveCone_coordinate,LocalRays.eta_eq_phase]
    change 2 * positiveVector s t 5 - -cubicRoot ^ 2 * (2 * positiveVector s t 2) = _
    ring

def normalChartScale : ℂ := (2 * projectionScale * cubicRoot ^ 2)⁻¹

theorem normalChartScale_ne : normalChartScale ≠ 0 := by
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) projectionScale_ne)
    (pow_ne_zero _ (primitive_cubicRoot.ne_zero (by decide))))

/-- Chart coordinates of the completed normal projection defining the official
intersection functional, for every chamber point in its projection domain. -/
theorem positiveNormalProjection_rep (s : Finset (Fin 5)) (t : BarySimplex 4)
    (x : projectionDomain) (hx : x.val = (PlaneTransport.normalizeCubic (yangYuPlane 0)
      ⟨dsOrderedChamber false s t,positiveChamber_mem_cubic s t⟩).val) :
    (normalProjection x).val = projPt ![1,
      normalChartScale * LocalRays.normal (pairedRadii s t 0),
      normalChartScale * LocalRays.normal (pairedRadii s t 1)] := by
  let v := positiveVector s t
  let w := PlaneTransport.normalizeVector (yangYuPlane 0) v
  have hv : v ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have hz : cubicRoot ^ 2 ≠ 0 := pow_ne_zero _ (primitive_cubicRoot.ne_zero (by decide))
  have hw₀ : w 0 = cubicRoot ^ 2 := by change cubicRoot ^ 2 * 1 = _; rw [mul_one]
  have hw : w ≠ 0 := fun e => hz (hw₀.symm.trans (congrFun e 0))
  have hr : projPt w = x.val := by
    rw [hx,PlaneTransport.normalize_rep _ _ hv (dsOrderedChamber_false_rep s t).symm]
  rw [normalProjection_rep x w hw hr]
  conv_rhs => rw [← OMA.ProjectorCells.projector_scale _ hz]
  apply congrArg projPt
  obtain ⟨h₁,h₂⟩ := positiveNormal_components s t
  have cancel (a k d : ℂ) (hk : k ≠ 0) (hd : d ≠ 0) :
      a/d = k * ((2*d*k)⁻¹ * (2*a)) := by field_simp
  funext i
  fin_cases i
  · simpa [projectionVector] using hw₀
  · change (cubicRoot ^ 2 * v 1 + 1 * v 3) / projectionScale =
      cubicRoot ^ 2 * (normalChartScale * LocalRays.normal (pairedRadii s t 0))
    rw [h₁]
    simp only [one_mul]
    exact cancel _ _ _ hz projectionScale_ne
  · change (cubicRoot ^ 2 * v 2 + 1 * v 5) / projectionScale =
      cubicRoot ^ 2 * (normalChartScale * LocalRays.normal (pairedRadii s t 1))
    rw [h₂]
    simp only [one_mul]
    exact cancel _ _ _ hz projectionScale_ne

end
end OMA.FermatFourfold.Pham
