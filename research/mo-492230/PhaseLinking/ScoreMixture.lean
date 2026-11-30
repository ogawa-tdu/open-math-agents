import PhaseLinking.StarSampling
import PhaseLinking.OverlapQuantileDef

/-! Conditional distribution of the observed triangle score given its first two rows. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

/-- The unit-weight triangle optimum as a function of its closure cosine. -/
def scoreOfCos (c : ℝ) : ℝ := 3 * Real.cos (Real.arccos c / 3)

@[fun_prop] theorem measurable_scoreOfCos : Measurable scoreOfCos := by
  unfold scoreOfCos
  fun_prop

private theorem scoreOfCos_cos {a : ℝ} (ha : |a| ≤ Real.pi) :
    scoreOfCos (Real.cos a) = 3 * Real.cos (a/3) := by
  rw [scoreOfCos, ← Real.cos_abs a, Real.arccos_cos (abs_nonneg _) ha,
    ← Real.cos_abs (a/3), abs_div]
  norm_num

theorem raw_triangle_score_eq {m : ℕ} (s : Observations 3 m) :
    optimizedScore (fun _ => 1) s =
      scoreOfCos (rowTriangleCos (standardizedSampleRow s 0)
        (standardizedSampleRow s 1) (standardizedSampleRow s 2)) := by
  let φ := trianglePhases (gram s 0 1) (gram s 1 2) (gram s 2 0)
  have hc : Real.cos (closurePhase φ) = triangleCosine s 0 1 2 := by
    simp only [φ, closurePhase, Real.Angle.cos_toReal, Real.Angle.cos_coe, Fin.sum_univ_three]
    rfl
  have ha : |closurePhase φ| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  rw [raw_rowTriangleCos, ← hc, scoreOfCos_cos ha, optimizedScore_triangle_eq]
  simpa only [Nat.cast_ofNat] using (cycleScore_isGreatest (by decide : 2 ≤ 3) φ).csSup_eq

private theorem phaseProduct_eq_cos_quotient {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phaseProduct a b = Real.cos (b/a).arg := by
  have hunit : conj (phaseUnit a) * phaseUnit a = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [phaseUnit, ha]
  have h : phaseUnit b = phaseUnit a * phaseUnit (b/a) := by
    rw [← phaseUnit_mul, mul_div_cancel₀ _ ha]
  rw [phaseProduct, h, ← mul_assoc, hunit, one_mul, phaseUnit, Complex.div_ofReal_re,
    Complex.cos_arg (div_ne_zero hb ha)]

private def coordinateRow (c s : ℝ) : SampleRow 2 := WithLp.toLp 2 ![(c:ℂ), (s:ℂ)]

private theorem project_coordinateRow (c s : ℝ) (z : SampleRow 2) :
    inner ℂ (coordinateRow c s) z = (c:ℂ) * z 0 + (s:ℂ) * z 1 := by
  simp [PiLp.inner_apply, coordinateRow, Fin.sum_univ_two, mul_comm]

private theorem gaussian_correlated_pair {m : ℕ} (u v : SampleRow m)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r t : ℝ} (hrt : r^2+t^2=1)
    (huv : inner ℂ u v = (r:ℂ)) :
    (stdGaussian (SampleRow m)).map (fun z => (inner ℂ u z, inner ℂ v z)) =
      ((stdGaussian ℂ).prod (stdGaussian ℂ)).map (fun p => (p.1, (r:ℂ)*p.1+(t:ℂ)*p.2)) := by
  have hn : ‖coordinateRow r t‖^2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, coordinateRow, Fin.sum_univ_two, Complex.norm_real, sq_abs] using hrt
  have h := gaussian_projection_pair_law u v (coordinateRow 1 0) (coordinateRow r t)
    (by simp [hu, coordinateRow, EuclideanSpace.norm_eq, Fin.sum_univ_two])
    (by rw [hv]; nlinarith [norm_nonneg (coordinateRow r t)])
    (by rw [project_coordinateRow]; simpa [coordinateRow] using huv)
  rw [← stdComplex_coordinate_pair_law, Measure.map_map (by fun_prop) (by fun_prop)]
  apply h.trans
  congr 1
  funext z
  simp [project_coordinateRow]

/-- Given the first two noncollinear, nonorthogonal rows, only their normalized
overlap and an independent ratio of two standard planar Gaussians determine
the law of the optimized score. -/
theorem conditional_triangle_score_law {m : ℕ} (x y : SampleRow m)
    (hxy : inner ℂ x y ≠ 0) (hlt : ‖inner ℂ x y‖ / (‖x‖*‖y‖) < 1) :
    (stdGaussian (SampleRow m)).map (fun z => scoreOfCos (rowTriangleCos x y z)) =
      ((stdGaussian ℂ).prod (stdGaussian ℂ)).map (fun p =>
        shiftedScore (‖inner ℂ x y‖ / (‖x‖*‖y‖)) (p.2 / p.1)) := by
  let r := ‖inner ℂ x y‖ / (‖x‖*‖y‖)
  let t := Real.sqrt (1-r^2)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := hlt
  have ht0 : 0 < 1-r^2 := by nlinarith [sq_lt_sq' (by linarith : -1 < r) hr1]
  have ht : 0 < t := Real.sqrt_pos.mpr ht0
  have hrt : r^2+t^2=1 := by dsimp [t]; rw [Real.sq_sqrt ht0.le]; ring
  obtain ⟨u,v,hu,hv,huv,hphase⟩ := aligned_triangle_rows x y hxy
  have hn (w : SampleRow m) (hw : ‖w‖ = 1) : w ≠ 0 := by
    rintro rfl; simp at hw
  let F := fun p : ℂ × ℂ => angleScore (p.2 / p.1)
  have hF : Measurable F := by dsimp [F, angleScore]; fun_prop
  have hrows := gaussian_correlated_pair u v hu hv hrt huv
  have hmap := congrArg (Measure.map F) hrows
  rw [Measure.map_map hF (by fun_prop), Measure.map_map hF (by fun_prop)] at hmap
  calc
    _ = _ := Measure.map_congr (g := F ∘ (fun z => (inner ℂ u z, inner ℂ v z))) (by
      filter_upwards [hphase, inner_row_ae_ne_zero (hn u hu), inner_row_ae_ne_zero (hn v hv)]
        with z hz hu' hv'
      rw [hz, phaseProduct_eq_cos_quotient hu' hv', scoreOfCos_cos]
      · rfl
      · exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
    _ = _ := hmap
    _ = _ := by
      apply Measure.map_congr
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.tendsto_ae scalar_ae_ne_zero] with p hp
      change angleScore (((r:ℂ)*p.1+(t:ℂ)*p.2)/p.1) = shiftedScore r (p.2 / p.1)
      have he : ((r:ℂ)*p.1+(t:ℂ)*p.2)/p.1 =
          (t:ℂ) * (p.2 / p.1 + ((r/t : ℝ):ℂ)) := by
        have hp0 : p.1 ≠ 0 := hp
        have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        rw [Complex.ofReal_div r t, add_div, mul_div_assoc, div_self hp0, mul_one, mul_add,
          mul_div_cancel₀ _ ht', mul_div_assoc, add_comm]
      rw [he, angleScore, Complex.arg_real_mul _ ht]
      rfl

end
end PhaseLinking
