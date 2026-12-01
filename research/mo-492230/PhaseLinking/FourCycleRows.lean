import PhaseLinking.FourWalk
import PhaseLinking.FourCyclePaths
import PhaseLinking.NonrealTriangle

/-! Transport the four-edge closure to four independent standard Gaussian rows. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate
noncomputable section

theorem rawFourRows_preserves (m : ℕ) :
    MeasurePreserving (fun z : Observations 4 m => (standardizedSampleRow z 0,
      standardizedSampleRow z 2, standardizedSampleRow z 1, standardizedSampleRow z 3))
      (noiseLaw 4 m) ((stdGaussian (SampleRow m)).prod ((stdGaussian (SampleRow m)).prod
        ((stdGaussian (SampleRow m)).prod (stdGaussian (SampleRow m))))) := by
  let μ := stdGaussian (SampleRow m)
  have ht := ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 1)
  have h := ((MeasurePreserving.id μ).prod ht).comp (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) 0)
  exact h.comp (standardizedRows_preserves 4 m)

private theorem cosine_four_args {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Real.cos (a.arg+b.arg+c.arg+d.arg) = (phaseUnit a * phaseUnit b * phaseUnit c * phaseUnit d).re := by
  have hang : ((a.arg+b.arg+c.arg+d.arg : ℝ) : Real.Angle) = ((a*b*c*d).arg : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle (mul_ne_zero (mul_ne_zero ha hb) hc) hd,
        Complex.arg_mul_coe_angle (mul_ne_zero ha hb) hc, Complex.arg_mul_coe_angle ha hb]
    simp only [Real.Angle.coe_add]
  have he := congrArg Real.Angle.cos hang
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe, Complex.cos_arg (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)] at he
  rw [← phaseUnit_mul, ← phaseUnit_mul, ← phaseUnit_mul]
  simpa only [phaseUnit, Complex.div_ofReal_re] using he

private theorem raw_fourRowClosure {m : ℕ} (z : Observations 4 m)
    (h01 : gram z 0 1 ≠ 0) (h12 : gram z 1 2 ≠ 0)
    (h23 : gram z 2 3 ≠ 0) (h30 : gram z 3 0 ≠ 0) :
    fourWalk z 0 1 2 3 = fourRowClosure (standardizedSampleRow z 0) (standardizedSampleRow z 2)
      (standardizedSampleRow z 1) (standardizedSampleRow z 3) := by
  have h (i j : Fin 4) :
      phaseUnit (inner ℂ (standardizedSampleRow z i) (standardizedSampleRow z j)) = phaseUnit (gram z j i) := by
    rw [inner_standardizedSampleRow, phaseUnit_mul]
    have ht : phaseUnit (2:ℂ) = 1 := by norm_num [phaseUnit]
    rw [ht, one_mul]
  have hc (i j : Fin 4) : conj (phaseUnit (gram z i j)) = phaseUnit (gram z j i) := by
    rw [conj_phaseUnit, gram_reverse z i j]
  change Real.cos (_+_+_+_) = _
  rw [cosine_four_args h01 h12 h23 h30]
  simp only [fourRowClosure, rowPath, h, map_mul, Complex.conj_conj]
  rw [hc, hc]
  congr 1
  ring

theorem fourCycleMean_eq_rows (k : ℕ) :
    fourCycleMean (k+2) = ∫ p : SampleRow (k+2) × SampleRow (k+2) × SampleRow (k+2) × SampleRow (k+2),
      fourRowClosure p.1 p.2.1 p.2.2.1 p.2.2.2 ∂(stdGaussian (SampleRow (k+2))).prod
        ((stdGaussian (SampleRow (k+2))).prod ((stdGaussian (SampleRow (k+2))).prod (stdGaussian (SampleRow (k+2))))) := by
  have hp := rawFourRows_preserves (k+2)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (show Measurable (fun p : SampleRow (k+2) × SampleRow (k+2) × SampleRow (k+2) × SampleRow (k+2) =>
      fourRowClosure p.1 p.2.1 p.2.2.1 p.2.2.2) by unfold fourRowClosure rowPath; fun_prop).aestronglyMeasurable]
  let r : Fin 3 ↪ Fin 4 := ⟨![0,1,2], by decide⟩
  let s : Fin 3 ↪ Fin 4 := ⟨![2,3,0], by decide⟩
  have hr := (noiseLaw_select_rows (m := k+2) r).quasiMeasurePreserving.tendsto_ae (ae_raw_triangle_edges_ne_zero (k+1))
  have hs := (noiseLaw_select_rows (m := k+2) s).quasiMeasurePreserving.tendsto_ae (ae_raw_triangle_edges_ne_zero (k+1))
  apply integral_congr_ae
  filter_upwards [hr, hs] with z hz hw
  exact raw_fourRowClosure z hz.1 hz.2.1 hw.1 hw.2.1

end
end PhaseLinking
