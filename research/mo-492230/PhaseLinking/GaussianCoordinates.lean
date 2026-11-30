import PhaseLinking.GaussianRadius
import PhaseLinking.EnergyRatio

/-! Coordinate laws for an isotropic Gaussian vector in complex dimension two. -/

open MeasureTheory ProbabilityTheory

namespace PhaseLinking

noncomputable section

/-- A standard Gaussian in complex Euclidean space is a vector of independent
standard planar Gaussians (real and imaginary parts each have variance one). -/
theorem stdComplexVec_eq_product {n : ℕ} :
    (Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin n)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℂ (Fin n))
  ext t
  rw [charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  simp only [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq t, Complex.ofReal_sum]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem stdComplex_coordinate_pair_law :
    (stdGaussian (EuclideanSpace ℂ (Fin 2))).map (fun z => (z 0, z 1)) =
      (stdGaussian ℂ).prod (stdGaussian ℂ) := by
  rw [← stdComplexVec_eq_product, Measure.map_map]
  · exact (measurePreserving_finTwoArrow (stdGaussian ℂ)).map_eq
  · fun_prop
  · exact (MeasurableEquiv.toLp 2 _).measurable

/-- The two half squared coordinate norms are independent unit-rate exponentials. -/
theorem stdComplex_coordinate_energy_law :
    (stdGaussian (EuclideanSpace ℂ (Fin 2))).map (fun z => (‖z 0‖ ^ 2 / 2, ‖z 1‖ ^ 2 / 2)) =
      (expMeasure 1).prod (expMeasure 1) := by
  let e : ℂ → ℝ := fun z => ‖z‖ ^ 2 / 2
  have he : Measurable e := by dsimp [e]; fun_prop
  have h : (stdGaussian ℂ).map e = expMeasure 1 := half_sq_norm_stdGaussian
  rw [← h, Measure.map_prod_map _ _ he he, ← stdComplex_coordinate_pair_law, Measure.map_map
    (he.prodMap he) (by fun_prop)]
  rfl

/-- The fraction of a two-look Gaussian row's energy in a given coordinate is uniform. -/
theorem stdComplex_coordinate_fraction_law :
    (stdGaussian (EuclideanSpace ℂ (Fin 2))).map (fun z => ‖z 1‖ ^ 2 / ‖z‖ ^ 2) =
      unitIntervalLaw := by
  rw [← exponential_ratio_law, ← stdComplex_coordinate_energy_law, Measure.map_map]
  · congr 1
    funext z
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq z, Fin.sum_univ_two]
    rw [← add_div, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · fun_prop
  · fun_prop

end

end PhaseLinking
