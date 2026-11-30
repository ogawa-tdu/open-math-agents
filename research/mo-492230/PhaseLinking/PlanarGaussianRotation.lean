import PhaseLinking.GaussianCoordinates

namespace PhaseLinking

open MeasureTheory ProbabilityTheory
noncomputable section

private abbrev PairSpace := EuclideanSpace ℂ (Fin 2)

private def mix (a b : ℝ) (z : PairSpace) : PairSpace :=
  WithLp.toLp 2 ![(a : ℂ) * z 0 + (b : ℂ) * z 1, (b : ℂ) * z 0 - (a : ℂ) * z 1]

private theorem mix_invol {a b : ℝ} (h : a^2+b^2=1) (z : PairSpace) :
    mix a b (mix a b z) = z := by
  have hc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast h
  ext i
  fin_cases i <;> simp [mix]
  · linear_combination z 0 * hc
  · linear_combination z 1 * hc

private def gaussianMixer {a b : ℝ} (h : a^2+b^2=1) : PairSpace ≃ₗᵢ[ℝ] PairSpace where
  toFun := mix a b
  invFun := mix a b
  left_inv := mix_invol h
  right_inv := mix_invol h
  map_add' z w := by ext i; fin_cases i <;> simp [mix] <;> ring
  map_smul' c z := by ext i; fin_cases i <;> simp [mix, Complex.real_smul] <;> ring
  norm_map' z := by
    change ‖mix a b z‖ = ‖z‖
    have hn : ‖mix a b z‖^2 = ‖z‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq]
      simp [mix, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      linear_combination ((z 0).re^2+(z 0).im^2+(z 1).re^2+(z 1).im^2) * h
    nlinarith [norm_nonneg (mix a b z), norm_nonneg z]

/-- The two components of an orthogonal real mixing of independent circular
Gaussians are again independent with the original law. -/
theorem planar_gaussian_pair_mixing {a b : ℝ} (h : a^2+b^2=1) :
    ((stdGaussian ℂ).prod (stdGaussian ℂ)).map (fun p : ℂ × ℂ =>
      ((a:ℂ)*p.1+(b:ℂ)*p.2, (b:ℂ)*p.1-(a:ℂ)*p.2)) = (stdGaussian ℂ).prod (stdGaussian ℂ) := by
  rw [← stdComplex_coordinate_pair_law, Measure.map_map (by fun_prop) (by fun_prop)]
  let ev := fun z : PairSpace => (z 0,z 1)
  have hm : Measurable ev := by dsimp [ev]; fun_prop
  have him := stdGaussian_map (gaussianMixer h)
  change (stdGaussian PairSpace).map (ev ∘ gaussianMixer h) = (stdGaussian PairSpace).map ev
  rw [← Measure.map_map hm (gaussianMixer h).continuous.measurable, him]

end
end PhaseLinking
