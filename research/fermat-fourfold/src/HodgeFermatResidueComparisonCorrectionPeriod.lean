import HodgeFermatResidueComparisonWeight
import HodgeFermatResidueChamberChain
import HodgeFermatResidueComparisonPeriodLinear

/-! # The nonvanishing projective correction period on the closed Pham cycle -/
namespace OMA.FermatFourfold.Pham.CorrectionDensity
open OMA.S_wp_hodge_conjecture AffineTransgression ResidueChart MeasureTheory
noncomputable section
set_option maxRecDepth 4096

private theorem coordinate_derivative (s : Finset (Fin 5)) (t w : Param 4) (i : Fin 5) :
    fderiv ℝ (parametrization s) t w i =
      phase s i * (fderiv ℝ (fun x => realCoordinates x i) t w : ℂ) := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i
  let L := phase s i • Complex.ofRealCLM
  have hc : ContDiff ℝ 1 (fun x => realCoordinates x i) :=
    ((height_smooth 1).inv (fun x => (Real.rpow_pos_of_pos (mass_pos x) _).ne')).mul ((bary_smooth 1 i).pow 2)
  have hl := P.hasFDerivAt.comp t (((parametrization_smooth s 1).differentiable (by simp) t).hasFDerivAt)
  have hr := L.hasFDerivAt.comp t ((hc.differentiable (by simp) t).hasFDerivAt)
  change HasFDerivAt (P ∘ parametrization s) _ t at hr
  exact congrArg (fun A : Param 4 →L[ℝ] ℂ => A w) (hl.unique hr)

private theorem frame_chamber (s : Finset (Fin 5)) (t : Param 4) :
    frameDet (parametrization s t) (fun k => fderiv ℝ (parametrization s) t (Pi.single k 1)) =
      cubicRoot^s.card * (density t : ℂ) := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := fun i => Fin.cons (realCoordinates t i)
    (fun k => fderiv ℝ (fun x => realCoordinates x i) t (Pi.single k 1))
  let B : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => phase s i * (A.map (fun x : ℝ => (x : ℂ))) i j
  have he : Matrix.vecCons (parametrization s t) (fun k => fderiv ℝ (parametrization s) t (Pi.single k 1)) =
      B.transpose := by
    funext j i
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact coordinate_derivative s t _ i
  have hd : A.det = density t := affineVolumePullback_eq_density t
  have hp : ∏ i, phase s i = cubicRoot ^ s.card := by simp [phase]
  rw [frameDet,he,Matrix.det_transpose,show B.det = _ from Matrix.det_mul_column _ _,hp,← hd]
  exact congrArg (cubicRoot ^ s.card * ·) (RingHom.map_det Complex.ofRealHom A).symm

theorem simplexPeriod_correction (s : Finset (Fin 5)) :
    simplexPeriod GlobalResidue.correction (chamber s) = cubicRoot ^ s.card *
      ((2/9 : ℂ) * ((∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, weightedDensity x : ℝ) : ℂ)) := by
  unfold simplexPeriod
  rw [← integral_complex_ofReal (f := weightedDensity)
    (μ := volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex 4)),← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun affine_compact.measurableSet
  intro t ht
  have h := extension_values (σ := chamber s) (f := embedding ∘ parametrization s)
    (fun r => (embedding_smooth r).comp (parametrization_smooth s r))
    (fun b => (chamber_coordinate_rep s b).symm) ht
  dsimp only
  rw [h.1,h.2]
  have dh := (parametrization_smooth s 1).differentiable (by simp) t
  have dg := (chartLift_smooth 1).differentiable (by simp) (parametrization s t)
  let g := chartLift ∘ parametrization s
  have he := GlobalResidue.correction_pullback (g := g) (u := t) (chartLift_ne _)
    (dg.comp t dh) (fun k => Pi.single k 1)
  have lift_eq : embedding ∘ parametrization s = fun x => projPt (g x) := rfl
  rw [lift_eq]
  rw [he]
  simp only [g,Function.comp_apply,fderiv_comp t dg dh,ContinuousLinearMap.comp_apply,chartLift_fderiv]
  have hp : phased s (realCoordinates t) = parametrization s t := rfl
  have hw := chart_correction_chamber s (realCoordinates t)
    (fun k => fderiv ℝ (parametrization s) t (Pi.single k 1)) (parametrization_level s t)
    (fun k => parametrization_tangent s t (Pi.single k 1))
  rw [hp] at hw
  rw [hw,frame_chamber]
  simp only [weightedDensity,Complex.ofReal_mul]
  ring

theorem cycle_correction_period :
    period GlobalResidue.correction cycle.val =
      (1 - cubicRoot)^5 * ((2/9 : ℂ) * ((∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4,
        weightedDensity x : ℝ) : ℂ)) := by
  have h := cycle_period GlobalResidue.correction (fun s => by simp [simplexPeriod_correction])
  simpa [simplexPeriod_correction] using h

theorem cycle_correction_period_ne_zero : period GlobalResidue.correction cycle.val ≠ 0 := by
  rw [cycle_correction_period]
  exact mul_ne_zero character_factor_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr integral_weightedDensity_pos.ne'))

/-- The directly extracted (3,1) component has a different period from the
normalized residue, even on the explicit closed smooth cycle. -/
theorem cycle_form_period_ne_mixed : period GlobalResidue.form cycle.val ≠ period GlobalResidue.mixed cycle.val := by
  rw [GlobalResidue.mixed,OMA.SmoothStokes.period_add_of_continuous _ _
    (GlobalResidue.form_smooth 1).continuous (GlobalResidue.correction_smooth 1).continuous _ cycle_smooth]
  exact fun h => cycle_correction_period_ne_zero (by linear_combination -h)

end
end OMA.FermatFourfold.Pham.CorrectionDensity
