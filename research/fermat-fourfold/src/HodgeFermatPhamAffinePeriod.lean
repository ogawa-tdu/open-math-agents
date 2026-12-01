import HodgeFermatPhamChamber
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A nonzero official chain period on the last affine chart

In the chart [y₀:…:y₄:−1] the form is the contraction of dy₀∧…∧dy₄
with the Euler vector field. Its values use the affine-coordinate ratios and
their derivatives on projector space. This computation concerns the affine
representative. Extension as a global smooth projective residue class requires
a comparison across infinity.
-/

namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface MeasureTheory

noncomputable section

private abbrev C5 := Fin 5 → ℂ

def readCoord (i : Fin 5) (p : HSpace 5) : ℂ :=
  -p (i.castSucc,Fin.last 5) / p (Fin.last 5,Fin.last 5)

theorem readCoord_differentiableAt (i : Fin 5) (p : HSpace 5) (h : p (Fin.last 5, Fin.last 5) ≠ 0) :
    DifferentiableAt ℝ (readCoord i) p := by
  have eval (j : Fin 6 × Fin 6) : DifferentiableAt ℝ (fun q : HSpace 5 => q j) p :=
    differentiableAt_apply j _
  change DifferentiableAt ℝ (fun q : HSpace 5 => -q (i.castSucc,Fin.last 5) / q (Fin.last 5,Fin.last 5)) _
  simp only [div_eq_mul_inv]
  exact (eval (i.castSucc,Fin.last 5)).neg.mul ((eval (Fin.last 5,Fin.last 5)).inv h)

private def representative (y : C5) : Fin 6 → ℂ := Fin.snoc y (-1)

private theorem representative_last (y : C5) : representative y (Fin.last 5) = -1 := Fin.snoc_last ..

private theorem rep_den (y : C5) :
    ∑ j, representative y j * star (representative y j) ≠ 0 := by
  apply projPt_den_ne_zero
  intro h
  exact (by norm_num : (-1 : ℂ) ≠ 0) ((representative_last y).symm.trans (congrFun h _))

private theorem read_rep (y : C5) (i : Fin 5) : readCoord i (projPt (representative y)) = y i := by
  unfold readCoord projPt
  simp only [representative_last,star_neg,star_one,mul_neg,mul_one,neg_neg]
  rw [show representative y i.castSucc = y i from Fin.snoc_castSucc ..]
  field_simp
  exact mul_div_cancel_right₀ _ (rep_den y)

private theorem last_diag_ne (s : Finset (Fin 5)) (t : BarySimplex 4) :
    chamber s t (Fin.last 5,Fin.last 5) ≠ 0 := by
  rw [chamber_coordinate_rep]
  let y : C5 := fun i => phase s i * (realCoordinates (affine t) i : ℂ)
  change projPt (representative y) _ ≠ 0
  simp only [projPt,representative_last,star_neg,star_one,neg_mul_neg,one_mul]
  exact div_ne_zero one_ne_zero (rep_den y)

private theorem read_chamber (s : Finset (Fin 5)) (t : BarySimplex 4) (i : Fin 5) :
    readCoord i (chamber s t) = phase s i * (realCoordinates (affine t) i : ℂ) := by
  rw [chamber_coordinate_rep]
  exact read_rep _ _

private def volumeForm : C5 [⋀^Fin 5]→L[ℂ] ℂ := by
  have hc : Continuous (Matrix.det : Matrix (Fin 5) (Fin 5) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := hc }

private theorem volumeForm_apply (v : Fin 5 → C5) : volumeForm v = Matrix.det v := rfl

/-- The affine Gelfand–Leray form in projector coordinates, evaluated using
the totalized coordinate ratios. All evaluations below have nonzero last coordinate. -/
def affineForm : AmbientForm (HSpace 5) 4 := fun p =>
  ((volumeForm.curryLeft (fun i => readCoord i p)).restrictScalars ℝ).compContinuousLinearMap
    (ContinuousLinearMap.pi fun i => fderiv ℝ (readCoord i) p)

theorem affineForm_apply (p : HSpace 5) (v : Fin 4 → HSpace 5) :
    affineForm p v = Matrix.det (Matrix.vecCons (fun i => readCoord i p)
      (fun k i => fderiv ℝ (readCoord i) p (v k))) := by
  let B : HSpace 5 →L[ℝ] C5 := ContinuousLinearMap.pi fun i => fderiv ℝ (readCoord i) p
  let y : C5 := fun i => readCoord i p
  have h0 : affineForm p v = (volumeForm.curryLeft y) (B ∘ v) := by
    simp only [affineForm,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_restrictScalars,B,y]
  have h1 := ContinuousAlternatingMap.curryLeft_apply_apply volumeForm y (B ∘ v)
  have h2 := volumeForm_apply (Matrix.vecCons y (B ∘ v))
  have h3 : Matrix.vecCons y (B ∘ v) = Matrix.vecCons (fun i => readCoord i p)
      (fun k i => fderiv ℝ (readCoord i) p (v k)) := by
    funext j i
    cases j using Fin.cases <;> rfl
  exact h0.trans (h1.trans (h2.trans (congrArg (fun A : Matrix (Fin 5) (Fin 5) ℂ => A.det) h3)))

private theorem coord_differentiable (x : Param 4) (i : Fin 5) :
    DifferentiableAt ℝ (fun t => realCoordinates t i) x :=
  (((height_smooth 1).differentiable (by norm_num) x).inv (Real.rpow_pos_of_pos (mass_pos _) _).ne').mul
    (((bary_smooth 1 i).differentiable (by norm_num) x).pow 2)

private theorem read_extension (s : Finset (Fin 5)) (i : Fin 5) :
    Set.EqOn ((readCoord i) ∘ simplexExtension (chamber s))
      (fun t => phase s i * (realCoordinates t i : ℂ)) (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
  intro t ht
  obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
  rw [Function.comp_apply,simplexExtension_agrees (chamber_smooth _) b]
  exact read_chamber s b i

private theorem read_tangent (s : Finset (Fin 5)) (i : Fin 5) (k : Fin 4) (t : Param 4)
    (ht : t ∈ OMA.S_wp_hodge_conjecture.stdSimplex 4) :
    let e := simplexExtension (chamber s)
    fderiv ℝ (readCoord i) (e t) (fderiv ℝ e t (Pi.single k 1)) =
      phase s i * ((fderiv ℝ (fun z => realCoordinates z i) t (Pi.single k 1) : ℝ) : ℂ) := by
  let e := simplexExtension (chamber s)
  have hs := chamber_smooth s
  have de : Differentiable ℝ e := by
    simpa only [e,simplexExtension,dif_pos hs] using (hs.choose_spec.1 1).differentiable (by simp)
  have hd : e t (Fin.last 5,Fin.last 5) ≠ 0 := by
    obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
    dsimp only [e]
    rw [simplexExtension_agrees hs b]
    exact last_diag_ne s b
  have dr := readCoord_differentiableAt i (e t) hd
  let B : ℝ →L[ℝ] ℂ := phase s i • Complex.ofRealCLM
  have dc := B.hasFDerivAt.comp t (coord_differentiable t i).hasFDerivAt
  have heq := read_extension s i
  have d := (dr.hasFDerivAt.comp t (de t).hasFDerivAt).hasFDerivWithinAt.congr
    heq.symm (heq.symm ht)
  have d' : HasFDerivWithinAt (fun t => phase s i * (realCoordinates t i : ℂ))
      (B.comp (fderiv ℝ (fun t => realCoordinates t i) t)) (OMA.S_wp_hodge_conjecture.stdSimplex 4) t :=
    dc.hasFDerivWithinAt
  have eD := (d.fderivWithin (uniqueDiffOn_simplex t ht)).symm.trans
    (d'.fderivWithin (uniqueDiffOn_simplex t ht))
  exact congrArg (fun L : Param 4 →L[ℝ] ℂ => L (Pi.single k 1)) eD

private theorem prod_phase (s : Finset (Fin 5)) : ∏ i, phase s i = cubicRoot ^ s.card := by
  simp [phase]

private theorem affineIntegrand (s : Finset (Fin 5)) (t : Param 4)
    (ht : t ∈ OMA.S_wp_hodge_conjecture.stdSimplex 4) :
    let e := simplexExtension (chamber s)
    affineForm (e t) (fun k => fderiv ℝ e t (Pi.single k 1)) = cubicRoot^s.card * (density t : ℂ) := by
  let e := simplexExtension (chamber s)
  let A : Matrix (Fin 5) (Fin 5) ℝ := fun i => Fin.cons (realCoordinates t i)
    (fun k => fderiv ℝ (fun z => realCoordinates z i) t (Pi.single k 1))
  let C : Matrix (Fin 5) (Fin 5) ℂ := fun i => Fin.cons (readCoord i (e t))
    (fun k => fderiv ℝ (readCoord i) (e t) (fderiv ℝ e t (Pi.single k 1)))
  let D : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vecCons (fun i => readCoord i (e t))
    (fun k i => fderiv ℝ (readCoord i) (e t) (fderiv ℝ e t (Pi.single k 1)))
  dsimp only
  rw [affineForm_apply]
  change D.det = _
  have hD : D = C.transpose := by
    funext j i
    cases j using Fin.cases <;> rfl
  have hC : C = Matrix.of (fun i j => phase s i * (A.map (fun r : ℝ => (r : ℂ))) i j) := by
    funext i j
    cases j using Fin.cases with
    | zero => exact read_extension s i ht
    | succ j => exact read_tangent s i j t ht
  rw [hD,Matrix.det_transpose,hC,Matrix.det_mul_column,prod_phase]
  have hd : A.det = density t := affineVolumePullback_eq_density t
  rw [← hd]
  exact congrArg (cubicRoot ^ s.card * ·) (RingHom.map_det Complex.ofRealHom A).symm

theorem simplexPeriod_affineForm (s : Finset (Fin 5)) :
    simplexPeriod affineForm (chamber s) = cubicRoot^s.card *
      ((∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, density x : ℝ) : ℂ) := by
  unfold simplexPeriod
  rw [← integral_complex_ofReal (f := density) (μ := volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex 4)),
    ← integral_const_mul]
  apply setIntegral_congr_fun affine_compact.measurableSet
  exact affineIntegrand s

theorem cycle_affineForm_period : period affineForm cycle.val = (1 - cubicRoot)^5 *
    ((∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, density x : ℝ) : ℂ) := by
  have h := cycle_period affineForm (fun s => by simp [simplexPeriod_affineForm])
  simpa [simplexPeriod_affineForm] using h

theorem cycle_affineForm_period_ne_zero : period affineForm cycle.val ≠ 0 := by
  rw [cycle_affineForm_period]
  exact mul_ne_zero character_factor_ne_zero (Complex.ofReal_ne_zero.mpr integral_density_pos.ne')

end
end OMA.FermatFourfold.Pham
