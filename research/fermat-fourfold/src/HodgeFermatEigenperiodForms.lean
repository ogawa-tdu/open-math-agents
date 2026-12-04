import HodgeFermatEigenperiodRotation
import HodgeFermatPhamChamber

/-! # The ambient differential form of the cubic-character projection -/

namespace OMA.FermatFourfold.Eigenperiod

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles MeasureTheory

noncomputable section

private theorem ClosedOfType.add {a b : ℕ} {ω η : AmbientForm (HSpace 5) 4}
    (h : ClosedOfType a b ω) (k : ClosedOfType a b η) : ClosedOfType a b (ω + η) := by
  refine ⟨fun r => (h.1 r).add (k.1 r), ?_⟩
  intro U g hg u hu
  have h₁ := h.2 U g hg u hu
  have h₂ := k.2 U g hg u hu
  constructor
  · intro v
    rw [extDeriv_add (((h.1 1).differentiable (by simp)) _) (((k.1 1).differentiable (by simp)) _)]
    exact (congrArg₂ (· + ·) (h₁.1 v) (h₂.1 v)).trans (add_zero _)
  · intro z hz v
    exact (congrArg₂ (· + ·) (h₁.2 z hz v) (h₂.2 z hz v)).trans (mul_add ..).symm

private theorem ClosedOfType.smul {a b : ℕ} {ω : AmbientForm (HSpace 5) 4}
    (h : ClosedOfType a b ω) (μ : ℂ) : ClosedOfType a b (μ • ω) := by
  refine ⟨fun r => contDiff_const.smul (h.1 r), ?_⟩
  intro U g hg u hu
  have ht := h.2 U g hg u hu
  constructor
  · intro v
    have he : extDeriv (μ • ω) = μ • extDeriv ω := by
      funext x
      simp only [extDeriv, Pi.smul_apply]
      rw [fderiv_const_smul (((h.1 1).differentiable (by simp)) x) μ,
        ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rw [he]
    exact (congrArg (μ * ·) (ht.1 v)).trans (mul_zero _)
  · intro z hz v
    exact (congrArg (μ * ·) (ht.2 z hz v)).trans (mul_left_comm ..)

/-- The unnormalized Fourier component of an actual ambient smooth form. -/
def characterForm (ω : AmbientForm (HSpace 5) 4) : AmbientForm (HSpace 5) 4 :=
  ω + cubicRoot ^ 2 • linearPullback rotateAmbient ω +
    cubicRoot • linearPullback rotateAmbient (linearPullback rotateAmbient ω)

theorem characterForm_offDiagonal {ω : AmbientForm (HSpace 5) 4} (h : OffDiagonalTest cubic 4 2 ω) :
    OffDiagonalTest cubic 4 2 (characterForm ω) := by
  obtain ⟨hsm,a,b,hab,hne,ht⟩ := h
  have h₀ : ClosedOfType a b ω := ⟨hsm,ht⟩
  have h₁ := rotate_closedOfType h₀
  have h₂ := rotate_closedOfType h₁
  have h₃ := (h₀.add (h₁.smul (cubicRoot^2))).add (h₂.smul cubicRoot)
  exact ⟨h₃.1,a,b,hab,hne,h₃.2⟩

private theorem rotate_three (x : HSpace 5) :
    rotateAmbient (rotateAmbient (rotateAmbient x)) = x := rotateProjector_three x

/-- The cubic-character equation holds on all ambient projector matrices. -/
theorem characterForm_eigen (ω : AmbientForm (HSpace 5) 4) :
    linearPullback rotateAmbient (characterForm ω) = cubicRoot • characterForm ω := by
  funext x
  ext v
  change ω (rotateAmbient x) (fun i => rotateAmbient (v i)) +
      cubicRoot ^ 2 * ω (rotateAmbient (rotateAmbient x)) (fun i => rotateAmbient (rotateAmbient (v i))) +
      cubicRoot * ω (rotateAmbient (rotateAmbient (rotateAmbient x)))
        (fun i => rotateAmbient (rotateAmbient (rotateAmbient (v i)))) =
    cubicRoot * (ω x v + cubicRoot ^ 2 * ω (rotateAmbient x) (fun i => rotateAmbient (v i)) +
      cubicRoot * ω (rotateAmbient (rotateAmbient x)) (fun i => rotateAmbient (rotateAmbient (v i))))
  simp only [rotate_three]
  linear_combination -(ω (rotateAmbient x) (fun i => rotateAmbient (v i))) * primitive_cubicRoot.pow_eq_one

private def integrand (ω : AmbientForm (HSpace 5) 4) (s : Simplex 4 (HSpace 5)) (t : Param 4) : ℂ :=
  ω (simplexExtension s t) (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))

private theorem integrable_form {ω : AmbientForm (HSpace 5) 4} (hω : Continuous ω)
    {s : Simplex 4 (HSpace 5)} (hs : IsSmoothSimplex s) :
    IntegrableOn (integrand ω s) (OMA.S_wp_hodge_conjecture.stdSimplex 4) := by
  let e := simplexExtension s
  have de : ContDiff ℝ (↑(2 : ℕ)) e := by
    simpa only [e,simplexExtension,dif_pos hs] using (hs.choose_spec.1 2)
  have hv : Continuous (fun t : Param 4 => fun i : Fin 4 => fderiv ℝ e t (Pi.single i (1 : ℝ))) :=
    continuous_pi fun i => (de.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf := ContinuousAlternatingMap.uniformContinuous_toContinuousMultilinearMap.continuous.comp
    (hω.comp de.continuous)
  exact (continuous_eval.comp (hf.prodMk hv)).continuousOn.integrableOn_compact Pham.affine_compact

private theorem simplexPeriod_character {ω : AmbientForm (HSpace 5) 4}
    (h : OffDiagonalTest cubic 4 2 ω) {s : Simplex 4 (HSpace 5)} (hs : IsSmoothSimplex s) :
    simplexPeriod (characterForm ω) s = simplexPeriod ω s +
      cubicRoot ^ 2 * simplexPeriod (linearPullback rotateAmbient ω) s +
      cubicRoot * simplexPeriod (linearPullback rotateAmbient (linearPullback rotateAmbient ω)) s := by
  let f := integrand ω s
  let g := integrand (linearPullback rotateAmbient ω) s
  let k := integrand (linearPullback rotateAmbient (linearPullback rotateAmbient ω)) s
  let S := OMA.S_wp_hodge_conjecture.stdSimplex 4
  have hf : IntegrableOn f S := integrable_form (h.1 1).continuous hs
  have hg : IntegrableOn g S := integrable_form ((rotate_offDiagonal h).1 1).continuous hs
  have hk : IntegrableOn k S := integrable_form ((rotate_offDiagonal (rotate_offDiagonal h)).1 1).continuous hs
  change (∫ x in S, f x + cubicRoot ^ 2 * g x + cubicRoot * k x) =
    (∫ x in S, f x) + cubicRoot ^ 2 * (∫ x in S, g x) + cubicRoot * (∫ x in S, k x)
  have hfg : IntegrableOn (fun x => f x + cubicRoot ^ 2 * g x) S := hf.add (hg.const_mul _)
  rw [integral_add hfg (hk.const_mul cubicRoot), integral_add hf (hg.const_mul (cubicRoot^2)),
    integral_const_mul, integral_const_mul]

/-- The official integral of the projected form is the unnormalized character sum. -/
theorem period_characterForm {ω : AmbientForm (HSpace 5) 4} (h : OffDiagonalTest cubic 4 2 ω)
    (c : Chain 4 (HSpace 5)) (hc : IsSmoothChain c) :
    period (characterForm ω) c = period ω c +
      cubicRoot ^ 2 * period (linearPullback rotateAmbient ω) c +
      cubicRoot * period (linearPullback rotateAmbient (linearPullback rotateAmbient ω)) c := by
  change (∑ s ∈ c.support, (c s : ℂ) * simplexPeriod (characterForm ω) s) =
    (∑ s ∈ c.support, _) + _ * (∑ s ∈ c.support, _) + _ * (∑ s ∈ c.support, _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [simplexPeriod_character h (hc s (Finsupp.mem_support_iff.mp hs))]
  ring

/-- The descended Fourier component is represented on smooth cycles by the
explicit ambient pure eigenform, with the normalization of the projection. -/
theorem project_descend_characterForm {ω : AmbientForm (HSpace 5) 4} (hω : OffDiagonalTest cubic 4 2 ω)
    (h : VanishesOnSmoothBoundaries cubic ω) (c : fourCycles cubic) (hc : IsSmoothChain c.val) :
    project (descend h) (fourCycleClass cubic c) = period (characterForm ω) c.val / 3 := by
  rw [project_descend_orbit h c hc, period_characterForm hω c.val hc]

/-- The Fourier projection also preserves the continuous-chain Stokes condition. -/
theorem characterForm_descends {ω : AmbientForm (HSpace 5) 4} (hω : OffDiagonalTest cubic 4 2 ω)
    (h : VanishesOnSmoothBoundaries cubic ω) : VanishesOnSmoothBoundaries cubic (characterForm ω) := by
  apply descends_iff.mp
  refine ⟨(3 : ℂ) • project (descend h), fun c hc => ?_⟩
  change 3 * project (descend h) (fourCycleClass cubic c) = _
  rw [project_descend_characterForm hω h c hc]
  ring

end
end OMA.FermatFourfold.Eigenperiod
