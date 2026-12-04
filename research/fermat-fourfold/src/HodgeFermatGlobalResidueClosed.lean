import HodgeFermatGlobalResidueLocalChart

/-! # Tangential closedness of the global mixed Griffiths residue

On each normalized affine fibre the Hermitian residue differs from the
holomorphic Euler contraction by the exterior derivative of a smooth
three-form. Pull back this identity by a local retraction and differentiate.
The resulting statement applies to every differentiable map into the cubic.
-/
namespace OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private abbrev beta := AffineTransgression.primitive AffineTransgression.hermitianTangent

private theorem beta_smooth (r : ℕ) : ContDiff ℝ r beta :=
  AffineTransgression.primitive_smooth _ (AffineTransgression.hermitianTangent_smooth r)

private theorem dBeta_smooth : ContDiff ℝ 1 (extDeriv beta) := by
  change ContDiff ℝ 1 ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℂ) ∘ fderiv ℝ beta)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℂ).contDiff.comp
    ((beta_smooth 2).fderiv_right (m := 1) (by norm_num))

private def eps (σ : Equiv.Perm (Fin 6)) : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
private def model (σ : Equiv.Perm (Fin 6)) : W → (W [⋀^Fin 4]→L[ℝ] ℂ) :=
  eps σ • ((2/9 : ℝ) • (fun y => radial y) + extDeriv beta)

private theorem model_diff (σ : Equiv.Perm (Fin 6)) : Differentiable ℝ (model σ) :=
  ((contDiff_const.smul ((contDiff_const.smul radial.contDiff).add dBeta_smooth)) :
    ContDiff ℝ 1 (model σ)).differentiable (by norm_num)

private theorem model_apply (σ : Equiv.Perm (Fin 6)) (y : W) (v : Fin 4 → W) :
    model σ y v = permSign σ * ((2/9 : ℂ) * AffineTransgression.frameDet y v + extDeriv beta y v) := by
  have h : radial y v = AffineTransgression.frameDet y v := by
    rw [radial,ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.coe_restrictScalars]
    exact (by rfl : PoleReduction.volume (Matrix.vecCons y v) = Matrix.det (Matrix.vecCons y v))
  simp only [model,Pi.smul_apply,Pi.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,Complex.real_smul,h,eps,permSign,Complex.ofReal_intCast,
    Complex.ofReal_div,Complex.ofReal_ofNat]

private theorem model_closed (σ : Equiv.Perm (Fin 6)) (y : W) (hy : level y = 1)
    (v : Fin 5 → W) (hv : ∀ i, covector y (v i) = 0) : extDeriv (model σ) y v = 0 := by
  have hr : DifferentiableAt ℝ ((2/9:ℝ) • (fun x => radial x)) y :=
    radial.differentiableAt.const_smul _
  rw [model,extDeriv_smul,extDeriv_add hr (dBeta_smooth.differentiable (by norm_num) y),extDeriv_smul,
    extDeriv_extDeriv_apply (beta_smooth 2).contDiffAt (by simp)]
  simp only [ContinuousAlternatingMap.smul_apply,radial_closed_tangent y hy v hv,smul_zero,add_zero]

private theorem good_event {y : W} (hy : level y ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 y, level x ∈ Complex.slitPlane :=
  (level_smooth 1).continuous.continuousAt (Complex.isOpen_slitPlane.mem_nhds hy)

private theorem retract_level_event {y : W} (hy : level y ∈ Complex.slitPlane) :
    (level ∘ retract) =ᶠ[𝓝 y] fun _ => 1 :=
  (good_event hy).mono fun _ hx => retract_level (Complex.slitPlane_ne_zero hx)

attribute [local irreducible] mixed homogeneous holomorphicComponent model retract

private theorem param_eval (σ : Equiv.Perm (Fin 6)) (y : W) (hy : level y ∈ Complex.slitPlane)
    (v : Fin 4 → W) :
    mixed (param σ y) (fun i => fderiv ℝ (param σ) y (v i)) =
      model σ (retract y) (fun i => fderiv ℝ retract y (v i)) := by
  let f := pack σ ∘ retract
  have hr := (retract_smoothAt 1 hy).differentiableAt (by norm_num)
  have hp := (pack_smooth σ 1).differentiable (by norm_num) (retract y)
  have he (w : W) : fderiv ℝ f y w = reindex σ (tangentLift (fderiv ℝ retract y w)) := by
    change fderiv ℝ (pack σ ∘ retract) y w = _
    rw [fderiv_comp y hp hr,ContinuousLinearMap.comp_apply,pack_fderiv]
  let b := fun i => fderiv ℝ retract y (v i)
  have hlevel : level (retract y) = 1 := retract_level (Complex.slitPlane_ne_zero hy)
  have ht (i : Fin 4) : ∑ j, (retract y j)^2 * b i j = 0 := by
    rw [← covector_apply]
    exact tangent hr (retract_level_event hy) (v i)
  have hA := AffineTransgression.hermitian_mixed_eq_radial_add_exact (retract y) b hlevel ht
  calc
    _ = homogeneous (f y) (fun i => fderiv ℝ f y (v i)) +
      holomorphicComponent (f y) (fun i => fderiv ℝ f y (v i)) :=
      by
        rw [show param σ = fun t => projPt (f t) from rfl]
        exact mixed_pullback (E := W) (g := f) (u := y) (pack_ne σ (retract y)) (hp.comp y hr) v
    _ = homogeneous (reindex σ (chartLift (retract y))) (fun i => reindex σ (tangentLift (b i))) +
      holomorphicComponent (reindex σ (chartLift (retract y))) (fun i => reindex σ (tangentLift (b i))) := by
      simp only [he,b]; rfl
    _ = _ := by
      rw [homogeneous_reindex,holomorphicComponent_reindex,← mul_add,hA,model_apply]

theorem param_closed (σ : Equiv.Perm (Fin 6)) (y : W) (hy : level y ∈ Complex.slitPlane)
    (v : Fin 5 → W) : extDeriv mixed (param σ y) (fun i => fderiv ℝ (param σ) y (v i)) = 0 := by
  have he : (fun x => (mixed (param σ x)).compContinuousLinearMap (fderiv ℝ (param σ) x)) =ᶠ[𝓝 y]
      (fun x => (model σ (retract x)).compContinuousLinearMap (fderiv ℝ retract x)) := by
    filter_upwards [good_event hy] with x hx
    apply ContinuousAlternatingMap.ext
    intro w
    change mixed (param σ x) (fun i => fderiv ℝ (param σ) x (w i)) =
      model σ (retract x) (fun i => fderiv ℝ retract x (w i))
    exact param_eval σ x hx w
  have H := he.extDeriv_eq
  rw [extDeriv_pullback ((mixed_smooth 1).differentiable (by simp) _) (param_smoothAt σ 2 hy) (by simp),
    extDeriv_pullback (model_diff σ _) (retract_smoothAt 2 hy) (by simp)] at H
  have ev := congrArg (fun A : W [⋀^Fin 5]→L[ℝ] ℂ => A v) H
  exact ev.trans (model_closed σ _ (retract_level (Complex.slitPlane_ne_zero hy)) _
    (fun i => tangent ((retract_smoothAt 1 hy).differentiableAt (by simp)) (retract_level_event hy) (v i)))

end
end OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart

namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface ClosedChart Filter
open scoped Topology
noncomputable section

/-- The exterior derivative vanishes on tangent vectors to every differentiable
map whose image is locally contained in the cubic, in arbitrary real dimension. -/
theorem mixed_closed_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → HSpace 5} {x : E} (hg : DifferentiableAt ℝ g x)
    (hX : ∀ᶠ y in 𝓝 x, g y ∈ cubic) (v : Fin 5 → E) :
    extDeriv mixed (g x) (fun i => fderiv ℝ g x (v i)) = 0 := by
  have hx := hX.self_of_nhds
  obtain ⟨σ,hpiv⟩ := exists_pivot hx
  have hfix := read_fixed σ hx hpiv
  have hdom : g x ∈ domain σ := ⟨hpiv,hfix.1 ▸ Complex.one_mem_slitPlane⟩
  have hU := hg.continuousAt ((domain_open σ).mem_nhds hdom)
  let f := read σ ∘ g
  have hf := ((read_smoothAt σ 1 hpiv).differentiableAt (by norm_num)).comp x hg
  have he : (param σ ∘ f) =ᶠ[𝓝 x] g := by
    filter_upwards [hU,hX] with t ht hct
    exact (read_fixed σ hct ht.1).2
  have hp := (param_smoothAt σ 1 hdom.2).differentiableAt (by norm_num)
  have hd : fderiv ℝ g x = (fderiv ℝ (param σ) (f x)).comp (fderiv ℝ f x) := by
    rw [← he.fderiv_eq,fderiv_comp x hp hf]
  rw [← hfix.2,hd]
  exact param_closed σ (f x) hdom.2 (fun i => fderiv ℝ f x (v i))

/-- Closedness with the exact lift quantifiers of the official test. -/
theorem mixed_tangentially_closed {d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → V} (hg : HolLiftInto cubic U g) {u : HChartSpace d} (hu : u ∈ U)
    (v : Fin 5 → HChartSpace d) :
    extDeriv mixed (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0 := by
  apply mixed_closed_mapsTo (differentiableAt_lift hg hu)
  filter_upwards [hg.1.mem_nhds hu] with t ht
  exact (hg.2.2 t ht).2

end
end OMA.FermatFourfold.Pham.GlobalResidue
