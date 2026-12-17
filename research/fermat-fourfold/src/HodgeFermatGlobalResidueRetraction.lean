import HodgeFermatResidueReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # A smooth retraction onto the Fermat affine fibre and its tangent hyperplane -/
namespace OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface Filter
open scoped Topology
noncomputable section

abbrev W := Fin 5 → ℂ

def level (y : W) : ℂ := ∑ i, y i^3
def cubeRoot (s : ℂ) : ℂ := s^((3 : ℂ)⁻¹)
def retract (y : W) : W := (cubeRoot (level y))⁻¹ • y

theorem level_smooth (r : ℕ) : ContDiff ℝ r level := by unfold level; fun_prop

theorem cubeRoot_cube (s : ℂ) : cubeRoot s ^ 3 = s :=
  Complex.cpow_nat_inv_pow s (by decide : (3:ℕ) ≠ 0)

theorem retract_level {y : W} (hy : level y ≠ 0) : level (retract y) = 1 := by
  change (∑ i, ((cubeRoot (level y))⁻¹ * y i)^3) = 1
  simp only [mul_pow,← Finset.mul_sum,inv_pow,cubeRoot_cube]
  exact inv_mul_cancel₀ hy

theorem retract_eq {y : W} (hy : level y = 1) : retract y = y := by simp [retract,cubeRoot,hy]

theorem retract_smoothAt (r : ℕ) {y : W} (hy : level y ∈ Complex.slitPlane) :
    ContDiffAt ℝ r retract y := by
  have d : DifferentiableOn ℂ cubeRoot Complex.slitPlane := fun s hs =>
    (Complex.hasStrictDerivAt_cpow_const (c := (3 : ℂ)⁻¹) hs).hasDerivAt.differentiableAt.differentiableWithinAt
  have hc : ContDiffAt ℂ r cubeRoot (level y) :=
    (d.contDiffOn Complex.isOpen_slitPlane _ hy).contDiffAt (Complex.isOpen_slitPlane.mem_nhds hy)
  have hn : cubeRoot (level y) ≠ 0 := by
    intro e
    have h := cubeRoot_cube (level y)
    rw [e,zero_pow (by decide : 3 ≠ 0)] at h
    exact Complex.slitPlane_ne_zero hy h.symm
  exact (((hc.restrict_scalars ℝ).comp y (level_smooth r).contDiffAt).fun_inv hn).smul contDiffAt_id

def covector (y : W) : W →L[ℂ] ℂ :=
  ∑ i, y i^2 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i

theorem covector_apply (y v : W) : covector y v = ∑ i, y i^2 * v i := by
  simp [covector,smul_eq_mul]

theorem covector_self (y : W) : covector y y = level y := by
  simp only [covector_apply,level,← pow_succ]

theorem level_derivative (y : W) : HasFDerivAt level ((3:ℂ) • covector y) y := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).hasFDerivAt (x := y)).pow 3
  have he : (3 : ℂ) • covector y =
      ∑ i, (3 • y i^(3-1 : ℕ)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i) := by
    simp [covector,Finset.smul_sum,smul_smul,nsmul_eq_mul]
  rw [he]
  exact h

/-- The velocities of a differentiable map taking values in the level fibre
near the base point annihilate its explicit nonzero normal covector. -/
theorem tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → W} {x : E}
    (hf : DifferentiableAt ℝ f x) (he : (level ∘ f) =ᶠ[𝓝 x] fun _ => 1) (v : E) :
    covector (f x) (fderiv ℝ f x v) = 0 := by
  have h := ((level_derivative (f x)).restrictScalars ℝ).comp x hf.hasFDerivAt
  have h' := h.congr_of_eventuallyEq he.symm
  have hh := congrArg (fun L : E →L[ℝ] ℂ => L v)
    (h'.unique (hasFDerivAt_const (1 : ℂ) x))
  change (3:ℂ) * covector (f x) (fderiv ℝ f x v) = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem tangent_volume_zero (y : W) (hy : level y = 1) (v : Fin 5 → W)
    (hv : ∀ i, covector y (v i) = 0) : PoleReduction.volume v = 0 := by
  have h := PoleReduction.covector_contraction (covector y) y v
  simpa only [hv,zero_mul,mul_zero,Finset.sum_const_zero,covector_self,hy,one_mul] using h.symm

/-- The real exterior derivative of the radial affine residue vanishes
on five tangent directions to the complex four-dimensional fibre. -/
def radial : W →L[ℝ] (W [⋀^Fin 4]→L[ℝ] ℂ) := (PoleReduction.volume.restrictScalars ℝ).curryLeft

theorem radial_closed_tangent (y : W) (hy : level y = 1) (v : Fin 5 → W)
    (hv : ∀ i, covector y (v i) = 0) : extDeriv (fun x => radial x) y v = 0 := by
  rw [extDeriv,radial.hasFDerivAt.fderiv,radial,ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
  change (5:ℕ) • PoleReduction.volume v = 0
  rw [tangent_volume_zero y hy v hv,nsmul_zero]

end
end OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
