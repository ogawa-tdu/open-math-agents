import HodgeFermatResidueCorrectionLine
import HodgeFermatGlobalResidueLocalChart
import HodgeFermatResidueCech

/-! An explicit holomorphic chart containing the whole affine line
(3,−6,4,5,t,−t). Its normalized coordinate normal has only one nonzero entry. -/
namespace OMA.FermatFourfold.Pham.CanonicalVanishing.LineChart
open OMA.S_wp_hodge_conjecture GlobalResidue GlobalResidue.ClosedChart
noncomputable section
set_option maxRecDepth 4096
abbrev Four := Fin 4 → ℂ
def radicand (y : Four) : ℂ := (27 + ∑ i, y i^3) / 216
def branch (y : Four) : ℂ := -6 * cubeRoot (radicand y)
def lift (y : Four) : V := Fin.cons 3 (Fin.cons (branch y) y)
def domain : Set Four := radicand ⁻¹' Complex.slitPlane
def parameter (t : ℂ) : Four := ![4,5,t,-t]

theorem radicand_smooth (k : ℕ) : ContDiff ℂ k radicand := by
  unfold radicand
  fun_prop

theorem domain_open : IsOpen domain := Complex.isOpen_slitPlane.preimage (radicand_smooth 1).continuous

theorem parameter_mem (t : ℂ) : parameter t ∈ domain := by
  have h : radicand (parameter t) = 1 := by simp [radicand,parameter,Fin.sum_univ_succ]; ring
  change radicand (parameter t) ∈ Complex.slitPlane
  rw [h]
  exact Complex.one_mem_slitPlane

theorem lift_parameter (t : ℂ) : lift (parameter t) = lineBase + t • lineDirection := by
  have h : radicand (parameter t) = 1 := by simp [radicand,parameter,Fin.sum_univ_succ]; ring
  have hb : branch (parameter t) = -6 := by simp [branch,h,cubeRoot]
  unfold lift
  rw [hb]
  funext i
  fin_cases i <;> simp [parameter,lineBase,lineDirection]

theorem lift_ne (y : Four) : lift y ≠ 0 := fun he => (by norm_num : (3:ℂ) ≠ 0) (congrFun he 0)

theorem lift_level (y : Four) : fermatValue (lift y) = 0 := by
  unfold fermatValue
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [lift,Fin.cons_zero,Fin.cons_succ,branch,mul_pow,cubeRoot_cube,radicand]
  ring

theorem branch_ne {y : Four} (hy : y ∈ domain) : branch y ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  intro he
  have h := cubeRoot_cube (radicand y)
  exact Complex.slitPlane_ne_zero hy (by simpa [he] using h.symm)

theorem branch_smoothAt {y : Four} (hy : y ∈ domain) (k : ℕ) : ContDiffAt ℂ k branch y := by
  have hc : DifferentiableOn ℂ cubeRoot Complex.slitPlane := fun _ hz =>
    (Complex.hasStrictDerivAt_cpow_const (c := (3:ℂ)⁻¹) hz).hasDerivAt.differentiableAt.differentiableWithinAt
  exact contDiffAt_const.mul (((hc.contDiffOn Complex.isOpen_slitPlane _ hy).contDiffAt
    (Complex.isOpen_slitPlane.mem_nhds hy)).comp y (radicand_smooth k).contDiffAt)

theorem lift_smoothAt {y : Four} (hy : y ∈ domain) (k : ℕ) : ContDiffAt ℂ k lift y := by
  apply contDiffAt_pi.mpr
  intro i
  refine Fin.cases contDiffAt_const (fun j => ?_) i
  exact Fin.cases (branch_smoothAt hy k) (fun a => (contDiff_apply ℂ ℂ a).contDiffAt) j

theorem hol_lift : HolLiftInto cubic domain lift := by
  refine ⟨domain_open,fun y hy => ((lift_smoothAt hy 1).differentiableAt (by simp)).differentiableWithinAt,
    fun y _ => ⟨lift_ne y,_,lift_ne y,rfl,lift_level y⟩⟩

theorem lift_derivative {y : Four} (hy : y ∈ domain) (v : Four) :
    fderiv ℝ lift y v = Fin.cons 0 (Fin.cons (fderiv ℝ branch y v) v) := by
  have hb := ((branch_smoothAt hy 1).restrict_scalars ℝ).differentiableAt (by simp)
  have hd : HasFDerivAt lift
      (ContinuousLinearMap.pi (Fin.cons 0 (Fin.cons (fderiv ℝ branch y) (fun i => ContinuousLinearMap.proj i)))) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    refine Fin.cases (hasFDerivAt_const 3 y) (fun j => ?_) i
    exact Fin.cases hb.hasFDerivAt (fun a => hasFDerivAt_apply a y) j
  rw [hd.fderiv]
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

theorem lift_tangent {y : Four} (hy : y ∈ domain) (v : Four) :
    ResidueCech.gradient (lift y) (fderiv ℝ lift y v) = 0 := by
  let g := lift y
  have hF : HasFDerivAt fermatValue
      (∑ i, (3 * g i ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i) g := by
    apply HasFDerivAt.fun_sum
    intro i _
    simpa [g] using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i).hasFDerivAt (x := lift y)).pow 3
  have hd := (hF.restrictScalars ℝ).comp y
    (((lift_smoothAt hy 1).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  rw [show fermatValue ∘ lift = fun _ => 0 from funext lift_level] at hd
  have hh := congrArg (fun L : Four →L[ℝ] ℂ => L v) (hd.unique (hasFDerivAt_const 0 y))
  change (∑ i, (3 * g i ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i)
    (fderiv ℝ lift y v) = 0 at hh
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end
end OMA.FermatFourfold.Pham.CanonicalVanishing.LineChart
