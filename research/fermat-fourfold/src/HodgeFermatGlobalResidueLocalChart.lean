import HodgeFermatGlobalResiduePermutation
import HodgeFermatGlobalResidueRetraction
import HodgeFermatResidueComparisonHermitian

/-! # Smooth local retractions in the official ambient matrix space

Read projective coordinates from a nonzero pivot column, normalize to
the affine cubic level by its local cube root, then project the result.
-/
namespace OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface OMA.ProjectorCells Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def pack (σ : Equiv.Perm (Fin 6)) (y : W) : V := reindex σ (chartLift y)
def param (σ : Equiv.Perm (Fin 6)) (y : W) : HSpace 5 := projPt (pack σ (retract y))

theorem pack_smooth (σ : Equiv.Perm (Fin 6)) (r : ℕ) : ContDiff ℝ r (pack σ) :=
  (reindex σ).restrictScalars ℝ |>.contDiff.comp (AffineTransgression.chartLift_contDiff r)

theorem pack_ne (σ : Equiv.Perm (Fin 6)) (y : W) : pack σ y ≠ 0 := by
  intro h
  apply AffineTransgression.chartLift_ne_zero y
  funext i
  have e := congrFun h (σ.symm i)
  simpa only [pack,reindex,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    Equiv.apply_symm_apply,Pi.zero_apply] using e

theorem pack_value (σ : Equiv.Perm (Fin 6)) (y : W) :
    fermatValue (pack σ y) = level y - 1 :=
  (Equiv.sum_comp σ (fun i => chartLift y i ^ 3)).trans (chartLift_value y)

theorem pack_fderiv (σ : Equiv.Perm (Fin 6)) (y v : W) :
    fderiv ℝ (pack σ) y v = reindex σ (tangentLift v) := by
  let P := (reindex σ).restrictScalars ℝ
  change fderiv ℝ (P ∘ chartLift) y v = _
  rw [fderiv_comp y P.differentiableAt ((AffineTransgression.chartLift_contDiff 1).differentiable (by simp) y),
    P.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,AffineTransgression.chartLift_fderiv]
  rfl

theorem proj_smoothAt (r : ℕ) {z : V} (hz : z ≠ 0) : ContDiffAt ℝ r (@projPt 5) z := by
  have hstar (j : Fin 6) : ContDiff ℝ r (fun t : V => star (t j)) :=
    Complex.conjCLE.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) j).contDiff
  have hden : ContDiff ℝ r (fun t : V => ∑ i, t i * star (t i)) :=
    ContDiff.sum fun i _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i).contDiff.mul (hstar i)
  apply contDiffAt_pi.mpr
  rintro ⟨i,j⟩
  simp only [projPt,div_eq_mul_inv]
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i).contDiff.mul (hstar j)).contDiffAt).mul
    (hden.contDiffAt.fun_inv (projPt_den_ne_zero hz))

theorem param_smoothAt (σ : Equiv.Perm (Fin 6)) (r : ℕ) {y : W} (hy : level y ∈ Complex.slitPlane) :
    ContDiffAt ℝ r (param σ) y := by
  change ContDiffAt ℝ r ((@projPt 5) ∘ (pack σ ∘ retract)) y
  exact (proj_smoothAt r (pack_ne σ (retract y))).comp y ((pack_smooth σ r).contDiffAt.comp y (retract_smoothAt r hy))

theorem param_mem (σ : Equiv.Perm (Fin 6)) {y : W} (hy : level y ≠ 0) : param σ y ∈ cubic :=
  ⟨pack σ (retract y),pack_ne _ _,rfl,(pack_value σ _).trans (sub_eq_zero.mpr (retract_level hy))⟩

def read (σ : Equiv.Perm (Fin 6)) (p : HSpace 5) (i : Fin 5) : ℂ :=
  -p (σ.symm i.castSucc,σ.symm (Fin.last 5)) / p (σ.symm (Fin.last 5),σ.symm (Fin.last 5))

def pivot (σ : Equiv.Perm (Fin 6)) (p : HSpace 5) := p (σ.symm (Fin.last 5),σ.symm (Fin.last 5))

theorem read_smoothAt (σ : Equiv.Perm (Fin 6)) (r : ℕ) {p : HSpace 5} (hp : pivot σ p ≠ 0) :
    ContDiffAt ℝ r (read σ) p := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [read,div_eq_mul_inv]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 × Fin 6 => ℂ)
    (σ.symm i.castSucc,σ.symm (Fin.last 5))).contDiff.contDiffAt.neg).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 × Fin 6 => ℂ)
      (σ.symm (Fin.last 5),σ.symm (Fin.last 5))).contDiff.contDiffAt.fun_inv hp)

private theorem recon (σ : Equiv.Perm (Fin 6)) (z : V) (hj : z (σ.symm (Fin.last 5)) ≠ 0) :
    pack σ (read σ (projPt z)) = -(z (σ.symm (Fin.last 5)))⁻¹ • z := by
  let k := σ.symm (Fin.last 5)
  have hz : z ≠ 0 := fun e => hj (congrFun e _)
  have hd := projPt_den_ne_zero hz
  have hk : z k ≠ 0 := hj
  have hstar : star (z k) ≠ 0 := by simpa using hk
  funext i
  change chartLift (read σ (projPt z)) (σ i) = -((z k)⁻¹) * z i
  generalize he : σ i = t
  have hi : i = σ.symm t := (σ.eq_symm_apply.mpr he)
  subst i
  induction t using Fin.lastCases with
  | last =>
    simp only [chartLift,Fin.snoc_last]
    change -1 = -(z k)⁻¹ * z k
    rw [neg_mul,inv_mul_cancel₀ hj]
  | cast j =>
    simp only [chartLift,Fin.snoc_castSucc,read,projPt]
    change -(z (σ.symm j.castSucc) * star (z k) / _) / (z k * star (z k) / _) =
      -(z k)⁻¹ * z (σ.symm j.castSucc)
    field_simp

theorem read_fixed (σ : Equiv.Perm (Fin 6)) {p : HSpace 5} (hp : p ∈ cubic) (hj : pivot σ p ≠ 0) :
    level (read σ p) = 1 ∧ param σ (read σ p) = p := by
  obtain ⟨z,hz,rfl,hF⟩ := hp
  let k := σ.symm (Fin.last 5)
  have hk : z k ≠ 0 := by
    intro he
    apply hj
    change z k * star (z k) / _ = 0
    rw [he,zero_mul,zero_div]
  have hr := recon σ z hk
  have hval := pack_value σ (read σ (projPt z))
  rw [hr] at hval
  have hy : level (read σ (projPt z)) = 1 := by
    apply sub_eq_zero.mp
    rw [← hval]
    simp only [fermatValue,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,hF,mul_zero]
  refine ⟨hy,?_⟩
  rw [param,retract_eq hy,hr]
  exact OMA.ProjectiveLineCycle.projector_scale_invariant _ (neg_ne_zero.mpr (inv_ne_zero hk))

theorem exists_pivot {p : HSpace 5} (hp : p ∈ cubic) : ∃ σ, pivot σ p ≠ 0 := by
  obtain ⟨z,hz,rfl,_⟩ := hp
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by by_contra! h; exact hz (funext h)
  refine ⟨Equiv.swap j (Fin.last 5),?_⟩
  have he : (Equiv.swap j (Fin.last 5)).symm (Fin.last 5) = j := by simp
  simp only [pivot,he,projPt]
  exact div_ne_zero (mul_ne_zero hj (by simpa using hj)) (projPt_den_ne_zero hz)

def domain (σ : Equiv.Perm (Fin 6)) : Set (HSpace 5) :=
  {p | pivot σ p ≠ 0 ∧ level (read σ p) ∈ Complex.slitPlane}

theorem domain_open (σ : Equiv.Perm (Fin 6)) : IsOpen (domain σ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hn,hl⟩
  have h₁ := ((continuous_apply (σ.symm (Fin.last 5),σ.symm (Fin.last 5))).continuousAt.eventually_ne hn)
  have h₂ := ((level_smooth 1).continuous.continuousAt.comp (read_smoothAt σ 1 hn).continuousAt)
    (Complex.isOpen_slitPlane.mem_nhds hl)
  exact Filter.Eventually.and h₁ h₂

def retractAmbient (σ : Equiv.Perm (Fin 6)) := param σ ∘ read σ

/-- On one open ambient neighbourhood the retraction is smooth to all
orders, maps into the cubic, and fixes the cubic pointwise. -/
theorem exists_smooth_retraction_germ {p : HSpace 5} (hp : p ∈ cubic) :
    ∃ U : Set (HSpace 5), IsOpen U ∧ p ∈ U ∧ ∃ r : HSpace 5 → HSpace 5,
      (∀ n : ℕ, ContDiffOn ℝ n r U) ∧ Set.MapsTo r U cubic ∧ Set.EqOn r id (U ∩ cubic) := by
  obtain ⟨σ,hpiv⟩ := exists_pivot hp
  have hl := (read_fixed σ hp hpiv).1
  refine ⟨domain σ,domain_open σ,⟨hpiv,hl ▸ Complex.one_mem_slitPlane⟩,retractAmbient σ,?_,?_,?_⟩
  · intro n x hx
    exact ((param_smoothAt σ n hx.2).comp x (read_smoothAt σ n hx.1)).contDiffWithinAt
  · intro x hx
    exact param_mem σ (Complex.slitPlane_ne_zero hx.2)
  · intro x hx
    exact (read_fixed σ hx.2 hx.1.1).2

end
end OMA.FermatFourfold.Pham.GlobalResidue.ClosedChart
