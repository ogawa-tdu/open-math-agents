import HodgeFermatResidueClosed
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! # The homogeneous (3,1) component of the double-pole residue

The normal vector used here has coordinates conjugate to the squares of the
homogeneous coordinates. Its antiholomorphic derivative in one argument
gives a real alternating four-form. The determinant kills the derivatives
of scalar normalizations. -/

namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture
noncomputable section
set_option maxRecDepth 4096

abbrev V := Fin 6 → ℂ
abbrev AForm (n : ℕ) := V [⋀^Fin n]→L[ℝ] ℂ

def volume : V [⋀^Fin 6]→L[ℂ] ℂ := by
  have hc : Continuous (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := by fun_prop
  exact { Matrix.detRowAlternating with cont := hc }

private theorem volume_apply (v : Fin 6 → V) : volume v = Matrix.det v := rfl

def normal (z : V) : V := fun i => star (z i) ^ 2

private def conjugateSlot (i : Fin 6) : V →L[ℝ] V :=
  (((ContinuousLinearMap.single ℂ (fun _ : Fin 6 => ℂ) i).restrictScalars ℝ).comp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)))

def antiDirection (z : V) : V →L[ℝ] V := ∑ i, star (z i) • conjugateSlot i

theorem antiDirection_apply (z v : V) (i : Fin 6) :
    antiDirection z v i = star (z i) * star (v i) := by
  classical
  simp [antiDirection,conjugateSlot,Finset.sum_apply,Pi.single_apply]

def baseFour (z : V) : AForm 4 :=
  (((volume.restrictScalars ℝ).curryLeft z).curryLeft (normal z))

/-- Sum over the four choices of the differentiated normal direction. -/
def numerator (z : V) : AForm 4 :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((baseFour z).curryLeft.comp (antiDirection z))

theorem numerator_apply (z : V) (v : Fin 4 → V) :
    numerator z v = ∑ i : Fin 4, (-1 : ℤ)^i.val •
      Matrix.det (Matrix.vecCons z (Matrix.vecCons (normal z)
        (Matrix.vecCons (antiDirection z (v i)) (i.removeNth v)))) := by
  rw [numerator,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.comp_apply,baseFour,ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.coe_restrictScalars,volume_apply]

theorem normal_smooth (r : ℕ) : ContDiff ℝ r normal := by
  apply contDiff_pi.mpr
  intro i
  exact (Complex.conjCLE.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i).contDiff).pow 2

theorem antiDirection_smooth (r : ℕ) : ContDiff ℝ r antiDirection := by
  exact ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i).contDiff).smul contDiff_const

theorem baseFour_smooth (r : ℕ) : ContDiff ℝ r baseFour := by
  let C := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℂ) (n := 4)).toContinuousLinearMap
  change ContDiff ℝ r (fun z : V => C ((volume.restrictScalars ℝ).curryLeft z) (normal z))
  exact (C.contDiff.comp (volume.restrictScalars ℝ).curryLeft.contDiff).clm_apply (normal_smooth r)

theorem numerator_smooth (r : ℕ) : ContDiff ℝ r numerator := by
  let C := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℂ) (n := 3)).toContinuousLinearMap
  change ContDiff ℝ r (fun z : V => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ
    ((C (baseFour z)).comp (antiDirection z)))
  have h := baseFour_smooth r
  have h' := antiDirection_smooth r
  fun_prop

def mass (z : V) : ℝ := ∑ i, Complex.normSq (z i) ^ 2

private theorem normSq_smooth (r : ℕ) : ContDiff ℝ r Complex.normSq := by
  change ContDiff ℝ r (fun v : ℂ => Complex.reCLM v * Complex.reCLM v + Complex.imCLM v * Complex.imCLM v)
  fun_prop

theorem mass_smooth (r : ℕ) : ContDiff ℝ r mass := by
  exact ContDiff.sum fun i _ => ((normSq_smooth r).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℂ) i).contDiff).pow 2

theorem mass_nonneg (z : V) : 0 ≤ mass z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_eq_zero_iff (z : V) : mass z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (Complex.normSq (z i)))).mp h
    funext i
    exact Complex.normSq_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (hz i (Finset.mem_univ i)))
  · rintro rfl
    simp [mass]

def homogeneous (z : V) : AForm 4 := ((2/9 : ℂ) / (mass z : ℂ)^2) • numerator z

def column (j : Fin 6) : HSpace 5 →L[ℝ] V :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i,j)

def denominator (p : HSpace 5) : ℝ :=
  (∑ j, mass (column j p)^2) + Complex.normSq ((∑ i, p (i,i)) - 1)

theorem denominator_pos (p : HSpace 5) : 0 < denominator p := by
  have h₁ : 0 ≤ ∑ j, mass (column j p)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ := Complex.normSq_nonneg ((∑ i, p (i,i)) - 1)
  by_contra! h
  unfold denominator at h
  have hs : ∑ j, mass (column j p)^2 = 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (mass (column j p)))).mp hs
  have hp : p = 0 := by
    funext q
    rcases q with ⟨i,j⟩
    exact congrFun ((mass_eq_zero_iff _).mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      (hz j (Finset.mem_univ j)))) i
  subst p
  norm_num at h₂ h
  nlinarith [sq_nonneg (mass 0)]

/-- A smooth extension to the entire official projector matrix space. -/
def form : AmbientForm (HSpace 5) 4 := fun p =>
  ((2/9 : ℂ) / denominator p) •
      ∑ j : Fin 6, (numerator (column j p)).compContinuousLinearMap (column j)

theorem denominator_smooth (r : ℕ) : ContDiff ℝ r denominator := by
  have tr : ContDiff ℝ r (fun p : HSpace 5 => (∑ i, p (i,i)) - 1) := by fun_prop
  exact (ContDiff.sum fun j _ => ((mass_smooth r).comp (column j).contDiff).pow 2).add
    ((normSq_smooth r).comp tr)

theorem form_smooth (r : ℕ) : ContDiff ℝ r form := by
  have hd := denominator_smooth r
  have hn := numerator_smooth r
  have hsR : ContDiff ℝ r (fun p => (2/9 : ℝ) / denominator p) :=
    contDiff_const.div hd (fun p => (denominator_pos p).ne')
  have hs : ContDiff ℝ r (fun p => (2/9 : ℂ) / denominator p) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsR
  apply hs.smul
  apply ContDiff.sum
  intro j _
  let P : AForm 4 →L[ℝ] (HSpace 5 [⋀^Fin 4]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℂ) (column j)
  change ContDiff ℝ r (P ∘ numerator ∘ column j)
  exact P.contDiff.comp (hn.comp (column j).contDiff)

end
end OMA.FermatFourfold.Pham.GlobalResidue
