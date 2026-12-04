import HodgeFermatMartinelliTopFrame
import Mathlib.Analysis.Complex.Conformal

/-! The (0,4) component of the actual real exterior derivative of an
antiholomorphic three-frame with variable complex coefficients. -/
namespace OMA.FermatFourfold.Pham.Martinelli
open ContinuousAlternatingMap ResidueCharts.ProjectiveChart
noncomputable section

private def antiPart (D : V →L[ℝ] ℂ) : V →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (D + Complex.I • D.comp ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ))

private theorem antiPart_apply (D : V →L[ℝ] ℂ) (v : V) :
    antiPart D v = (D v + Complex.I * D (Complex.I • v)) / 2 := by
  change (2 : ℂ)⁻¹ * _ = _
  rw [div_eq_inv_mul]
  rfl

private def conjugatePart (D : V →L[ℝ] ℂ) : V →L[ℂ] ℂ := by
  let q := Complex.conjCLE.toContinuousLinearMap.comp (antiPart D)
  have hI (v : V) : q (Complex.I • v) = Complex.I * q v := by
    change star (antiPart D (Complex.I • v)) = Complex.I * star (antiPart D v)
    simp only [antiPart_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
      star_div₀, star_ofNat, star_add, star_mul, Complex.star_def, Complex.conj_I, map_neg]
    ring_nf
    simp [Complex.I_sq]
    ring
  refine { toFun := q, map_add' := q.map_add, cont := q.continuous, map_smul' := ?_ }
  intro c v
  let line := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have hs := real_linearMap_map_smul_complex (ℓ := (q.comp line).toLinearMap)
    (by simpa [line, smul_eq_mul] using hI v) c 1
  simpa [line] using hs

private theorem conjugatePart_apply (D : V →L[ℝ] ℂ) (v : V) :
    star (conjugatePart D v) = antiPart D v := star_star _

/-- Conjugating the antiholomorphic part of a real differential gives a
complex-linear covector, evaluated here on arbitrary real tangent vectors. -/
theorem exists_conjugate_wirtinger_direction (D : V →L[ℝ] ℂ) :
    ∃ P : V →L[ℂ] ℂ, ∀ v : V, star (P v) = (D v + Complex.I * D (Complex.I • v)) / 2 :=
  ⟨conjugatePart D, fun v => (conjugatePart_apply D v).trans (antiPart_apply D v)⟩

private theorem top_laplace (D : V →L[ℂ] ℂ) (a : V) (v : Fin 4 → V) :
    ∑ i, (-1 : ℂ)^i.val * D (v i) * TopCoefficient.volume (Fin.cons a (i.removeNth v)) =
      D a * TopCoefficient.volume v := by
  let A := alternatizeUncurryFin (D.smulRight TopCoefficient.volume)
  have hz : A (Fin.cons a v) = 0 := by
    apply A.toAlternatingMap.map_linearDependent
    intro h
    have hh := h.fintype_card_le_finrank
    simp [V] at hh
  change alternatizeUncurryFin (D.smulRight TopCoefficient.volume) (Fin.cons a v) = 0 at hz
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_succ] at hz
  have hr (i : Fin 4) : i.succ.removeNth (α := fun _ => V) (Fin.cons a v) =
      Fin.cons a (i.removeNth v) := by
    funext j
    induction j using Fin.cases <;> simp [Fin.removeNth]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,Fin.cons_succ,
    ContinuousLinearMap.smulRight_apply,coe_smul,Pi.smul_apply,smul_eq_mul,
    Fin.removeNth_zero,Fin.tail_cons, Fin.val_succ,pow_succ,hr,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,mul_neg_one,neg_mul,← mul_assoc,
    Finset.sum_neg_distrib] at hz
  linear_combination -hz

private theorem anti_laplace (D : V →L[ℝ] ℂ) (a : V) (v : Fin 4 → V) :
    (∑ i, (-1 : ℂ)^i.val * antiPart D (v i) * antiTopFrame (Fin.cons a (i.removeNth v))) =
      antiPart D a * antiTopFrame v := by
  have h := congrArg star (top_laplace (conjugatePart D) a v)
  simp only [star_sum, star_mul, star_pow, star_neg, star_one, conjugatePart_apply] at h
  simpa only [antiTopFrame_apply, TopCoefficient.volume_apply, mul_comm, mul_left_comm, mul_assoc] using h

def antiThreeFrame (j : Fin 4) : V [⋀^Fin 3]→L[ℝ] ℂ :=
  antiTopFrame.curryLeft (Pi.single j 1)

theorem antiThreeFrame_scale (j : Fin 4) (c : ℂ) (v : Fin 3 → V) :
    antiThreeFrame j (fun k => c • v k) = (star c)^3 * antiThreeFrame j v := by
  let Ω := TopCoefficient.volume.curryLeft (Pi.single j 1)
  change star (Ω (fun k => c • v k)) = (star c)^3 * star (Ω v)
  rw [Ω.map_smul_univ]
  simp

def dbarThree (B : V → V [⋀^Fin 3]→L[ℝ] ℂ) (x : V) (v : Fin 4 → V) : ℂ :=
  (extDeriv B x v + extDeriv B x (fun i => Complex.I • v i)) / 2

/-- For a coefficient times a constant (0,3) frame, the (0,4) projection of
the exterior derivative differentiates precisely its missing coordinate. -/
theorem dbarThree_smul_frame {g : V → ℂ} {x : V} (hg : DifferentiableAt ℝ g x)
    (j : Fin 4) (v : Fin 4 → V) :
    dbarThree (fun y => g y • antiThreeFrame j) x v = wirtinger g x j * antiTopFrame v := by
  let D := fderiv ℝ g x
  have de (w : Fin 4 → V) :
      extDeriv (fun y => g y • antiThreeFrame j) x w =
        ∑ i, (-1 : ℂ)^i.val * D (w i) * antiThreeFrame j (i.removeNth w) := by
    rw [extDeriv,(hg.hasFDerivAt.smul_const (antiThreeFrame j)).fderiv,alternatizeUncurryFin_apply]
    simp only [ContinuousLinearMap.smulRight_apply, coe_smul, Pi.smul_apply, smul_eq_mul,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, D, mul_assoc]
  have hrot (i : Fin 4) : antiThreeFrame j (i.removeNth (fun k => Complex.I • v k)) =
      Complex.I * antiThreeFrame j (i.removeNth v) := by
    change antiThreeFrame j (fun k => Complex.I • i.removeNth v k) = _
    rw [antiThreeFrame_scale, Complex.star_def, Complex.conj_I]
    ring_nf
    simp
  have he : Complex.I • (Pi.single j (1 : ℂ) : V) = Pi.single j Complex.I := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  rw [dbarThree,de,de,← Finset.sum_add_distrib,Finset.sum_div]
  change _ = wirtinger g x j * antiTopFrame v
  calc
    _ = ∑ i, (-1 : ℂ)^i.val * antiPart D (v i) * antiTopFrame
        (Fin.cons (Pi.single j 1) (i.removeNth v)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrot, antiPart_apply]
      have frame (u : Fin 3 → V) :
          antiThreeFrame j u = antiTopFrame (Fin.cons (Pi.single j 1) u) := rfl
      simp only [frame]
      ring
    _ = _ := by rw [anti_laplace,antiPart_apply,he]; rfl

end
end OMA.FermatFourfold.Pham.Martinelli
