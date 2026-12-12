import HodgeFermatKoppelmanOffRegular
import HodgeFermatKoppelmanFlux

/-! Scalar divergence of the three-form in a constant complex frame. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli ContinuousAlternatingMap Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

def directionalWirtinger (f : V → ℂ) (y v : V) : ℂ :=
  (fderiv ℝ f y v + Complex.I * fderiv ℝ f y (Complex.I • v)) / 2

theorem wirtinger_in_frame {f : V → ℂ} {y : V} (hf : DifferentiableAt ℝ f y)
    (L : V ≃L[ℂ] V) (i : Fin 4) :
    wirtinger (f ∘ L.symm) (L y) i = directionalWirtinger f y (L.symm (Pi.single i 1)) := by
  have e : (Pi.single i Complex.I : V) = Complex.I • (Pi.single i 1 : V) := by
    ext j
    by_cases h : j = i <;> simp [h]
  have hd : HasFDerivAt (f ∘ L.symm)
      ((fderiv ℝ f y).comp (L.symm.toContinuousLinearMap.restrictScalars ℝ)) (L y) :=
    (show HasFDerivAt f (fderiv ℝ f y) (L.symm (L y)) by simpa using hf.hasFDerivAt).comp _
      (L.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
  simp [wirtinger, directionalWirtinger, hd.fderiv, e]

theorem lerayChartForm_rotated (A B : ProjectiveChart) (a : V) {y : V} (hy : y ∈ B.target)
    (v : Fin 3 → V) : lerayChartForm A B a y (fun j => Complex.I • v j) =
      Complex.I * lerayChartForm A B a y v := by
  let S := fderiv ℂ B.lift y
  have hS : fderiv ℝ B.lift y = S.restrictScalars ℝ :=
    (((B.hol.2.1 y hy).differentiableAt (B.hol.1.mem_nhds hy)).hasFDerivAt.restrictScalars ℝ).fderiv
  let F := polarizedKernel A.pivot (A.lift a) (B.lift y) (star (B.lift y))
  let c := -6 * KoppelmanLeray.residueFactor A a
  change c * F (fun j => star (fderiv ℝ B.lift y (Complex.I • v j))) =
    Complex.I * (c * F (fun j => star (fderiv ℝ B.lift y (v j))))
  rw [hS]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, star_smul,
    Complex.star_def, Complex.conj_I, F.map_smul_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf
  simp

/-- The complex-frame scalar divergence vanishes at distinct projective points. -/
theorem lerayChartForm_signed_divergence (A B : ProjectiveChart) {a y : V}
    (ha : a ∈ A.target) (hy : y ∈ B.target) (hne : A.point a ≠ B.point y)
    (v : Fin 4 → V) :
    ∑ i, (-1 : ℂ)^i.val * directionalWirtinger
      (fun z => lerayChartForm A B a z (i.removeNth v)) y (v i) = 0 := by
  let F := lerayChartForm A B a
  have hs : DifferentiableAt ℝ F y := ((lerayChartForm_jointSmooth A B ha hy hne).comp y
    (contDiffAt_const.prodMk (contDiffAt_id (𝕜 := ℝ)))).differentiableAt one_ne_zero
  have hrot (i : Fin 4) : (fun z => F z (i.removeNth (fun j => Complex.I • v j))) =ᶠ[𝓝 y]
      fun z => Complex.I * F z (i.removeNth v) := by
    filter_upwards [B.hol.1.mem_nhds hy] with z hz
    exact lerayChartForm_rotated A B a hz _
  have he := dbar_lerayChartForm A B ha hy hne v
  change (extDeriv F y v + extDeriv F y (fun j => Complex.I • v j)) / 2 = 0 at he
  rw [extDeriv_apply hs, extDeriv_apply hs, ← Finset.sum_add_distrib, Finset.sum_div] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hrot i).fderiv_eq (𝕜 := ℝ), ((hs.continuousAlternatingMap_apply_const _).hasFDerivAt.const_mul
    Complex.I).fderiv]
  simp only [directionalWirtinger, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change (-1 : ℂ)^i.val * ((fderiv ℝ (fun z => F z (i.removeNth v)) y (v i) +
    Complex.I * fderiv ℝ (fun z => F z (i.removeNth v)) y (Complex.I • v i)) / 2) =
    ((-1 : ℂ)^i.val * fderiv ℝ (fun z => F z (i.removeNth v)) y (v i) +
     (-1 : ℂ)^i.val * (Complex.I * fderiv ℝ (fun z => F z (i.removeNth v)) y (Complex.I • v i))) / 2
  ring

end
end OMA.FermatFourfold.Pham.KoppelmanOff
