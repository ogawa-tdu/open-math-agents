import HodgeFermatKoppelmanOffPolarized
import HodgeFermatKoppelmanHefer
import HodgeFermatKoppelmanGram

/-! For fixed source w, the surviving top-input determinant coefficient has
rows [weighted horizontal Hefer, Leray b, D b, D b, D b]. Its polarized target
exterior derivative vanishes off the projective diagonal. All statements here
use that determinant order, before the universal wedge and residue factors. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def polarizedKernel (k : Fin 6) (w z : Homogeneous) :=
  polarizedForm k w z (Hefer.Projective.weightedHefer w z)

theorem polarizedGram_star (w z : Homogeneous) :
    polarizedGram w z (star z) = (KoppelmanGram.gram w z : ℂ) := by
  rw [polarizedGram_eq, KoppelmanGram.gram_complex]
  simp only [dot, Pi.star_apply]
  congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem extDeriv_polarizedKernel (k : Fin 6) (w z t : Homogeneous) (hw : w k ≠ 0)
    (hFw : fermatValue w = 0) (hFz : fermatValue z = 0) (ht : polarizedGram w z t ≠ 0) :
    extDeriv (polarizedKernel k w z) t = 0 := by
  exact polarizedForm_closed k w z t _ hw ht
    (Hefer.Projective.weightedHefer_horizontal w z (fun h => hw (congrFun h k)))
    (Hefer.Projective.weightedHefer_cubic w z hFw hFz)

private theorem lerayRow_jointSmooth (k : Fin 6) (w z t : Homogeneous)
    (ht : polarizedGram w z t ≠ 0) :
    ContDiffAt ℂ 2 (fun p : Homogeneous × Homogeneous => lerayRow k w p.1 p.2) (z,t) := by
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℂ 2 (fun p : Homogeneous × Homogeneous =>
    lerayNumerator w p.2 (k.succAbove i) / polarizedGram w p.1 p.2) (z,t)
  have hN : ContDiff ℂ 2 (fun p : Homogeneous × Homogeneous => lerayNumerator w p.2 (k.succAbove i)) := by
    simp only [lerayNumerator, dot]
    fun_prop
  have hG : ContDiff ℂ 2 (fun p : Homogeneous × Homogeneous => polarizedGram w p.1 p.2) := by
    simp only [polarizedGram, dot, lerayNumerator]
    fun_prop
  exact hN.contDiffAt.div hG.contDiffAt ht

private def doubleInsert : Row →L[ℂ] Row →L[ℂ] (Row [⋀^Fin 3]→L[ℂ] ℂ) :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℂ) (E := Row) (F := ℂ) (n := 3)).toContinuousLinearMap.comp
    determinant.curryLeft

/-- Joint holomorphicity treats the target lift and its conjugate as independent
variables. It includes the parameter dependence of the partial derivative Db. -/
theorem polarizedKernel_jointHol (k : Fin 6) (w z t : Homogeneous)
    (ht : polarizedGram w z t ≠ 0) :
    DifferentiableAt ℂ (fun p : Homogeneous × Homogeneous => polarizedKernel k w p.1 p.2) (z,t) := by
  let F (p : Homogeneous × Homogeneous) := lerayRow k w p.1
  have hF : ContDiffAt ℂ 2 (Function.uncurry F) ((z,t),t) := by
    let g : (Homogeneous × Homogeneous) × Homogeneous → Homogeneous × Homogeneous :=
      fun p => (p.1.1, p.2)
    have hg : ContDiff ℂ 2 g := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    exact (lerayRow_jointSmooth k w z t ht).comp ((z,t),t) (f := g) hg.contDiffAt
  have hD : ContDiffAt ℂ 1 (fun p : Homogeneous × Homogeneous => fderiv ℂ (F p) p.2) (z,t) :=
    hF.fderiv contDiffAt_snd (by decide)
  have hL : DifferentiableAt ℂ (fun p : Homogeneous × Homogeneous =>
      affineRow k (Hefer.Projective.weightedHefer w p.1)) (z,t) := by
    apply differentiableAt_pi.mpr
    intro i
    exact (Hefer.Projective.weightedHefer_holomorphic w (Pi.single (k.succAbove i) 1) z).comp
      (z,t) (f := Prod.fst) differentiableAt_fst
  have hn : DifferentiableAt ℂ (fun p : Homogeneous × Homogeneous =>
      doubleInsert (affineRow k (Hefer.Projective.weightedHefer w p.1))) (z,t) := by
    have hc : ContDiff ℂ 1 doubleInsert := ContinuousLinearMap.contDiff _
    exact (hc.differentiable one_ne_zero _).comp (z,t) hL
  have hb := hn.clm_apply ((lerayRow_jointSmooth k w z t ht).differentiableAt (by decide))
  exact hb.continuousAlternatingMapCompContinuousLinearMap (hD.differentiableAt one_ne_zero)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
