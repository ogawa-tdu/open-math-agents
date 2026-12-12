import HodgeFermatMartinelliOrientedOverlap

/-! Transport of the antiholomorphic volume frame in the top-degree
coefficient of a Koppelman formula on the cubic. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
open OMA.FermatFourfold.Pham.Martinelli Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The coordinate (0,4) frame evaluated on real tangent vectors. -/
def antiTopFrame : V [⋀^Fin 4]→L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (TopCoefficient.volume.restrictScalars ℝ)

theorem antiTopFrame_apply (v : Fin 4 → V) : antiTopFrame v = star (Matrix.det v) := rfl

theorem antiTopFrame_standard : antiTopFrame (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  change star (Matrix.det (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1
  rw [Matrix.det_one,star_one]

theorem antiTopFrame_type (c : ℂ) (v : Fin 4 → V) :
    antiTopFrame (fun i => c • v i) = (star c)^4 * antiTopFrame v := by
  have h := congrArg star (Matrix.det_smul (v : Matrix (Fin 4) (Fin 4) ℂ) c)
  exact h.trans (by simp [antiTopFrame_apply,mul_comm])

private theorem volume_linear (L : V →L[ℂ] V) (v : Fin 4 → V) :
    TopCoefficient.volume (fun i => L (v i)) = L.det * TopCoefficient.volume v := by
  let D := TopCoefficient.volume.toAlternatingMap
  let e := Pi.basisFun ℂ (Fin 4)
  change D (L.toLinearMap ∘ v) = L.det * D v
  rw [D.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,e.det_comp]
  ring

variable (A B : ProjectiveChart)

def antiMultiplier (z : V) : ℂ := star (fderiv ℂ (A.transition B) z).det

theorem topFrame_transition {z : V} (hz : z ∈ (A.transition B).source) (v : Fin 4 → V) :
    antiTopFrame (fun i => fderiv ℝ (A.transition B) z (v i)) =
      A.antiMultiplier B z * antiTopFrame v := by
  rw [((A.transition_hol B hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  change star (TopCoefficient.volume (fun i => fderiv ℂ (A.transition B) z (v i))) =
    star _ * star (TopCoefficient.volume v)
  rw [volume_linear,star_mul,mul_comm]

theorem antiMultiplier_cocycle (C : ProjectiveChart) {z : V}
    (hz : z ∈ (A.transition B).source) (hw : A.transition B z ∈ (B.transition C).source) :
    A.antiMultiplier C z = B.antiMultiplier C (A.transition B z) * A.antiMultiplier B z := by
  have h : (B.transition C ∘ A.transition B) =ᶠ[𝓝 z] A.transition C := by
    filter_upwards [(A.transition B).open_source.mem_nhds hz] with y hy
    exact A.transition_cocycle B C hy
  unfold antiMultiplier
  rw [← h.fderiv_eq, fderiv_comp z (B.transition_hol C hw) (A.transition_hol B hz)]
  change star (LinearMap.det (_ ∘ₗ _)) = _
  rw [LinearMap.det_comp,star_mul,mul_comm]

/-- The signed diagonal integral of a target coefficient recovers its
pulled-back (0,4)-form at the center, on arbitrary source tangent vectors. -/
theorem topFrame_overlap_diagonal {x : cubic}
    (hx : x ∈ A.toOpenPartialHomeomorph.source ∩ B.toOpenPartialHomeomorph.source)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ (A.transition B).target) (v : Fin 4 → V) :
    let T := A.transition B
    let a := A.toOpenPartialHomeomorph x
    let b := B.toOpenPartialHomeomorph x
    (-(6 / (Real.pi : ℂ)^4) * (∑ i, ∫ z in T.source, (fderiv ℝ T z).det •
      (coefficient i (T z - b) * wirtinger φ (T z) i))) *
      (A.antiMultiplier B a * antiTopFrame v) =
      φ b * antiTopFrame (fun i => fderiv ℝ T a (v i)) := by
  have ha : A.toOpenPartialHomeomorph x ∈ (A.transition B).source :=
    ⟨A.toOpenPartialHomeomorph.map_source hx.1, by
      change A.toOpenPartialHomeomorph.symm (A.toOpenPartialHomeomorph x) ∈
        B.toOpenPartialHomeomorph.source
      simpa only [A.toOpenPartialHomeomorph.left_inv hx.1] using hx.2⟩
  dsimp only
  rw [(A.oriented_overlap_diagonal B hx hφ hs ht).2, A.topFrame_transition B ha]

end
end OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
