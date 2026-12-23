import HodgeFermatKoppelmanLocalHomotopy

/-! On an overlap, pullback commutes with the top antiholomorphic
component of the real exterior derivative. Local integral primitives of
compatible top coefficients therefore differ by a dbar-closed form. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
open OMA.S_wp_hodge_conjecture Martinelli ContinuousAlternatingMap Filter
open scoped Topology
noncomputable section

variable (A B : ProjectiveChart)

theorem transition_smoothAt (n : ℕ) {z : V} (hz : z ∈ (A.transition B).source) :
    ContDiffAt ℝ n (A.transition B) z := by
  have hpt := (A.point_smoothOn n z hz.1).contDiffAt (A.hol.1.mem_nhds hz.1)
  have eval (p : Fin 6 × Fin 6) : ContDiffAt ℝ n (fun y => A.point y p) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 × Fin 6 => ℂ) p).contDiff.contDiffAt.comp z hpt
  have hp : A.point z (B.pivot,B.pivot) ≠ 0 := by
    rw [← A.symm_coe hz.1]
    exact hz.2.1
  have hs : ContDiffAt ℝ n (fun y => B.coord (A.point y)) z := by
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ n (fun y => A.point y (_,B.pivot) / A.point y (B.pivot,B.pivot)) z
    simp only [div_eq_mul_inv]
    exact (eval _).mul ((eval (B.pivot,B.pivot)).fun_inv hp)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(A.transition B).open_source.mem_nhds hz] with w hw using A.transition_eq B hw

def pullThree (P : V → V [⋀^Fin 3]→L[ℝ] ℂ) (z : V) : V [⋀^Fin 3]→L[ℝ] ℂ :=
  (P (A.transition B z)).compContinuousLinearMap (fderiv ℝ (A.transition B) z)

theorem dbar_pullThree {P : V → V [⋀^Fin 3]→L[ℝ] ℂ} {z : V}
    (hz : z ∈ (A.transition B).source) (hP : DifferentiableAt ℝ P (A.transition B z))
    (v : Fin 4 → V) :
    dbarThree (A.pullThree B P) z v =
      dbarThree P (A.transition B z) (fun i => fderiv ℝ (A.transition B) z (v i)) := by
  have hd := extDeriv_pullback hP (A.transition_smoothAt B 2 hz) (by simp)
  unfold dbarThree pullThree
  rw [hd, ((A.transition_hol B hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  have lin (w : V) : (fderiv ℂ (A.transition B) z).restrictScalars ℝ (Complex.I • w) =
      Complex.I • (fderiv ℂ (A.transition B) z).restrictScalars ℝ w :=
    (fderiv ℂ (A.transition B) z).map_smul Complex.I w
  simp only [compContinuousLinearMap_apply,Function.comp_def,lin]

private theorem dbar_sub {P Q : V → V [⋀^Fin 3]→L[ℝ] ℂ} {z : V}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z) (v : Fin 4 → V) :
    dbarThree (fun y => P y - Q y) z v = dbarThree P z v - dbarThree Q z v := by
  have he : extDeriv (fun y => P y - Q y) z = extDeriv P z - extDeriv Q z := by
    change (alternatizeUncurryFinCLM ℝ V ℂ) (fderiv ℝ (fun y => P y - Q y) z) = _
    rw [fderiv_fun_sub hP hQ, map_sub]
    rfl
  simp only [dbarThree,he,ContinuousAlternatingMap.sub_apply]
  ring

/-- The cutoff extensions may differ outside the overlap. At each point where
their values obey the top-frame transition law, the difference of the two
local primitives has zero (0,4) exterior derivative. -/
theorem localTopPrimitive_overlap_closed {f g : V → ℂ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) {z : V}
    (hz : z ∈ (A.transition B).source)
    (hc : f z = g (A.transition B z) * A.antiMultiplier B z) (v : Fin 4 → V) :
    dbarThree (fun y => localTopPrimitive f y - A.pullThree B (localTopPrimitive g) y) z v = 0 := by
  have hT := A.transition_smoothAt B 2 hz
  have hg' := (localTopPrimitive_smooth (n := 1) hg hgs).differentiable one_ne_zero (A.transition B z)
  have hp : DifferentiableAt ℝ (A.pullThree B (localTopPrimitive g)) z :=
    (hg'.comp z (hT.differentiableAt (by decide))).continuousAlternatingMapCompContinuousLinearMap
      ((hT.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
  rw [dbar_sub ((localTopPrimitive_smooth (n := 1) hf hfs).differentiable one_ne_zero z) hp,
    A.dbar_pullThree B hz hg', dbar_localTopPrimitive hf hfs, dbar_localTopPrimitive hg hgs,
    A.topFrame_transition B hz, hc]
  ring

/-- Extension-free local data produce compact chart coefficients with the
prescribed germs and a closed difference of integral primitives on a neighborhood. -/
theorem exists_localTopPrimitive_overlap {f g : V → ℂ}
    (hf : ContDiffOn ℝ 1 f A.target) (hg : ContDiffOn ℝ 1 g B.target) {z : V}
    (hz : z ∈ (A.transition B).source)
    (hc : ∀ᶠ w in 𝓝 z, f w = g (A.transition B w) * A.antiMultiplier B w) :
    ∃ F G : V → ℂ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ ContDiff ℝ 1 G ∧
      HasCompactSupport G ∧ F =ᶠ[𝓝 z] f ∧ G =ᶠ[𝓝 (A.transition B z)] g ∧
      ∀ᶠ w in 𝓝 z, ∀ v : Fin 4 → V,
        dbarThree (fun y => localTopPrimitive F y - A.pullThree B (localTopPrimitive G) y) w v = 0 := by
  obtain ⟨F,hF,hFs,_,heF⟩ := projective_local_top_homotopy A hf z hz.1
  obtain ⟨G,hG,hGs,_,heG⟩ := projective_local_top_homotopy B hg (A.transition B z)
    ((A.transition B).map_source hz).1
  have hFf : F =ᶠ[𝓝 z] f := heF.mono fun w hw => by
    simpa only [antiTopFrame_standard,mul_one] using
      (dbar_localTopPrimitive hF hFs w (1 : Matrix (Fin 4) (Fin 4) ℂ)).symm.trans (hw _)
  have hGg : G =ᶠ[𝓝 (A.transition B z)] g := heG.mono fun w hw => by
    simpa only [antiTopFrame_standard,mul_one] using
      (dbar_localTopPrimitive hG hGs w (1 : Matrix (Fin 4) (Fin 4) ℂ)).symm.trans (hw _)
  refine ⟨F,G,hF,hFs,hG,hGs,hFf,hGg,?_⟩
  filter_upwards [hFf, (A.transition_hol B hz).continuousAt hGg,
    (A.transition B).open_source.mem_nhds hz, hc] with w hw₁ hw₂ hw hco
  exact A.localTopPrimitive_overlap_closed B hF hFs hG hGs hw (hw₁.trans (hco.trans (by rw [hw₂])))

/-- On triple overlaps the differences of primitives satisfy the additive
Čech cocycle law, with forms transported to the first chart. -/
theorem primitive_difference_cocycle (C : ProjectiveChart)
    (P Q R : V → V [⋀^Fin 3]→L[ℝ] ℂ) {z : V}
    (hz : z ∈ (A.transition B).source) (hw : A.transition B z ∈ (B.transition C).source) :
    (P z - A.pullThree B Q z) +
      A.pullThree B (fun y => Q y - B.pullThree C R y) z = P z - A.pullThree C R z := by
  have h : (B.transition C ∘ A.transition B) =ᶠ[𝓝 z] A.transition C := by
    filter_upwards [(A.transition B).open_source.mem_nhds hz] with y hy
    exact A.transition_cocycle B C hy
  have hD := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((B.transition_hol C hw).restrictScalars ℝ)
    ((A.transition_hol B hz).restrictScalars ℝ)] at hD
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [pullThree, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    compContinuousLinearMap_apply, A.transition_cocycle B C hz, ← hD, Function.comp_def,
    ContinuousLinearMap.comp_apply]
  abel

end
end OMA.FermatFourfold.Pham.ResidueCharts.ProjectiveChart
