import HodgeFermatPlanes
import HodgePlaneCells
import HodgeSurfacePeriods
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Holomorphic local coordinates with differentiable ambient inverses
through every point of the Fermat cubic in its official projector embedding. -/
namespace OMA.FermatFourfold.Pham.ResidueCharts
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface Filter
open scoped Topology
noncomputable section

private abbrev Six := Fin 6 → ℂ
private abbrev Four := HChartSpace 4

def normalized (i : Fin 6) (x : HSpace 5) : Six := fun k => x (k,i) / x (i,i)

theorem normalized_diff (i : Fin 6) {x : HSpace 5} (h : x (i,i) ≠ 0) :
    DifferentiableAt ℝ (normalized i) x := by
  apply differentiableAt_pi.mpr
  intro k
  simp only [normalized,div_eq_mul_inv]
  exact (differentiableAt_apply (k,i) x).mul ((differentiableAt_apply (i,i) x).inv h)

theorem diag_iff (i : Fin 6) {z : Six} (hz : z ≠ 0) :
    projPt z (i,i) ≠ 0 ↔ z i ≠ 0 := by
  change z i * star (z i) / _ ≠ 0 ↔ _
  constructor
  · intro h he
    apply h
    simp [he]
  · intro hi
    exact div_ne_zero (mul_ne_zero hi (by simpa using hi)) (projPt_den_ne_zero hz)

theorem normalized_spec {i : Fin 6} {x : HSpace 5} (hx : x ∈ cubic) (hi : x (i,i) ≠ 0) :
    normalized i x i = 1 ∧ (∑ k, normalized i x k ^ 3) = 0 ∧ projPt (normalized i x) = x := by
  obtain ⟨z,hz,rfl,hF⟩ := hx
  have hz' := (diag_iff i hz).mp hi
  have h : normalized i (projPt z) = (z i)⁻¹ • z := by
    ext k
    let D := ∑ j, z j * star (z j)
    have hD : D ≠ 0 := projPt_den_ne_zero hz
    change (z k * star (z i) / D) / (z i * star (z i) / D) = (z i)⁻¹ * z k
    field_simp [hD,hz',show star (z i) ≠ 0 by simpa using hz']
  refine ⟨div_self hi,?_,?_⟩
  · simp [h,Pi.smul_apply,mul_pow,← Finset.mul_sum,hF]
  · rw [h,OMA.ProjectorCells.projector_scale _ (inv_ne_zero hz')]

def parameters (i : Fin 6) (j : Fin 5) (x : HSpace 5) : Four :=
  fun k => normalized i x (i.succAbove (j.succAbove k))

def rhs (y : Four) : ℂ := -(1 + ∑ k, y k ^ 3)

theorem rhs_diff : Differentiable ℂ rhs := by unfold rhs; fun_prop

theorem rhs_parameters {i : Fin 6} {j : Fin 5} {x : HSpace 5}
    (hx : x ∈ cubic) (hi : x (i,i) ≠ 0) :
    rhs (parameters i j x) = normalized i x (i.succAbove j) ^ 3 := by
  obtain ⟨hi',hF,_⟩ := normalized_spec hx hi
  rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j,hi',one_pow] at hF
  unfold rhs parameters
  linear_combination -hF

def cubeChart (a : ℂ) (ha : a ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  ((hasStrictDerivAt_pow 3 a).hasStrictFDerivAt_equiv (by simpa using ha)).toOpenPartialHomeomorph _

theorem cube_source {a : ℂ} (ha : a ≠ 0) : a ∈ (cubeChart a ha).source :=
  ((hasStrictDerivAt_pow 3 a).hasStrictFDerivAt_equiv (by simpa using ha)).mem_toOpenPartialHomeomorph_source

def fill (i : Fin 6) (j : Fin 5) (Q : OpenPartialHomeomorph ℂ ℂ) (y : Four) : Six :=
  i.insertNth 1 (j.insertNth (Q.symm (rhs y)) y)

theorem fill_hol {a : ℂ} (ha : a ≠ 0) (i : Fin 6) (j : Fin 5) :
    let Q := cubeChart a ha
    HolLiftInto cubic (rhs ⁻¹' (Q.target ∩ {0}ᶜ)) (fill i j Q) := by
  let Q := cubeChart a ha
  let U := rhs ⁻¹' (Q.target ∩ {0}ᶜ)
  have hU : IsOpen U := (Q.open_target.inter isClosed_singleton.isOpen_compl).preimage rhs_diff.continuous
  have inv {y : Four} (hy : y ∈ U) : (Q.symm (rhs y))^3 = rhs y := Q.right_inv hy.1
  refine ⟨hU,?_,?_⟩
  · intro y hy
    have hn : Q.symm (rhs y) ≠ 0 := by
      intro he
      apply hy.2
      rw [← inv hy,he]
      norm_num
    have hd := Q.hasDerivAt_symm hy.1 (f' := 3 * Q.symm (rhs y)^2) (by simp [hn])
      (by simpa [Q,cubeChart] using (hasDerivAt_pow 3 (Q.symm (rhs y))))
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro k
    induction k using i.succAboveCases with
    | x => simp [fill]
    | p k =>
      induction k using j.succAboveCases with
      | x => simpa [fill,Q,Function.comp_def] using hd.differentiableAt.comp y (rhs_diff y)
      | p k => simpa [fill] using (differentiableAt_apply k y (𝕜 := ℂ))
  · intro y hy
    have hn : fill i j Q y ≠ 0 := by
      intro h
      simpa [fill] using congrFun h i
    refine ⟨hn,_,hn,rfl,?_⟩
    rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j]
    simp only [fill,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,one_pow,inv hy]
    unfold rhs
    ring

theorem exists_chart_indices {x : HSpace 5} (hx : x ∈ cubic) :
    ∃ (i : Fin 6) (j : Fin 5), x (i,i) ≠ 0 ∧ normalized i x (i.succAbove j) ≠ 0 := by
  obtain ⟨z,hz,he,hF⟩ := hx
  have hx' : x ∈ cubic := ⟨z,hz,he,hF⟩
  obtain ⟨i,hzi⟩ : ∃ i, z i ≠ 0 := by simpa [funext_iff] using hz
  have hi : x (i,i) ≠ 0 := he ▸ (diag_iff i hz).mpr hzi
  have hex : ∃ j : Fin 5, normalized i x (i.succAbove j) ≠ 0 := by
    by_contra! hn
    have ⟨h₀,hF,_⟩ := normalized_spec hx' hi
    rw [Fin.sum_univ_succAbove _ i] at hF
    simp [hn,h₀] at hF
  obtain ⟨j,hj⟩ := hex
  exact ⟨i,j,hi,hj⟩

/-- Each point has an actual four-complex-dimensional holomorphic lift with a
real-differentiable inverse defined in the ambient projector coordinates. -/
theorem local_coordinates {x : HSpace 5} (hx : x ∈ cubic) :
    ∃ (U : Set Four) (g : Four → Six) (p : HSpace 5 → Four),
      HolLiftInto cubic U g ∧ p x ∈ U ∧ DifferentiableAt ℝ p x ∧
        ∀ᶠ y in 𝓝 x, y ∈ cubic → projPt (g (p y)) = y := by
  obtain ⟨i,j,hi,hj⟩ := exists_chart_indices hx
  let a := normalized i x (i.succAbove j)
  let Q := cubeChart a hj
  have ha : a ∈ Q.source := cube_source hj
  have dnorm := normalized_diff i hi
  refine ⟨rhs ⁻¹' (Q.target ∩ {0}ᶜ),fill i j Q,parameters i j,fill_hol hj i j,?_,?_,?_⟩
  · change rhs (parameters i j x) ∈ Q.target ∩ {0}ᶜ
    rw [rhs_parameters hx hi]
    exact ⟨Q.map_source ha,pow_ne_zero _ hj⟩
  · apply differentiableAt_pi.mpr
    intro k
    exact (differentiableAt_apply (i.succAbove (j.succAbove k)) (normalized i x) (𝕜 := ℝ)).comp x dnorm
  · have hne : ∀ᶠ y in 𝓝 x, y (i,i) ≠ 0 :=
      (continuous_apply (i,i)).continuousAt.eventually_ne hi
    have hsource : ∀ᶠ y in 𝓝 x, normalized i y (i.succAbove j) ∈ Q.source :=
      ((continuous_apply _).continuousAt.comp dnorm.continuousAt) (Q.open_source.mem_nhds ha)
    filter_upwards [hne,hsource] with y hi' hs hy
    refine (congrArg projPt ?_).trans (normalized_spec hy hi').2.2
    funext k
    induction k using i.succAboveCases with
    | x => simpa [fill] using (normalized_spec hy hi').1.symm
    | p k =>
      induction k using j.succAboveCases with
      | x => simp only [fill,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,rhs_parameters hy hi']; exact Q.left_inv hs
      | p k => simp [fill,parameters]

end
end OMA.FermatFourfold.Pham.ResidueCharts
