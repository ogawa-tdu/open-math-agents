import HodgeChernLog
import HodgeProjectiveLineCycle

namespace OMA.LineWinding
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.Chern OMA.ProjectiveLineCycle

/-- First homogeneous coordinate on the oriented characteristic triangle of the line. -/
noncomputable def boundaryCoordinate : Simplex 2 ℂ :=
  ⟨fun t => lift t 0, by
    have c (i : Fin 3) : Continuous (fun t : BarySimplex 2 => t.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have e (x y : ℝ) : Complex.mk x y = (x:ℂ) + (y:ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    change Continuous (fun t : BarySimplex 2 => Complex.mk _ _)
    simp_rw [e]
    exact (Complex.continuous_ofReal.comp ((c 1).sub (c 0))).add
      ((Complex.continuous_ofReal.comp ((c 2).sub (c 0))).mul continuous_const)⟩

private theorem coords (t : BarySimplex 1) :
    simplexFace boundaryCoordinate 0 t = Complex.mk (t.val 0) (t.val 1) ∧
    simplexFace boundaryCoordinate 1 t = Complex.mk (-t.val 0) (t.val 1-t.val 0) ∧
    simplexFace boundaryCoordinate 2 t = Complex.mk (t.val 1-t.val 0) (-t.val 0) := by
  simp [simplexFace,boundaryCoordinate,lift,stdSimplex.map,
    FunOnFinite.linearMap_apply_apply,Finset.sum_filter,Fin.sum_univ_succ,Fin.succAbove,Fin.lt_def]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

private theorem branches (t : BarySimplex 1) :
    simplexFace boundaryCoordinate 0 t ∈ Complex.slitPlane ∧
    -(simplexFace boundaryCoordinate 1 t) ∈ Complex.slitPlane ∧
    simplexFace boundaryCoordinate 2 t ∈ Complex.slitPlane := by
  rcases coords t with ⟨e₀,e₁,e₂⟩
  have h : t.val 0 + t.val 1 = 1 := by simpa [Fin.sum_univ_succ] using t.property.2
  rw [e₀,e₁,e₂]
  change (0 < t.val 0 ∨ t.val 1 ≠ 0) ∧
    (0 < -(-t.val 0) ∨ -(t.val 1-t.val 0) ≠ 0) ∧
    (0 < t.val 1-t.val 0 ∨ -t.val 0 ≠ 0)
  rcases (t.property.1 0).eq_or_lt with h₀|h₀
  · constructor
    · right; linarith
    · exact ⟨Or.inr (by linarith),Or.inl (by linarith)⟩
  · exact ⟨Or.inl h₀,Or.inl (by linarith),Or.inr (by linarith)⟩

private theorem inc_log (f : Simplex 1 ℂ) (h : ∀ t, f t ∈ Complex.slitPlane) :
    logIncrement f = Complex.log (f (stdSimplex.vertex 1)) -
      Complex.log (f (stdSimplex.vertex 0)) := by
  exact logIncrement_of_log f ⟨fun t => Complex.log (f t),f.continuous.clog h⟩
    (fun t => Complex.exp_log (Complex.slitPlane_ne_zero (h t)))

private theorem inc_rotated (f : Simplex 1 ℂ) (h : ∀ t, -(f t) ∈ Complex.slitPlane) :
    logIncrement f = Complex.log (-f (stdSimplex.vertex 1)) -
      Complex.log (-f (stdSimplex.vertex 0)) := by
  let g : Simplex 1 ℂ := ⟨fun t => Complex.log (-f t) + Complex.log (-1),
    (f.continuous.neg.clog h).add continuous_const⟩
  have hg (t) : Complex.exp (g t) = f t := by
    change Complex.exp (_+_) = _
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (h t)),
      Complex.exp_log (by norm_num : (-1:ℂ) ≠ 0)]
    ring
  rw [logIncrement_of_log f g hg]
  dsimp only [g,ContinuousMap.coe_mk]
  ring

private theorem log_difference (z : ℂ) (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = (Real.pi:ℂ) * Complex.I := by
  simp only [Complex.log,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,Complex.ofReal_sub]
  ring

/-- With face signs +,-,+ the boundary winds once counterclockwise. -/
theorem line_boundary_winding :
    logIncrement (simplexFace boundaryCoordinate 0) -
    logIncrement (simplexFace boundaryCoordinate 1) +
    logIncrement (simplexFace boundaryCoordinate 2) = Chern.period := by
  rw [inc_log _ (fun t => (branches t).1),inc_rotated _ (fun t => (branches t).2.1),
    inc_log _ (fun t => (branches t).2.2)]
  simp only [(coords _).1,(coords _).2.1,(coords _).2.2]
  have e (x y : ℝ) : Complex.mk x y = (x:ℂ) + (y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  simp [e,Complex.log_I,Complex.log_neg_I,Chern.period]
  have hd := log_difference (1+Complex.I) (by simp)
  rw [show Complex.I+1=1+Complex.I by ring,show -1 + -Complex.I = -(1+Complex.I) by ring]
  linear_combination hd

end OMA.LineWinding
