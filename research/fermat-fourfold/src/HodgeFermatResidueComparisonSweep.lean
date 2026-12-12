import HodgeFermatResidueComparison

/-! # Transgression along a family of transverse lines

During the interpolation `w + λ u` the tangent in the interpolation
direction is `t u`. The two-parameter contour therefore has a simple
pole. Its residue is the explicit three-form with numerator
`det[z,w,u,v₁,v₂,v₃]`, independent of λ and of the derivatives of the
three tangent lifts.
-/
namespace OMA.FermatFourfold.Pham.MovingResidue
noncomputable section
set_option maxRecDepth 4096

abbrev Triple := Fin 3 → Vector

/-- The primitive obtained by differentiating the normal tube. -/
def sweepPrimitive (z w u : Vector) (v : Triple) : ℂ :=
  contraction z w (Matrix.vecCons u v) / 9

private theorem update_head {E : Type*} (a b : E) (v : Fin 3 → E) :
    Function.update (Matrix.vecCons a v) 0 b = Matrix.vecCons b v := by
  funext i
  cases i using Fin.cases <;> simp

private theorem update_tail {E : Type*} (a b : E) (v : Fin 3 → E) (j : Fin 3) :
    Function.update (Matrix.vecCons a v) j.succ b = Matrix.vecCons a (Function.update v j b) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
  | succ k => by_cases h : k = j <;> simp [h]

private theorem zero_head (z w : Vector) (v : Triple) :
    contraction z w (Matrix.vecCons 0 v) = 0 := by
  rw [← ContinuousAlternatingMap.curryLeft_apply_apply]
  simp

theorem sweep_coefficient (z w u : Vector) (v dv : Triple) :
    coefficient z w (Matrix.vecCons 0 v) (Matrix.vecCons u dv) = sweepPrimitive z w u v := by
  rw [coefficient,Fin.sum_univ_succ]
  simp [update_head,update_tail,zero_head,sweepPrimitive]

theorem sweepPrimitive_shift (z w u : Vector) (v : Triple) (a : ℂ) :
    sweepPrimitive z (w + a • u) u v = sweepPrimitive z w u v := by
  unfold sweepPrimitive contraction
  simp only [map_add,map_smul,← ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_add,ContinuousAlternatingMap.curryLeft_smul,
    ContinuousAlternatingMap.curryLeft_same,add_apply,smul_apply,smul_zero,add_zero]

theorem sweep_meridian_integral (z w u : Vector) (a : ℂ) (v dv : Triple)
    (hz : fermatValue z = 0) (hw : first z w = 1) (hu : first z u = 0) {R : ℝ} (hr : 0 < R)
    (hp : ∀ t ∈ Metric.closedBall (0 : ℂ) R, factor z (w + a • u) t ≠ 0) :
    (circleIntegral (fun t : ℂ => doublePole (z + t • (w + a • u))
      (Matrix.vecCons (w + a • u) (Matrix.vecCons (t • u) (fun j => v j + t • dv j)))) 0 R) /
      (2 * Real.pi * Complex.I) = sweepPrimitive z w u v := by
  have hfirst : first z (w + a • u) = 1 := by
    have he : first z (w + a • u) = first z w + a * first z u := by
      unfold first
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he,hw,hu,mul_zero,add_zero]
  have he := meridian_integral z (w + a • u) (Matrix.vecCons 0 v) (Matrix.vecCons u dv)
    hz hfirst hr hp
  have rows (t : ℂ) : (fun i => Matrix.vecCons (0 : Vector) v i + t • Matrix.vecCons u dv i) =
      Matrix.vecCons (t • u) (fun j => v j + t • dv j) := by
    funext i
    cases i using Fin.cases <;> simp
  simp_rw [rows] at he
  exact he.trans ((sweep_coefficient _ _ _ _ _).trans (sweepPrimitive_shift z w u v a))

end
end OMA.FermatFourfold.Pham.MovingResidue
