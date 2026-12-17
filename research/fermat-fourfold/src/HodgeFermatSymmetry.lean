import HodgeFermatPlanes
import HodgeSegreSpanning

/-! # A diagonal cubic symmetry on the Fermat fourfold and on its rational homology -/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open scoped BigOperators

noncomputable section

/-- The same primitive root used to parametrize the Yang–Yu planes. -/
def cubicRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem primitive_cubicRoot : IsPrimitiveRoot cubicRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

theorem cubicRoot_character : cubicRoot ^ 2 + cubicRoot + 1 = 0 := by
  have h := primitive_cubicRoot.pow_eq_one
  have he : (cubicRoot ^ 2 + cubicRoot + 1) * (cubicRoot - 1) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (primitive_cubicRoot.ne_one (by decide)))

private def weight (i : Fin 6) : ℂ := if i = 0 then cubicRoot else 1

private theorem weight_cube (i : Fin 6) : weight i ^ 3 = 1 := by
  by_cases h : i = 0 <;> simp [weight, h, primitive_cubicRoot.pow_eq_one]

private theorem weight_unitary (i : Fin 6) : weight i * star (weight i) = 1 := by
  change weight i * (starRingEnd ℂ) (weight i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h : ‖weight i‖ = 1 := by
    by_cases hi : i = 0 <;> simp [weight, hi, primitive_cubicRoot.norm'_eq_one (by decide)]
  simp [h]

/-- Multiply the first homogeneous coordinate by a primitive cube root. -/
def rotateVector (z : Fin 6 → ℂ) (i : Fin 6) : ℂ := weight i * z i

/-- The resulting unitary conjugation on matrices in projector coordinates. -/
def rotateProjector (x : HSpace 5) (ij : Fin 6 × Fin 6) : ℂ :=
  (weight ij.1 * star (weight ij.2)) * x ij

theorem rotate_projPt (z : Fin 6 → ℂ) :
    projPt (rotateVector z) = rotateProjector (projPt z) := by
  have hd : ∑ i, rotateVector z i * star (rotateVector z i) = ∑ i, z i * star (z i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [rotateVector, star_mul]
    calc
      _ = (weight i * star (weight i)) * (z i * star (z i)) := by ring
      _ = _ := by rw [weight_unitary, one_mul]
  funext ij
  unfold projPt rotateProjector
  rw [hd]
  simp only [rotateVector, star_mul, div_eq_mul_inv]
  ring

theorem rotate_preserves_cubic : Set.MapsTo rotateProjector cubic cubic := by
  rintro _ ⟨z, hz, rfl, hsum⟩
  refine ⟨rotateVector z, ?_, rotate_projPt z, ?_⟩
  · intro he
    apply hz
    ext i
    have hi := congrFun he i
    have hwi : weight i ≠ 0 := by
      intro hn
      simpa [hn] using weight_cube i
    exact (mul_eq_zero.mp hi).resolve_left hwi
  · simpa [rotateVector, mul_pow, weight_cube] using hsum

/-- The continuous automorphism of the cubic in the official projective model. -/
def rotateCubic : C(cubic, cubic) where
  toFun x := ⟨rotateProjector x.val, rotate_preserves_cubic x.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro ij
    exact continuous_const.mul ((continuous_apply ij).comp continuous_subtype_val)

theorem rotateProjector_three (x : HSpace 5) :
    rotateProjector (rotateProjector (rotateProjector x)) = x := by
  funext ij
  change _ * (_ * (_ * x ij)) = x ij
  have hc : star (weight ij.2) ^ 3 = 1 := by
    simpa only [star_pow, star_one] using congrArg star (weight_cube ij.2)
  calc
    _ = (weight ij.1 ^ 3 * star (weight ij.2) ^ 3) * x ij := by ring
    _ = x ij := by rw [weight_cube, hc, one_mul, one_mul]

theorem rotateCubic_three :
    rotateCubic.comp (rotateCubic.comp rotateCubic) = ContinuousMap.id cubic :=
  ContinuousMap.ext fun x => Subtype.ext (rotateProjector_three x.val)

/-- The action on points is genuinely nontrivial, as seen on the first pair of coordinates. -/
theorem rotateCubic_ne_id : rotateCubic ≠ ContinuousMap.id cubic := by
  let w : Fin 6 → ℂ := ![1, -1, 0, 0, 0, 0]
  have hw : w ≠ 0 := by intro h; simpa [w] using congrFun h 0
  let p : cubic := ⟨projPt w, w, hw, rfl, by norm_num [w, Fin.sum_univ_succ]⟩
  have hc : projPt w (0, 1) = -(1 / 2 : ℂ) := by norm_num [w, projPt, Fin.sum_univ_succ]
  intro he
  have heval := congrArg (fun f : C(cubic, cubic) => (f p).val (0, 1)) he
  change (weight 0 * star (weight 1)) * projPt w (0, 1) = projPt w (0, 1) at heval
  simp [weight, hc] at heval
  exact primitive_cubicRoot.ne_one (by decide) (by linear_combination heval)

/-- The induced action on the actual four-cycle quotient of the official problem. -/
def rotateFourHomology : FourHomology cubic →ₗ[ℚ] FourHomology cubic := moveFourHomology rotateCubic

theorem rotateFourHomology_three (x : FourHomology cubic) :
    rotateFourHomology (rotateFourHomology (rotateFourHomology x)) = x := by
  unfold rotateFourHomology
  rw [moveFourHomology_comp rotateCubic rotateCubic, moveFourHomology_comp]
  change moveFourHomology (rotateCubic.comp (rotateCubic.comp rotateCubic)) x = x
  rw [rotateCubic_three, moveFourHomology_id]

end

end OMA.FermatFourfold
