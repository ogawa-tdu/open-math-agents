import PhaseLinking.TriangleEdges

/-! A global phase fit which remains optimal after deleting each channel has
zero sine residual on every edge. This forces every triangle product to be real. -/

namespace PhaseLinking

open scoped ComplexConjugate
noncomputable section

private def incidence {n : ℕ} (i : Fin n) (e : Edge n) : ℝ :=
  (if e.1.1 = i then 1 else 0) - (if e.1.2 = i then 1 else 0)

private def residual {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ) (e : Edge n) : ℝ :=
  (gram z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2)

private theorem vertex_stationary {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ)
    (w : Edge n → ℝ) (hmax : ∀ η, weightedScore w z η ≤ weightedScore w z θ) (i : Fin n) :
    ∑ e, w e * (Real.sin (residual z θ e) * incidence i e) = 0 := by
  let F := fun t : ℝ => ∑ e, w e * Real.cos (residual z θ e - t * incidence i e)
  have hmax' : IsLocalMax F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    let η := fun j : Fin n => θ j + t * (if j = i then 1 else 0)
    have h := hmax η
    have he (e : Edge n) : (gram z e.1.1 e.1.2).arg - (η e.1.1 - η e.1.2) =
        residual z θ e - t * incidence i e := by unfold η residual incidence; ring
    simpa only [F, weightedScore, he, zero_mul, sub_zero, residual] using h
  apply hmax'.hasDerivAt_eq_zero
  apply HasDerivAt.fun_sum
  intro e _
  have h := (((hasDerivAt_const (0 : ℝ) (residual z θ e)).sub
    ((hasDerivAt_id (0:ℝ)).mul_const (incidence i e))).cos).const_mul (w e)
  simpa [mul_assoc] using h

/-- Global and vertex-deleted first-order conditions isolate each oriented edge. -/
theorem edge_sine_zero_of_deletion_maxima {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ)
    (hfull : ∀ η, weightedScore (fun _ => 1) z η ≤ weightedScore (fun _ => 1) z θ)
    (hdel : ∀ (h : Fin n) η,
      weightedScore (fun e => if e.1.1 ≠ h ∧ e.1.2 ≠ h then 1 else 0) z η ≤
      weightedScore (fun e => if e.1.1 ≠ h ∧ e.1.2 ≠ h then 1 else 0) z θ)
    (e : Edge n) :
    Real.sin ((gram z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2)) = 0 := by
  let keep := fun f : Edge n => f.1.1 ≠ e.1.2 ∧ f.1.2 ≠ e.1.2
  let g := fun f : Edge n => Real.sin (residual z θ f) * incidence e.1.1 f
  have hall : ∑ f, g f = 0 := by
    simpa only [g, one_mul] using vertex_stationary z θ _ hfull e.1.1
  have hpart : ∑ f, (if keep f then 1 else 0) * g f = 0 :=
    vertex_stationary z θ _ (hdel e.1.2) e.1.1
  have hdiff : (∑ f, g f) - (∑ f, (if keep f then 1 else 0) * g f) = g e := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · simp [keep]
    · intro f _ hne
      by_cases hk : keep f
      · simp [hk]
      have hinc : incidence e.1.1 f = 0 := by
        have hab := e.2
        have hcd := f.2
        have hfst : f.1.1 ≠ e.1.1 := by
          intro he
          have hsame : f.1.2 = e.1.2 := by
            by_contra hd
            exact hk ⟨by rw [he]; exact hab.ne, hd⟩
          exact hne (Subtype.ext (Prod.ext he hsame))
        have hsnd : f.1.2 ≠ e.1.1 := by
          intro he
          apply hk
          exact ⟨(hcd.trans (he ▸ hab)).ne, he ▸ hab.ne⟩
        simp [incidence, hfst, hsnd]
      simp [g, hinc]
    · simp
  have hji : e.1.2 ≠ e.1.1 := e.2.ne'
  rw [hall, hpart, sub_self] at hdiff
  simpa [g, incidence, hji, residual] using hdiff.symm

/-- Vanishing edge sines make the closure phase of every oriented triangle a multiple of π. -/
theorem triangle_im_zero_of_edge_sines {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ)
    (h : ∀ e : Edge n,
      Real.sin ((gram z e.1.1 e.1.2).arg - (θ e.1.1 - θ e.1.2)) = 0)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (gram z a b * gram z b c * gram z c a).im = 0 := by
  by_cases hz : gram z a b * gram z b c * gram z c a = 0
  · simp [hz]
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h₃ := right_ne_zero_of_mul hz
  have hang : ((gram z a b * gram z b c * gram z c a).arg : Real.Angle) =
      (((gram z a b).arg + (gram z b c).arg - (gram z a c).arg : ℝ) : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle (mul_ne_zero h₁ h₂) h₃, Complex.arg_mul_coe_angle h₁ h₂,
      gram_reverse z a c, Complex.arg_conj_coe_angle, Real.Angle.coe_sub, Real.Angle.coe_add,
      sub_eq_add_neg]
  let s := fun i j => (gram z i j).arg - (θ i - θ j)
  have hs : (gram z a b).arg + (gram z b c).arg - (gram z a c).arg =
      s a b + s b c - s a c := by unfold s; ring
  have hsin := congrArg Real.Angle.sin hang
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Complex.sin_arg, hs, Real.sin_sub, Real.sin_add,
    show Real.sin (s a b) = 0 from h ⟨(a,b), hab⟩,
    show Real.sin (s b c) = 0 from h ⟨(b,c), hbc⟩,
    show Real.sin (s a c) = 0 from h ⟨(a,c), hab.trans hbc⟩] at hsin
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at hsin
  exact (div_eq_zero_iff.mp hsin).resolve_right (norm_ne_zero_iff.mpr hz)

end
end PhaseLinking
