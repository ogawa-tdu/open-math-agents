import PhaseLinking.Threshold

/-! Isotropic two-look rows and their energy in an arbitrary complex direction. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

abbrev TwoLookRow := EuclideanSpace ℂ (Fin 2)

noncomputable def twoLookGaussian : Measure TwoLookRow := stdGaussian TwoLookRow

instance : IsProbabilityMeasure twoLookGaussian := by
  unfold twoLookGaussian
  infer_instance

noncomputable def coordinateFraction (z : TwoLookRow) : ℝ :=
  ‖z 1‖ ^ 2 / ‖z‖ ^ 2

noncomputable def directionFraction (x z : TwoLookRow) : ℝ :=
  ‖inner ℂ x z‖ ^ 2 / ‖z‖ ^ 2

noncomputable def rowClosure (x y z : TwoLookRow) : ℂ :=
  inner ℂ x y * inner ℂ y z * inner ℂ z x

noncomputable def normalizedRow (x : TwoLookRow) : TwoLookRow :=
  ((‖x‖ : ℂ)⁻¹) • x

noncomputable def pairOverlap (x y : TwoLookRow) : ℝ :=
  ‖inner ℂ (normalizedRow x) (normalizedRow y)‖

@[fun_prop] theorem measurable_pairOverlap (x : TwoLookRow) : Measurable (pairOverlap x) := by
  unfold pairOverlap normalizedRow
  fun_prop

theorem inner_ne_zero_of_pairOverlap_pos {x y : TwoLookRow} (h : 0 < pairOverlap x y) :
    inner ℂ x y ≠ 0 := by
  intro hz
  simp [pairOverlap, normalizedRow, hz] at h

@[fun_prop] theorem measurable_rowClosure : Measurable
    (fun p : TwoLookRow × TwoLookRow × TwoLookRow => rowClosure p.1 p.2.1 p.2.2) := by
  unfold rowClosure
  fun_prop

private theorem norm_normalizedRow {x : TwoLookRow} (hx : x ≠ 0) :
    ‖normalizedRow x‖ = 1 := by
  simp [normalizedRow, norm_smul, hx]

private theorem norm_inner_normalized (x z : TwoLookRow) (hx : x ≠ 0) :
    ‖inner ℂ x z‖ ^ 2 = ‖x‖ ^ 2 * ‖inner ℂ (normalizedRow x) z‖ ^ 2 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [normalizedRow, mul_pow]
  field_simp

private theorem measurable_coordinateFraction : Measurable coordinateFraction := by
  unfold coordinateFraction
  fun_prop

theorem measurable_directionFraction (x : TwoLookRow) : Measurable (directionFraction x) := by
  unfold directionFraction
  fun_prop

/-- Every complex unitary change of coordinates preserves the real isotropic
Gaussian on the underlying four-dimensional space. -/
theorem twoLookGaussian_unitary (e : TwoLookRow ≃ₗᵢ[ℂ] TwoLookRow) :
    twoLookGaussian.map e = twoLookGaussian := by
  let e' : TwoLookRow ≃ₗᵢ[ℝ] TwoLookRow :=
    { e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map }
  exact stdGaussian_map e'

private theorem exists_basis_end (x : TwoLookRow) (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℂ TwoLookRow, b 1 = x := by
  let s : Set (Fin 2) := {1}
  let f : Fin 2 → TwoLookRow := fun _ => x
  have h : Orthonormal ℂ (s.domRestrict f) := by
    constructor
    · exact fun _ => hx
    · intro i j hij
      exact (hij (Subtype.ext (i.property.trans j.property.symm))).elim
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [TwoLookRow])
  exact ⟨b, hb 1 rfl⟩

/-- The coordinate energy law determines the energy law in every unit direction. -/
theorem directionFraction_law (hLaw : twoLookGaussian.map coordinateFraction = unitIntervalLaw)
    {x : TwoLookRow} (hx : ‖x‖ = 1) : twoLookGaussian.map (directionFraction x) = unitIntervalLaw := by
  obtain ⟨b, hb⟩ := exists_basis_end x hx
  have hcomp : coordinateFraction ∘ b.repr = directionFraction x := by
    funext z
    simp [coordinateFraction, directionFraction, b.repr_apply_apply, hb]
  rw [← hcomp, ← Measure.map_map measurable_coordinateFraction b.repr.continuous.measurable,
    twoLookGaussian_unitary, hLaw]

private theorem basis_energy_sum {p q : TwoLookRow} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℂ p q = 0) (z : TwoLookRow) :
    ‖inner ℂ p z‖ ^ 2 + ‖inner ℂ q z‖ ^ 2 = ‖z‖ ^ 2 := by
  let v : Fin 2 → TwoLookRow := ![p,q]
  have hqp : inner ℂ q p = 0 := by rw [← inner_conj_symm, hpq]; simp
  have ho : Orthonormal ℂ v := by
    constructor
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact hpq | exact hqp | exact (hij rfl).elim
  let b := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [TwoLookRow])).ge
  have h := b.sum_sq_norm_inner_right z
  simpa [b, v, Fin.sum_univ_two] using h

private theorem plus_minus (a b : ℂ) :
    ‖a+b‖ ^ 2 - ‖a-b‖ ^ 2 = 4 * (b * star a).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Two unit directions of positive real overlap determine a unit direction
whose projected energy decides the sign of the triangle closure product. -/
theorem closure_halfspace_of_aligned {x y : TwoLookRow} {r : ℝ} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hr : 0 < r) (hr' : r < 1) (hxy : inner ℂ x y = r) :
    ∃ q : TwoLookRow, ‖q‖ = 1 ∧ ∀ z : TwoLookRow,
      0 ≤ (rowClosure x y z).re ↔ 2 * directionFraction q z ≤ 1+r := by
  have hplus : ‖x+y‖ ^ 2 = 2*(1+r) := by
    rw [@norm_add_sq ℂ, hx, hy, hxy]
    simp
    ring
  have hminus : ‖x-y‖ ^ 2 = 2*(1-r) := by
    rw [@norm_sub_sq ℂ, hx, hy, hxy]
    simp
    ring
  have hplus' : x+y ≠ 0 := by intro h; rw [h] at hplus; simp at hplus; linarith
  have hminus' : x-y ≠ 0 := by intro h; rw [h] at hminus; simp at hminus; linarith
  let p := normalizedRow (x+y)
  let q := normalizedRow (x-y)
  have hyx : inner ℂ y x = r := by rw [← inner_conj_symm, hxy]; simp
  have hpq : inner ℂ p q = 0 := by
    have horth : inner ℂ (x+y) (x-y) = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hx, hy, hxy, hyx]
      push_cast
      ring
    simp only [p, q, normalizedRow, inner_smul_left, inner_smul_right, horth, mul_zero]
  refine ⟨q, norm_normalizedRow hminus', fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    simp [rowClosure, directionFraction]
    linarith
  have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hsum := basis_energy_sum (norm_normalizedRow hplus') (norm_normalizedRow hminus') hpq z
  change ‖inner ℂ p z‖ ^ 2 + ‖inner ℂ q z‖ ^ 2 = _ at hsum
  have hP := norm_inner_normalized (x+y) z hplus'
  have hQ := norm_inner_normalized (x-y) z hminus'
  rw [inner_add_left, hplus] at hP
  rw [inner_sub_left, hminus] at hQ
  have hdiff := plus_minus (inner ℂ x z) (inner ℂ y z)
  change ‖inner ℂ x z + inner ℂ y z‖ ^ 2 = _ * ‖inner ℂ p z‖ ^ 2 at hP
  change ‖inner ℂ x z - inner ℂ y z‖ ^ 2 = _ * ‖inner ℂ q z‖ ^ 2 at hQ
  rw [hP, hQ] at hdiff
  have hzconj : inner ℂ z x = star (inner ℂ x z) := (inner_conj_symm z x).symm
  have re_mul (t : ℝ) (a : ℂ) : ((t : ℂ)*a).re = t*a.re := by simp [Complex.mul_re]
  rw [rowClosure, hxy, hzconj, mul_assoc, re_mul, mul_nonneg_iff_of_pos_left hr,
    directionFraction, ← mul_div_assoc, div_le_iff₀ hnorm, ← hsum]
  constructor <;> intro h <;> linarith

private theorem scale_rowClosure (s t : ℂ) (x y z : TwoLookRow) :
    rowClosure (s • x) (t • y) z =
      ((‖s‖ ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) * rowClosure x y z := by
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul']
  simp only [rowClosure, inner_smul_left, inner_smul_right]
  ring

private theorem scale_nonneg {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (x y z : TwoLookRow) :
    0 ≤ (rowClosure (s • x) (t • y) z).re ↔ 0 ≤ (rowClosure x y z).re := by
  rw [scale_rowClosure]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg_iff_of_pos_left (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hs))
    (sq_pos_of_pos (norm_pos_iff.mpr ht)))

theorem pairOverlap_sq_law (hLaw : twoLookGaussian.map coordinateFraction = unitIntervalLaw)
    {x : TwoLookRow} (hx : x ≠ 0) :
    twoLookGaussian.map (fun y => pairOverlap x y ^ 2) = unitIntervalLaw := by
  convert directionFraction_law hLaw (norm_normalizedRow hx) using 2
  funext y
  simp [pairOverlap, normalizedRow, directionFraction, mul_pow, div_eq_mul_inv]
  ring

theorem closure_halfspace (x y : TwoLookRow)
    (hr : 0 < pairOverlap x y) (hr' : pairOverlap x y < 1) :
    ∃ q : TwoLookRow, ‖q‖ = 1 ∧ ∀ z : TwoLookRow,
      0 ≤ (rowClosure x y z).re ↔ 2 * directionFraction q z ≤ 1 + pairOverlap x y := by
  let xn := normalizedRow x
  let yn := normalizedRow y
  let a := inner ℂ xn yn
  change 0 < ‖a‖ at hr
  have ha : a ≠ 0 := norm_pos_iff.mp hr
  have hx : x ≠ 0 := by
    rintro rfl
    simp [a, xn, normalizedRow] at ha
  have hy : y ≠ 0 := by
    rintro rfl
    simp [a, yn, normalizedRow] at ha
  let t : ℂ := star a / ‖a‖
  have ht : ‖t‖ = 1 := by simp [t, ha]
  have ht' : t ≠ 0 := by intro h; simp [h] at ht
  have ha' : inner ℂ xn (t • yn) = (‖a‖ : ℂ) := by
    rw [inner_smul_right]
    change star a / (‖a‖ : ℂ) * a = (‖a‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
    field_simp [ha]
  obtain ⟨q, hq, hl⟩ := closure_halfspace_of_aligned (norm_normalizedRow hx)
    (show ‖t • yn‖ = 1 by simp [norm_smul, ht, yn, norm_normalizedRow hy])
    hr hr' ha'
  refine ⟨q, hq, fun z => ?_⟩
  change _ ↔ 2 * directionFraction q z ≤ 1 + ‖a‖
  rw [← hl z]
  change _ ↔ 0 ≤ (rowClosure (((‖x‖ : ℂ)⁻¹) • x) (t • (((‖y‖ : ℂ)⁻¹) • y)) z).re
  rw [smul_smul]
  exact (scale_nonneg (by simp [hx]) (mul_ne_zero ht' (by simp [hy])) x y z).symm

/-- Conditional half-plane probability for a fresh isotropic third row. -/
theorem closure_halfspace_probability
    (hLaw : twoLookGaussian.map coordinateFraction = unitIntervalLaw) (x y : TwoLookRow)
    (hr : 0 < pairOverlap x y) (hr' : pairOverlap x y < 1) :
    twoLookGaussian {z | 0 ≤ (rowClosure x y z).re} =
      ENNReal.ofReal ((1 + pairOverlap x y) / 2) := by
  let r := pairOverlap x y
  obtain ⟨q, hq, hcond⟩ := closure_halfspace x y hr hr'
  let s := Prod.mk (r ^ 2) ⁻¹' twoLookHighEvent
  have hmeas : MeasurableSet s := by
    change MeasurableSet {v : ℝ | 2 * v ≤ 1 + Real.sqrt (r^2)}
    apply measurableSet_le <;> fun_prop
  have heq : {z : TwoLookRow | 0 ≤ (rowClosure x y z).re} = directionFraction q ⁻¹' s := by
    ext z
    change _ ↔ 2 * directionFraction q z ≤ 1 + Real.sqrt (r^2)
    rw [Real.sqrt_sq hr.le]
    exact hcond z
  have hI : r ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [mul_self_le_mul_self hr.le hr'.le]⟩
  rw [heq, ← Measure.map_apply (measurable_directionFraction q) hmeas, directionFraction_law hLaw hq]
  have hr0 : 0 ≤ r := hr.le
  simpa only [s, Real.sqrt_sq hr0] using uniform_high_slice _ hI

end PhaseLinking
