import HodgeFermatSymmetry
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # The all-ones residue character of the Fermat Jacobian ring

The projective volume numerator supplies one factor of the rotating cube root in
each coordinate. Hence its all-ones character selects the invariant polynomial
numerators. In the actual Jacobian quotient these are precisely the constants.
-/

namespace OMA.FermatFourfold.Pham.Jacobian
open MvPolynomial
noncomputable section

abbrev Poly := MvPolynomial (Fin 6) ℂ
abbrev Exponent := Fin 6 →₀ ℕ

/-- The Jacobian ideal of the same polynomial that defines the official cubic. -/
def ideal : Ideal Poly := Ideal.span (Set.range fun i => pderiv i cubicPolynomial)

theorem cubic_partial (i : Fin 6) : pderiv i cubicPolynomial = 3 * (X i : Poly) ^ 2 := by
  classical
  simp [cubicPolynomial, map_sum, pderiv_X, Pi.single_apply]

private def squares : Set Exponent := Set.range fun i : Fin 6 => Finsupp.single i 2

theorem ideal_eq_squares :
    ideal = Ideal.span ((fun d : Exponent => monomial d (1 : ℂ)) '' squares) := by
  classical
  have hm (i : Fin 6) : (X i : Poly) ^ 2 = monomial (Finsupp.single i 2) 1 :=
    X_pow_eq_monomial ..
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change pderiv i cubicPolynomial ∈ Ideal.span _
    rw [cubic_partial, hm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hp : pderiv i cubicPolynomial ∈ ideal := Ideal.subset_span ⟨i, rfl⟩
    have h := ideal.mul_mem_left (C (1 / 3 : ℂ)) hp
    have h3 : (3 : Poly) = C (3 : ℂ) := (map_natCast (C : ℂ →+* Poly) 3).symm
    rw [cubic_partial, ← mul_assoc, h3, ← map_mul] at h
    norm_num at h
    change monomial (Finsupp.single i 2) (1 : ℂ) ∈ ideal
    rw [← hm]
    exact h

/-- A quotient class is determined by the 64 coefficients with squarefree exponents. -/
theorem mem_ideal_iff (p : Poly) :
    p ∈ ideal ↔ ∀ d : Exponent, (∀ i, d i ≤ 1) → coeff d p = 0 := by
  rw [ideal_eq_squares, mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    by_contra hn
    obtain ⟨_, ⟨i, rfl⟩, hl⟩ := h d (mem_support_iff.mpr hn)
    have hi := hl i
    simp only [Finsupp.single_eq_same] at hi
    have := hd i
    omega
  · intro h d hd
    by_contra hn
    have hall (i : Fin 6) : d i ≤ 1 := by
      by_contra! hi
      apply hn
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Finsupp.single_eq_same] using (show 2 ≤ d i by omega)
      · simp [Ne.symm hj]
    exact (mem_support_iff.mp hd) (h d hall)

theorem quotient_eq_iff (p q : Poly) :
    Ideal.Quotient.mk ideal p = Ideal.Quotient.mk ideal q ↔
      ∀ d : Exponent, (∀ i, d i ≤ 1) → coeff d p = coeff d q := by
  rw [Ideal.Quotient.eq, mem_ideal_iff]
  simp only [coeff_sub, sub_eq_zero]

/-- Actual substitution rotating the indicated homogeneous coordinate. -/
def rotation (i : Fin 6) : Poly →ₐ[ℂ] Poly :=
  aeval fun j => C (if j = i then cubicRoot else 1) * X j

private theorem rotation_monomial (i : Fin 6) (d : Exponent) (a : ℂ) :
    rotation i (monomial d a) = monomial d (cubicRoot ^ d i * a) := by
  classical
  have hscale : (∏ j ∈ d.support, (if j = i then cubicRoot else 1) ^ d j) = cubicRoot ^ d i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [monomial_eq, map_mul, monomial_eq]
  simp only [rotation, aeval_C, Finsupp.prod, map_prod, map_pow, aeval_X, mul_pow,
    Finset.prod_mul_distrib]
  simp only [← map_pow, ← map_prod, hscale, map_mul]
  change C a * _ = _
  ring

theorem coeff_rotation (i : Fin 6) (p : Poly) (d : Exponent) :
    coeff d (rotation i p) = cubicRoot ^ d i * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [rotation_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => simp [map_add, coeff_add, hp, hq, mul_add]

/-- The volume form already has the all-ones character; its polynomial factor
represents this same character exactly when its class is a constant. -/
theorem invariant_iff_constant (p : Poly) :
    (∀ i, Ideal.Quotient.mk ideal (rotation i p) = Ideal.Quotient.mk ideal p) ↔
      Ideal.Quotient.mk ideal p = Ideal.Quotient.mk ideal (C (coeff 0 p)) := by
  classical
  constructor
  · intro h
    apply (quotient_eq_iff ..).mpr
    intro d hd
    by_cases hzero : d = 0
    · subst d
      simp
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra! hh
        exact hzero (Finsupp.ext fun j => hh j)
      have hone : d i = 1 := by have := hd i; omega
      have he := (quotient_eq_iff ..).mp (h i) d hd
      rw [coeff_rotation, hone, pow_one] at he
      rw [coeff_C_of_ne_zero hzero]
      have hz : (cubicRoot - 1) * coeff d p = 0 := by linear_combination he
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (primitive_cubicRoot.ne_one (by decide)))
  · intro h i
    apply (quotient_eq_iff ..).mpr
    intro d hd
    rw [coeff_rotation]
    by_cases hzero : d = 0
    · subst d
      simp
    · rw [(quotient_eq_iff ..).mp h d hd, coeff_C_of_ne_zero hzero, mul_zero]

/-- A nonzero invariant projective numerator of pole order `k` is confined
to the double pole by homogeneity `degree + 6 = 3*k`. -/
theorem nonzero_invariant_pole_order {p : Poly} {degree k : ℕ}
    (hp : p.IsHomogeneous degree) (hdegree : degree + 6 = 3 * k)
    (hinv : ∀ i, Ideal.Quotient.mk ideal (rotation i p) = Ideal.Quotient.mk ideal p)
    (hn : Ideal.Quotient.mk ideal p ≠ 0) : degree = 0 ∧ k = 2 := by
  have hc := (invariant_iff_constant p).mp hinv
  have h0 : coeff 0 p ≠ 0 := by
    intro h
    apply hn
    simpa [h] using hc
  have hd : degree = 0 := by
    by_contra h
    exact h0 (hp.coeff_eq_zero (by simpa using Ne.symm h))
  omega

theorem unit_class_ne_zero : Ideal.Quotient.mk ideal (1 : Poly) ≠ 0 := by
  intro h
  have he := (mem_ideal_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h) 0 (by simp)
  simp at he

/-- Constants embed in the Jacobian quotient, so the scalar parametrizing the
all-ones character is unique. -/
theorem constant_class_injective : Function.Injective (fun a : ℂ =>
    Ideal.Quotient.mk ideal (C a)) := by
  intro a b he
  have hc := (quotient_eq_iff ..).mp he 0 (by simp)
  simpa using hc

theorem invariant_unique_scalar {p : Poly}
    (h : ∀ i, Ideal.Quotient.mk ideal (rotation i p) = Ideal.Quotient.mk ideal p) :
    ∃! a : ℂ, Ideal.Quotient.mk ideal p = Ideal.Quotient.mk ideal (C a) := by
  have hc := (invariant_iff_constant p).mp h
  exact ⟨coeff 0 p, hc, fun a ha => constant_class_injective (ha.symm.trans hc)⟩

end
end OMA.FermatFourfold.Pham.Jacobian
