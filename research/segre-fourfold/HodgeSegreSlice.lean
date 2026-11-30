import HodgeSegreFourfold

namespace OMA.SegreSlice
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry

def ell (u : Fin 3 → ℂ) : ℂ := u 0 + u 2

def sliceForm : (Fin 9 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := z (entry 0 0) + z (entry 0 2) + z (entry 2 0) + z (entry 2 2)
  map_add' _ _ := by simp only [Pi.add_apply]; abel
  map_smul' _ _ := by simp only [Pi.smul_apply, RingHom.id_apply, smul_add]

def hyperplane := projectivized sliceForm.ker

theorem sliceForm_tensor (u v : Fin 3 → ℂ) :
    sliceForm (segreVector u v) = ell u * ell v := by
  change segreVector u v (entry 0 0) + segreVector u v (entry 0 2) +
    segreVector u v (entry 2 0) + segreVector u v (entry 2 2) = _
  simp only [segreVector_entry, ell]
  ring

theorem hyperplane_algebraic : ProjAlg 8 hyperplane := projAlg_projectivized _

theorem tensor_mem_hyperplane {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    projectorTensor (projPt u) (projPt v) ∈ hyperplane ↔ ell u = 0 ∨ ell v = 0 := by
  rw [← projPt_segreVector, hyperplane, projPt_mem_projectivized_iff (segreVector_ne_zero hu hv),
    LinearMap.mem_ker, sliceForm_tensor, mul_eq_zero]

/-- On the coordinate point times the whole plane the hyperplane cuts a single line. -/
theorem row_slice {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : u 0 = 0) (h1 : u 1 = 0) :
    projectorTensor (projPt u) (projPt v) ∈ hyperplane ↔ ell v = 0 := by
  have h2 : u 2 ≠ 0 := by
    intro h2
    apply hu
    funext i
    fin_cases i <;> assumption
  simp [tensor_mem_hyperplane hu hv, ell, h0, h2]

theorem column_slice {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : v 0 = 0) (h1 : v 1 = 0) :
    projectorTensor (projPt u) (projPt v) ∈ hyperplane ↔ ell u = 0 := by
  have h2 : v 2 ≠ 0 := by
    intro h2
    apply hv
    funext i
    fin_cases i <;> assumption
  simp [tensor_mem_hyperplane hu hv, ell, h0, h2]

/-- On the middle quadric the cut consists of the two rulings through
([0:1:0],[0:1:0]). These are equations on the actual projector carrier. -/
theorem middle_slice {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu2 : u 2 = 0) (hv2 : v 2 = 0) :
    projectorTensor (projPt u) (projPt v) ∈ hyperplane ↔ u 0 = 0 ∨ v 0 = 0 := by
  simp [tensor_mem_hyperplane hu hv, ell, hu2, hv2]

theorem middle_affine_equation (s t : ℂ) :
    sliceForm (segreVector ![s,1,0] ![t,1,0]) = s*t := by rw [sliceForm_tensor]; change (s+0)*(t+0)=_; ring

private noncomputable def monomialIdeal (i j : ℕ) : Ideal (MvPolynomial Bool ℂ) :=
  Ideal.span ((fun e : Bool →₀ ℕ => MvPolynomial.monomial e (1:ℂ)) ''
    {OMA.P2Product.exponent i j})

private theorem mem_monomialIdeal (P : MvPolynomial Bool ℂ) (i j : ℕ) :
    P ∈ monomialIdeal i j ↔ ∀ e ∈ P.support, i ≤ e false ∧ j ≤ e true := by
  rw [monomialIdeal, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  constructor
  · intro h
    exact ⟨by simpa using h false, by simpa using h true⟩
  · rintro ⟨hf,ht⟩ b
    cases b <;> simpa

private theorem mono_eq_span_axes (i j : ℕ) :
    monomialIdeal i j = Ideal.span
      { (MvPolynomial.X false : MvPolynomial Bool ℂ)^i * MvPolynomial.X true ^ j } := by
  rw [monomialIdeal, Set.image_singleton]
  apply congrArg Ideal.span
  congr 1
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
  simp [OMA.P2Product.exponent]

/-- Scheme-level equation in the affine crossing chart. -/
theorem middle_slice_ideal :
    Ideal.span {(MvPolynomial.X false : MvPolynomial Bool ℂ) * MvPolynomial.X true} =
      Ideal.span {MvPolynomial.X false} ⊓ Ideal.span {MvPolynomial.X true} := by
  have h (i j : ℕ) := mono_eq_span_axes i j
  have h11 := h 1 1
  have h10 := h 1 0
  have h01 := h 0 1
  simp only [pow_one, pow_zero, one_mul, mul_one] at h11 h10 h01
  rw [← h11, ← h10, ← h01]
  ext P
  change P ∈ monomialIdeal 1 1 ↔ P ∈ monomialIdeal 1 0 ∧ P ∈ monomialIdeal 0 1
  simp only [mem_monomialIdeal, Nat.zero_le, true_and, and_true]
  exact ⟨fun h => ⟨fun e he => (h e he).1, fun e he => (h e he).2⟩,
    fun ⟨h1,h2⟩ e he => ⟨h1 e he,h2 e he⟩⟩

end OMA.SegreSlice
