import HodgeFermatGeometricDegree
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Trace

/-! # The projective Pham module of the Fermat cubic fourfold

In Looijenga, *Fermat varieties and the periods of some hypersurfaces*,
§2, the affine module has five generators with individual relations
`1 + u + u² = 0`. Its basis consists of the 32 monomials with binary
exponents. Compactification imposes the norm relation for the product of
the five generators. We compute the dimension of this rational presentation.
-/

namespace OMA.FermatFourfold.Pham

open OMA.HodgeFourCycles
open scoped Kronecker

noncomputable section

abbrev Binary := Fin 2
abbrev Monomial := Binary × Binary × Binary × Binary × Binary
abbrev AffineModule := Monomial → ℚ

/-- Multiplication by a cube root on the ordered basis `1, u`. -/
def rotation : Matrix Binary Binary ℚ := !![0, -1; 1, -1]

/-- Multiplication by the square of the cube root in the same basis. -/
def rotationSq : Matrix Binary Binary ℚ := !![-1, 1; -1, 0]

/-- Tensor the same matrix on all five coordinate factors. -/
def fiveFactors (a : Matrix Binary Binary ℚ) : Matrix Monomial Monomial ℚ :=
  a ⊗ₖ (a ⊗ₖ (a ⊗ₖ (a ⊗ₖ a)))

private theorem fiveFactors_mul (a b : Matrix Binary Binary ℚ) :
    fiveFactors a * fiveFactors b = fiveFactors (a * b) := by
  simp only [fiveFactors, ← Matrix.mul_kronecker_mul]

private theorem fiveFactors_one : fiveFactors 1 = 1 := by
  simp only [fiveFactors, Matrix.one_kronecker_one]

private theorem fiveFactors_trace (a : Matrix Binary Binary ℚ) :
    (fiveFactors a).trace = a.trace ^ 5 := by
  simp only [fiveFactors, Matrix.trace_kronecker]
  ring

/-- The rational norm idempotent for simultaneous rotation of the five factors. -/
def normProjector : Matrix Monomial Monomial ℚ :=
  (1 / 3 : ℚ) • (1 + fiveFactors rotation + fiveFactors rotationSq)

theorem normProjector_idempotent : normProjector * normProjector = normProjector := by
  have rules : rotation * rotation = rotationSq ∧ rotation * rotationSq = 1 ∧
      rotationSq * rotation = 1 ∧ rotationSq * rotationSq = rotation := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [rotation, rotationSq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  obtain ⟨aa, ab, ba, bb⟩ := rules
  unfold normProjector
  rw [smul_mul_assoc, mul_smul_comm]
  simp only [add_mul, mul_add, one_mul, mul_one, fiveFactors_mul, aa, ab, ba, bb, fiveFactors_one]
  module

theorem normProjector_trace : normProjector.trace = 10 := by
  have ha : rotation.trace = -1 := by norm_num [rotation, Matrix.trace, Fin.sum_univ_two, Matrix.diag]
  have hb : rotationSq.trace = -1 := by norm_num [rotationSq, Matrix.trace, Fin.sum_univ_two, Matrix.diag]
  norm_num [normProjector, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    fiveFactors_trace, ha, hb, Monomial, Binary]

/-- The subspace of relations introduced by the diagonal cubic norm. -/
def normRelations : Submodule ℚ AffineModule := LinearMap.range normProjector.toLin'

theorem normRelations_finrank : Module.finrank ℚ normRelations = 10 := by
  have h : IsIdempotentElem normProjector.toLin' := by
    change normProjector.toLin'.comp normProjector.toLin' = _
    rw [← Matrix.toLin'_mul, normProjector_idempotent]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace
  rw [Matrix.trace_toLin'_eq, normProjector_trace] at ht
  exact_mod_cast ht.symm

/-- The quotient of the affine presentation by its projective norm relations. -/
abbrev ProjectiveModule := AffineModule ⧸ normRelations

theorem projectiveModule_finrank : Module.finrank ℚ ProjectiveModule = 22 := by
  have h := normRelations.finrank_quotient_add_finrank
  have ha : Module.finrank ℚ AffineModule = 32 := by simp [AffineModule, Monomial, Binary]
  rw [normRelations_finrank, ha] at h
  change Module.finrank ℚ ProjectiveModule + 10 = 32 at h
  omega

/-- Split the ambient degree off official homology using the last plane as its section. -/
def splitDegree : FourHomology cubic ≃ₗ[ℚ] ℚ × LinearMap.ker geometricDegree where
  toFun x := (geometricDegree x,
    ⟨x - geometricDegree x • yangYuClass (Fin.last 20), by simp [LinearMap.mem_ker]⟩)
  invFun x := x.2.val + x.1 • yangYuClass (Fin.last 20)
  left_inv x := by simp
  right_inv := by
    rintro ⟨r, ⟨x, hx⟩⟩
    change geometricDegree x = 0 at hx
    ext <;> simp [hx]
  map_add' x y := by ext <;> simp [add_smul]; abel
  map_smul' r x := by ext <;> simp [smul_sub, smul_smul]

/-- The remaining topological comparison is a presentation of the primitive
kernel by affine Pham cycles: surjectivity and exactly the norm relations. -/
theorem official_betti_of_presentation
    (cycles : AffineModule →ₗ[ℚ] LinearMap.ker geometricDegree)
    (covers : Function.Surjective cycles) (relations : LinearMap.ker cycles = normRelations) :
    FiniteDimensional ℚ (FourHomology cubic) ∧ Module.finrank ℚ (FourHomology cubic) = 23 := by
  let e : ProjectiveModule ≃ₗ[ℚ] LinearMap.ker geometricDegree := by
    change (AffineModule ⧸ normRelations) ≃ₗ[ℚ] _
    rw [← relations]
    exact cycles.quotKerEquivOfSurjective covers
  let : FiniteDimensional ℚ (LinearMap.ker geometricDegree) := e.finiteDimensional
  refine ⟨splitDegree.symm.finiteDimensional, ?_⟩
  rw [splitDegree.finrank_eq, Module.finrank_prod, ← e.finrank_eq, projectiveModule_finrank]
  norm_num

end
end OMA.FermatFourfold.Pham
