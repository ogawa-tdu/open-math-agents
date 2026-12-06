import HodgeFermatIntegralPlaneIndex
import HodgeFermatIntegralPlaneGenerator
import Mathlib.Data.ZMod.Basic

/-! Two explicit congruences for integral plane coordinates on the Fermat cubic fourfold. -/
namespace OMA.FermatFourfold.Pham
open Matrix
noncomputable section

private abbrev EvaluationVector := Fin 21 → ℤ

private def residueOfRow (n : ℕ) (row : EvaluationVector) :
    EvaluationVector →ₗ[ℤ] ZMod n :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun e => (row ⬝ᵥ e : ℤ)
    map_zero' := by simp
    map_add' := by intro x y; simp [dotProduct_add] }

/-- The zeroth row of the certified inverse numerator is read modulo nine.
The fifth row, whose coefficients are all divisible by three, is divided
over the integers and then read modulo three. Row indices start at zero. -/
def planeResidues : EvaluationVector →ₗ[ℤ] ZMod 9 × ZMod 3 :=
  (residueOfRow 9 (nineIncidenceInverse 0)).prod
    (residueOfRow 3 (fun i => nineIncidenceInverse 5 i / 3))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem residue_row_products :
    nineIncidenceInverse 0 ᵥ* auxiliaryIncidence = Pi.single (0 : Fin 21) 9 ∧
    (fun i => nineIncidenceInverse 5 i / 3) ᵥ* auxiliaryIncidence = Pi.single (5 : Fin 21) 3 := by
  constructor <;> funext i <;> fin_cases i <;> decide

private theorem residues_vanish_on_columns : incidenceColumnLattice ≤ LinearMap.ker planeResidues := by
  rintro _ ⟨a,rfl⟩
  change (((nineIncidenceInverse 0 ⬝ᵥ (auxiliaryIncidence *ᵥ a) : ℤ) : ZMod 9),
    (((fun i => nineIncidenceInverse 5 i / 3) ⬝ᵥ (auxiliaryIncidence *ᵥ a) : ℤ) : ZMod 3)) = 0
  rw [dotProduct_mulVec, dotProduct_mulVec, residue_row_products.1, residue_row_products.2]
  simp [dotProduct, Pi.single_apply, ite_mul, show (9 : ZMod 9) = 0 by decide,
    show (3 : ZMod 3) = 0 by decide]

private def quotientResidues :
    (EvaluationVector ⧸ incidenceColumnLattice) →ₗ[ℤ] ZMod 9 × ZMod 3 :=
  incidenceColumnLattice.liftQ planeResidues residues_vanish_on_columns

private theorem quotientResidues_surjective : Function.Surjective quotientResidues := by
  let first : EvaluationVector := Pi.single 2 1 - Pi.single 1 1
  let second : EvaluationVector := Pi.single 1 1
  have h₁ : planeResidues first = (1,0) := by decide
  have h₂ : planeResidues second = (0,1) := by decide
  rintro ⟨u,v⟩
  refine ⟨incidenceColumnLattice.mkQ ((u.val : ℤ) • first + (v.val : ℤ) • second), ?_⟩
  change planeResidues _ = _
  rw [map_add, map_smul, map_smul, h₁, h₂]
  ext <;> simp [zsmul_eq_mul]

/-- The full auxiliary incidence cokernel has invariant factors three and nine. -/
def incidenceCokernelResidueEquiv :
    (EvaluationVector ⧸ incidenceColumnLattice) ≃ₗ[ℤ] ZMod 9 × ZMod 3 := by
  letI : Finite (EvaluationVector ⧸ incidenceColumnLattice) :=
    Nat.finite_of_card_ne_zero (by rw [incidence_cokernel_card]; decide)
  apply LinearEquiv.ofBijective quotientResidues
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨quotientResidues_surjective, ?_⟩
  rw [incidence_cokernel_card, Nat.card_eq_fintype_card]
  decide

/-- An evaluation vector is an integral combination of the incidence columns
exactly when both of its residues vanish. -/
theorem mem_incidenceColumnLattice_iff_residues (e : EvaluationVector) :
    e ∈ incidenceColumnLattice ↔ planeResidues e = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change incidenceColumnLattice.mkQ e = 0 ↔
    incidenceCokernelResidueEquiv (incidenceColumnLattice.mkQ e) = 0
  rw [map_eq_zero_iff _ incidenceCokernelResidueEquiv.injective]

/-- For an integral period-zero class viewed in rational homology, the two
residues of its genuine plane intersection numbers decide membership in the
integer span of the Yang–Yu planes. -/
theorem mem_rationalizedPlaneLattice_iff_residues (x : rationalizedPeriodKernel) :
    x ∈ rationalizedPlaneLattice ↔ planeResidues (periodKernelEvaluation x) = 0 := by
  rw [← mem_incidenceColumnLattice_iff_residues, ← Submodule.Quotient.mk_eq_zero,
    ← Submodule.Quotient.mk_eq_zero]
  change rationalizedPlaneLattice.mkQ x = 0 ↔
    planeQuotientEvaluation (rationalizedPlaneLattice.mkQ x) = 0
  rw [map_eq_zero_iff _ planeQuotientEvaluation_injective]

/-- A corrected affine generator gives a zero-period integral class on the projective cubic. -/
def correctedKernelPoint (j : NonpivotMonomial) : rationalizedPeriodKernel :=
  ⟨_, compactifyIntegral (correctedAffineClass j), correctedAffineClass_zero_period j, rfl⟩

/-- Equality of the two lattices in rational homology reduces to two explicit
congruences on each of the thirty corrected compactified Pham classes. -/
theorem rationalizedPlaneLattice_eq_top_iff_corrected_residues :
    rationalizedPlaneLattice = ⊤ ↔
      ∀ j, planeResidues (periodKernelEvaluation (correctedKernelPoint j)) = 0 := by
  constructor
  · intro h j
    apply (mem_rationalizedPlaneLattice_iff_residues _).mp
    rw [h]
    trivial
  · intro h
    apply top_unique
    intro x _
    obtain ⟨u,hu,he⟩ := x.property
    obtain ⟨a,n,hu'⟩ := (integral_kernel_iff_named_generators u).mp hu
    have hp : integralYangYuClass 0 ∈ integralYangYuSpan := Submodule.subset_span ⟨0,rfl⟩
    let p : rationalizedPeriodKernel :=
      ⟨_, integralYangYuClass 0, integralYangYuSpan_le_periodKernel hp, rfl⟩
    have hp' : p ∈ rationalizedPlaneLattice := ⟨_,hp,rfl⟩
    have hx : x = (∑ j, a j • correctedKernelPoint j) + n • p := by
      apply Subtype.ext
      rw [← he, hu']
      simp [correctedKernelPoint, p]
    rw [hx]
    exact rationalizedPlaneLattice.add_mem
      (rationalizedPlaneLattice.sum_mem fun j _ => rationalizedPlaneLattice.smul_mem (a j)
        ((mem_rationalizedPlaneLattice_iff_residues _).mpr (h j)))
      (rationalizedPlaneLattice.smul_mem n hp')

end
end OMA.FermatFourfold.Pham
