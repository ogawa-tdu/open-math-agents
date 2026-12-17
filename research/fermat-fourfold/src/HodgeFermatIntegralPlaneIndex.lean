import HodgeFermatIntegralNinePlaneBound
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! The index of the Yang–Yu plane lattice in the rationalized integral period kernel. -/
namespace OMA.FermatFourfold.Pham
open OMA.HodgeFourCycles OMA.IntegralSingular
noncomputable section

abbrev incidenceColumnLattice : Submodule ℤ (Fin 21 → ℤ) :=
  LinearMap.range (Matrix.toLin' auxiliaryIncidence)

/-- The 21 incidence columns span an index-27 sublattice of the integral evaluation vectors. -/
theorem incidence_cokernel_card : Nat.card ((Fin 21 → ℤ) ⧸ incidenceColumnLattice) = 27 := by
  have hinj : Function.Injective (Matrix.toLin' auxiliaryIncidence) :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [auxiliaryIncidence_det]; norm_num)
  let e := LinearEquiv.ofInjective (Matrix.toLin' auxiliaryIncidence) hinj
  have h := Submodule.natAbs_det_equiv incidenceColumnLattice e
  change (LinearMap.det (Matrix.toLin' auxiliaryIncidence)).natAbs = _ at h
  rw [LinearMap.det_toLin', auxiliaryIncidence_det] at h
  exact h.symm

/-- The image of the integral zero-period classes in official rational homology. -/
def rationalizedPeriodKernel := (LinearMap.ker integralGriffithsPeriod).map integralToOfficial

/-- The image of the integral plane lattice, viewed inside the rationalized kernel. -/
def rationalizedPlaneLattice : Submodule ℤ rationalizedPeriodKernel :=
  (integralYangYuSpan.map integralToOfficial).comap rationalizedPeriodKernel.subtype

private theorem integral_value (x : rationalizedPeriodKernel) (i : Fin 21) :
    ∃ z : ℤ, auxiliaryEvaluation i x.val = z := by
  obtain ⟨u,_,hu⟩ := x.property
  rw [← hu]
  exact auxiliaryEvaluation_integral i u

/-- The integer intersection vector of a rationalized integral period-zero class. -/
def periodKernelEvaluation : rationalizedPeriodKernel →ₗ[ℤ] (Fin 21 → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x i => (integral_value x i).choose
    map_zero' := by
      funext i
      apply Int.cast_injective (α := ℚ)
      rw [← (integral_value 0 i).choose_spec]
      exact (map_zero _).trans Int.cast_zero.symm
    map_add' := by
      intro x y
      funext i
      apply Int.cast_injective (α := ℚ)
      change (((integral_value (x+y) i).choose : ℤ) : ℚ) =
        (((integral_value x i).choose + (integral_value y i).choose : ℤ) : ℚ)
      rw [Int.cast_add, ← (integral_value (x+y) i).choose_spec,
        ← (integral_value x i).choose_spec, ← (integral_value y i).choose_spec]
      exact map_add _ _ _ }

theorem periodKernelEvaluation_cast (x : rationalizedPeriodKernel) (i : Fin 21) :
    (periodKernelEvaluation x i : ℚ) = auxiliaryEvaluation i x.val :=
  (integral_value x i).choose_spec.symm

theorem periodKernelEvaluation_injective : Function.Injective periodKernelEvaluation := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨u,hu,he⟩ := x.property
  have hs : x.val ∈ Submodule.span ℚ (Set.range yangYuClass) := by
    rw [← he, ← middle_hodge_eq_plane_span, diagonal_eq_single_period_kernel]
    exact hu
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hs
  let A : Matrix (Fin 21) (Fin 21) ℚ := fun r i => auxiliaryEvaluation r (yangYuClass i)
  have hq0 : A.mulVec q = A.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    have hz := congrArg (fun w : Fin 21 → ℤ => (w i : ℚ)) hx
    change (periodKernelEvaluation x i : ℚ) = (0 : ℤ) at hz
    rw [periodKernelEvaluation_cast, ← hq, map_sum, Int.cast_zero] at hz
    simpa [Matrix.mulVec, dotProduct, A, mul_comm] using hz
  have hinj := Matrix.mulVec_injective_of_det_ne_zero (M := A)
    (by rw [show A.det = -27 from auxiliaryEvaluation_det]; norm_num)
  apply Subtype.ext
  rw [← hq, hinj hq0]
  simp

private def planeVector (a : Fin 21 → ℤ) : rationalizedPeriodKernel :=
  ⟨integralToOfficial (∑ i, a i • integralYangYuClass i),
    _, integralYangYuSpan_le_periodKernel (integralYangYuSpan.sum_mem fun i _ =>
      integralYangYuSpan.smul_mem (a i) (Submodule.subset_span ⟨i,rfl⟩)), rfl⟩

private theorem planeVector_evaluation (a : Fin 21 → ℤ) :
    periodKernelEvaluation (planeVector a) = Matrix.toLin' auxiliaryIncidence a := by
  funext i
  apply Int.cast_injective (α := ℚ)
  rw [periodKernelEvaluation_cast]
  change auxiliaryEvaluation i (integralToOfficial (∑ j, a j • integralYangYuClass j)) =
    ((∑ j, auxiliaryIncidence i j * a j : ℤ) : ℚ)
  simp [map_sum, integralToOfficial_yangYu, auxiliaryEvaluation_yangYu, zsmul_eq_mul, mul_comm]

private theorem mem_rationalizedPlaneLattice_iff (x : rationalizedPeriodKernel) :
    x ∈ rationalizedPlaneLattice ↔ ∃ a, planeVector a = x := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
    exact ⟨a, Subtype.ext he⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, integralYangYuSpan.sum_mem fun i _ =>
      integralYangYuSpan.smul_mem (a i) (Submodule.subset_span ⟨i,rfl⟩), rfl⟩

private abbrev evaluationModColumns := incidenceColumnLattice.mkQ.comp periodKernelEvaluation

private theorem evaluation_kernel : rationalizedPlaneLattice = LinearMap.ker evaluationModColumns := by
  ext x
  rw [mem_rationalizedPlaneLattice_iff]
  change (∃ a, planeVector a = x) ↔ incidenceColumnLattice.mkQ (periodKernelEvaluation x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,(planeVector_evaluation a).symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a, periodKernelEvaluation_injective ((planeVector_evaluation a).trans ha)⟩

/-- Integral intersections embed the geometric plane quotient into the incidence cokernel. -/
def planeQuotientEvaluation : (rationalizedPeriodKernel ⧸ rationalizedPlaneLattice) →ₗ[ℤ]
    ((Fin 21 → ℤ) ⧸ incidenceColumnLattice) :=
  rationalizedPlaneLattice.liftQ evaluationModColumns evaluation_kernel.le

theorem planeQuotientEvaluation_injective : Function.Injective planeQuotientEvaluation :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ evaluation_kernel)

theorem rationalized_plane_index_dvd :
    Nat.card (rationalizedPeriodKernel ⧸ rationalizedPlaneLattice) ∣ 27 := by
  rw [← incidence_cokernel_card]
  exact AddSubgroup.card_dvd_of_injective planeQuotientEvaluation.toAddMonoidHom
    planeQuotientEvaluation_injective

end
end OMA.FermatFourfold.Pham
