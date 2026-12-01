import HodgeFermatPlanePurity
import HodgeFermatRelativeComparison

/-! # Uniqueness and cyclic symmetry of the supported intersection test -/

namespace OMA.FermatFourfold.StandardPlaneNormal

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreAssembly OMA.SingularComparison
open IntersectionComparison
noncomputable section

private abbrev Away := cubic \ plane.carrier
private abbrev incl : Away ⊆ cubic := Set.sdiff_subset

def cycleMap : C(cubic, cubic) := ⟨cycleCubic, cycleCubic.continuous⟩

def cycleHomology : FourHomology cubic →ₗ[ℚ] FourHomology cubic :=
  moveFourHomology cycleMap

theorem cycleHomology_three (x : FourHomology cubic) : cycleHomology (cycleHomology (cycleHomology x)) = x := by
  unfold cycleHomology
  rw [moveFourHomology_comp, moveFourHomology_comp,
    show (cycleMap.comp cycleMap).comp cycleMap =
      ContinuousMap.id _ by ext y : 1; exact cycleCubic_three y,
    moveFourHomology_id]

private def offCycle : C(Away, Away) where
  toFun x := ⟨(cycleCubic ⟨x.val,x.property.1⟩).val,
    (cycleCubic ⟨x.val,x.property.1⟩).property, fun h => x.property.2 ((cycleCubic_plane_iff _).mp h)⟩
  continuous_toFun := (continuous_subtype_val.comp
    (cycleCubic.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

private theorem cycleHomology_inclusion (x : FourHomology Away) :
    cycleHomology (includeFourHomology incl x) =
      includeFourHomology incl (moveFourHomology offCycle x) := by
  unfold cycleHomology
  rw [← moveFourHomology_inclusion, ← moveFourHomology_inclusion,
    moveFourHomology_comp, moveFourHomology_comp]
  rfl

private def coord : FourHomology cubic →ₗ[ℚ] ℚ :=
  cubicPlaneRelativeIso.toLinearEquiv.toLinearMap.comp (relativeClass incl)

private theorem coord_zero_iff (x : FourHomology cubic) :
    coord x = 0 ↔ x ∈ LinearMap.range (includeFourHomology incl) := by
  rw [← relativeClass_zero_iff]
  exact cubicPlaneRelativeIso.toLinearEquiv.map_eq_zero_iff

/-- Every scalar evaluation supported on the plane is proportional to any
supported evaluation normalized on one specified class. -/
theorem supportedEvaluation_proportional (I J : FourHomology cubic →ₗ[ℚ] ℚ) (p : FourHomology cubic)
    (hI : ∀ a : FourHomology (cubic \ plane.carrier), I (includeFourHomology Set.sdiff_subset a) = 0)
    (hJ : ∀ a : FourHomology (cubic \ plane.carrier), J (includeFourHomology Set.sdiff_subset a) = 0)
    (hp : I p = 1) (x : FourHomology cubic) : J x = J p * I x := by
  have hn : coord p ≠ 0 := by
    intro h
    obtain ⟨a,ha⟩ := (coord_zero_iff _).mp h
    exact zero_ne_one ((hI a).symm.trans ((congrArg I ha).trans hp))
  let t := coord x / coord p
  have hz : coord (x - t • p) = 0 := by
    rw [map_sub,map_smul]
    change coord x - (coord x / coord p) * coord p = 0
    rw [div_mul_cancel₀ _ hn,sub_self]
  obtain ⟨a,ha⟩ := (coord_zero_iff _).mp hz
  have hi := hI a
  have hj := hJ a
  change I (includeFourHomology incl a) = 0 at hi
  change J (includeFourHomology incl a) = 0 at hj
  rw [ha,map_sub,map_smul,hp] at hi
  rw [ha,map_sub,map_smul] at hj
  have hi' : I x = t := by simpa [smul_eq_mul,sub_eq_zero] using hi
  rw [hi',mul_comm]
  exact sub_eq_zero.mp hj

theorem supportedEvaluation_unique (I J : FourHomology cubic →ₗ[ℚ] ℚ) (p : FourHomology cubic)
    (hI : ∀ a : FourHomology (cubic \ plane.carrier), I (includeFourHomology Set.sdiff_subset a) = 0)
    (hJ : ∀ a : FourHomology (cubic \ plane.carrier), J (includeFourHomology Set.sdiff_subset a) = 0)
    (hp : I p = 1) (hq : J p = 1) : J = I := by
  apply LinearMap.ext
  intro x
  simpa [hq] using supportedEvaluation_proportional I J p hI hJ hp x

/-- The order-three permutation acts trivially on a rational normalized
intersection test supported on the standard plane. -/
theorem supportedEvaluation_cycle (I : FourHomology cubic →ₗ[ℚ] ℚ) (p : FourHomology cubic)
    (hI : ∀ a : FourHomology (cubic \ plane.carrier), I (includeFourHomology Set.sdiff_subset a) = 0)
    (hp : I p = 1) (x : FourHomology cubic) : I (cycleHomology x) = I x := by
  let c := I (cycleHomology p)
  have hJ (a : FourHomology Away) : (I.comp cycleHomology) (includeFourHomology incl a) = 0 := by
    rw [LinearMap.comp_apply,cycleHomology_inclusion]
    exact hI _
  have h (z : FourHomology cubic) : I (cycleHomology z) = c * I z :=
    supportedEvaluation_proportional I (I.comp cycleHomology) p hI hJ hp z
  have hc : c ^ 3 = 1 := calc
    c ^ 3 = c * (c * (c * I p)) := by rw [hp]; ring
    _ = I (cycleHomology (cycleHomology (cycleHomology p))) := by rw [h,h,h]
    _ = 1 := by rw [cycleHomology_three,hp]
  have hprod : (c-1)*(c^2+c+1) = 0 := by linear_combination hc
  have hpos : 0 < c^2+c+1 := by nlinarith [sq_nonneg (c+(1:ℚ)/2)]
  have h1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  simpa [h1] using h x

end
end OMA.FermatFourfold.StandardPlaneNormal
