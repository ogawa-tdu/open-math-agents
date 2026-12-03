import HodgeFermatStandardPlaneGeometry
import HodgeFermatPlaneIntersectionConstruction
import HodgeFermatPlaneLocalization
import HodgeProjectivePlaneDegreeCheck

/-! Projection to the two normal coordinates, completed projectively. Removing
the two residual components of the linear section gives a domain containing
the entire transverse plane. On this domain the intersection test is a scalar
map on the official homology, normalized on its existing fundamental cycle. -/

namespace OMA.FermatFourfold.StandardPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.ProjectorCells OMA.HolomorphicSurface OMA.ProjectivePlaneDegree

noncomputable section

abbrev projectionScale : ℂ := 1 - cubicRoot^2
theorem projectionScale_ne : projectionScale ≠ 0 := sub_ne_zero.mpr square_ne_one.symm

/-- Together with the two normal equations, this cofactor cuts out the
residual components of their common zero locus on the cubic. -/
def residual : Set (HSpace 5) := {x | ∃ w : Vec, w ≠ 0 ∧ projPt w = x ∧
  normalEquations w = 0 ∧ w 0^2 - w 0*w 1 + w 1^2 = 0}

def projectionDomain : Set (HSpace 5) := cubic \ residual

def projectionVector (w : Vec) : Fin 3 → ℂ := ![w 0, (w 2+w 3)/projectionScale, (w 4+w 5)/projectionScale]

theorem projectionVector_embedding (u : Fin 3 → ℂ) :
    projectionVector ((yangYuPlane 20).embedding u) = u := by
  let w := (yangYuPlane 20).embedding u
  have h := (last_range w).mp ⟨u,rfl⟩
  obtain ⟨a,b,c⟩ := last_leading u
  have hb : w 2+w 3 = u 1*projectionScale := by dsimp [projectionScale]; change w 2 = u 1 at b; rw [← b]; linear_combination h.2.1
  have hc : w 4+w 5 = u 2*projectionScale := by dsimp [projectionScale]; change w 4 = u 2 at c; rw [← c]; linear_combination h.2.2
  funext i
  fin_cases i
  · exact a
  · change (w 2+w 3)/projectionScale = u 1
    rw [hb, mul_div_cancel_right₀ _ projectionScale_ne]
  · change (w 4+w 5)/projectionScale = u 2
    rw [hc, mul_div_cancel_right₀ _ projectionScale_ne]

theorem last_subset_projectionDomain : (yangYuPlane 20).carrier ⊆ projectionDomain := by
  intro x hx
  refine ⟨(yangYuPlane 20).carrier_subset_cubic hx, ?_⟩
  rintro ⟨w,hw,rfl,he,hq⟩
  obtain ⟨u,hu⟩ := (projPt_mem_projectivized_iff hw).mp hx
  change (yangYuPlane 20).embedding u = w at hu
  have h := (last_range w).mp ⟨u,hu⟩
  have h₁ : w 1 = -(w 0) := by linear_combination h.1
  rw [h₁] at hq
  have h₀ : w 0 = 0 := by
    have ht : (3 : ℂ)*w 0^2 = 0 := by linear_combination hq
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp ht).resolve_left (by norm_num))
  have hb : w 2+w 3 = 0 := congrFun he 0
  have hc : w 4+w 5 = 0 := congrFun he 1
  have hz : projectionVector w = 0 := by ext i; fin_cases i <;> simp [projectionVector,h₀,hb,hc]
  rw [← hu, projectionVector_embedding] at hz
  exact hw (hu.symm.trans (by rw [hz,map_zero]))

theorem vector_nonzero (w : Vec) (hw : w ≠ 0) (hx : projPt w ∈ projectionDomain) :
    projectionVector w ≠ 0 := by
  intro h
  have h₀ : w 0 = 0 := congrFun h 0
  have hb : w 2+w 3 = 0 := (div_eq_zero_iff.mp (congrFun h 1)).resolve_right projectionScale_ne
  have hc : w 4+w 5 = 0 := (div_eq_zero_iff.mp (congrFun h 2)).resolve_right projectionScale_ne
  have he : normalEquations w = 0 := by ext i; fin_cases i <;> assumption
  obtain ⟨z,hz,ez,hF⟩ := hx.1
  obtain ⟨c,ec⟩ := scalar_multiple_of_projPt_eq hz ez.symm
  have hcub : ∑ i, w i^3 = 0 := by
    rw [ec]; simp only [Pi.smul_apply, smul_eq_mul,mul_pow,← Finset.mul_sum,hF,mul_zero]
  by_cases hq : w 0^2 - w 0*w 1 + w 1^2 = 0
  · exact hx.2 ⟨w,hw,rfl,he,hq⟩
  · have hfirst := ((standard_range w).mp ((local_equations hcub hq).mpr he)).1
    have h₁ : w 1 = 0 := by simpa [h₀] using hfirst
    exact hq (by simp [h₀,h₁])

private def projectionFamily := PlaneLocalClass.induced (m := 5) (n := 2)
  (T := Unit) (A := projectionDomain) (Set.sdiff_subset.trans cubic_subset_projective)
  (fun _ w => projectionVector w) (by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [projectionVector] <;> fun_prop)
  (by intro _ c w; funext i; fin_cases i <;> simp [projectionVector] <;> ring)
  (fun _ => vector_nonzero)

def normalProjection : C(projectionDomain, projectorPlane) :=
  projectionFamily.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

theorem normalProjection_rep (x : projectionDomain) (w : Vec) (hw : w ≠ 0) (he : projPt w = x.val) :
    (normalProjection x).val = projPt (projectionVector w) := by
  change (projectionFamily ((),x)).val = _
  unfold projectionFamily
  apply PlaneLocalClass.induced_rep <;> assumption

/-- On this domain exactly the standard plane lies over the parameter vertex. -/
theorem normalProjection_vertex_iff (x : projectionDomain) :
    (normalProjection x).val = PlaneLocalClass.vertex ↔ x.val ∈ standard.carrier := by
  obtain ⟨w,hw,he,hF⟩ := x.property.1
  have hn := vector_nonzero w hw (he.symm ▸ x.property)
  rw [normalProjection_rep x w hw he, ← he, PlaneData.carrier, projPt_mem_projectivized_iff hw]
  have hv : (![1,0,0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  constructor
  · intro e
    obtain ⟨c,ec⟩ := scalar_multiple_of_projPt_eq hv e
    have hb : (w 2+w 3)/projectionScale = 0 := (congrFun ec 1).trans (mul_zero c)
    have hd : (w 4+w 5)/projectionScale = 0 := (congrFun ec 2).trans (mul_zero c)
    have en : normalEquations w = 0 := by
      funext i; fin_cases i
      · exact (div_eq_zero_iff.mp hb).resolve_right projectionScale_ne
      · exact (div_eq_zero_iff.mp hd).resolve_right projectionScale_ne
    exact (local_equations hF (fun hq => x.property.2 ⟨w,hw,he,en,hq⟩)).mpr en
  · intro h
    obtain ⟨_,hb,hc⟩ := (standard_range w).mp h
    have e : projectionVector w = w 0 • (![1,0,0] : Fin 3 → ℂ) := by
      funext i; fin_cases i <;> simp [projectionVector,hb,hc]
    have hu : w 0 ≠ 0 := fun h0 => hn (e.trans (by rw [h0,zero_smul]))
    exact (congrArg (projPt (n := 2)) e).trans (projector_scale _ hu _)

/-- A numerical functional on the official four-homology of the domain. -/
def projectionIntersection : FourHomology projectionDomain →ₗ[ℚ] ℚ :=
  hyperplaneSquareDegree.comp (moveFourHomology normalProjection)

/-- The transverse plane gives a global section of the normal projection. -/
def normalSection : C(projectorPlane,projectionDomain) :=
  (ContinuousMap.inclusion last_subset_projectionDomain).comp
    ⟨(yangYuPlane 20).projectiveHomeomorph,(yangYuPlane 20).projectiveHomeomorph.continuous⟩

theorem normalProjection_section : normalProjection.comp normalSection = ContinuousMap.id _ := by
  let P := yangYuPlane 20
  let f : C(projectorPlane,P.carrier) := ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩
  let j := ContinuousMap.inclusion last_subset_projectionDomain
  ext x : 1
  apply Subtype.ext
  obtain ⟨w,hw,he⟩ := x.property
  have hne : P.embedding w ≠ 0 := fun h => hw (P.embedding_injective (h.trans P.embedding.map_zero.symm))
  have hp : projPt (P.embedding w) = (j (f x)).val := by
    obtain rfl : x = ⟨projPt w,w,hw,rfl⟩ := Subtype.ext he.symm
    exact (P.projectiveHomeomorph_rep w hw).symm
  change (normalProjection (j (f x))).val = x.val
  rw [normalProjection_rep _ _ hne hp,projectionVector_embedding,he]

theorem projectionIntersection_last :
    projectionIntersection (includeFourHomology last_subset_projectionDomain
      (fourCycleClass _ (yangYuPlane 20).planeCycle)) = 1 := by
  let P := yangYuPlane 20
  let f : C(projectorPlane,P.carrier) := ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩
  let j := ContinuousMap.inclusion last_subset_projectionDomain
  have e : normalProjection.comp (j.comp f) = ContinuousMap.id _ := normalProjection_section
  change hyperplaneSquareDegree (moveFourHomology normalProjection
    (includeFourHomology _ (moveFourHomology f (fourCycleClass _ OMA.SegreQuadratic.namedPlaneCycle)))) = 1
  rw [← moveFourHomology_inclusion]
  change hyperplaneSquareDegree (moveFourHomology normalProjection (moveFourHomology j (moveFourHomology f _))) = 1
  rw [moveFourHomology_comp j,moveFourHomology_comp normalProjection,e,moveFourHomology_id]
  exact hyperplaneSquareDegree_named

theorem projectionIntersection_away (x : FourHomology (projectionDomain \ standard.carrier)) :
    projectionIntersection (includeFourHomology Set.sdiff_subset x) = 0 := by
  let j := ContinuousMap.inclusion (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)
  let g : C(↥(projectionDomain \ standard.carrier), PlaneLocalClass.punctured) := {
    toFun := fun x => ⟨(normalProjection (j x)).val,(normalProjection (j x)).property,
      fun h => x.property.2 ((normalProjection_vertex_iff (j x)).mp h)⟩
    continuous_toFun := (continuous_subtype_val.comp (normalProjection.continuous.comp j.continuous)).subtype_mk _ }
  let i := ContinuousMap.inclusion (Set.sdiff_subset : PlaneLocalClass.punctured ⊆ projectorPlane)
  have e : normalProjection.comp j = i.comp g := by ext; rfl
  change hyperplaneSquareDegree (moveFourHomology normalProjection (includeFourHomology _ x)) = 0
  rw [← moveFourHomology_inclusion]
  change hyperplaneSquareDegree (moveFourHomology normalProjection (moveFourHomology j x)) = 0
  rw [moveFourHomology_comp,e,← moveFourHomology_comp]
  have hz : moveFourHomology i (moveFourHomology g x) = 0 :=
    (moveFourHomology_inclusion _ _).trans (PlaneLocalClass.include_punctured_zero _)
  rw [hz,map_zero]

/-- The transverse fundamental class survives localization on the cubic with
the residual components deleted. -/
theorem projectionDomain_localClass_ne_zero :
    OMA.SegreSkeleton.toRel (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)
      (includeFourHomology last_subset_projectionDomain (fourCycleClass _ (yangYuPlane 20).planeCycle)) ≠ 0 := by
  intro hz
  have hm : includeFourHomology last_subset_projectionDomain (fourCycleClass _ (yangYuPlane 20).planeCycle) ∈
      LinearMap.ker (OMA.SegreSkeleton.toRel (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain)) := hz
  rw [← OMA.SegreSkeleton.range_inclusion_eq_ker] at hm
  obtain ⟨y,hy⟩ := hm
  exact one_ne_zero (projectionIntersection_last.symm.trans ((congrArg projectionIntersection hy).symm.trans
    (projectionIntersection_away y)))

theorem rotated_localizes_to_zero : standard.localize rotated.cubicClass = 0 :=
  standard.localize_disjoint_plane rotated disjoint_rotated.symm

end
end OMA.FermatFourfold.StandardPlane
