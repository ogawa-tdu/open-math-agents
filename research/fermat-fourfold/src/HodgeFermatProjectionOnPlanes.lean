import HodgeFermatStandardPlaneProjection
import HodgeFermatGeometricDegree

/-! # Evaluating the normal projection on all planes in its domain

A complex linear change of homogeneous coordinates on the parameter plane
fixes its normalized fourth homology. In projective five-space one may deform
the coordinate map into a second, disjoint block of three coordinates.
-/

namespace OMA.FermatFourfold.StandardPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreQuadratic
open OMA.ProjectorCells OMA.ProjectiveDegreeFour OMA.ProjectivePlaneDegree

noncomputable section

private abbrev Param := Fin 3 → ℂ

private def front : Param →ₗ[ℂ] Vec where
  toFun := padVector
  map_add' u v := by funext i; by_cases h : i.val < 3 <;> simp [padVector,h]
  map_smul' c u := by funext i; by_cases h : i.val < 3 <;> simp [padVector,h]

private def back : Param →ₗ[ℂ] Vec := LinearMap.pi fun i =>
  (![0,0,0,LinearMap.proj 0,LinearMap.proj 1,LinearMap.proj 2] : Fin 6 → Param →ₗ[ℂ] ℂ) i

private theorem front_injective : Function.Injective front := by
  intro u v h
  funext i
  simpa [front,padVector,i.isLt] using congrFun h (i.castAdd 3)

private theorem back_tail (u : Param) (i : Fin 3) : back u (i.natAdd 3) = u i := by
  fin_cases i <;> rfl

private theorem back_injective : Function.Injective back := by
  intro u v h
  funext i
  simpa only [back_tail] using congrFun h (i.natAdd 3)

private theorem front_tail (u : Param) (i : Fin 3) : front u (i.natAdd 3) = 0 := by
  fin_cases i <;> rfl

private def blockPath (A : Param →ₗ[ℂ] Param) (t : unitInterval) : Param →ₗ[ℂ] Vec :=
  (1 - ((t : ℝ) : ℂ)) • (front.comp A) + ((t : ℝ) : ℂ) • back

private def blockHomotopy (A : Param →ₗ[ℂ] Param) (hA : Function.Injective A) :
    (projectiveMapOfInjection (front.comp A) (front_injective.comp hA)).Homotopy
      (projectiveMapOfInjection back back_injective) := by
  apply projectiveHomotopyOfInjections _ _ (blockPath A)
  · change Continuous fun p : unitInterval × Param =>
      (1 - ((p.1 : ℝ) : ℂ)) • (front.comp A) p.2 + ((p.1 : ℝ) : ℂ) • back p.2
    have ht := Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst
      (X := unitInterval) (Y := Param)))
    exact ((continuous_const.sub ht).smul ((front.comp A).toContinuousLinearMap.continuous.comp
      continuous_snd)).add (ht.smul (back.toContinuousLinearMap.continuous.comp continuous_snd))
  · intro t
    by_cases ht : ((t : ℝ) : ℂ) = 0
    · simpa [blockPath,ht] using (front_injective.comp hA)
    · intro u v h
      funext i
      have he := congrFun h (i.natAdd 3)
      change (1-((t : ℝ) : ℂ)) * (front (A u) _) + ((t : ℝ) : ℂ) * (back u _) =
        (1-((t : ℝ) : ℂ)) * (front (A v) _) + ((t : ℝ) : ℂ) * (back v _) at he
      simp only [front_tail,back_tail,mul_zero,zero_add] at he
      exact mul_left_cancel₀ ht he
  · simp [blockPath]
  · simp [blockPath]

/-- A projective map induced by a nonsingular complex linear map on the three
homogeneous coordinates fixes rational fourth homology of the parameter plane. -/
theorem projective_linear_H4 (f : C(projectorPlane,projectorPlane)) (A : Param →ₗ[ℂ] Param)
    (hA : Function.Injective A)
    (hf : ∀ (u : Param) (hu : u ≠ 0), (f ⟨projPt u,u,hu,rfl⟩).val = projPt (A u)) :
    moveFourHomology f = LinearMap.id := by
  have he : standardInclusion.comp f = projectiveMapOfInjection (front.comp A) (front_injective.comp hA) := by
    ext x : 1
    obtain ⟨_,u,hu,rfl⟩ := x
    apply Subtype.ext
    rw [projectiveMapOfInjection_rep _ _ _ hu rfl]
    change padMatrix (f ⟨projPt u,u,hu,rfl⟩).val = _
    rw [hf u hu, pad_projPt]
    rfl
  have hi : standardInclusion = projectiveMapOfInjection (front.comp LinearMap.id)
      (front_injective.comp Function.injective_id) := by
    ext x : 1
    obtain ⟨_,u,hu,rfl⟩ := x
    apply Subtype.ext
    rw [projectiveMapOfInjection_rep _ _ _ hu rfl,standardInclusion_projPt u hu]
    rfl
  have hom := (blockHomotopy A hA).trans (blockHomotopy LinearMap.id Function.injective_id).symm
  rw [← he, ← hi] at hom
  have hpush := moveFourHomology_homotopy hom
  apply LinearMap.ext
  intro x
  have inj : Function.Injective (moveFourHomology standardInclusion) := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨q,rfl⟩ := standardPlaneCycle_generates z
    change moveFourHomology standardInclusion (q • _) = 0 at hz
    rw [map_smul] at hz
    have hq := (smul_eq_zero.mp hz).resolve_right standardClass_ne_zero
    simp [hq]
  apply inj
  rw [moveFourHomology_comp]
  exact LinearMap.congr_fun hpush x

private def projectionLinear : Vec →ₗ[ℂ] Param where
  toFun := projectionVector
  map_add' x y := by funext i; fin_cases i <;> simp [projectionVector] <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp [projectionVector] <;> ring

/-- Every paired plane contained in the domain of the normal projection has
intersection value one on its official, normalized fundamental class. -/
theorem projectionIntersection_plane (P : PlaneData) (hP : P.carrier ⊆ projectionDomain) :
    projectionIntersection (includeFourHomology hP (fourCycleClass _ P.planeCycle)) = 1 := by
  let A := projectionLinear.comp P.embedding.toLinearMap
  have hA : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro u hu
    by_contra hn
    have hu' : u ≠ 0 := hn
    have hw : P.embedding u ≠ 0 := fun h => hu' (P.embedding_injective (h.trans P.embedding.map_zero.symm))
    exact vector_nonzero _ hw (hP ⟨_,⟨u,rfl⟩,hw,rfl⟩) hu
  let param : C(projectorPlane,P.carrier) := ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩
  let j := ContinuousMap.inclusion hP
  let f := normalProjection.comp (j.comp param)
  have hf (u : Param) (hu : u ≠ 0) : (f ⟨projPt u,u,hu,rfl⟩).val = projPt (A u) := by
    have hw : P.embedding u ≠ 0 := fun h => hu (P.embedding_injective (h.trans P.embedding.map_zero.symm))
    exact normalProjection_rep _ _ hw (P.projectiveHomeomorph_rep u hu).symm
  have hh := projective_linear_H4 f A hA hf
  change hyperplaneSquareDegree (moveFourHomology normalProjection
    (includeFourHomology _ (moveFourHomology param (fourCycleClass _ namedPlaneCycle)))) = 1
  rw [← moveFourHomology_inclusion]
  change hyperplaneSquareDegree (moveFourHomology normalProjection (moveFourHomology j
    (moveFourHomology param _))) = 1
  rw [moveFourHomology_comp j,moveFourHomology_comp normalProjection, show
    moveFourHomology (normalProjection.comp (j.comp param)) = LinearMap.id from hh]
  exact hyperplaneSquareDegree_named

private def cofactor (w : Vec) := w 0^2 - w 0*w 1 + w 1^2

private theorem cofactor_pencil (w z : Vec) (hw : cofactor w ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ cofactor (w + a • z) ≠ 0 := by
  by_contra! h
  have e : cofactor w = 3 * cofactor (w+(1:ℂ)•z) - 3 * cofactor (w+(2:ℂ)•z) +
      cofactor (w+(3:ℂ)•z) := by simp [cofactor]; ring
  apply hw
  rw [e,h 1 one_ne_zero,h 2 (by norm_num),h 3 (by norm_num)]
  ring

private theorem normal_pencil (w z : Vec) (a : ℂ) :
    normalEquations (w+a•z) = normalEquations w + a • normalEquations z := by
  funext i
  fin_cases i <;> simp [normalEquations] <;> ring

/-- If a plane has a single common point with the standard plane and that
point avoids the residual locus, the entire plane avoids the residual locus.
On the pencil of representatives satisfying the two normal equations, the
quadratic cofactor is nonzero at one of three nonzero parameters. -/
theorem subset_projectionDomain_of_singleton (P : PlaneData) {x : HSpace 5}
    (hs : P.carrier ∩ standard.carrier = {x}) (hx : x ∉ residual) :
    P.carrier ⊆ projectionDomain := by
  have hmem : x ∈ P.carrier ∩ standard.carrier := hs ▸ Set.mem_singleton x
  obtain ⟨w,hwP,hw,hxw⟩ := hmem.1
  have hwQ := (standard_range w).mp ((projPt_mem_projectivized_iff hw).mp (hxw ▸ hmem.2))
  have hn : normalEquations w = 0 := by funext i; fin_cases i <;> first | exact hwQ.2.1 | exact hwQ.2.2
  have hq : cofactor w ≠ 0 := fun h => hx ⟨w,hw,hxw,hn,h⟩
  intro y hy
  refine ⟨P.carrier_subset_cubic hy,?_⟩
  rintro ⟨z,hz,hyz,hnz,hqz⟩
  have hzP := (projPt_mem_projectivized_iff hz).mp (hyz ▸ hy)
  obtain ⟨a,ha,hqa⟩ := cofactor_pencil w z hq
  have hm : w+a•z ∈ P.embedding.toLinearMap.range :=
    P.embedding.toLinearMap.range.add_mem hwP (P.embedding.toLinearMap.range.smul_mem a hzP)
  obtain ⟨u,hu⟩ := hm
  have hc : ∑ i, (w+a•z) i ^ 3 = 0 := by
    change P.embedding u = w+a•z at hu
    rw [← hu]
    exact P.sum_cube_embedding u
  have hnormal : normalEquations (w+a•z) = 0 := by rw [normal_pencil,hn,hnz,smul_zero,add_zero]
  have hfirst := ((standard_range _).mp ((local_equations hc hqa).mpr hnormal)).1
  change w 0 + a * z 0 + (w 1 + a * z 1) = 0 at hfirst
  have he : a * (z 0+z 1) = 0 := by linear_combination hfirst - hwQ.1
  have hzQ := (standard_range z).mpr ⟨(mul_eq_zero.mp he).resolve_left ha, congrFun hnz 0, congrFun hnz 1⟩
  have hyQ : y ∈ standard.carrier := ⟨z,hzQ,hz,hyz⟩
  have ey : y ∈ ({x} : Set _) := hs ▸ (show y ∈ P.carrier ∩ standard.carrier from ⟨hy,hyQ⟩)
  exact hx (ey ▸ (show y ∈ residual from ⟨z,hz,hyz,hnz,hqz⟩))

end
end OMA.FermatFourfold.StandardPlane
