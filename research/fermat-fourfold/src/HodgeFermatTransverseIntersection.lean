import HodgeFermatStandardPlaneIntersection
import HodgeFermatProjectionOnPlanes
import HodgeFermatSupportedSymmetry

/-! The same global functional evaluates every isolated intersection of a
paired-coordinate plane with the standard plane. Cycling the three coordinate
pairs places the intersection point in one of the three affine charts. -/

namespace OMA.FermatFourfold.StandardPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreQuadratic OMA.ProjectorCells StandardPlaneNormal
noncomputable section

/-- Vanishing off the standard plane and one complex-oriented transverse
normalization determine the functional on the entire official homology. -/
theorem intersection_unique (J : FourHomology cubic →ₗ[ℚ] ℚ)
    (hJ : ∀ a : FourHomology (cubic \ standard.carrier), J (includeFourHomology Set.sdiff_subset a) = 0)
    (h₁ : J (yangYuClass 20) = 1) : J = intersection :=
  supportedEvaluation_unique intersection J (yangYuClass 20)
    (fun a => intersection_disjoint Set.sdiff_subset (Set.disjoint_left.mpr (fun _ h => h.2)) a)
    hJ intersection_last h₁

private def cyclePlane (P : PlaneData) : PlaneData where
  order := P.order.trans pairCycle.symm
  phase := P.phase
  cube_one := P.cube_one

private theorem cyclePlane_embedding (P : PlaneData) (u : Fin 3 → ℂ) :
    (cyclePlane P).embedding u = P.embedding u ∘ pairCycle := rfl

private theorem vector_comp_ne (σ : Equiv.Perm (Fin 6)) {w : Vec} (hw : w ≠ 0) : w ∘ σ ≠ 0 := by
  intro h; apply hw; funext i
  simpa using congrFun h (σ.symm i)

private theorem cyclePlane_mem (P : PlaneData) (x : cubic) :
    (cycleCubic x).val ∈ (cyclePlane P).carrier ↔ x.val ∈ P.carrier := by
  obtain ⟨w,hw,he,_⟩ := x.property
  rw [cycleCubic_rep x he, ← he, PlaneData.carrier,PlaneData.carrier,
    projPt_mem_projectivized_iff (vector_comp_ne pairCycle hw),projPt_mem_projectivized_iff hw]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,funext fun i => ?_⟩
    change (cyclePlane P).embedding u = w ∘ pairCycle at hu
    rw [cyclePlane_embedding] at hu
    simpa using congrFun hu (pairCycle.symm i)
  · rintro ⟨u,hu⟩
    exact ⟨u, congrArg (fun f : Vec => f ∘ pairCycle) hu⟩

private def toCubic (P : PlaneData) : C(projectorPlane,cubic) :=
  (ContinuousMap.inclusion P.carrier_subset_cubic).comp ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩

private theorem toCubic_rep (P : PlaneData) {w : Fin 3 → ℂ} (hw : w ≠ 0) :
    (toCubic P ⟨projPt w,w,hw,rfl⟩).val = projPt (P.embedding w) := P.projectiveHomeomorph_rep w hw

private theorem toCubic_class (P : PlaneData) :
    moveFourHomology (toCubic P) (fourCycleClass _ namedPlaneCycle) = P.cubicClass := by
  unfold toCubic
  rw [← moveFourHomology_comp]
  exact moveFourHomology_inclusion P.carrier_subset_cubic _

private theorem cycle_class (P : PlaneData) : cycleHomology P.cubicClass = (cyclePlane P).cubicClass := by
  have hf : cycleMap.comp (toCubic P) = toCubic (cyclePlane P) := by
    ext x : 1
    apply Subtype.ext
    obtain ⟨_,w,hw,rfl⟩ := x
    change (cycleCubic (toCubic P _)).val = (toCubic (cyclePlane P) _).val
    rw [cycleCubic_rep _ (toCubic_rep P hw).symm,toCubic_rep (cyclePlane P) hw,cyclePlane_embedding]
  rw [← toCubic_class P,← toCubic_class (cyclePlane P)]
  change moveFourHomology _ (moveFourHomology _ _) = _
  rw [moveFourHomology_comp,hf]

private theorem evaluation_cycle (P : PlaneData) : intersection (cyclePlane P).cubicClass = intersection P.cubicClass := by
  rw [← cycle_class]
  apply supportedEvaluation_cycle intersection (yangYuClass 20) _ intersection_last
  exact fun a => intersection_disjoint Set.sdiff_subset (Set.disjoint_left.mpr (fun _ h => h.2)) a

private theorem cycle_singleton (P : PlaneData) (p : cubic)
    (hs : P.carrier ∩ standard.carrier = {p.val}) :
    (cyclePlane P).carrier ∩ standard.carrier = {(cycleCubic p).val} := by
  have hp : p.val ∈ P.carrier ∩ standard.carrier := hs.symm ▸ Set.mem_singleton _
  ext y
  constructor
  · rintro ⟨hy,hq⟩
    let yc : cubic := ⟨y,(cyclePlane P).carrier_subset_cubic hy⟩
    obtain ⟨z,hz⟩ := cycleCubic.surjective yc
    have he : (cycleCubic z).val = y := congrArg Subtype.val hz
    have hP := (cyclePlane_mem P z).mp (he.symm ▸ hy)
    have hQ := (cycleCubic_plane_iff z).mp (he.symm ▸ hq)
    have hm : z.val ∈ ({p.val} : Set _) := hs ▸ (show z.val ∈ P.carrier ∩ standard.carrier from ⟨hP,hQ⟩)
    have hzp : z = p := Subtype.ext hm
    exact he.symm.trans (congrArg (fun u : cubic => (cycleCubic u).val) hzp)
  · rintro rfl
    exact ⟨(cyclePlane_mem P p).mpr hp.1,(cycleCubic_plane_iff p).mpr hp.2⟩

private theorem orbit_hits_domain (p : cubic) (hp : p.val ∈ standard.carrier) :
    p.val ∉ residual ∨ (cycleCubic p).val ∉ residual ∨ (cycleCubic (cycleCubic p)).val ∉ residual := by
  by_contra! h
  obtain ⟨w,hw,he,_⟩ := p.property
  have zeroFirst (x : cubic) (v : Vec) (hv : v ≠ 0) (ev : projPt v = x.val)
      (hq : x.val ∈ standard.carrier) (hr : x.val ∈ residual) : v 0 = 0 := by
    have hm : x.val ∈ removedLine := residual_meets_standard ▸ (show x.val ∈ standard.carrier ∩ residual from ⟨hq,hr⟩)
    exact ((mem_removedLine_iff hv).mp (ev.symm ▸ hm)).1
  have h₀ := zeroFirst p w hw he hp h.1
  have e₁ := (cycleCubic_rep p he).symm
  have e₂ := (cycleCubic_rep (cycleCubic p) e₁).symm
  have hq₁ := (cycleCubic_plane_iff p).mpr hp
  have hq₂ := (cycleCubic_plane_iff (cycleCubic p)).mpr hq₁
  have h₂ : w 2 = 0 := zeroFirst _ _ (vector_comp_ne pairCycle hw) e₁ hq₁ h.2.1
  have h₄ : w 4 = 0 := zeroFirst _ _ (vector_comp_ne pairCycle (vector_comp_ne pairCycle hw)) e₂ hq₂ h.2.2
  obtain ⟨a,b,c⟩ := (standard_range w).mp ((projPt_mem_projectivized_iff hw).mp (he.symm ▸ hp))
  simp [h₀,h₂,h₄] at a b c
  exact hw (by funext i; fin_cases i <;> assumption)

private theorem intersection_in_chart (P : PlaneData) {p : HSpace 5}
    (hs : P.carrier ∩ standard.carrier = {p}) (hp : p ∉ residual) : intersection P.cubicClass = 1 := by
  let h := subset_projectionDomain_of_singleton P hs hp
  have e : P.cubicClass = includeFourHomology (Set.sdiff_subset : projectionDomain ⊆ cubic)
      (includeFourHomology h (fourCycleClass _ P.planeCycle)) := rfl
  rw [e,intersection_on_domain,projectionIntersection_plane]

/-- A paired-coordinate plane meeting the standard plane in one projective
point has intersection number +1 on the cubic's official rational homology. -/
theorem intersection_singleton (P : PlaneData) {p : HSpace 5}
    (hs : P.carrier ∩ standard.carrier = {p}) : intersection P.cubicClass = 1 := by
  have hp : p ∈ P.carrier ∩ standard.carrier := hs.symm ▸ Set.mem_singleton _
  let x : cubic := ⟨p,P.carrier_subset_cubic hp.1⟩
  rcases orbit_hits_domain x hp.2 with h | h | h
  · exact intersection_in_chart P hs h
  · rw [← evaluation_cycle P]
    exact intersection_in_chart _ (cycle_singleton P x hs) h
  · rw [← evaluation_cycle P,← evaluation_cycle (cyclePlane P)]
    exact intersection_in_chart _ (cycle_singleton _ (cycleCubic x) (cycle_singleton P x hs)) h

end
end OMA.FermatFourfold.StandardPlane
