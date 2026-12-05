import HodgeFermatPhamPlaneCalibration
import HodgeFermatPhamLocalEvaluationChart
import HodgeFermatPhamLocalEvaluationChains

/-! Transport the regular value of the half-shuffle to the official vertex. -/
namespace OMA.FermatFourfold.Pham.PlaneCalibration
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts
open OMA.SegreQuadratic OMA.ProjectiveLineCycle OMA.IntegralChains OMA.SegreChains
open OMA.SegreSkeleton StandardPlane LocalEvaluation
noncomputable section

abbrev centerB : ℂ := -(leftRoot+rightRoot)
abbrev centerC : ℂ := leftRoot*rightRoot

private def changeFrame : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 2, v 1 - centerB * v 2, v 0 - centerC * v 2]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp <;> ring

private theorem frame_inj : Function.Injective changeFrame := by
  intro u v h
  have h₂ : u 2 = v 2 := congrFun h 0
  have h₁ : u 1 - centerB*u 2 = v 1 - centerB*v 2 := congrFun h 1
  have h₀ : u 0 - centerC*u 2 = v 0 - centerC*v 2 := congrFun h 2
  rw [h₂] at h₁ h₀
  funext i
  fin_cases i
  exacts [sub_left_inj.mp h₀,sub_left_inj.mp h₁,h₂]

def recenter : C(projectorPlane,projectorPlane) :=
  (PlaneLocalClass.induced (T := Unit) (m := 2) (n := 2) (Set.Subset.rfl : projectorPlane ⊆ _)
    (fun _ v => changeFrame v) (changeFrame.toContinuousLinearMap.continuous.comp continuous_snd)
    (fun _ => changeFrame.map_smul) (fun _ _u hu _ h => hu (frame_inj (h.trans changeFrame.map_zero.symm)))).comp
    ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

theorem recenter_rep (x : projectorPlane) (u : Fin 3 → ℂ) (hu : u ≠ 0) (he : projPt u = x.val) :
    (recenter x).val = projPt (changeFrame u) := by
  exact PlaneLocalClass.induced_rep (Set.Subset.rfl : projectorPlane ⊆ _)
    (fun _ : Unit => fun v => changeFrame v) (changeFrame.toContinuousLinearMap.continuous.comp continuous_snd)
    (fun _ => changeFrame.map_smul) (fun _ _v hv _ h => hv (frame_inj (h.trans changeFrame.map_zero.symm)))
    () x u hu he

theorem recenter_monic (b c : ℂ) :
    recenter (monicQuadratic b c) = affineVertex ![b-centerB,c-centerC] := by
  have hn : (![c,b,1] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
  apply Subtype.ext
  rw [recenter_rep _ _ hn rfl]
  apply congrArg projPt
  funext i
  fin_cases i
  · rfl
  · change b - centerB * 1 = b - centerB
    rw [mul_one]
  · change c - centerC * 1 = c - centerC
    rw [mul_one]

private theorem recenter_injective : Function.Injective recenter := by
  intro x y h
  obtain ⟨u,hu,eu⟩ := x.property
  obtain ⟨v,hv,ev⟩ := y.property
  have hn : changeFrame v ≠ 0 := fun e => hv (frame_inj (e.trans changeFrame.map_zero.symm))
  have he := congrArg Subtype.val h
  rw [recenter_rep _ _ hu eu,recenter_rep _ _ hv ev] at he
  obtain ⟨k,hk⟩ := scalar_multiple_of_projPt_eq hn he
  have hvu := frame_inj (hk.trans (changeFrame.map_smul k v).symm)
  have hne : k ≠ 0 := fun h₀ => hu (by simpa [h₀] using hvu)
  exact Subtype.ext (eu.symm.trans ((congrArg (projPt (n := 2)) hvu).trans
    ((OMA.ProjectorCells.projector_scale k hne _).trans ev)))

theorem recenter_vertex_iff (p : projectorPlane) :
    (recenter p).val = PlaneLocalClass.vertex ↔ p = value := by
  have e : (recenter value).val = PlaneLocalClass.vertex := by
    rw [show value = monicQuadratic centerB centerC from rfl,recenter_monic]
    apply (affineVertex_eq_iff _).mpr
    funext i; fin_cases i <;> simp
  exact ⟨fun h => recenter_injective (Subtype.ext (h.trans e.symm)),fun h => h ▸ e⟩

theorem recenter_H4 : moveFourHomology recenter = LinearMap.id :=
  projective_linear_H4 _ changeFrame frame_inj (fun _ hu => recenter_rep _ _ hu rfl)

private def project : C(projectorPlane,HSpace 2) := ⟨fun x => (recenter x).val,
  continuous_subtype_val.comp recenter.continuous⟩
def centeredReference : Simplex 4 (HSpace 2) := project.comp (referenceSimplex true true 0)
private abbrev absolute := moveFourCycles recenter namedPlaneCycle

private theorem move_named :
    pushAlong project 4 (rat integralStandardPlaneChain) = absolute.val := by
  rw [integralStandardPlaneChain_rat]
  have e : (∑ s ∈ namedPlaneCycle.val.support, Finsupp.single s (namedPlaneCycle.val s)) =
      namedPlaneCycle.val := Finsupp.sum_single _
  change pushAlong project 4 (moveChain _ 4 namedPlaneCycle.val) = moveChain recenter 4 namedPlaneCycle.val
  conv_lhs => rw [← e,map_sum,map_sum]
  conv_rhs => rw [← e,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hx := namedPlaneCycle.property.1 s (Finsupp.mem_support_iff.mp hs)
  rw [moveChain_single_on _ _ hx,pushAlong_single,moveChain_single_on _ _ hx]
  rfl

theorem centeredReference_difference :
    ChainIn PlaneLocalClass.punctured (absolute.val - unitChain centeredReference) := by
  have h := pushAlong_supported project (show Set.MapsTo project {value}ᶜ PlaneLocalClass.punctured from
    fun p hp => ⟨(recenter p).property,fun h => hp ((recenter_vertex_iff _).mp h)⟩) _ reference_difference
  simpa [map_sub,unitChain,pushAlong_single,centeredReference,move_named] using h

def centeredRelative : relCycles projectorPlane PlaneLocalClass.punctured :=
  ⟨unitChain centeredReference,unitChain_in _ (fun t => (recenter _).property),by
    have e := chainIn_boundary centeredReference_difference
    change boundary 3 (absolute.val - unitChain centeredReference) ∈ chainsIn _ 3 at e
    rw [map_sub,absolute.property.2,zero_sub] at e
    exact (Submodule.neg_mem_iff (chainsIn PlaneLocalClass.punctured 3)).mp e⟩

/-- The explicit regular branch with coefficient one gives precisely the
vertex generator used by the normal projection. -/
theorem centeredRelative_generator :
    LocalChains.ofCycle Set.sdiff_subset centeredRelative = vertexGenerator := by
  calc
    _ = LocalChains.ofCycle Set.sdiff_subset
        (toRelCycles projectorPlane PlaneLocalClass.punctured absolute) :=
      (LocalChains.ofCycle_eq_of_difference_away Set.sdiff_subset
        (toRelCycles projectorPlane PlaneLocalClass.punctured absolute) centeredRelative centeredReference_difference).symm
    _ = _ := by
      rw [LocalChains.ofCycle_absolute]
      change IntersectionComparison.relativeClass _
        (moveFourHomology recenter (fourCycleClass projectorPlane namedPlaneCycle)) = _
      rw [recenter_H4]
      rfl

end
end OMA.FermatFourfold.Pham.PlaneCalibration
