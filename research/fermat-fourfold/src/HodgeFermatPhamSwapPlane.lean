import HodgeFermatPlaneFunctionalSupport

/-! The phase-corrected exchange within any coordinate pair of a Fermat plane
preserves its normalized intersection functional. -/
namespace OMA.FermatFourfold.Pham.SwapPlane
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles StandardPlane PlaneTransport
noncomputable section

private theorem separate (i r : Fin 3) (h : i ≠ r) :
    firstSlot i ≠ firstSlot r ∧ firstSlot i ≠ secondSlot r ∧
    secondSlot i ≠ firstSlot r ∧ secondSlot i ≠ secondSlot r := by
  revert i r
  decide

private theorem slot_ne (r : Fin 3) : secondSlot r ≠ firstSlot r := by revert r; decide

private theorem phase_ne (P : PlaneData) (r : Fin 3) : P.phase r ≠ 0 := by
  intro e
  simpa [e] using P.cube_one r

private def exchange (r : Fin 3) : Equiv.Perm (Fin 6) := Equiv.swap (firstSlot r) (secondSlot r)

/-- The standard plane presented with exactly its indicated pair reversed. -/
def normalPair (r : Fin 3) : PlaneData where
  order := exchange r
  phase _ := 1
  cube_one _ := one_pow _

theorem normalPair_carrier (r : Fin 3) : (normalPair r).carrier = standard.carrier := by
  apply congrArg projectivized
  ext v
  rw [PlaneData.mem_range_iff,PlaneData.mem_range_iff]
  apply forall_congr'
  intro i
  change 1 * v (exchange r (firstSlot i)) + v (exchange r (secondSlot i)) = 0 ↔
    1 * v (firstSlot i) + v (secondSlot i) = 0
  by_cases hi : i = r
  · subst i
    simp [exchange,add_comm]
  · obtain ⟨ha,hb,hc,hd⟩ := separate i r hi
    simp [exchange,Equiv.swap_apply_def,ha,hb,hc,hd]

/-- Swap the given two coordinates with the reciprocal phases that preserve
the equation `P.phase r * z_a + z_b = 0`. -/
def swapVector (P : PlaneData) (r : Fin 3) (v : Vec) (j : Fin 6) : ℂ :=
  if j = P.order (firstSlot r) then (P.phase r)⁻¹ * v (P.order (secondSlot r))
  else if j = P.order (secondSlot r) then P.phase r * v (P.order (firstSlot r))
  else v j

private theorem normalize_first (P : PlaneData) (v : Vec) (i : Fin 3) :
    normalizeVector P v (firstSlot i) = P.phase i * v (P.order (firstSlot i)) := by
  fin_cases i <;> rfl

private theorem normalize_second (P : PlaneData) (v : Vec) (i : Fin 3) :
    normalizeVector P v (secondSlot i) = v (P.order (secondSlot i)) := by
  fin_cases i <;> exact one_mul _

private theorem normalized_exchange (r : Fin 3) (v : Vec) (j : Fin 6) :
    normalizeVector (normalPair r) v j = v (exchange r j) := by
  fin_cases j <;> exact one_mul _

private theorem slots_cover (j : Fin 6) : (∃ r, j = firstSlot r) ∨ (∃ r, j = secondSlot r) := by
  revert j
  decide

theorem normalize_swapVector (P : PlaneData) (r : Fin 3) (v : Vec) :
    normalizeVector P (swapVector P r v) = normalizeVector (normalPair r) (normalizeVector P v) := by
  funext j
  rw [normalized_exchange]
  rcases slots_cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [normalize_first]
    by_cases hi : i = r
    · subst i
      simp [swapVector,exchange,normalize_second,phase_ne]
    · obtain ⟨ha,hb,_,_⟩ := separate i r hi
      simp [swapVector,exchange,Equiv.swap_apply_def,ha,hb,normalize_first]
  · rw [normalize_second]
    by_cases hi : i = r
    · subst i
      simp [swapVector,exchange,slot_ne,normalize_first]
    · obtain ⟨_,_,hc,hd⟩ := separate i r hi
      simp [swapVector,exchange,Equiv.swap_apply_def,hc,hd,normalize_second]

private theorem normalizeVector_injective (P : PlaneData) : Function.Injective (normalizeVector P) := by
  intro u v h
  funext j
  obtain ⟨j,rfl⟩ := P.order.surjective j
  rcases slots_cover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact mul_left_cancel₀ (phase_ne P i) (by simpa only [normalize_first] using congrFun h (firstSlot i))
  · simpa only [normalize_second] using congrFun h (secondSlot i)

private theorem normalize_ne (P : PlaneData) {v : Vec} (hv : v ≠ 0) : normalizeVector P v ≠ 0 :=
  fun he => hv (normalizeVector_injective P (he.trans (normalizeVector P).map_zero.symm))

/-- The actual monomial symmetry of the cubic, constructed by conjugating the
coordinate permutation in the normalized chart. -/
def onCubic (P : PlaneData) (r : Fin 3) : C(cubic,cubic) :=
  let restore : C(cubic,cubic) := ⟨(normalizeHomeomorph P).symm, (normalizeHomeomorph P).symm.continuous⟩
  restore.comp ((normalizeCubic (normalPair r)).comp (normalizeCubic P))

theorem normalize_swap (P : PlaneData) (r : Fin 3) (x : cubic) :
    normalizeCubic P (onCubic P r x) = normalizeCubic (normalPair r) (normalizeCubic P x) :=
  (normalizeHomeomorph P).apply_symm_apply _

theorem onCubic_rep (P : PlaneData) (r : Fin 3) (x : cubic) {v : Vec}
    (hv : v ≠ 0) (he : projPt v = x.val) : (onCubic P r x).val = projPt (swapVector P r v) := by
  let u := swapVector P r v
  have hu : u ≠ 0 := by
    intro hz
    have hn := normalize_swapVector P r v
    change normalizeVector P u = _ at hn
    rw [hz,map_zero] at hn
    exact normalize_ne (normalPair r) (normalize_ne P hv) hn.symm
  obtain ⟨w,hw,ew,_⟩ := (onCubic P r x).property
  have hz := congrArg Subtype.val (normalize_swap P r x)
  rw [normalize_rep P _ hw ew,normalize_rep (normalPair r) _ (normalize_ne P hv)
    (normalize_rep P x hv he).symm,← normalize_swapVector] at hz
  obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq (normalize_ne P hu) hz
  have hwu : w = c • u := normalizeVector_injective P (hc.trans ((normalizeVector P).map_smul c u).symm)
  have hcn : c ≠ 0 := fun e => hw (by simpa [e] using hwu)
  rw [← ew,hwu,OMA.ProjectorCells.projector_scale c hcn]

theorem plane_iff (P : PlaneData) (r : Fin 3) (x : cubic) :
    (onCubic P r x).val ∈ P.carrier ↔ x.val ∈ P.carrier := by
  rw [← normalize_mem_standard P (onCubic P r x),normalize_swap,
    normalize_mem_standard,normalPair_carrier,normalize_mem_standard]

/-- The oriented plane intersection is invariant on the whole official
fourth homology, including classes not spanned by algebraic planes. -/
theorem intersection_invariant (P : PlaneData) (r : Fin 3) (x : FourHomology cubic) :
    P.intersectionFunctional (moveFourHomology (onCubic P r) x) = P.intersectionFunctional x := by
  have h : (normalizeCubic P).comp (onCubic P r) =
      (normalizeCubic (normalPair r)).comp (normalizeCubic P) :=
    ContinuousMap.ext (normalize_swap P r)
  change intersection (moveFourHomology (normalizeCubic P) (moveFourHomology (onCubic P r) x)) = _
  rw [moveFourHomology_comp,h,← moveFourHomology_comp]
  exact LinearMap.congr_fun ((normalPair r).intersectionFunctional_eq_standard_of_carrier (normalPair_carrier r)) _

/-- Applying the phase-corrected exchange twice fixes every point of the cubic. -/
theorem onCubic_involutive (P : PlaneData) (r : Fin 3) : Function.Involutive (onCubic P r) := by
  intro x
  apply normalize_injective P
  rw [normalize_swap,normalize_swap]
  apply Subtype.ext
  obtain ⟨v,hv,he,_⟩ := (normalizeCubic P x).property
  rw [normalize_rep (normalPair r) _ (normalize_ne _ hv) (normalize_rep (normalPair r) _ hv he).symm,← he]
  apply congrArg projPt
  funext j
  simp only [normalized_exchange,exchange,Equiv.swap_apply_self]

end
end OMA.FermatFourfold.Pham.SwapPlane
