import HodgeFermatGeometricDegree
import HodgeSegreAllDegrees
import HodgeCellularRelative
import HodgeProjectiveAmbientFrames

/-! Localization of the normalized projective fundamental class at the first
coordinate point. Deleting this point leaves nothing in degree four: shrinking
the first coordinate deforms the punctured plane onto a projective line. -/

namespace OMA.FermatFourfold.PlaneLocalClass

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.ProjectorCells OMA.HolomorphicSurface OMA.ProjectiveCW OMA.SegreAllDegrees
open Topology
noncomputable section

abbrev vertex : HSpace 2 := projPt (![1,0,0] : Fin 3 → ℂ)
abbrev punctured : Set (HSpace 2) := projectorPlane \ {vertex}

private theorem tail_ne_zero (u : Fin 3 → ℂ) (hu : u ≠ 0) (hp : projPt u ∈ punctured) :
    (![u 1,u 2] : Fin 2 → ℂ) ≠ 0 := by
  intro hz
  have h1 : u 1 = 0 := congrFun hz 0
  have h2 : u 2 = 0 := congrFun hz 1
  have he : u = u 0 • (![1,0,0] : Fin 3 → ℂ) := by
    funext i
    fin_cases i <;> simp [h1,h2]
  have h0 : u 0 ≠ 0 := fun h => hu (by simpa [h] using he)
  apply hp.2
  change projPt u = vertex
  exact (congrArg (projPt (n := 2)) he).trans (projector_scale _ h0 _)

/-- Projectivize a homogeneous continuous family wherever no nonzero input
representative is sent to zero. The map only needs this property on its domain. -/
def induced {m n : ℕ} {T : Type} [TopologicalSpace T] {A : Set (HSpace m)}
    (hA : A ⊆ points m) (F : T → (Fin (m+1) → ℂ) → (Fin (n+1) → ℂ))
    (hf : Continuous (fun a : T × (Fin (m+1) → ℂ) => F a.1 a.2))
    (hs : ∀ t (c : ℂ) u, F t (c • u) = c • F t u)
    (hn : ∀ t u, u ≠ 0 → projPt u ∈ A → F t u ≠ 0) :
    C(T × A, points n) := by
  let w (x : A) := (hA x.property).choose
  have hw (x : A) := (hA x.property).choose_spec
  let f (p : T × A) : points n := ⟨projPt (F p.1 (w p.2)), F p.1 (w p.2),
    hn _ _ (hw _).1 ((hw _).2.symm ▸ p.2.property), rfl⟩
  have frep (t : T) (x : A) (u : Fin (m+1) → ℂ) (hu : u ≠ 0) (he : projPt u = x.val) :
      (f (t,x)).val = projPt (F t u) := by
    obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hu ((hw x).2.trans he.symm)
    have hc0 : c ≠ 0 := fun h => (hw x).1 (by simpa [h] using hc)
    change projPt (F t (w x)) = projPt (F t u)
    rw [show w x = c • u from hc,hs,projector_scale _ hc0]
  refine ⟨f,Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p => ?_) _⟩
  obtain ⟨u,hu,he⟩ := hA p.2.property
  let v (q : T × A) := OMA.ProjectiveAmbientFrames.projectVector q.2.val u
  have coord (a b : Fin (m+1)) : Continuous (fun q : T × A => q.2.val (a,b)) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ (fun j _ => (coord i j).mul continuous_const)
  have hc : Continuous (fun q : T × A => OMA.ProjectiveAmbientFrames.overlap (projPt u) q.2.val) := by
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (coord j i)))
  have hself : OMA.ProjectiveAmbientFrames.overlap (projPt u) p.2.val ≠ 0 := by
    rw [he,OMA.ProjectiveAmbientFrames.overlap_self (hA p.2.property)]
    exact one_ne_zero
  have hnear := hc.continuousAt.eventually_ne hself
  have joint : ContinuousAt (fun q : T × A => F q.1 (v q)) p :=
    hf.continuousAt.comp (continuous_fst.continuousAt.prodMk hv.continuousAt)
  have hnv := OMA.ProjectiveAmbientFrames.transport_vector (hA p.2.property) hself
  have hnz : F p.1 (v p) ≠ 0 := hn _ _ hnv.1 (hnv.2.symm ▸ p.2.property)
  apply ((differentiableAt_projPt hnz).continuousAt.comp
    (f := fun q : T × A => F q.1 (v q)) joint).congr_of_eventuallyEq
  filter_upwards [hnear] with q hq
  have hnvq := OMA.ProjectiveAmbientFrames.transport_vector (hA q.2.property) hq
  exact frep q.1 q.2 _ hnvq.1 hnvq.2

theorem induced_rep {m n : ℕ} {T : Type} [TopologicalSpace T] {A : Set (HSpace m)}
    (hA : A ⊆ points m) (F : T → (Fin (m+1) → ℂ) → (Fin (n+1) → ℂ))
    (hf hs hn) (t : T) (x : A) (u : Fin (m+1) → ℂ) (hu : u ≠ 0) (he : projPt u = x.val) :
    ((induced hA F hf hs hn) (t,x)).val = projPt (F t u) := by
  obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hu ((hA x.property).choose_spec.2.trans he.symm)
  have hn' : c ≠ 0 := fun h => (hA x.property).choose_spec.1 (by simpa [h] using hc)
  change projPt (F t (hA x.property).choose) = _
  rw [hc,hs,projector_scale _ hn']

private def deformation (t : unitInterval) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(1 - ((t : ℝ) : ℂ)) * u 0,u 1,u 2]

private def shrink : C(unitInterval × punctured,projectorPlane) :=
  induced (m := 2) (n := 2) Set.sdiff_subset deformation (by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [deformation] <;> fun_prop) (by
    intro t c u
    funext i
    fin_cases i <;> simp [deformation] <;> ring) (by
    intro t u hu hp he
    apply tail_ne_zero u hu hp
    funext i
    fin_cases i
    · exact congrFun he 1
    · exact congrFun he 2)

private def cutFamily : C(Unit × punctured,points 1) :=
  induced (m := 2) (n := 1) Set.sdiff_subset (fun _ u => ![u 1,u 2]) (by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop) (by
    intro t c u
    funext i
    fin_cases i <;> rfl) (fun _ => tail_ne_zero)

private def padFamily : C(Unit × points 1,projectorPlane) :=
  induced (m := 1) (n := 2) (Set.Subset.rfl) (fun _ u => ![0,u 0,u 1]) (by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop) (by
    intro t c u
    funext i
    fin_cases i <;> simp) (by
    intro t u hu hp he
    apply hu
    funext i
    fin_cases i
    · exact congrFun he 1
    · exact congrFun he 2)

private def cut : C(punctured,points 1) :=
  cutFamily.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

private def pad : C(points 1,projectorPlane) :=
  padFamily.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))

private theorem shrink_rep (t : unitInterval) (x : punctured) (u : Fin 3 → ℂ)
    (hu : u ≠ 0) (he : projPt u = x.val) : (shrink (t,x)).val = projPt (deformation t u) := by
  unfold shrink
  apply induced_rep _ deformation _ _ _ t x u hu he

private theorem cut_rep (x : punctured) (u : Fin 3 → ℂ)
    (hu : u ≠ 0) (he : projPt u = x.val) : (cut x).val = projPt (![u 1,u 2] : Fin 2 → ℂ) := by
  change (cutFamily ((),x)).val = _
  unfold cutFamily
  exact induced_rep _ (fun (_ : Unit) (w : Fin 3 → ℂ) => (![w 1,w 2] : Fin 2 → ℂ))
    _ _ _ () x u hu he

private theorem pad_rep (x : points 1) (u : Fin 2 → ℂ)
    (hu : u ≠ 0) (he : projPt u = x.val) : (pad x).val = projPt (![0,u 0,u 1] : Fin 3 → ℂ) := by
  change (padFamily ((),x)).val = _
  unfold padFamily
  exact induced_rep _ (fun (_ : Unit) (w : Fin 2 → ℂ) => (![0,w 0,w 1] : Fin 3 → ℂ))
    _ _ _ () x u hu he

private def homotopy : (ContinuousMap.inclusion (Set.sdiff_subset : punctured ⊆ projectorPlane)).Homotopy
    (pad.comp cut) where
  toFun := shrink
  continuous_toFun := shrink.continuous
  map_zero_left x := by
    obtain ⟨u,hu,he⟩ := x.property.1
    apply Subtype.ext
    rw [shrink_rep 0 x u hu he]
    apply Eq.trans _ he
    apply congrArg (projPt (n := 2))
    funext i
    fin_cases i <;> simp [deformation]
  map_one_left x := by
    obtain ⟨u,hu,he⟩ := x.property.1
    have hv := tail_ne_zero u hu (he.symm ▸ x.property)
    have ec := cut_rep x u hu he
    apply Subtype.ext
    change (shrink (1,x)).val = (pad (cut x)).val
    have hpad := pad_rep (cut x) (![u 1,u 2] : Fin 2 → ℂ) hv ec.symm
    calc
      _ = projPt (deformation 1 u) := shrink_rep 1 x u hu he
      _ = projPt (![0,u 1,u 2] : Fin 3 → ℂ) := by
        apply congrArg (projPt (n := 2))
        funext i
        fin_cases i <;> simp [deformation]
      _ = _ := hpad.symm

/-- Shrinking the first coordinate stays in the punctured plane at every
time, so its identity factors through the projective line up to homotopy. -/
theorem punctured_dominated_by_line :
    ∃ (f : C(punctured,points 1)) (g : C(points 1,punctured)),
      (ContinuousMap.id punctured).Homotopic (g.comp f) := by
  have away {a : Fin 3 → ℂ} (hn : (![a 1,a 2] : Fin 2 → ℂ) ≠ 0) :
      projPt a ≠ vertex := by
    intro h
    have hv : (![1,0,0] : Fin 3 → ℂ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
    obtain ⟨k,hk⟩ := scalar_multiple_of_projPt_eq hv h
    apply hn
    rw [hk]
    ext i
    fin_cases i <;> simp
  have pad_away (x : points 1) : (pad x).val ∈ punctured := by
    obtain ⟨u,hu,he⟩ := x.property
    refine ⟨(pad x).property,?_⟩
    rw [pad_rep x u hu he]
    apply away
    intro hz
    apply hu
    funext i
    fin_cases i
    · exact congrFun hz 0
    · exact congrFun hz 1
  have stays (t : unitInterval) (x : punctured) : (shrink (t,x)).val ∈ punctured := by
    obtain ⟨u,hu,he⟩ := x.property.1
    refine ⟨(shrink (t,x)).property,?_⟩
    rw [shrink_rep t x u hu he]
    exact away (tail_ne_zero u hu (he.symm ▸ x.property))
  let g : C(points 1,punctured) := ⟨fun x => ⟨(pad x).val,pad_away x⟩,
    (continuous_subtype_val.comp pad.continuous).subtype_mk _⟩
  refine ⟨cut,g,⟨?_⟩⟩
  exact {
    toFun := fun p => ⟨(shrink p).val,stays p.1 p.2⟩
    continuous_toFun := (continuous_subtype_val.comp shrink.continuous).subtype_mk _
    map_zero_left := fun x => Subtype.ext (congrArg (fun p : projectorPlane => p.val) (homotopy.map_zero_left x))
    map_one_left := fun x => Subtype.ext (congrArg (fun p : projectorPlane => p.val) (homotopy.map_one_left x)) }

private theorem line_four_zero : Subsingleton (FourHomology (points 1)) := by
  let _ := projectiveCW 1
  have sparse (n : ℕ) : ¬ (Nonempty (RelCWComplex.cell (points 1) n) ∧
      Nonempty (RelCWComplex.cell (points 1) (n+1))) := by
    rintro ⟨⟨i⟩,⟨j⟩⟩
    have hi := (show cellIndices 1 n from i).property
    have hj := (show cellIndices 1 (n+1) from j).property
    omega
  let ei : (cellIndices 1 4 →₀ ℤ) ≃+ ZHomology (points 1) 4 := by
    apply Classical.choice
    obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells (points 1) sparse 4
    exact ⟨e.addCommGroupIsoToAddEquiv.trans (standardIntegralEquiv (points 1) 4).symm⟩
  let e := (rationalBasisOfIntegral _ 4 ei).trans (supportedHomologyEquiv (points 1) 4).symm
  have : IsEmpty (cellIndices 1 4) := ⟨fun i => by have h := i.property; have h' := i.val.isLt; omega⟩
  exact e.symm.injective.subsingleton

/-- Inclusion of the punctured plane kills every official four-class. -/
theorem include_punctured_zero (a : FourHomology punctured) :
    includeFourHomology (Set.sdiff_subset : punctured ⊆ projectorPlane) a = 0 := by
  have := line_four_zero
  calc
    _ = moveFourHomology (ContinuousMap.inclusion _) a := (moveFourHomology_inclusion _ _).symm
    _ = moveFourHomology (pad.comp cut) a := LinearMap.congr_fun (moveFourHomology_homotopy homotopy) a
    _ = moveFourHomology pad (moveFourHomology cut a) := (moveFourHomology_comp pad cut a).symm
    _ = 0 := by rw [Subsingleton.elim (moveFourHomology cut a) 0,map_zero]

/-- The normalized plane fundamental class cannot be represented away from the vertex. -/
theorem fundamental_not_in_punctured_range :
    fourCycleClass projectorPlane OMA.SegreQuadratic.namedPlaneCycle ∉
      LinearMap.range (includeFourHomology (Set.sdiff_subset : punctured ⊆ projectorPlane)) := by
  rintro ⟨a,ha⟩
  exact standardPlaneCycle_ne_zero (ha.symm.trans (include_punctured_zero a))

def vertexPoint : projectorPlane :=
  ⟨vertex,![1,0,0],fun h => one_ne_zero (congrFun h 0),rfl⟩

/-- Transport the puncture to the embedded plane by its actual parametrization. -/
abbrev puncturedCarrier (P : PlaneData) : Set (HSpace 5) :=
  P.carrier \ {(P.projectiveHomeomorph vertexPoint).val}

theorem plane_include_punctured_zero (P : PlaneData) (a : FourHomology (puncturedCarrier P)) :
    includeFourHomology (Set.sdiff_subset : puncturedCarrier P ⊆ P.carrier) a = 0 := by
  let param : C(projectorPlane,P.carrier) := ⟨P.projectiveHomeomorph,P.projectiveHomeomorph.continuous⟩
  let inv := P.projectiveHomeomorph.symm
  let iP := ContinuousMap.inclusion (Set.sdiff_subset : puncturedCarrier P ⊆ P.carrier)
  let iS := ContinuousMap.inclusion (Set.sdiff_subset : punctured ⊆ projectorPlane)
  let g : C(puncturedCarrier P,punctured) := {
    toFun := fun y => ⟨(inv (iP y)).val,(inv (iP y)).property,fun h => by
      have h' : inv (iP y) = vertexPoint := Subtype.ext h
      have eq := congrArg P.projectiveHomeomorph h'
      rw [show P.projectiveHomeomorph (inv (iP y)) = iP y from P.projectiveHomeomorph.apply_symm_apply _] at eq
      exact y.property.2 (congrArg Subtype.val eq)⟩
    continuous_toFun := (continuous_subtype_val.comp (inv.continuous.comp iP.continuous)).subtype_mk _ }
  have he : iP = param.comp (iS.comp g) := by
    ext x : 1
    exact (P.projectiveHomeomorph.apply_symm_apply (iP x)).symm
  change includeFourHomology _ a = 0
  rw [← moveFourHomology_inclusion]
  change moveFourHomology iP a = 0
  rw [he,← moveFourHomology_comp,← moveFourHomology_comp]
  have hz : moveFourHomology iS (moveFourHomology g a) = 0 :=
    (moveFourHomology_inclusion _ _).trans (include_punctured_zero _)
  rw [hz,map_zero]

/-- The localized fundamental class of any of the actual planes is nonzero in
the quotient by the image of the complement of its parameter vertex. -/
theorem plane_fundamental_not_in_punctured_range (P : PlaneData) :
    fourCycleClass P.carrier P.planeCycle ∉
      LinearMap.range (includeFourHomology (Set.sdiff_subset : puncturedCarrier P ⊆ P.carrier)) := by
  rintro ⟨a,ha⟩
  exact P.planeCycle_ne_zero (ha.symm.trans (plane_include_punctured_zero P a))

/-- Localization on the source plane retains the normalized projective class. -/
theorem plane_toRel_fundamental_ne_zero (P : PlaneData) :
    OMA.SegreSkeleton.toRel (Set.sdiff_subset : puncturedCarrier P ⊆ P.carrier)
      (fourCycleClass P.carrier P.planeCycle) ≠ 0 := by
  intro h
  apply plane_fundamental_not_in_punctured_range P
  rw [OMA.SegreSkeleton.range_inclusion_eq_ker]
  exact h

end
end OMA.FermatFourfold.PlaneLocalClass
