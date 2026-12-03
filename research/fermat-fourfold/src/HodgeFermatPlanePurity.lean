import HodgeFermatPlaneThom
import HodgeFermatLinePurity
import HodgeFermatPlaneClasses
import HodgeFermatCubicLinePurity

/-! # The rational local intersection space of the standard plane

On deleting its line at infinity the plane lies in a single four-dimensional
complex chart. The pair is locally modeled on two longitudinal and two normal
complex coordinates.
-/

namespace OMA.FermatFourfold.StandardPlaneNormal

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Hatcher.Relative Set

noncomputable section

private abbrev Two := Fin 2 → ℂ
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
private abbrev R := ModuleCat.of ℚ ℚ
private abbrev F := homologyFunctor R 4
private abbrev Mid := cubic \ removedLine
private abbrev Away := cubic \ plane.carrier

private theorem line_subset_plane : removedLine ⊆ plane.carrier := by
  rintro _ ⟨w, hw, hne, rfl⟩
  exact ⟨w, ker_pairs ▸ hw.1, hne, rfl⟩

theorem away_subset_mid : Away ⊆ Mid := fun _ h => ⟨h.1, fun hl => h.2 (line_subset_plane hl)⟩

private def separate : Four ≃ₜ Two × Two where
  toFun y := (![y 0, y 2], ![y 0 + y 1, y 2 + y 3])
  invFun z := ![z.1 0, z.2 0 - z.1 0, z.1 1, z.2 1 - z.1 1]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv z := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> simp
  continuous_toFun := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

private def window : Set Mid := {x | (⟨x.val,x.property.1⟩ : cubic) ∈ chartDomain (Equiv.refl _)}

private def target : Set (Two × Two) := separate.symm ⁻¹' sliceTarget

private def windowChart : window ≃ₜ chartDomain (Equiv.refl _) where
  toFun x := ⟨⟨x.val.val,x.val.property.1⟩,x.property⟩
  invFun x := ⟨⟨x.val.val,x.val.property,firstDomain_avoids_line x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private def modelChart : window ≃ₜ target :=
  (windowChart.trans firstChart).trans (separate.subtype (fun y =>
    by change y ∈ sliceTarget ↔ separate.symm (separate y) ∈ sliceTarget; simp))

private theorem zeroSection (u : Two) : (u, (0 : Two)) ∈ target := by
  have h : (![u 0, 0 - u 0, u 1, 0 - u 1] : Four) ∈ sliceTarget := by
    have e : rhs ![u 0, 0 - u 0, u 1, 0 - u 1] = rhs 0 := by simp [rhs]; ring
    rw [sliceTarget, Set.mem_ofPred_eq, e]
    exact zero_mem_sliceTarget
  exact h

private theorem modelChart_mem (p : window) :
    p.val.val ∈ plane.carrier ↔ (modelChart p).val.2 = 0 := by
  let y := firstChart (windowChart p)
  refine (firstChart_plane_iff (windowChart p)).trans ?_
  change (_ ∧ _) ↔ (![y.val 0 + y.val 1,y.val 2 + y.val 3] : Two) = 0
  constructor
  · rintro ⟨ha,hb⟩
    ext i
    fin_cases i <;> first | exact ha | exact hb
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩

/-- With the missing line deleted, the relative group for the full affine
piece of the standard plane is one copy of the rational coefficient object. -/
def puncturedPlaneIsoWith (M : C) :
    (homologyFunctor M 4).obj (TopPair.ofSubsets (X := TopCat.of (HSpace 5)) away_subset_mid) ≅ M := by
  let A : Set Mid := (Subtype.val : Mid → HSpace 5) ⁻¹' Away
  let D := LinePurity.offSection Two 2
  have ha : A = (Subtype.val : Mid → HSpace 5) ⁻¹' plane.carrierᶜ := by
    ext x
    exact and_iff_right x.property.1
  have hclosed : IsClosed plane.carrier := by
    let : CompactSpace projectorPlane := (OMA.ProjectorCells.characteristic_surjective 2).compactSpace
      (OMA.ProjectorCells.characteristic_continuous 2)
    exact (isCompact_iff_compactSpace.mpr plane.projectiveHomeomorph.compactSpace).isClosed
  have ho : IsOpen window := (chartDomain_open (Equiv.refl _)).preimage
    (show Continuous (fun x : Mid => (⟨x.val,x.property.1⟩ : cubic)) from continuous_subtype_val.subtype_mk _)
  have hc : Aᶜ ⊆ window := by
    intro x hx
    apply firstDomain_of_plane _ x.property.2
    exact Classical.not_not.mp (fun h => hx ⟨x.property.1,h⟩)
  have ht : Dᶜ ⊆ target := by
    rintro ⟨u,v⟩ hv
    have e : v = 0 := Classical.not_not.mp hv
    exact e ▸ zeroSection u
  have he (p : window) : p.val ∈ A ↔ (modelChart p).val ∈ D := by
    rw [ha]
    exact (modelChart_mem p).not
  let e := LinePurity.chartHomologyIsoWith M (ha ▸ hclosed.isOpen_compl.preimage continuous_subtype_val) ho hc
    (show IsOpen D from isClosed_singleton.isOpen_compl.preimage continuous_snd)
    (sliceTarget_open.preimage separate.symm.continuous) ht modelChart he 4
  exact (homologyFunctor M 4).mapIso (LinePurity.ambientPairIso away_subset_mid) ≪≫ e ≪≫
    LinePurity.flatHomologyIsoWith Two 2 M 3 3 rfl ≪≫ (Hatcher.Sphere.reducedHomology_sphere.{0} M 3).1.some

def puncturedPlaneIso :
    F.obj (TopPair.ofSubsets (X := TopCat.of (HSpace 5)) away_subset_mid) ≅ R := puncturedPlaneIsoWith R

private def restoration : TopTriple where
  X := TopCat.of cubic
  A := TopCat.of Mid
  B := TopCat.of Away
  mapBA := TopCat.ofHom (ContinuousMap.inclusion away_subset_mid)
  mapAX := TopCat.ofHom (ContinuousMap.inclusion Set.sdiff_subset)
  isEmbedding_mapBA := Topology.IsEmbedding.inclusion away_subset_mid
  isEmbedding_mapAX := Topology.IsEmbedding.inclusion Set.sdiff_subset

/-- The rational relative intersection space is one-dimensional also on the
whole cubic. Degree four and five along the omitted line both vanish. -/
def cubicPlaneRelativeIsoWith (M : C) :
    (homologyFunctor M 4).obj (TopPair.ofSubsets (X := TopCat.of (HSpace 5))
      (Set.sdiff_subset : cubic \ plane.carrier ⊆ cubic)) ≅ M := by
  let g := (homologyFunctor M 4).map (TopTriple.pairABToXB restoration)
  have h := tripleSequence_exact restoration M 5 4 rfl
  haveI : Mono g := (h.exact 2).mono_g ((CubicLinePurity.removedLine_vanishingWith M 4 (by decide) (by decide)).eq_of_src _ _)
  haveI : Epi g := (h.exact 3).epi_f ((CubicLinePurity.removedLine_vanishingWith M 3 (by decide) (by decide)).eq_of_tgt _ _)
  haveI : IsIso g := isIso_of_mono_of_epi g
  exact (asIso g).symm ≪≫ puncturedPlaneIsoWith M

def cubicPlaneRelativeIso :
    F.obj (TopPair.ofSubsets (X := TopCat.of (HSpace 5))
      (Set.sdiff_subset : cubic \ plane.carrier ⊆ cubic)) ≅ R := cubicPlaneRelativeIsoWith R

theorem cubicPlaneRelative_finrank :
    Module.finrank ℚ (F.obj (TopPair.ofSubsets (X := TopCat.of (HSpace 5))
      (Set.sdiff_subset : cubic \ plane.carrier ⊆ cubic))) = 1 := by
  simpa using cubicPlaneRelativeIso.toLinearEquiv.finrank_eq

end
end OMA.FermatFourfold.StandardPlaneNormal
