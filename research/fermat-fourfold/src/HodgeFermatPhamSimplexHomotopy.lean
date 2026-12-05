import HodgeFermatPhamLocalEvaluationChains
import Hatcher.Singular.RelativeHomotopy

/-! Homotopies of a parametrized simplex with its boundary in a prescribed subset. -/
namespace OMA.FermatFourfold.Pham.LocalChamber
open AlgebraicTopology CategoryTheory Hatcher.Relative OMA.SegreSkeleton OMA.SingularComparison
open OMA.S_wp_hodge_conjecture OMA.SegreProducts OMA.SegreChains OMA.HodgeFourCycles
noncomputable section

def faces : Set (BarySimplex 4) := {t | ∃ i, t.val i = 0}

private theorem face_mem (i : Fin 5) (t : BarySimplex 3) :
    _root_.stdSimplex.map i.succAbove t ∈ faces := by
  refine ⟨i,?_⟩
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) i = 0
  simp [FunOnFinite.linearMap_apply_apply,Fin.succAbove_ne]

variable {E : Type} [TopologicalSpace E] {A : Set E}

def simplexCycle (f : Simplex 4 E) (hf : Set.MapsTo f faces A) :
    relCycles Set.univ A := by
  refine ⟨unitChain f, fun _ _ _ => Set.mem_univ _, ?_⟩
  change boundary 3 (unitChain f) ∈ chainsIn A 3
  rw [unitChain,boundary_single]
  apply (chainsIn _ _).sum_mem
  intro i _
  have h := unitChain_in (simplexFace f i) (X := A) fun t => hf (face_mem i t)
  simpa [unitChain,Finsupp.smul_single] using (chainsIn A 3).smul_mem ((-1 : ℚ)^i.val) h

private def ambientSimplex (f : Simplex 4 E) : C((Set.univ : Set (BarySimplex 4)),(Set.univ : Set E)) :=
  ⟨fun t => ⟨f t.val,Set.mem_univ _⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def simplexPairMap (f : Simplex 4 E) (hf : Set.MapsTo f faces A) :
    LocalChains.pair (Set.subset_univ faces) ⟶ LocalChains.pair (Set.subset_univ A) :=
  TopPair.ofHom
    (TopCat.ofHom (ambientSimplex f))
    (TopCat.ofHom (Y := TopCat.of A) ⟨fun t : faces => ⟨f t.val,hf t.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

theorem universal_push (f : Simplex 4 E) (hf : Set.MapsTo f faces A) :
    LocalChains.HF.map (simplexPairMap f hf) (LocalChains.ofCycle (Set.subset_univ faces)
      (simplexCycle (ContinuousMap.id _) (Set.mapsTo_id _))) =
    LocalChains.ofCycle (Set.subset_univ A) (simplexCycle f hf) := by
  apply LocalChains.ofCycle_natural
  change Finsupp.single f 1 = moveChain (ambientSimplex f) 4 (Finsupp.single (ContinuousMap.id _) 1)
  rw [moveChain_single_on (ambientSimplex f) (ContinuousMap.id _) (fun _ => Set.mem_univ _)]
  rfl

/-- An arbitrary homotopy of parametrized four-simplices induces equality in
actual relative singular homology as long as each face stays in the subspace. -/
theorem simplexClass_homotopy {f g : Simplex 4 E} (hf : Set.MapsTo f faces A)
    (hg : Set.MapsTo g faces A) (H : f.Homotopy g)
    (h : ∀ t (x : faces), H (t,x.val) ∈ A) :
    LocalChains.ofCycle (Set.subset_univ A) (simplexCycle f hf) =
    LocalChains.ofCycle (Set.subset_univ A) (simplexCycle g hg) := by
  let G : TopPair.Homotopy (simplexPairMap f hf) (simplexPairMap g hg) :=
    { fst := {
        toFun := fun p : unitInterval × (Set.univ : Set (BarySimplex 4)) => ⟨H (p.1,p.2.val),Set.mem_univ _⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (H.map_zero_left x.val)
        map_one_left := fun x => Subtype.ext (H.map_one_left x.val) }
      snd := {
        toFun := fun p : unitInterval × faces => ⟨H (p.1,p.2.val),h p.1 p.2⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (H.map_zero_left x.val)
        map_one_left := fun x => Subtype.ext (H.map_one_left x.val) }
      w := by ext; rfl }
  rw [← universal_push f hf,← universal_push g hg,congr_homologyMap G coeff 4]

end
end OMA.FermatFourfold.Pham.LocalChamber
