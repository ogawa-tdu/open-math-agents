import HodgeFermatPhamLocalDegreeChamber
import HodgeFermatPhamLocalEvaluationChains
import HodgeFermatPhamSimplexCenter

/-! Localization of the oriented cross-polytope chain at its center. -/
namespace OMA.FermatFourfold.Pham.LocalChamber
open AlgebraicTopology CategoryTheory Hatcher.Relative OMA.SegreSkeleton
open OMA.SingularComparison OMA.HodgeFourCycles IntersectionComparison
noncomputable section

abbrev V := Fin 4 → ℝ
private abbrev hR := Set.subset_univ rim
private abbrev hP (p : V) := Set.subset_univ ({p}ᶜ : Set V)

private theorem path_off_rim (t : unitInterval) : t.val • calibrationPoint ∉ rim := by
  intro h
  change (∑ i : Fin 4, |t.val * (1/5 : ℝ)|) = 1 at h
  have hp : 0 ≤ t.val * (1/5 : ℝ) := mul_nonneg t.property.1 (by norm_num)
  simp only [abs_of_nonneg hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith [t.property.2]

theorem center_off_rim : (0 : V) ∉ rim := by simpa using path_off_rim 0
theorem regular_off_rim : calibrationPoint ∉ rim := by simpa using path_off_rim 1

private theorem rim_subset {p : V} (hp : p ∉ rim) : rim ⊆ ({p}ᶜ : Set V) :=
  fun _ hx he => hp (he ▸ hx)

private def localizeAt (p : V) (hp : p ∉ rim) : LocalChains.pair hR ⟶ LocalChains.pair (hP p) :=
  pairInclusion hR (hP p) (Set.Subset.rfl) (rim_subset hp)

def translateCalibration : LocalChains.pair (hP calibrationPoint) ⟶ LocalChains.pair (hP 0) :=
  TopPair.ofHom
    (TopCat.ofHom (Y := TopCat.of (Set.univ : Set V)) ⟨fun x : (Set.univ : Set V) =>
      ⟨x.val - calibrationPoint,Set.mem_univ _⟩, (continuous_subtype_val.sub continuous_const).subtype_mk _⟩)
    (TopCat.ofHom (Y := TopCat.of ({0}ᶜ : Set V)) ⟨fun x : ({calibrationPoint}ᶜ : Set V) =>
      ⟨x.val - calibrationPoint, fun he => x.property (sub_eq_zero.mp he)⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩)
    (by ext; rfl)

private theorem translation_ne (t : unitInterval) (x : rim) :
    x.val - t.val • calibrationPoint ≠ 0 :=
  fun he => path_off_rim t (sub_eq_zero.mp he ▸ x.property)

private def slide : TopPair.Homotopy (localizeAt 0 center_off_rim)
    (localizeAt calibrationPoint regular_off_rim ≫ translateCalibration) where
  fst := {
    toFun := fun a : unitInterval × (Set.univ : Set V) =>
      ⟨a.2.val - a.1.val • calibrationPoint,Set.mem_univ _⟩
    continuous_toFun := ((continuous_subtype_val.comp continuous_snd).sub
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by change x.val - (0 : ℝ) • _ = x.val; simp)
    map_one_left := fun x => Subtype.ext (by change x.val - (1 : ℝ) • _ = x.val - calibrationPoint; simp) }
  snd := {
    toFun := fun a : unitInterval × rim => ⟨a.2.val - a.1.val • calibrationPoint,translation_ne a.1 a.2⟩
    continuous_toFun := ((continuous_subtype_val.comp continuous_snd).sub
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by change x.val - (0 : ℝ) • _ = x.val; simp)
    map_one_left := fun x => Subtype.ext (by change x.val - (1 : ℝ) • _ = x.val - calibrationPoint; simp) }
  w := by ext; rfl

private def rimCycle : relCycles Set.univ rim :=
  ⟨starChain, fun _ _ _ => Set.mem_univ _, boundary_starChain_supported⟩

/-- After transporting the puncture from the barycenter to the origin, the
whole star at the origin equals the single positively ordered affine simplex. -/
theorem star_class_at_center :
    LocalChains.ofCycle (hP 0) (starAt 0 center_off_rim) =
    LocalChains.HF.map translateCalibration (LocalChains.ofCycle (hP calibrationPoint) calibrationSimplex) := by
  have hz := LocalChains.ofCycle_inclusion hR (hP 0) Set.Subset.rfl (rim_subset center_off_rim)
    rimCycle (starAt 0 center_off_rim) rfl
  have hp := LocalChains.ofCycle_inclusion hR (hP calibrationPoint) Set.Subset.rfl (rim_subset regular_off_rim)
    rimCycle (starAt calibrationPoint regular_off_rim) rfl
  have hc := LocalChains.ofCycle_eq_of_difference_away (hP calibrationPoint)
    (starAt calibrationPoint regular_off_rim) calibrationSimplex calibration_difference
  rw [← hz,← hc,← hp]
  change LocalChains.HF.map (localizeAt 0 center_off_rim) _ =
    LocalChains.HF.map translateCalibration (LocalChains.HF.map (localizeAt calibrationPoint regular_off_rim) _)
  rw [congr_homologyMap slide coeff 4, Functor.map_comp]
  rfl

private theorem calibration_interior : Interior calibrationParameter := by
  intro i
  change (0 : ℝ) < 1/5
  norm_num

def centeredCycle : relCycles Set.univ ({0}ᶜ : Set V) :=
  centeredAt calibrationParameter calibration_interior

theorem centeredCycle_val : centeredCycle.val = OMA.SegreProducts.unitChain centeredSimplex := rfl

/-- The origin's oriented star is exactly the ordinary centered identity
simplex in real coordinates, with coefficient one. -/
theorem star_class_at_centered_simplex :
    LocalChains.ofCycle (hP 0) (starAt 0 center_off_rim) =
      LocalChains.ofCycle (hP 0) centeredCycle := by
  rw [star_class_at_center]
  have he : LocalChains.HF.map translateCalibration (LocalChains.ofCycle (hP calibrationPoint) calibrationSimplex) =
      LocalChains.HF.map cyclicMap (LocalChains.ofCycle (hP 0) centeredCycle) := by
    apply LocalChains.ofCycle_maps_eq
    let f : C((Set.univ : Set V),(Set.univ : Set V)) := ⟨fun x => ⟨x.val-calibrationPoint,Set.mem_univ _⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
    let g : C((Set.univ : Set V),(Set.univ : Set V)) := (TopPair.Hom.fst cyclicMap).hom
    change moveChain f 4 (Finsupp.single (simplex ∅) 1) = moveChain g 4 (Finsupp.single centeredSimplex 1)
    rw [moveChain_single_on f (simplex ∅) (fun _ => Set.mem_univ _),
      moveChain_single_on g centeredSimplex (fun _ => Set.mem_univ _)]
    congr 1
    ext t : 1
    change simplex ∅ t - calibrationPoint = cyclic (centeredSimplex t)
    rw [centered_paired,simplex_eq_paired]
    rfl
  exact he.trans (ConcreteCategory.congr_hom (cyclic_homology coeff 4) _)

end
end OMA.FermatFourfold.Pham.LocalChamber
