import HodgeFermatPhamLocalEvaluationChart
import HodgeFermatPhamLocalEvaluationProjectedCap
import HodgeFermatPhamPositiveRadial
import HodgeFermatPhamLocalDegreeChamber

/-! The normal projection of the upper projective Pham cap has the same
relative class as its straight, signed barycentric star in `ℂ²`. -/
namespace OMA.FermatFourfold.Pham.LocalEvaluation
open AlgebraicTopology CategoryTheory OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open OMA.SegreSkeleton OMA.SegreGeometry OMA.SingularComparison StandardPlane
noncomputable section

private abbrev R4 := Fin 4 → ℝ
private abbrev origin := (Set.subset_univ ({0}ᶜ : Set R4))

private theorem pack_continuous : Continuous packAxes := by
  apply continuous_pi
  intro i
  have mk (a b : ℝ) : (⟨a,b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I :=
    (Complex.re_add_im (⟨a,b⟩ : ℂ)).symm
  fin_cases i <;> dsimp [packAxes] <;> simp_rw [mk] <;> fun_prop

private theorem pack_ne {x : R4} (hx : x ≠ 0) : packAxes x ≠ 0 := by
  intro h
  have a := congrArg Complex.re (congrFun h 0)
  have b := congrArg Complex.im (congrFun h 0)
  have c := congrArg Complex.re (congrFun h 1)
  have d := congrArg Complex.im (congrFun h 1)
  apply hx
  funext i
  fin_cases i <;> first | exact a | exact b | exact c | exact d

/-- Coordinate order is `(Re z₁, Im z₁, Re z₂, Im z₂)`. -/
def packPair : LocalChains.pair origin ⟶ slicePair :=
  TopPair.ofHom (TopCat.ofHom (Y := TopCat.of Slice)
      ⟨fun x : (Set.univ : Set R4) => packAxes x.val,pack_continuous.comp continuous_subtype_val⟩)
    (TopCat.ofHom (Y := TopCat.of ({0}ᶜ : Set Slice))
      ⟨fun x : ({0}ᶜ : Set R4) => ⟨packAxes x.val,pack_ne x.property⟩,
        (pack_continuous.comp continuous_subtype_val).subtype_mk _⟩) (by rfl)

private theorem origin_off_rim : (0 : R4) ∉ LocalChamber.rim := by
  simp [LocalChamber.rim]

def packedStar : H.obj slicePair :=
  H.map packPair (LocalChains.ofCycle origin (LocalChamber.starAt 0 origin_off_rim))

private abbrev fullMap := packPair ≫ chartEndMap ≫ chartPair

private theorem projected_chain_eq :
    moveChain normalProjection 4 upperChain =
      moveChain (TopPair.Hom.fst fullMap).hom 4 LocalChamber.starChain := by
  change moveChain normalProjection 4
    (∑ s ∈ LocalChamber.upper, Finsupp.single (normalizedChamber s) ((-1 : ℚ)^s.card)) =
    moveChain _ 4
    (∑ s ∈ LocalChamber.upper, Finsupp.single (LocalChamber.simplex s) ((-1 : ℚ)^s.card))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hu := upperChamber_in_domain s (Finset.mem_filter.mp hs).2
  let g : C((Set.univ : Set R4),projectorPlane) := (TopPair.Hom.fst fullMap).hom
  change _ = moveChain g 4 (Finsupp.single (LocalChamber.simplex s) ((-1 : ℚ)^s.card))
  rw [moveChain_single_on _ _ hu,moveChain_single_on g (LocalChamber.simplex s) (fun _ => Set.mem_univ _)]
  apply congrArg (fun σ : Simplex 4 (HSpace 2) => Finsupp.single σ ((-1 : ℚ)^s.card))
  ext t : 1
  change (normalProjection ⟨normalizedChamber s t, hu t⟩).val =
    (affineVertex (chartDeformation 1 (packAxes (LocalChamber.simplex s t)))).val
  rw [positiveNormalProjection_rep s t _ rfl,LocalChamber.simplex_eq_paired]
  change projPt _ = projPt (Fin.cons 1 (chartDeformation 1 (pairedBary s t)))
  apply congrArg (projPt (n := 2))
  funext i
  fin_cases i
  · rfl
  · exact (chart_end s t 0).symm
  · exact (chart_end s t 1).symm

theorem project_upper_eq_packedStar : H.map project upperNormalClass = H.map chartPair packedStar := by
  have he := LocalChains.ofCycle_maps_eq
    (Set.sdiff_subset : projectionDomain \ standard.carrier ⊆ projectionDomain) origin
    (Set.sdiff_subset : PlaneLocalClass.punctured ⊆ projectorPlane)
    project fullMap upperRelativeCycle (LocalChamber.starAt 0 origin_off_rim) projected_chain_eq
  apply he.trans
  have hm : H.map fullMap = H.map packPair ≫ H.map chartPair := by
    rw [show fullMap = packPair ≫ chartEndMap ≫ chartPair from rfl,Functor.map_comp,Functor.map_comp,
      chartEndMap_homology,Category.id_comp]
  exact ConcreteCategory.congr_hom hm _

theorem ds_first_intersection_iff_packedStar :
    (yangYuPlane 0).intersectionFunctional (dsOrderedClass false) = 1 ↔
      packedStar = complexSliceGenerator := by
  rw [ds_first_intersection_iff_upper,project_upper_eq_packedStar,← chartPair_generator]
  exact ⟨fun e => (ModuleCat.mono_iff_injective (H.map chartPair)).mp inferInstance e,congrArg _⟩

end
end OMA.FermatFourfold.Pham.LocalEvaluation
