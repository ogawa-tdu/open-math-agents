import HodgeFermatLinePurity
import HodgeCellularSingular
import Hatcher.Singular.TripleChains
import Hatcher.Singular.RelativeIsomorphism

/-! # The relative homology shift for one real normal coordinate -/

namespace OMA.FermatFourfold.FlagThom

open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SingularComparison
open scoped unitInterval ContinuousMap

noncomputable section

variable {Y : Type} [TopologicalSpace Y] (A : Set Y)

abbrev rel (n : ℕ) := Hatcher.Relative.homologyFunctor coeff n

def realOff : Set (Y × ℝ) := {p | p.1 ∈ A ∨ p.2 ≠ 0}
def lower : Set (Y × ℝ) := {p | p.1 ∈ A ∨ p.2 < 0}
omit [TopologicalSpace Y] in
theorem lower_le : lower A ⊆ realOff A := fun _ h => h.imp_right LT.lt.ne

theorem realOff_open (ha : IsOpen A) : IsOpen (realOff A) :=
  (ha.preimage continuous_fst).union (isClosed_singleton.isOpen_compl.preimage continuous_snd)

theorem lower_open (ha : IsOpen A) : IsOpen (lower A) :=
  (ha.preimage continuous_fst).union (isOpen_lt continuous_snd continuous_const)

private def filtration : TopTriple :=
  ⟨TopCat.of (Y × ℝ), TopCat.of (realOff A), TopCat.of (lower A),
    TopCat.ofHom (ContinuousMap.inclusion (lower_le A)), TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,
    Topology.IsEmbedding.inclusion (lower_le A), Topology.IsEmbedding.subtypeVal⟩

private def slide (s : I) (p : Y × ℝ) : Y × ℝ := (p.1, (1-s.val)*(-1)+s.val*p.2)

private theorem slide_cont : Continuous (fun q : I × (Y × ℝ) => slide q.1 q.2) := by
  unfold slide
  fun_prop

omit [TopologicalSpace Y] in
private theorem slide_mem (s : I) (p : lower A) : slide s p.val ∈ lower A := by
  rcases p.property with h | h
  · exact Or.inl h
  · right
    change (1 - s.val)*(-1)+s.val*p.val.2 < 0
    by_cases hs : s.val = 0
    · simp [hs]
    have hneg := mul_neg_of_pos_of_neg (lt_of_le_of_ne s.property.1 (Ne.symm hs)) h
    linarith [s.property.2]

private def lowerEquiv : lower A ≃ₕ (Y × ℝ) where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := ⟨fun p => ⟨(p.1,-1),Or.inr (by norm_num)⟩, (continuous_fst.prodMk continuous_const).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun q => ⟨slide q.1 q.2.val,slide_mem A q.1 q.2⟩
    continuous_toFun := (slide_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left p := Subtype.ext (by ext <;> simp [slide])
    map_one_left p := Subtype.ext (by ext <;> simp [slide]) }⟩
  right_inv := ⟨{
    toFun := fun q => slide q.1 q.2
    continuous_toFun := slide_cont
    map_zero_left p := by ext <;> simp [slide]
    map_one_left p := by ext <;> simp [slide] }⟩

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Limits.HasCoproducts.{0} C]

private theorem lower_relative_zero (M : C) (n : ℕ) : IsZero ((homologyFunctor M n).obj (TopTriple.pairXB.obj (filtration A))) := by
  let D := TopPair.diag.obj (TopCat.of (lower A))
  let P := singularPairFunctor.obj D
  have : IsIso D.map := by change IsIso (𝟙 _); infer_instance
  have : IsIso P.hom := by change IsIso (TopCat.toSSet.map D.map); infer_instance
  have hz : IsZero ((homologyFunctor M n).obj D) := ((P.chainComplex M).acyclic_of_isZero (P.isZero_chainComplex M) n).isZero_homology
  let f : D ⟶ TopTriple.pairXB.obj (filtration A) :=
    TopPair.ofHom (TopCat.ofHom (lowerEquiv A).toFun) (𝟙 _) (by ext; rfl)
  have hf : IsIso ((homologyFunctor M n).map f) := by
    apply homologyMap_isIso_of_components
    · intro j
      change IsIso (((AlgebraicTopology.singularHomologyFunctor C j).obj M).map (𝟙 _))
      infer_instance
    · intro j
      exact (Hatcher.Singular.homologyIsoOfHomotopyEquiv (lowerEquiv A) M j).isIso_hom
  exact hz.of_iso (@asIso _ _ _ _ _ hf).symm

def realConnectingIsoWith (M : C) (n : ℕ) : (homologyFunctor M (n+1)).obj (TopPair.ofSubset (X := TopCat.of (Y × ℝ)) (realOff A)) ≅
    (homologyFunctor M n).obj (TopPair.ofSubsets (X := TopCat.of (Y × ℝ)) (lower_le A)) := by
  let T := filtration A
  let hS := tripleChainComplexShortComplex_shortExact T M
  let d := tripleConnecting T M (n+1) n rfl
  haveI : Mono d := hS.mono_δ (n+1) n (by simp) (lower_relative_zero A M (n+1))
  haveI : Epi d := hS.epi_δ (n+1) n (by simp) (lower_relative_zero A M n)
  have hd : IsIso d := isIso_of_mono_of_epi d
  exact @asIso _ _ _ _ d hd

theorem realShift_zeroWith (M : C) : IsZero ((homologyFunctor M 0).obj (TopPair.ofSubset (X := TopCat.of (Y × ℝ)) (realOff A))) := by
  let T := filtration A
  let S := tripleChainComplexShortComplex T M
  have : Epi S.g := (tripleChainComplexShortComplex_shortExact T M).epi_g
  let g := HomologicalComplex.homologyMap S.g 0
  have h : Epi g := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
  exact @IsZero.of_epi _ _ _ _ _ g h (lower_relative_zero A M 0)

abbrev realConnectingIso (n : ℕ) := realConnectingIsoWith A coeff n

theorem realShift_zero : IsZero ((rel 0).obj (TopPair.ofSubset (X := TopCat.of (Y × ℝ)) (realOff A))) :=
  realShift_zeroWith A coeff

end
end OMA.FermatFourfold.FlagThom
