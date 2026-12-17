import HodgeFermatLinePurity
import HodgeFermatPlaneThom
import Hatcher.Singular.TripleChains

/-! # Fifth relative homology after deleting the Fermat line

Separate the affine line from its point at infinity. In the cubic charts the
normal spaces have complex dimensions three and four. Excision in the charts
and the exact sequence of the triple give the vanishing on the actual cubic.
-/

namespace OMA.FermatFourfold.CubicLinePurity

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface
open StandardPlaneNormal CategoryTheory CategoryTheory.Limits AlgebraicTopology Hatcher.Relative Set

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
private abbrev H (M : C) (n : ℕ) := homologyFunctor M n

private def awayLine : Set cubic := {x | x.val ∉ removedLine}
private def awayPoint : Set cubic := {lastCubicPoint}ᶜ

private theorem projective_closed {U : Submodule ℂ Six} (hU : IsClosed (U : Set Six)) :
    IsClosed {x : cubic | x.val ∈ projectivized U} := by
  have hset : {x : cubic | x.val ∈ projectivized U} =
      ⋂ j : Fin 6, (fun x : cubic => fun i : Fin 6 => x.val (i,j)) ⁻¹' (U : Set Six) := by
    ext x
    obtain ⟨w,hw,he,hc⟩ := x.property
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, ← he]
    rw [projPt_mem_projectivized_iff hw]
    let d := ∑ i, w i * star (w i)
    have hcol (j : Fin 6) : (fun i : Fin 6 => projPt w (i,j)) = (star (w j)/d) • w := by
      funext i
      change w i * star (w j) / d = star (w j)/d * w i
      ring
    simp_rw [hcol]
    constructor
    · intro h j; exact U.smul_mem _ h
    · intro h
      obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hn : star (w j)/d ≠ 0 := div_ne_zero (by simpa using hj) (projPt_den_ne_zero hw)
      have h' := U.smul_mem (star (w j)/d)⁻¹ (h j)
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using h'
  rw [hset]
  apply isClosed_iInter
  intro j
  exact hU.preimage (continuous_pi fun i => (continuous_apply (i,j)).comp continuous_subtype_val)

private theorem awayLine_open : IsOpen awayLine := by
  have h₁ : IsClosed {v : Six | pairs v = 0} :=
    isClosed_eq pairs.toContinuousLinearMap.continuous continuous_const
  have h₂ : IsClosed {v : Six | v 0 = 0} := isClosed_eq (continuous_apply _) continuous_const
  have h : IsClosed {x : cubic | x.val ∈ removedLine} :=
    projective_closed (U := LinearMap.ker pairs ⊓ LinearMap.ker (LinearMap.proj 0)) (h₁.inter h₂)
  exact h.isOpen_compl

private theorem awayPoint_open : IsOpen awayPoint := isClosed_singleton.isOpen_compl

private theorem awayLine_subset : awayLine ⊆ awayPoint := by
  intro x h he
  change x = lastCubicPoint at he
  exact h (he ▸ last_mem_removedLine)

private theorem point_group (M : C) (j : ℕ) (hj : j ≠ 7) :
    IsZero ((H M (j+1)).obj (TopPair.ofSubset (X := TopCat.of cubic) awayPoint)) := by
  let V := Fin 4 → ℂ
  let D : Set V := {0}ᶜ
  have hc : awayPointᶜ ⊆ chartDomain thirdPair := by
    intro x hx
    have e : x = lastCubicPoint := by simpa [awayPoint] using hx
    exact e ▸ last_mem_pointDomain
  have hv : Dᶜ ⊆ sliceTarget := by
    intro y hy
    have e : y = 0 := by simpa [D] using hy
    exact e ▸ zero_mem_sliceTarget
  have e := LinePurity.chartHomologyIsoWith M awayPoint_open (chartDomain_open thirdPair) hc
    (show IsOpen D from isClosed_singleton.isOpen_compl) sliceTarget_open hv pointChart
    (fun z => (pointChart_eq_iff z).not) (j+1)
  exact (LinePurity.punctured_isZeroWith M 4 7 j rfl hj).of_iso e

private def lineWindow : Set awayPoint := (Subtype.val : awayPoint → cubic) ⁻¹' chartDomain secondPair

private def lineWindowEquiv : lineWindow ≃ₜ chartDomain secondPair where
  toFun z := ⟨z.1.1,z.2⟩
  invFun z := ⟨⟨z.1,lineDomain_ne_last z.2⟩,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem line_group (M : C) (j : ℕ) (hj : j ≠ 5) :
    IsZero ((H M (j+1)).obj (TopPair.ofSubsets (X := TopCat.of cubic) awayLine_subset)) := by
  let A : Set awayPoint := (Subtype.val : awayPoint → cubic) ⁻¹' awayLine
  let D := LinePurity.offSection ℂ 3
  have hc : Aᶜ ⊆ lineWindow := by
    intro x hx
    exact lineDomain_of_line (Classical.not_not.mp hx) x.2
  have hv : Dᶜ ⊆ lineTarget := by
    rintro ⟨t,v⟩ hv
    have e : v = 0 := Classical.not_not.mp hv
    exact e ▸ lineTarget_zeroSection t
  have e := LinePurity.chartHomologyIsoWith M (awayLine_open.preimage continuous_subtype_val)
    ((chartDomain_open secondPair).preimage continuous_subtype_val) hc
    (show IsOpen D from isClosed_singleton.isOpen_compl.preimage continuous_snd)
    lineTarget_open hv (lineWindowEquiv.trans lineChart)
    (fun z => (lineChart_mem_iff (lineWindowEquiv z)).not) (j+1)
  exact (LinePurity.flatHomology_isZeroWith ℂ 3 M 5 j rfl hj).of_iso
    ((H M (j+1)).mapIso (LinePurity.ambientPairIso awayLine_subset) ≪≫ e)

private def stratification : TopTriple where
  X := TopCat.of cubic
  A := TopCat.of awayPoint
  B := TopCat.of awayLine
  mapBA := TopCat.ofHom (ContinuousMap.inclusion awayLine_subset)
  mapAX := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  isEmbedding_mapBA := Topology.IsEmbedding.inclusion awayLine_subset
  isEmbedding_mapAX := Topology.IsEmbedding.subtypeVal

private theorem whole_group (M : C) (j : ℕ) (h₅ : j ≠ 5) (h₇ : j ≠ 7) :
    IsZero ((H M (j+1)).obj (TopPair.ofSubset (X := TopCat.of cubic) awayLine)) := by
  let S := tripleSequence stratification M (j+1) j rfl
  have h := tripleSequence_exact stratification M (j+1) j rfl
  have hp : IsZero (S.obj 2) := point_group M j h₇
  have hl : IsZero (S.obj 0) := line_group M j h₅
  have hep : Epi (S.map' 0 1) := (h.exact 0).epi_f (hp.eq_of_tgt _ _)
  exact @IsZero.of_epi _ _ _ _ _ (S.map' 0 1) hep hl

/-- Relative homology of the cubic away from the line vanishes
in every positive degree except possibly six and eight. -/
theorem removedLine_vanishingWith (M : C) (j : ℕ) (h₅ : j ≠ 5) (h₇ : j ≠ 7) :
    IsZero ((homologyFunctor M (j+1)).obj
      (TopPair.ofSubsets (X := TopCat.of (HSpace 5))
        (Set.sdiff_subset : cubic \ removedLine ⊆ cubic))) := by
  let h : cubic \ removedLine ⊆ cubic := Set.sdiff_subset
  have hs : (Subtype.val : cubic → HSpace 5) ⁻¹' (cubic \ removedLine) = awayLine := by
    ext x
    exact and_iff_right x.2
  have hzero : IsZero ((H M (j+1)).obj (TopPair.ofSubset (X := TopCat.of cubic)
      ((Subtype.val : cubic → HSpace 5) ⁻¹' (cubic \ removedLine)))) := by
    rw [hs]
    exact whole_group M j h₅ h₇
  exact hzero.of_iso ((H M (j+1)).mapIso (LinePurity.ambientPairIso h))

theorem removedLine_vanishing (j : ℕ) (h₅ : j ≠ 5) (h₇ : j ≠ 7) :
    IsZero ((homologyFunctor (ModuleCat.of ℚ ℚ) (j+1)).obj
      (TopPair.ofSubsets (X := TopCat.of (HSpace 5))
        (Set.sdiff_subset : cubic \ removedLine ⊆ cubic))) :=
  removedLine_vanishingWith (ModuleCat.of ℚ ℚ) j h₅ h₇

theorem removedLine_degreeFour :
    IsZero ((homologyFunctor (ModuleCat.of ℚ ℚ) 4).obj (TopPair.ofSubsets
      (X := TopCat.of (HSpace 5)) (Set.sdiff_subset : cubic \ removedLine ⊆ cubic))) :=
  removedLine_vanishing 3 (by decide) (by decide)

theorem removedLine_degreeFive :
    IsZero ((homologyFunctor (ModuleCat.of ℚ ℚ) 5).obj (TopPair.ofSubsets
      (X := TopCat.of (HSpace 5)) (Set.sdiff_subset : cubic \ removedLine ⊆ cubic))) :=
  removedLine_vanishing 4 (by decide) (by decide)

end
end OMA.FermatFourfold.CubicLinePurity
