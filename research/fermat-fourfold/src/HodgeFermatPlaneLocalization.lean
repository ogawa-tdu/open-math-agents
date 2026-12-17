import HodgeCellularRelative
import HodgeFermatPlaneClasses

/-! Localization of the official rational four-cycles at a plane. The relative
map is defined on all four-classes of the cubic. The scalar normalization
criterion isolates precisely what the local-to-global comparison must prove. -/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreSkeleton

noncomputable section

variable {E : Type*} [TopologicalSpace E] {X Y A B : Set E}

/-- Inclusion of pairs in the supported rational relative chain model. -/
def includeRelativeFour (hA : A ⊆ X) (hB : B ⊆ Y) (hXY : X ⊆ Y) (hAB : A ⊆ B) :
    RelH4 hA →ₗ[ℚ] RelH4 hB :=
  (LinearMap.range (relBoundaryMap hA)).mapQ _
    (Submodule.inclusion (show relCycles X A ≤ relCycles Y B from fun c hc =>
      ⟨fun s hs t => hXY (hc.1 s hs t), fun s hs t => hAB (hc.2 s hs t)⟩)) (by
      rintro c ⟨⟨b,a⟩, rfl⟩
      exact ⟨(⟨b.val, fun s hs t => hXY (b.property s hs t)⟩,
        ⟨a.val, fun s hs t => hAB (a.property s hs t)⟩), rfl⟩)

theorem includeRelativeFour_toRel (hA : A ⊆ X) (hB : B ⊆ Y) (hXY : X ⊆ Y)
    (hAB : A ⊆ B) (c : FourHomology X) :
    includeRelativeFour hA hB hXY hAB (toRel hA c) = toRel hB (includeFourHomology hXY c) := by
  obtain ⟨z, rfl⟩ := (fourBoundaries X).mkQ_surjective c
  rfl

/-- Localize at `Q`, before choosing a dual class of the normal bundle. -/
abbrev PlaneData.localize (Q : PlaneData) :=
  toRel (Set.sdiff_subset : cubic \ Q.carrier ⊆ cubic)

theorem PlaneData.localize_eq_zero_iff (Q : PlaneData) (z : fourCycles cubic) :
    Q.localize (fourCycleClass cubic z) = 0 ↔
      z.val ∈ supportedRepresentatives cubic (cubic \ Q.carrier) := by
  rw [mem_supportedRepresentatives_iff_class_in_range Set.sdiff_subset,
    range_inclusion_eq_ker]
  rfl

/-- Every class carried by a set disjoint from `Q` is killed, in any degree-four
representative on the official chain complex. -/
theorem PlaneData.localize_disjoint (Q : PlaneData) {S : Set (HSpace 5)}
    (hS : S ⊆ cubic) (h : Disjoint S Q.carrier) (x : FourHomology S) :
    Q.localize (includeFourHomology hS x) = 0 := by
  change includeFourHomology hS x ∈ LinearMap.ker (toRel _)
  rw [← range_inclusion_eq_ker]
  refine ⟨includeFourHomology (show S ⊆ cubic \ Q.carrier from
    fun _ hs => ⟨hS hs, Set.disjoint_left.mp h hs⟩) x, ?_⟩
  obtain ⟨z, rfl⟩ := (fourBoundaries S).mkQ_surjective x
  rfl

theorem PlaneData.localize_disjoint_plane (Q P : PlaneData) (h : Disjoint P.carrier Q.carrier) :
    Q.localize P.cubicClass = 0 :=
  Q.localize_disjoint P.carrier_subset_cubic h _

/-- A single intersection point permits localization first on the punctured
source plane. This is the actual map of pairs on the normalized plane class. -/
theorem PlaneData.localize_singleton (Q P : PlaneData) {p : HSpace 5}
    (h : P.carrier ∩ Q.carrier = {p}) :
    let incl : P.carrier \ {p} ⊆ cubic \ Q.carrier := fun x hx =>
      ⟨P.carrier_subset_cubic hx.1, fun hQ => hx.2 (h ▸ (show x ∈ P.carrier ∩ Q.carrier from ⟨hx.1,hQ⟩))⟩
    includeRelativeFour Set.sdiff_subset Set.sdiff_subset P.carrier_subset_cubic incl
      (toRel Set.sdiff_subset (fourCycleClass _ P.planeCycle)) = Q.localize P.cubicClass := by
  exact includeRelativeFour_toRel _ _ _ _ _

/-- A nonzero localized class admits a rational normalization. Conversely, a
normalized functional vanishing on the complement certifies this nonvanishing. -/
theorem PlaneData.exists_normalized_iff (Q : PlaneData) (x : FourHomology cubic) :
    (∃ I : FourHomology cubic →ₗ[ℚ] ℚ, I x = 1 ∧
      ∀ y : FourHomology (cubic \ Q.carrier), I (includeFourHomology Set.sdiff_subset y) = 0) ↔
    Q.localize x ≠ 0 := by
  constructor
  · rintro ⟨I, hx, hI⟩ hz
    have hm : x ∈ LinearMap.ker Q.localize := hz
    rw [PlaneData.localize, ← range_inclusion_eq_ker] at hm
    obtain ⟨y, rfl⟩ := hm
    exact one_ne_zero (hx.symm.trans (hI y))
  · intro hx
    let v := Q.localize x
    let line := LinearMap.toSpanSingleton ℚ _ v
    have hinj : Function.Injective line := by
      apply (injective_iff_map_eq_zero line).mpr
      intro t ht
      change t • v = 0 at ht
      exact (smul_eq_zero.mp ht).resolve_right hx
    refine ⟨line.leftInverse.comp Q.localize, ?_, ?_⟩
    · change line.leftInverse v = 1
      simpa [line] using (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) (1 : ℚ))
    · intro y
      have hz : includeFourHomology (Set.sdiff_subset : cubic \ Q.carrier ⊆ cubic) y ∈
          LinearMap.ker Q.localize := by
        rw [PlaneData.localize, ← range_inclusion_eq_ker]
        exact ⟨y,rfl⟩
      change line.leftInverse (Q.localize _) = 0
      rw [show Q.localize _ = 0 from hz, map_zero]

end

end OMA.FermatFourfold
