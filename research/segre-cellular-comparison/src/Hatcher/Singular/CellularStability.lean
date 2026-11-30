/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
Adapted for Lean 4.33.1. A generator of each sphere is chosen from its
integral homology isomorphism; the same choice orients every cell of that dimension.
-/
import Hatcher.Singular.CellularPairBasis

noncomputable section

namespace Hatcher.ClassicalCW

open CategoryTheory CategoryTheory.Limits _root_.Topology

universe u

/-- Hatcher Lemma 2.34(c), one-stage form, for the actual skeleton inclusion.
The ordinary degree-zero window and the empty initial stage are included. -/
theorem skeletonStepHomologyStability
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (p k : ℕ) :
    let P : TopPair.{u} := skeletalStagePair C p
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of.{u} (ULift.{u} ℤ)
    let H : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
      (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} k).obj R
    let i := H.map P.map
    (k ≠ p → Function.Surjective i) ∧
    (k + 1 ≠ p → Function.Injective i) ∧
    (k ≠ p → k + 1 ≠ p → IsIso i) := by
  let P : TopPair.{u} := skeletalStagePair C p
  let R : AddCommGrpCat.{u} := AddCommGrpCat.of.{u} (ULift.{u} ℤ)
  let H : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
    (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} k).obj R
  let i : H.obj P.snd ⟶ H.obj P.fst := H.map P.map
  change (k ≠ p → Function.Surjective i) ∧
    (k + 1 ≠ p → Function.Injective i) ∧
    (k ≠ p → k + 1 ≠ p → IsIso i)
  let Q : SSetPair.{u} := Hatcher.Relative.singularPairFunctor.obj P
  let δ : (Hatcher.Relative.homologyFunctor R (k + 1)).obj P ⟶ H.obj P.snd :=
    Hatcher.Relative.pairConnecting P R (k + 1) k rfl
  let π : H.obj P.fst ⟶ (Hatcher.Relative.homologyFunctor R k).obj P :=
    Q.homologyπ R k
  let L : ComposableArrows AddCommGrpCat.{u} 5 :=
    Hatcher.Relative.pairSequence P R (k + 1) k rfl
  have hL : L.Exact := Hatcher.Relative.pairSequence_exact P R (k + 1) k rfl
  have hiL : L.map' 3 4 = i := by
    rfl
  have hrel (q : ℕ) (hq : q ≠ p) :
      IsZero ((Hatcher.Relative.homologyFunctor R q).obj P) :=
    (skeletonRelativeHomology C p).1 q hq
  have hmono (hk : k + 1 ≠ p) : Mono i := by
    have hδ : δ = 0 := (hrel (k + 1) hk).eq_zero_of_src δ
    have hδL : L.map' 2 3 = 0 := by
      change δ = 0
      exact hδ
    have hm : Mono (L.map' 3 4) := (hL.exact 2 (by decide)).mono_g hδL
    rw [hiL] at hm
    exact hm
  have hepi (hk : k ≠ p) : Epi i := by
    have hπ : π = 0 := (hrel k hk).eq_zero_of_tgt π
    have hπL : L.map' 4 5 = 0 := by
      change π = 0
      exact hπ
    have he : Epi (L.map' 3 4) := (hL.exact 3 (by decide)).epi_f hπL
    rw [hiL] at he
    exact he
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    exact (AddCommGrpCat.epi_iff_surjective i).mp (hepi hk)
  · intro hk
    exact (AddCommGrpCat.mono_iff_injective i).mp (hmono hk)
  · intro hk hk'
    letI : Mono i := hmono hk'
    letI : Epi i := hepi hk
    exact isIso_of_mono_of_epi i

end Hatcher.ClassicalCW

end

noncomputable section

namespace Hatcher.ClassicalCW

open AlgebraicTopology CategoryTheory CategoryTheory.Limits _root_.Topology

universe u

private abbrev skeletonVanishingCoefficient : AddCommGrpCat.{u} :=
  AddCommGrpCat.of.{u} (ULift.{u} ℤ)

private abbrev skeletonVanishingHomology (k : ℕ) : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor AddCommGrpCat.{u} k).obj skeletonVanishingCoefficient.{u}

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  (C : Set X) [CWComplex C]

private abbrev skeletonVanishingTop (n : ℕ) : TopCat.{u} :=
  TopCat.of ↑(CWComplex.skeleton C (n : ℕ∞) : Set X)

private theorem skeletonVanishing_standard_strict (n : ℕ) :
    (CWComplex.skeleton C (n : ℕ∞) : Set X) =
      (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
  change (RelCWComplex.skeletonLT C ((n : ℕ∞) + 1) : Set X) =
    (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)
  exact congrArg (fun p : ℕ∞ ↦ (RelCWComplex.skeletonLT C p : Set X))
    (by simp only [Nat.cast_add, Nat.cast_one])

private noncomputable def skeletonVanishingStepSourceIso (n : ℕ) :
    skeletonVanishingTop C n ≅ (skeletalStagePair C (n + 1)).snd :=
  TopCat.isoOfHomeo (Homeomorph.setCongr (skeletonVanishing_standard_strict C n))

/- The pinned skeleton constructor requires T2Space X even in its carrier
statements, so this helper retains that genuinely used instance. -/
private noncomputable def skeletonVanishingStepTargetIso (n : ℕ) :
    (skeletalStagePair C (n + 1)).fst ≅ skeletonVanishingTop C (n + 1) := by
  have hcast : (((n + 1 : ℕ) : ℕ∞) + 1) = (((n + 1) + 1 : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add, Nat.cast_one]
  have h : (RelCWComplex.skeletonLT C (((n + 1 : ℕ) : ℕ∞) + 1) : Set X) =
      (CWComplex.skeleton C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
    (congrArg (fun p : ℕ∞ ↦ (RelCWComplex.skeletonLT C p : Set X)) hcast).trans
      (skeletonVanishing_standard_strict C (n + 1)).symm
  exact TopCat.isoOfHomeo (Homeomorph.setCongr h)

/-- Ordinary integral homology of the actual n-skeleton vanishes strictly
above n, without any bound on its number of cells. -/
theorem skeletonHomologyVanishing (n k : ℕ) (hnk : n < k) :
    IsZero (((singularHomologyFunctor AddCommGrpCat.{u} k).obj
      (AddCommGrpCat.of.{u} (ULift.{u} ℤ))).obj
        (TopCat.of ↑(CWComplex.skeleton C (n : ℕ∞) : Set X))) := by
  induction n generalizing k with
  | zero =>
      let R : AddCommGrpCat.{u} := skeletonVanishingCoefficient.{u}
      let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := skeletonVanishingHomology.{u} k
      let Z : TopCat.{u} := TopCat.of (WithDiscreteTopology (RelCWComplex.cell C 0))
      let e : Z ≅ skeletonVanishingTop C 0 :=
        TopCat.isoOfHomeo (zeroSkeletonHomeomorphCells C)
      let _ : TotallyDisconnectedSpace Z := inferInstance
      have hz : IsZero (H.obj Z) :=
        isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          AddCommGrpCat.{u} k R Z (Nat.ne_of_gt hnk)
      exact hz.of_iso (H.mapIso e).symm
  | succ n ih =>
      let R : AddCommGrpCat.{u} := skeletonVanishingCoefficient.{u}
      let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := skeletonVanishingHomology.{u} k
      let P : TopPair.{u} := skeletalStagePair C (n + 1)
      let a : skeletonVanishingTop C n ≅ P.snd := skeletonVanishingStepSourceIso C n
      let i : H.obj P.snd ⟶ H.obj P.fst := H.map P.map
      have hk : k ≠ n + 1 := Nat.ne_of_gt hnk
      have hk' : k + 1 ≠ n + 1 :=
        Nat.ne_of_gt (Nat.lt_trans hnk (Nat.lt_succ_self k))
      have hi : IsIso i := (skeletonStepHomologyStability C (n + 1) k).2.2 hk hk'
      let _ : IsIso i := hi
      let b : P.fst ≅ skeletonVanishingTop C (n + 1) :=
        skeletonVanishingStepTargetIso C n
      let e : H.obj (skeletonVanishingTop C n) ≅
          H.obj (skeletonVanishingTop C (n + 1)) :=
        H.mapIso a ≪≫ asIso i ≪≫ H.mapIso b
      have hz : IsZero (H.obj (skeletonVanishingTop C n)) :=
        ih k (Nat.lt_trans (Nat.lt_succ_self n) hnk)
      exact hz.of_iso e.symm

/-- A genuine equality of the actual skeleton with the complex transfers the
same ordinary vanishing result to the whole space. -/
theorem homologyVanishingOfSkeletonEq (n k : ℕ)
    (hbound : (CWComplex.skeleton C (n : ℕ∞) : Set X) = C) (hnk : n < k) :
    IsZero (((singularHomologyFunctor AddCommGrpCat.{u} k).obj
      (AddCommGrpCat.of.{u} (ULift.{u} ℤ))).obj (TopCat.of ↑C)) := by
  let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := skeletonVanishingHomology.{u} k
  let e : skeletonVanishingTop C n ≅ TopCat.of ↑C :=
    TopCat.isoOfHomeo (Homeomorph.setCongr hbound)
  exact (skeletonHomologyVanishing C n k hnk).of_iso (H.mapIso e).symm

private theorem skeletonEqOfCellDimensionBound (n : ℕ)
    (hbound : ∀ m : ℕ, n < m → IsEmpty (RelCWComplex.cell C m)) :
    (CWComplex.skeleton C (n : ℕ∞) : Set X) = C := by
  apply Set.Subset.antisymm (CWComplex.skeleton C (n : ℕ∞)).subset_complex
  intro x hx
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
  obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  by_cases hm : m ≤ n
  · exact (CWComplex.skeleton_mono (C := C) (Nat.cast_le.mpr hm))
      (CWComplex.openCell_subset_skeleton (C := C) m i hxi)
  · let _ : IsEmpty (RelCWComplex.cell C m) := hbound m (Nat.lt_of_not_ge hm)
    exact (IsEmpty.false i).elim

/-- Every genuine bound on the cell dimensions yields the asserted vanishing;
no surviving cell family is required to be finite. -/
theorem homologyVanishingOfCellDimensionBound (n : ℕ)
    (hbound : ∀ m : ℕ, n < m → IsEmpty (RelCWComplex.cell C m)) :
    ∀ k : ℕ, n < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat.{u} k).obj
        (AddCommGrpCat.of.{u} (ULift.{u} ℤ))).obj (TopCat.of ↑C)) := by
  intro k hk
  exact homologyVanishingOfSkeletonEq C n k
    (skeletonEqOfCellDimensionBound C n hbound) hk

/-- Finite dimension supplies an actual skeleton bound; finite cell counts
and finite type are not hypotheses. -/
theorem finiteDimensionalHomologyVanishing [CWComplex.FiniteDimensional C] :
    ∃ n : ℕ, (CWComplex.skeleton C (n : ℕ∞) : Set X) = C ∧
      ∀ k : ℕ, n < k →
        IsZero (((singularHomologyFunctor AddCommGrpCat.{u} k).obj
          (AddCommGrpCat.of.{u} (ULift.{u} ℤ))).obj (TopCat.of ↑C)) := by
  let hRel : RelCWComplex C (∅ : Set X) := CWComplex.instRelCWComplex C
  let hFinite : @RelCWComplex.FiniteDimensional X inferInstance C (∅ : Set X) hRel :=
    inferInstance
  have h : ∀ᶠ m : ℕ in Filter.atTop,
      IsEmpty (@RelCWComplex.cell X inferInstance C (∅ : Set X) hRel m) :=
    @RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      X inferInstance C (∅ : Set X) hRel hFinite
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hbound : ∀ m : ℕ, N < m → IsEmpty (RelCWComplex.cell C m) :=
    fun m hm ↦ hN m hm.le
  exact ⟨N, skeletonEqOfCellDimensionBound C N hbound,
    homologyVanishingOfCellDimensionBound C N hbound⟩

end Hatcher.ClassicalCW

noncomputable section

namespace Hatcher.ClassicalCW

open AlgebraicTopology CategoryTheory CategoryTheory.Limits _root_.Topology

universe u

private abbrev finiteStageCoefficient : AddCommGrpCat.{u} :=
  AddCommGrpCat.of.{u} (ULift.{u} ℤ)

private abbrev finiteStageHomology (k : ℕ) : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor AddCommGrpCat.{u} k).obj finiteStageCoefficient.{u}

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  (C : Set X) [CWComplex C]

private abbrev finiteStageTop (n : ℕ) : TopCat.{u} :=
  TopCat.of ↑(CWComplex.skeleton C (n : ℕ∞) : Set X)

private noncomputable def finiteStageInclusion (n m : ℕ) (hnm : n ≤ m) :
    finiteStageTop C n ⟶ finiteStageTop C m :=
  TopCat.ofHom (ContinuousMap.inclusion
    (CWComplex.skeleton_mono (C := C) (Nat.cast_le.mpr hnm)))

private theorem finiteStageInclusion_id (n : ℕ) :
    finiteStageInclusion C n n (Nat.le_refl n) = 𝟙 (finiteStageTop C n) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  rfl

private theorem finiteStageInclusion_comp (n m l : ℕ)
    (hnm : n ≤ m) (hml : m ≤ l) :
    finiteStageInclusion C n m hnm ≫ finiteStageInclusion C m l hml =
      finiteStageInclusion C n l (Nat.le_trans hnm hml) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  rfl

private theorem finiteStage_standard_strict (n : ℕ) :
    (CWComplex.skeleton C (n : ℕ∞) : Set X) =
      (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
  change (RelCWComplex.skeletonLT C ((n : ℕ∞) + 1) : Set X) =
    (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)
  exact congrArg (fun p : ℕ∞ ↦ (RelCWComplex.skeletonLT C p : Set X))
    (by simp only [Nat.cast_add, Nat.cast_one])

private noncomputable def finiteStageStepSourceIso (n : ℕ) :
    finiteStageTop C n ≅ (skeletalStagePair C (n + 1)).snd :=
  TopCat.isoOfHomeo (Homeomorph.setCongr (finiteStage_standard_strict C n))

/- Carrier and inclusion wrappers retain T2Space X because the pinned
skeleton objects themselves require it; no unused pure binder is added. -/
private noncomputable def finiteStageStepTargetIso (n : ℕ) :
    (skeletalStagePair C (n + 1)).fst ≅ finiteStageTop C (n + 1) := by
  have hcast : (((n + 1 : ℕ) : ℕ∞) + 1) = (((n + 1) + 1 : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add, Nat.cast_one]
  have h : (RelCWComplex.skeletonLT C (((n + 1 : ℕ) : ℕ∞) + 1) : Set X) =
      (CWComplex.skeleton C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
    (congrArg (fun p : ℕ∞ ↦ (RelCWComplex.skeletonLT C p : Set X)) hcast).trans
      (finiteStage_standard_strict C (n + 1)).symm
  exact TopCat.isoOfHomeo (Homeomorph.setCongr h)

private theorem finiteStageInclusion_step (n : ℕ) :
    finiteStageInclusion C n (n + 1) (Nat.le_succ n) =
      (finiteStageStepSourceIso C n).hom ≫ (skeletalStagePair C (n + 1)).map ≫
        (finiteStageStepTargetIso C n).hom := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  rfl

private theorem finiteStageIdentityHomology (n k : ℕ) :
    let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := finiteStageHomology.{u} k
    let i := H.map (finiteStageInclusion C n n (Nat.le_refl n))
    Function.Surjective i ∧ IsIso i := by
  let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := finiteStageHomology.{u} k
  let i : H.obj (finiteStageTop C n) ⟶ H.obj (finiteStageTop C n) :=
    H.map (finiteStageInclusion C n n (Nat.le_refl n))
  have hi : i = 𝟙 (H.obj (finiteStageTop C n)) :=
    (congrArg (fun f : finiteStageTop C n ⟶ finiteStageTop C n ↦ H.map f)
      (finiteStageInclusion_id C n)).trans (H.map_id (finiteStageTop C n))
  have hs : Function.Surjective i := by
    intro y
    exact ⟨y, ConcreteCategory.congr_hom hi y⟩
  have he : IsIso i :=
    Eq.mpr (congrArg (fun f : H.obj (finiteStageTop C n) ⟶
      H.obj (finiteStageTop C n) ↦ IsIso f) hi) inferInstance
  exact ⟨hs, he⟩

private theorem finiteStageOneStep (n k : ℕ) :
    let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := finiteStageHomology.{u} k
    let i := H.map (finiteStageInclusion C n (n + 1) (Nat.le_succ n))
    (k ≤ n → Function.Surjective i) ∧ (k < n → IsIso i) := by
  let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := finiteStageHomology.{u} k
  let P : TopPair.{u} := skeletalStagePair C (n + 1)
  let a : finiteStageTop C n ≅ P.snd := finiteStageStepSourceIso C n
  let b : P.fst ≅ finiteStageTop C (n + 1) := finiteStageStepTargetIso C n
  let E := H.mapIso a
  let E₂ := H.mapIso b
  let p : H.obj (finiteStageTop C n) ⟶ H.obj P.snd := E.hom
  let q₀ : H.obj P.snd ⟶ H.obj P.fst := H.map P.map
  let q : H.obj P.snd ⟶ H.obj (finiteStageTop C (n + 1)) :=
    H.map (P.map ≫ b.hom)
  have hpost : q₀ ≫ E₂.hom = q := (H.map_comp P.map b.hom).symm
  let i : H.obj (finiteStageTop C n) ⟶ H.obj (finiteStageTop C (n + 1)) :=
    H.map (finiteStageInclusion C n (n + 1) (Nat.le_succ n))
  have hmap : p ≫ q = i :=
    (H.map_comp a.hom (P.map ≫ b.hom)).symm.trans
      (congrArg (fun f : finiteStageTop C n ⟶ finiteStageTop C (n + 1) ↦ H.map f)
        (finiteStageInclusion_step C n).symm)
  refine ⟨?_, ?_⟩
  · intro hk
    have hq₀ : Function.Surjective q₀ :=
      (skeletonStepHomologyStability C (n + 1) k).1
        (Nat.ne_of_lt (Nat.lt_succ_of_le hk))
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨z, hz⟩ := hq₀ (E₂.inv y)
      have he : E₂.hom (E₂.inv y) = y := ConcreteCategory.congr_hom E₂.inv_hom_id y
      have h := ConcreteCategory.congr_hom hpost z
      change E₂.hom (q₀ z) = q z at h
      exact ⟨z, h.symm.trans ((congrArg E₂.hom hz).trans he)⟩
    intro y
    obtain ⟨z, hz⟩ := hq y
    let x := E.inv z
    have hp : p x = z := ConcreteCategory.congr_hom E.inv_hom_id z
    have h := ConcreteCategory.congr_hom hmap x
    change q (p x) = i x at h
    exact ⟨x, h.symm.trans ((congrArg q hp).trans hz)⟩
  · intro hk
    have hp : IsIso p := inferInstance
    have hq₀ : IsIso q₀ := (skeletonStepHomologyStability C (n + 1) k).2.2
      (Nat.ne_of_lt (Nat.lt_succ_of_le hk.le))
      (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.succ_le_of_lt hk)))
    have he : IsIso E₂.hom := inferInstance
    have hq : IsIso q := Eq.mp (congrArg
      (fun f : H.obj P.snd ⟶ H.obj (finiteStageTop C (n + 1)) ↦ IsIso f) hpost)
        (IsIso.comp_isIso' hq₀ he)
    exact Eq.mp (congrArg
      (fun f : H.obj (finiteStageTop C n) ⟶ H.obj (finiteStageTop C (n + 1)) ↦ IsIso f)
      hmap) (IsIso.comp_isIso' hp hq)

/-- The actual finite-to-finite skeleton inclusion is surjective on ordinary
integral homology in degrees at most n and an isomorphism in degrees below n.
The identity and empty cases use the same literal maps. -/
theorem finiteStageHomologyStability (n m : ℕ) (hnm : n ≤ m) (k : ℕ) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of.{u} (ULift.{u} ℤ)
    let H : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
      (singularHomologyFunctor AddCommGrpCat.{u} k).obj R
    let A : Set X := CWComplex.skeleton C (n : ℕ∞)
    let B : Set X := CWComplex.skeleton C (m : ℕ∞)
    let hAB : A ⊆ B := CWComplex.skeleton_mono (C := C) (Nat.cast_le.mpr hnm)
    let i := H.map (TopCat.ofHom (ContinuousMap.inclusion hAB))
    (k ≤ n → Function.Surjective i) ∧ (k < n → IsIso i) := by
  let H : TopCat.{u} ⥤ AddCommGrpCat.{u} := finiteStageHomology.{u} k
  change (k ≤ n → Function.Surjective (H.map (finiteStageInclusion C n m hnm))) ∧
    (k < n → IsIso (H.map (finiteStageInclusion C n m hnm)))
  induction m generalizing n with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst n
      exact ⟨fun _ ↦ (finiteStageIdentityHomology C 0 k).1,
        fun _ ↦ (finiteStageIdentityHomology C 0 k).2⟩
  | succ m ih =>
      by_cases hn : n = m + 1
      · subst n
        exact ⟨fun _ ↦ (finiteStageIdentityHomology C (m + 1) k).1,
          fun _ ↦ (finiteStageIdentityHomology C (m + 1) k).2⟩
      · have hnm' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hnm hn)
        let i₀ : H.obj (finiteStageTop C n) ⟶ H.obj (finiteStageTop C m) :=
          H.map (finiteStageInclusion C n m hnm')
        let i₁ : H.obj (finiteStageTop C m) ⟶ H.obj (finiteStageTop C (m + 1)) :=
          H.map (finiteStageInclusion C m (m + 1) (Nat.le_succ m))
        let i : H.obj (finiteStageTop C n) ⟶ H.obj (finiteStageTop C (m + 1)) :=
          H.map (finiteStageInclusion C n (m + 1) hnm)
        have hcomp : i₀ ≫ i₁ = i :=
          (H.map_comp (finiteStageInclusion C n m hnm')
            (finiteStageInclusion C m (m + 1) (Nat.le_succ m))).symm.trans
              (congrArg
                (fun f : finiteStageTop C n ⟶ finiteStageTop C (m + 1) ↦ H.map f)
                (finiteStageInclusion_comp C n m (m + 1) hnm' (Nat.le_succ m)))
        have hold := ih n hnm'
        have hlast := finiteStageOneStep C m k
        refine ⟨?_, ?_⟩
        · intro hk
          have h₀ : Function.Surjective i₀ := hold.1 hk
          have h₁ : Function.Surjective i₁ := hlast.1 (Nat.le_trans hk hnm')
          intro y
          obtain ⟨z, hz⟩ := h₁ y
          obtain ⟨x, hx⟩ := h₀ z
          have h := ConcreteCategory.congr_hom hcomp x
          change i₁ (i₀ x) = i x at h
          exact ⟨x, h.symm.trans ((congrArg i₁ hx).trans hz)⟩
        · intro hk
          have h₀ : IsIso i₀ := hold.2 hk
          have h₁ : IsIso i₁ := hlast.2 (lt_of_lt_of_le hk hnm')
          exact Eq.mp (congrArg
            (fun f : H.obj (finiteStageTop C n) ⟶ H.obj (finiteStageTop C (m + 1)) ↦ IsIso f)
            hcomp) (IsIso.comp_isIso' h₀ h₁)

end Hatcher.ClassicalCW

noncomputable section

namespace Hatcher.ClassicalCW

open AlgebraicTopology CategoryTheory CategoryTheory.Limits _root_.Topology

universe u

private theorem skeletonSpaceClassMap
    (K L : ChainComplex AddCommGrpCat.{u} ℕ) (φ : K ⟶ L) (k : ℕ)
    (c : K.cycles k) (d : L.cycles k)
    (h : φ.f k (K.iCycles k c) = L.iCycles k d) :
    HomologicalComplex.homologyMap φ k (K.homologyπ k c) = L.homologyπ k d := by
  have hc : HomologicalComplex.cyclesMap φ k c = d := by
    apply (AddCommGrpCat.mono_iff_injective (L.iCycles k)).mp inferInstance
    have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ k) c
    change L.iCycles k (HomologicalComplex.cyclesMap φ k c) =
      φ.f k (K.iCycles k c) at hi
    exact hi.trans h
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality φ k) c
  change HomologicalComplex.homologyMap φ k (K.homologyπ k c) =
    L.homologyπ k (HomologicalComplex.cyclesMap φ k c) at hπ
  exact hπ.trans (congrArg (L.homologyπ k) hc)

private theorem skeletonSpaceClassBoundary_iff
    (K : ChainComplex AddCommGrpCat.{u} ℕ) (k : ℕ) (c : K.cycles k) :
    K.homologyπ k c = 0 ↔
      ∃ w : K.X (k + 1), K.d (k + 1) k w = K.iCycles k c := by
  let B : ShortComplex AddCommGrpCat.{u} :=
    ShortComplex.mk (K.toCycles (k + 1) k) (K.homologyπ k)
      (K.toCycles_comp_homologyπ (k + 1) k)
  have hB : B.Exact :=
    B.exact_of_g_is_cokernel (K.homologyIsCokernel (k + 1) k
      ((ComplexShape.down ℕ).prev_eq'
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)))
  constructor
  · intro hc
    obtain ⟨w, hw⟩ := (B.ab_exact_iff).mp hB c hc
    refine ⟨w, ?_⟩
    have hi := ConcreteCategory.congr_hom (K.toCycles_i (k + 1) k) w
    change K.iCycles k (K.toCycles (k + 1) k w) = K.d (k + 1) k w at hi
    exact hi.symm.trans (congrArg (K.iCycles k) hw)
  · rintro ⟨w, hw⟩
    have hc : K.toCycles (k + 1) k w = c := by
      apply (AddCommGrpCat.mono_iff_injective (K.iCycles k)).mp inferInstance
      have hi := ConcreteCategory.congr_hom (K.toCycles_i (k + 1) k) w
      change K.iCycles k (K.toCycles (k + 1) k w) = K.d (k + 1) k w at hi
      exact hi.trans hw
    have hz := ConcreteCategory.congr_hom
      (K.toCycles_comp_homologyπ (k + 1) k) w
    change K.homologyπ k (K.toCycles (k + 1) k w) = 0 at hz
    exact (congrArg (K.homologyπ k) hc).symm.trans hz

/-- Hatcher Lemma 2.34(c): the actual skeleton-to-space inclusion on ordinary
integral homology, including H0, empty and unbounded CW complexes. -/
theorem skeletonToSpaceHomologyStability
    {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (n k : ℕ) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of.{u} (ULift.{u} ℤ)
    let H : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
      (singularHomologyFunctor AddCommGrpCat.{u} k).obj R
    let i := H.map (singularSkeletonInclusion C n)
    (k ≤ n → Function.Surjective i) ∧ (k < n → IsIso i) := by
  let R : AddCommGrpCat.{u} := AddCommGrpCat.of.{u} (ULift.{u} ℤ)
  let F : TopCat.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
    (singularChainComplexFunctor AddCommGrpCat.{u}).obj R
  let H : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
    (singularHomologyFunctor AddCommGrpCat.{u} k).obj R
  let T : TopCat.{u} := TopCat.of ↑C
  let T₀ : TopCat.{u} := TopCat.of ↑(CWComplex.skeleton C (n : ℕ∞) : Set X)
  let K : ChainComplex AddCommGrpCat.{u} ℕ := F.obj T
  let K₀ : ChainComplex AddCommGrpCat.{u} ℕ := F.obj T₀
  let φ : K₀ ⟶ K := singularSkeletonChainMap C n
  let i : K₀.homology k ⟶ K.homology k := H.map (singularSkeletonInclusion C n)
  change (k ≤ n → Function.Surjective i) ∧ (k < n → IsIso i)
  have hsurj (hk : k ≤ n) : Function.Surjective i := by
    intro y
    obtain ⟨c, hc⟩ :=
      ((AddCommGrpCat.epi_iff_surjective (K.homologyπ k)).mp inferInstance) y
    let z : K.X k := K.iCycles k c
    let l : ℕ := (ComplexShape.down ℕ).next k
    have hz : K.d k l z = 0 := by
      have h := ConcreteCategory.congr_hom (K.iCycles_d k l) c
      change K.d k l z = 0 at h
      exact h
    obtain ⟨N, hN, _, _, _, _, lift, hLift⟩ :=
      singularChain_exists_boundedSkeletonLift C (fun _ : Unit ↦ k) (fun _ : Unit ↦ z) n
    let Tₙ : TopCat.{u} := TopCat.of ↑(CWComplex.skeleton C (N : ℕ∞) : Set X)
    let Kₙ : ChainComplex AddCommGrpCat.{u} ℕ := F.obj Tₙ
    let φₙ : Kₙ ⟶ K := singularSkeletonChainMap C N
    let zₙ : Kₙ.X k := lift ()
    have hLiftz : φₙ.f k zₙ = z := hLift ()
    have hzₙ : Kₙ.d k l zₙ = 0 :=
      (singularSkeletonChainMap_cycle_iff C N k l zₙ).mp
        ((congrArg (K.d k l) hLiftz).trans hz)
    let cₙ : Kₙ.cycles k := (Kₙ.sc k).abCyclesIso.inv ⟨zₙ, hzₙ⟩
    have hcₙ : Kₙ.iCycles k cₙ = zₙ :=
      (Kₙ.sc k).abCyclesIso_inv_apply_iCycles ⟨zₙ, hzₙ⟩
    have himage : H.map (singularSkeletonInclusion C N) (Kₙ.homologyπ k cₙ) = y := by
      have h := skeletonSpaceClassMap Kₙ K φₙ k cₙ c
        ((congrArg (φₙ.f k) hcₙ).trans hLiftz)
      change H.map (singularSkeletonInclusion C N) (Kₙ.homologyπ k cₙ) =
        K.homologyπ k c at h
      exact h.trans hc
    let f : T₀ ⟶ Tₙ := TopCat.ofHom (ContinuousMap.inclusion
      (CWComplex.skeleton_mono (C := C) (Nat.cast_le.mpr hN)))
    have hs : Function.Surjective (H.map f) :=
      (finiteStageHomologyStability C n N hN k).1 hk
    obtain ⟨x, hx⟩ := hs (Kₙ.homologyπ k cₙ)
    have hinc : f ≫ singularSkeletonInclusion C N = singularSkeletonInclusion C n := by
      apply TopCat.ext
      intro x
      apply Subtype.ext
      rfl
    have hcomp : H.map f ≫ H.map (singularSkeletonInclusion C N) = i :=
      (H.map_comp f (singularSkeletonInclusion C N)).symm.trans
        (congrArg (fun g : T₀ ⟶ T ↦ H.map g) hinc)
    have h := ConcreteCategory.congr_hom hcomp x
    change H.map (singularSkeletonInclusion C N) (H.map f x) = i x at h
    exact ⟨x, h.symm.trans
      ((congrArg (H.map (singularSkeletonInclusion C N)) hx).trans himage)⟩
  refine ⟨hsurj, ?_⟩
  intro hk
  have hzero (x : K₀.homology k) (hx : i x = 0) : x = 0 := by
    obtain ⟨c, hc⟩ :=
      ((AddCommGrpCat.epi_iff_surjective (K₀.homologyπ k)).mp inferInstance) x
    let ca : K.cycles k := HomologicalComplex.cyclesMap φ k c
    have hm := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ k) c
    change i (K₀.homologyπ k c) = K.homologyπ k ca at hm
    have hnull : K.homologyπ k ca = 0 :=
      hm.symm.trans ((congrArg i hc).trans hx)
    obtain ⟨w, hw⟩ := (skeletonSpaceClassBoundary_iff K k ca).mp hnull
    let z₀ : K₀.X k := K₀.iCycles k c
    have hca := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ k) c
    change K.iCycles k ca = φ.f k z₀ at hca
    have hbound : K.d (k + 1) k w = φ.f k z₀ := hw.trans hca
    obtain ⟨N, hN, _, _, _, _, lift, hLift⟩ :=
      singularChain_exists_boundedSkeletonLift C
        (fun _ : Unit ↦ k + 1) (fun _ : Unit ↦ w) n
    let Tₙ : TopCat.{u} := TopCat.of ↑(CWComplex.skeleton C (N : ℕ∞) : Set X)
    let Kₙ : ChainComplex AddCommGrpCat.{u} ℕ := F.obj Tₙ
    let φₙ : Kₙ ⟶ K := singularSkeletonChainMap C N
    let wₙ : Kₙ.X (k + 1) := lift ()
    have hLiftw : φₙ.f (k + 1) wₙ = w := hLift ()
    let f : T₀ ⟶ Tₙ := TopCat.ofHom (ContinuousMap.inclusion
      (CWComplex.skeleton_mono (C := C) (Nat.cast_le.mpr hN)))
    let ψ : K₀ ⟶ Kₙ := F.map f
    let zₙ : Kₙ.X k := ψ.f k z₀
    have hinc : f ≫ singularSkeletonInclusion C N = singularSkeletonInclusion C n := by
      apply TopCat.ext
      intro x
      apply Subtype.ext
      rfl
    have hchain : ψ ≫ φₙ = φ :=
      (F.map_comp f (singularSkeletonInclusion C N)).symm.trans
        (congrArg (fun g : T₀ ⟶ T ↦ F.map g) hinc)
    have hzmap : φₙ.f k zₙ = φ.f k z₀ := by
      have h := ConcreteCategory.congr_hom
        (congrArg (fun g : K₀ ⟶ K ↦ g.f k) hchain) z₀
      change φₙ.f k zₙ = φ.f k z₀ at h
      exact h
    have hreflect : K.d (k + 1) k (φₙ.f (k + 1) wₙ) = φₙ.f k zₙ :=
      (congrArg (K.d (k + 1) k) hLiftw).trans (hbound.trans hzmap.symm)
    have hwₙ : Kₙ.d (k + 1) k wₙ = zₙ :=
      (singularSkeletonChainMap_boundary_iff C N (k + 1) k wₙ zₙ).mp hreflect
    let cₙ : Kₙ.cycles k := HomologicalComplex.cyclesMap ψ k c
    have hcₙ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ k) c
    change Kₙ.iCycles k cₙ = zₙ at hcₙ
    have hnullₙ : Kₙ.homologyπ k cₙ = 0 :=
      (skeletonSpaceClassBoundary_iff Kₙ k cₙ).mpr ⟨wₙ, hwₙ.trans hcₙ.symm⟩
    have hmap := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality ψ k) c
    change H.map f (K₀.homologyπ k c) = Kₙ.homologyπ k cₙ at hmap
    have hfx : H.map f x = 0 :=
      (congrArg (H.map f) hc).symm.trans (hmap.trans hnullₙ)
    let _ : IsIso (H.map f) := (finiteStageHomologyStability C n N hN k).2 hk
    have hinj : Function.Injective (H.map f) :=
      (AddCommGrpCat.mono_iff_injective (H.map f)).mp inferInstance
    exact hinj (hfx.trans (map_zero (H.map f).hom).symm)
  have hinj : Function.Injective i := by
    intro x y hxy
    have hz : i (x - y) = 0 :=
      (map_sub i.hom x y).trans (sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp (hzero (x - y) hz)
  let _ : Mono i := (AddCommGrpCat.mono_iff_injective i).mpr hinj
  let _ : Epi i := (AddCommGrpCat.epi_iff_surjective i).mpr (hsurj hk.le)
  exact isIso_of_mono_of_epi i

end Hatcher.ClassicalCW

end
