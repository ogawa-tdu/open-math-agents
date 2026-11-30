import HodgeCellularAttachments

namespace OMA.SegreSkeleton
open OMA.ProjectorCells OMA.SegreGeometry Topology
noncomputable section

/-- Identifying all points of a subset with one another. -/
def collapse (T : Type*) (A : Set T) : Setoid T where
  r x y := x = y ∨ x ∈ A ∧ y ∈ A
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro x y (rfl | ⟨hx,hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy,hx⟩, by
    rintro x y z (rfl | ⟨hx,hy⟩) hz
    · exact hz
    · rcases hz with rfl | ⟨_,hz⟩
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hz⟩⟩

def diskBoundary (ij : Fin 3 × Fin 3) : Set (disk ij.1.val × disk ij.2.val) :=
  {z | ‖z.1.val‖ = 1 ∨ ‖z.2.val‖ = 1}

def oldSkeleton (k : ℕ) : Set (skeleton (k+2)) := {x | x.val ∈ skeleton k}

/-- The distinguished point and every attaching boundary form one equivalence class. -/
def attachingBoundaries (k : ℕ) : Set (Unit ⊕ stageDisks k) :=
  Sum.elim (fun _ => True) (fun d => d.2 ∈ diskBoundary d.1.val)

abbrev SkeletonQuotient (k : ℕ) := Quotient (collapse _ (oldSkeleton k))

/-- The bouquet of the product disks of this stage, with all their boundaries
identified to one basepoint. -/
abbrev DiskBouquet (k : ℕ) := Quotient (collapse _ (attachingBoundaries k))

private def tag (k : ℕ) : skeleton k ⊕ stageDisks k → Unit ⊕ stageDisks k :=
  Sum.map (fun _ => ()) id

private theorem skeleton_nonempty (k : ℕ) : Nonempty (skeleton k) := by
  obtain ⟨x,hx⟩ := segreCellIndex_surjective (0,0)
  exact ⟨⟨x.val,x.property,by simp [hx,realCellDimension]⟩⟩

private theorem tag_quotient (k : ℕ) : IsQuotientMap (tag k) := by
  let _ : CompactSpace (skeleton k) := isCompact_iff_compactSpace.mp (skeleton_compact k)
  apply IsQuotientMap.of_surjective_continuous
  · rintro (⟨⟩ | z)
    · exact ⟨.inl (skeleton_nonempty k).some,rfl⟩
    · exact ⟨.inr z,rfl⟩
  · exact continuous_const.sumMap continuous_id

private theorem old_iff_boundary (k : ℕ) (u : skeleton k ⊕ stageDisks k) :
    attach k u ∈ oldSkeleton k ↔ tag k u ∈ attachingBoundaries k := by
  cases u with
  | inl x => exact iff_of_true x.property trivial
  | inr d => exact productDiskMap_boundary_iff d.1.val k d.1.property d.2

private theorem collapse_fibres (k : ℕ) (u v : skeleton k ⊕ stageDisks k) :
    (collapse _ (oldSkeleton k)).r (attach k u) (attach k v) ↔
      (collapse _ (attachingBoundaries k)).r (tag k u) (tag k v) := by
  change (_ = _ ∨ _ ∈ _ ∧ _ ∈ _) ↔ (_ = _ ∨ _ ∈ _ ∧ _ ∈ _)
  rw [old_iff_boundary, old_iff_boundary]
  constructor
  · rintro (e | h)
    · by_cases hu : attach k u ∈ oldSkeleton k
      · exact Or.inr ⟨(old_iff_boundary k u).mp hu,(old_iff_boundary k v).mp (e ▸ hu)⟩
      · cases u with
        | inl x => exact (hu x.property).elim
        | inr u =>
          cases v with
          | inl y => exact (hu (e ▸ y.property)).elim
          | inr v =>
            have he := stageDisks_injective_off_skeleton k (u := u) (v := v) hu
              (congrArg (fun p : skeleton (k+2) => p.val) e)
            rw [he]
            exact Or.inl rfl
    · exact Or.inr h
  · rintro (e | h)
    · cases u with
      | inl x =>
        cases v with
        | inl y => exact Or.inr ⟨trivial,trivial⟩
        | inr v => contradiction
      | inr u =>
        cases v with
        | inl y => contradiction
        | inr v =>
          change Sum.inr u = Sum.inr v at e
          cases Sum.inr.inj e
          exact Or.inl rfl
    · exact Or.inr h

private def skeletonProjection (k : ℕ) : C(skeleton k ⊕ stageDisks k, SkeletonQuotient k) :=
  ⟨fun u => Quotient.mk _ (attach k u), continuous_quotient_mk'.comp (attach_continuous k)⟩

private def bouquetProjection (k : ℕ) : C(skeleton k ⊕ stageDisks k, DiskBouquet k) :=
  ⟨fun u => Quotient.mk _ (tag k u), continuous_quotient_mk'.comp (tag_quotient k).continuous⟩

private theorem projections_eq (k : ℕ) (u v : skeleton k ⊕ stageDisks k) :
    skeletonProjection k u = skeletonProjection k v ↔ bouquetProjection k u = bouquetProjection k v :=
  Quotient.eq.trans ((collapse_fibres k u v).trans Quotient.eq.symm)

private theorem skeletonProjection_quotient (k : ℕ) (hk : Even k) :
    IsQuotientMap (skeletonProjection k) :=
  isQuotientMap_quotient_mk'.comp (attach_quotient k hk)

private theorem bouquetProjection_quotient (k : ℕ) : IsQuotientMap (bouquetProjection k) :=
  isQuotientMap_quotient_mk'.comp (tag_quotient k)

private def toBouquet (k : ℕ) (hk : Even k) : C(SkeletonQuotient k, DiskBouquet k) :=
  (skeletonProjection_quotient k hk).lift (bouquetProjection k) (fun _ _ => (projections_eq k _ _).mp)

private def fromBouquet (k : ℕ) : C(DiskBouquet k, SkeletonQuotient k) :=
  (bouquetProjection_quotient k).lift (skeletonProjection k) (fun _ _ => (projections_eq k _ _).mpr)

private theorem toBouquet_apply (k : ℕ) (hk : Even k) (u : skeleton k ⊕ stageDisks k) :
    toBouquet k hk (skeletonProjection k u) = bouquetProjection k u :=
  DFunLike.congr_fun ((skeletonProjection_quotient k hk).lift_comp (bouquetProjection k)
    (fun _ _ => (projections_eq k _ _).mp)) u

private theorem fromBouquet_apply (k : ℕ) (u : skeleton k ⊕ stageDisks k) :
    fromBouquet k (bouquetProjection k u) = skeletonProjection k u :=
  DFunLike.congr_fun ((bouquetProjection_quotient k).lift_comp (skeletonProjection k)
    (fun _ _ => (projections_eq k _ _).mpr)) u

/-- Collapsing the previous even skeleton gives the bouquet of the actual
attaching product disks with all their boundaries collapsed to the basepoint. -/
def skeletonQuotientHomeomorph (k : ℕ) (hk : Even k) : SkeletonQuotient k ≃ₜ DiskBouquet k where
  toFun := toBouquet k hk
  invFun := fromBouquet k
  left_inv x := by
    obtain ⟨u,rfl⟩ := (skeletonProjection_quotient k hk).surjective x
    rw [toBouquet_apply, fromBouquet_apply]
  right_inv x := by
    obtain ⟨u,rfl⟩ := (bouquetProjection_quotient k).surjective x
    rw [fromBouquet_apply, toBouquet_apply]
  continuous_toFun := (toBouquet k hk).continuous
  continuous_invFun := (fromBouquet k).continuous

theorem skeletonQuotientHomeomorph_cell (k : ℕ) (hk : Even k) (z : stageDisks k) :
    skeletonQuotientHomeomorph k hk (Quotient.mk _ (attach k (.inr z))) =
      Quotient.mk _ (Sum.inr z) := toBouquet_apply k hk (.inr z)

theorem skeletonQuotientHomeomorph_old (k : ℕ) (hk : Even k) (x : skeleton k) :
    skeletonQuotientHomeomorph k hk (Quotient.mk _ (attach k (.inl x))) =
      Quotient.mk _ (Sum.inl ()) := toBouquet_apply k hk (.inl x)

end
end OMA.SegreSkeleton
