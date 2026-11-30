import Mathlib.Topology.CWComplex.Classical.Finite

namespace OMA.FiniteCWImage

open Topology Set Metric
noncomputable section
universe u

variable {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]

private theorem cell_target_mem (A : Set E) [CWComplex A] (d : ℕ) (i : RelCWComplex.cell A d) :
    (RelCWComplex.map d i).target ⊆ A := by
  rw [← (RelCWComplex.map d i).image_source_eq_target,RelCWComplex.source_eq]
  exact RelCWComplex.openCell_subset_complex d i

private def imageCell (A : Set E) [CWComplex A] (f : C(E,F)) (g : C(F,E))
    (hgf : LeftInvOn g f A) (d : ℕ) (i : RelCWComplex.cell A d) :
    PartialEquiv (Fin d → ℝ) F where
  toFun x := f (RelCWComplex.map d i x)
  invFun y := (RelCWComplex.map d i).symm (g y)
  source := (RelCWComplex.map d i).source
  target := f '' (RelCWComplex.map d i).target
  map_source' _ hx := ⟨_,(RelCWComplex.map d i).map_source hx,rfl⟩
  map_target' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hgf (cell_target_mem A d i hx)]
    exact (RelCWComplex.map d i).map_target hx
  left_inv' := by
    intro x hx
    rw [hgf (cell_target_mem A d i ((RelCWComplex.map d i).map_source hx))]
    exact (RelCWComplex.map d i).left_inv hx
  right_inv' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hgf (cell_target_mem A d i hx), (RelCWComplex.map d i).right_inv hx]

/-- Transport the characteristic maps of a finite CW complex through an ambient
continuous map whose restriction to the carrier has an ambient continuous inverse. -/
@[instance_reducible] def imageCW (A : Set E) (B : Set F) [CWComplex A] [CWComplex.Finite A]
    (f : C(E,F)) (g : C(F,E)) (hf : MapsTo f A B) (hg : MapsTo g B A)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g B) : CWComplex B := by
  let p := imageCell A f g hgf
  refine CWComplex.mkFinite B (RelCWComplex.cell A) p
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := A))
    (RelCWComplex.FiniteType.finite_cell (C := A))
    (fun d i => RelCWComplex.source_eq d i) ?_ ?_ ?_ ?_ ?_
  · exact fun d i => f.continuous.comp_continuousOn (RelCWComplex.continuousOn d i)
  · intro d i
    apply (RelCWComplex.continuousOn_symm d i).comp g.continuous.continuousOn
    rintro _ ⟨x,hx,rfl⟩
    rwa [hgf (cell_target_mem A d i hx)]
  · rintro ⟨d,i⟩ _ ⟨e,j⟩ _ hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hu : RelCWComplex.map e j y = RelCWComplex.map d i x :=
      hgf.injOn (RelCWComplex.openCell_subset_complex e j ⟨y,hy,rfl⟩)
        (RelCWComplex.openCell_subset_complex d i ⟨x,hx,rfl⟩) he
    exact (Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hne))
      ⟨x,hx,rfl⟩ ⟨y,hy,hu⟩
  · intro d i x hx
    obtain ⟨I,hI⟩ := CWComplex.mapsTo d i
    obtain ⟨e,he,j,_,y,hy,eq⟩ := by
      simpa only [Set.mem_iUnion] using hI hx
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,Set.mem_iUnion.mpr
      ⟨j,y,hy,congrArg f eq⟩⟩⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨d,i,x,hx,eq⟩ := by simpa only [Set.mem_iUnion] using hy
      exact eq ▸ hf (RelCWComplex.closedCell_subset_complex d i ⟨x,hx,rfl⟩)
    · intro hy
      have hx := hg hy
      rw [← CWComplex.union (C := A)] at hx
      obtain ⟨d,i,x,hx,eq⟩ := by simpa only [Set.mem_iUnion] using hx
      exact Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨i,x,hx,(congrArg f eq).trans (hfg hy)⟩⟩

theorem image_finite (A : Set E) (B : Set F) [CWComplex A] [CWComplex.Finite A]
    (f : C(E,F)) (g : C(F,E)) (hf : MapsTo f A B) (hg : MapsTo g B A)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g B) :
    letI := imageCW A B f g hf hg hgf hfg
    CWComplex.Finite B := by
  let _ := imageCW A B f g hf hg hgf hfg
  exact { eventually_isEmpty_cell := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := A)
          finite_cell := RelCWComplex.FiniteType.finite_cell (C := A) }

theorem image_skeleton_eq [T2Space E] [T2Space F] (A : Set E) (B : Set F)
    [CWComplex A] [CWComplex.Finite A] (f : C(E,F)) (g : C(F,E))
    (hf : MapsTo f A B) (hg : MapsTo g B A) (hgf : LeftInvOn g f A)
    (hfg : LeftInvOn f g B) (d : ℕ) :
    letI := imageCW A B f g hf hg hgf hfg
    (CWComplex.skeleton B (d : ℕ∞) : Set F) = f '' (CWComplex.skeleton A (d : ℕ∞) : Set E) := by
  let _ := imageCW A B f g hf hg hgf hfg
  ext y
  constructor
  · intro hy
    obtain ⟨q,hq,i,x,hx,rfl⟩ := (CWComplex.mem_skeleton_iff (C := B)).mp hy
    exact ⟨_,(CWComplex.mem_skeleton_iff (C := A)).mpr ⟨q,hq,i,x,hx,rfl⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨q,hq,i,s,hs,rfl⟩ := (CWComplex.mem_skeleton_iff (C := A)).mp hx
    exact (CWComplex.mem_skeleton_iff (C := B)).mpr ⟨q,hq,i,s,hs,rfl⟩

end
end OMA.FiniteCWImage
