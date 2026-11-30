import HodgeCellularCube
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.LocalAtTarget

namespace OMA.ProjectiveCW
open OMA.ProjectorCells OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
open Metric Topology Filter Set
noncomputable section

/-- Index the unique real 2i-cell of projective space by the last occupied coordinate. -/
abbrev cellIndices (d r : ℕ) := {i : Fin (d+1) // 2*i.val = r}

private def pad {a b : ℕ} (u : Fin a → ℂ) (t : Fin b) : ℂ :=
  if h : t.val < a then u ⟨t.val,h⟩ else 0

private theorem pad_cast {a b : ℕ} (h : a ≤ b) (u : Fin a → ℂ) (t : Fin a) :
    pad u (Fin.castLE h t) = u t := dif_pos t.isLt

private theorem pad_ne {a b : ℕ} (h : a ≤ b) {u : Fin a → ℂ} (hu : u ≠ 0) :
    (pad u : Fin b → ℂ) ≠ 0 := by
  intro hz
  apply hu
  funext i
  exact (pad_cast h u i).symm.trans (congrFun hz (i.castLE h))

private theorem pad_denom {a b : ℕ} (h : a ≤ b) (u : Fin a → ℂ) :
    (∑ t : Fin b, pad u t * star (pad u t)) = ∑ i, u i * star (u i) := by
  classical
  let S := Finset.univ.image (Fin.castLE h)
  have restr : (∑ t ∈ S, pad u t * star (pad u t)) =
      ∑ t : Fin b, pad u t * star (pad u t) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ¬ i.val < a := fun ht => hi (Finset.mem_image.mpr ⟨⟨i.val,ht⟩,Finset.mem_univ _,rfl⟩)
    simp [pad,hn]
  rw [← restr]
  dsimp only [S]
  rw [Finset.sum_image (show Set.InjOn (Fin.castLE h) _ from
    fun _ _ _ _ eq => Fin.ext (congrArg (fun j : Fin b => j.val) eq))]
  simp only [pad_cast]

private def padMatrix {a b : ℕ} (x : HSpace a) : HSpace b := fun ij =>
  if hi : ij.1.val < a+1 then
    if hj : ij.2.val < a+1 then x (⟨_,hi⟩,⟨_,hj⟩) else 0
  else 0

private theorem proj_pad {a b : ℕ} (h : a ≤ b) (u : Fin (a+1) → ℂ) :
    projPt (pad u : Fin (b+1) → ℂ) = padMatrix (projPt u) := by
  funext ij
  rcases ij with ⟨i,j⟩
  unfold projPt
  rw [pad_denom (Nat.succ_le_succ h) u]
  simp only [padMatrix,pad]
  split <;> split <;> simp_all

private theorem padMatrix_cont (a b : ℕ) : Continuous (@padMatrix a b) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  by_cases hi : i.val < a+1 <;> by_cases hj : j.val < a+1 <;>
    simp [padMatrix,hi,hj] <;> fun_prop

private theorem padMatrix_inj {a b : ℕ} (h : a ≤ b) : Function.Injective (@padMatrix a b) := by
  intro x y eq
  funext ij
  obtain ⟨i,j⟩ := ij
  simpa [padMatrix,i.isLt,j.isLt] using congrFun eq
    ((i.castLE (Nat.succ_le_succ h)),(j.castLE (Nat.succ_le_succ h)))

private def flagDisk {d : ℕ} (i : Fin (d+1)) (z : disk i.val) : HSpace d :=
  padMatrix (characteristic i.val z).val

private theorem flagDisk_cont {d : ℕ} (i : Fin (d+1)) : Continuous (flagDisk i) :=
  (padMatrix_cont _ _).comp (continuous_subtype_val.comp (characteristic_continuous _))

private theorem flagDisk_range {d : ℕ} (i : Fin (d+1)) (x : HSpace d) :
    x ∈ Set.range (flagDisk i) ↔
      ∃ u : Fin (d+1) → ℂ, u ≠ 0 ∧ projPt u = x ∧ ∀ t, i < t → u t = 0 := by
  classical
  have h := Nat.le_of_lt_succ i.isLt
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,hu,he⟩ := (characteristic _ z).property
    refine ⟨pad u,pad_ne (Nat.succ_le_succ h) hu,(proj_pad h u).trans (congrArg padMatrix he), ?_⟩
    intro t ht
    have ht' : ¬ t.val < i.val+1 := by change i.val < t.val at ht; omega
    simp [pad,ht']
  · rintro ⟨u,hu,rfl,hzero⟩
    let w (s : Fin (i.val+1)) := u (s.castLE (Nat.succ_le_succ h))
    have hp : (pad w : Fin (d+1) → ℂ) = u := by
      funext t
      by_cases ht : t.val < i.val+1
      · simp [pad,ht,w]
      · rw [hzero t (show i.val < t.val by omega)]
        simp [pad,ht]
    have hw : w ≠ 0 := by
      intro e
      apply hu
      rw [← hp,e]
      funext t
      simp only [pad,Pi.zero_apply,dite_eq_ite,ite_self]
    obtain ⟨z,hz⟩ := characteristic_surjective i.val ⟨projPt w,w,hw,rfl⟩
    exact ⟨z,(congrArg (@padMatrix i.val d) (congrArg Subtype.val hz)).trans
      ((proj_pad h w).symm.trans (congrArg projPt hp))⟩

private def coords (a : ℕ) : (Fin (2*a) → ℝ) ≃ₜ V a :=
  (OMA.CellularDisks.cubeCoordinates a 0).trans
    { toFun := Prod.fst
      invFun := fun z => (z,0)
      left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }

private theorem coords_norm (a : ℕ) (x : Fin (2*a) → ℝ) : ‖coords a x‖ = ‖x‖ := by
  have h := OMA.CellularDisks.cubeCoordinates_norm a 0 x
  let p := OMA.CellularDisks.cubeCoordinates a 0 x
  change ‖p.1‖ = _
  change max ‖p.1‖ ‖p.2‖ = _ at h
  simpa only [show p.2 = 0 from Subsingleton.elim _ _, norm_zero, max_eq_left (norm_nonneg _)] using h

private def cellCoords (d r : ℕ) (i : cellIndices d r) : (Fin r → ℝ) ≃ₜ V i.val.val := by
  obtain ⟨i,rfl⟩ := i
  exact coords i.val

private theorem cellCoords_norm (d r : ℕ) (i : cellIndices d r) (x : Fin r → ℝ) :
    ‖cellCoords d r i x‖ = ‖x‖ := by
  obtain ⟨i,rfl⟩ := i
  exact coords_norm i.val x

private def param {d r : ℕ} (i : cellIndices d r) (x : ↥(closedBall (0 : Fin r → ℝ) 1)) :
    disk i.val.val := ⟨cellCoords d r i x.val, mem_closedBall_zero_iff.mpr
      ((cellCoords_norm _ _ _ _).le.trans (mem_closedBall_zero_iff.mp x.property))⟩

private def closedMap {d r : ℕ} (i : cellIndices d r) :
    ↥(closedBall (0 : Fin r → ℝ) 1) → HSpace d := flagDisk i.val ∘ param i

private theorem closedMap_cont {d r : ℕ} (i : cellIndices d r) : Continuous (closedMap i) :=
  (flagDisk_cont _).comp (((cellCoords d r i).continuous.comp continuous_subtype_val).subtype_mk _)

private def cellMap {d r : ℕ} (i : cellIndices d r) (x : Fin r → ℝ) : HSpace d := by
  classical
  exact if hx : x ∈ closedBall 0 1 then closedMap i ⟨x,hx⟩ else 0

private theorem cellMap_closed {d r : ℕ} (i : cellIndices d r) {x : Fin r → ℝ}
    (hx : x ∈ closedBall 0 1) : cellMap i x = closedMap i ⟨x,hx⟩ := by simp [cellMap,hx]

private theorem closed_image {d r : ℕ} (i : cellIndices d r) :
    cellMap i '' closedBall 0 1 = Set.range (flagDisk i.val) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨param i ⟨x,hx⟩,(cellMap_closed i hx).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,e⟩ := (cellCoords d r i).surjective z.val
    have hx : x ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff,← cellCoords_norm d r i x,e]
      exact mem_closedBall_zero_iff.mp z.property
    exact ⟨x,hx,(cellMap_closed i hx).trans (congrArg (flagDisk i.val) (Subtype.ext e))⟩

private theorem open_unique {d r : ℕ} (i : cellIndices d r) {x y : Fin r → ℝ}
    (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1) (he : cellMap i x = cellMap i y) : x = y := by
  let a := param i ⟨x,ball_subset_closedBall hx⟩
  let b := param i ⟨y,hy⟩
  rw [cellMap_closed i (ball_subset_closedBall hx),cellMap_closed i hy] at he
  have hp : characteristic _ a = characteristic _ b :=
    Subtype.ext (padMatrix_inj (Nat.le_of_lt_succ i.val.isLt) he)
  have ha : ‖a.val‖ < 1 := (cellCoords_norm d r i x).trans_lt (mem_ball_zero_iff.mp hx)
  have hb : ‖b.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp b.property) fun h =>
    ha.ne ((characteristic_on_boundary_iff a).mp (hp ▸ (characteristic_on_boundary_iff b).mpr h))
  have eo : openCellHomeomorph i.val.val ⟨a.val,mem_ball_zero_iff.mpr ha⟩ =
    openCellHomeomorph i.val.val ⟨b.val,mem_ball_zero_iff.mpr hb⟩ := Subtype.ext hp
  exact (cellCoords d r i).injective (congrArg Subtype.val ((openCellHomeomorph _).injective eo))

private def partialCell (d r : ℕ) (i : cellIndices d r) : PartialEquiv (Fin r → ℝ) (HSpace d) :=
  Set.InjOn.toPartialEquiv (cellMap i) (ball 0 1) fun _ hx _ hy =>
    open_unique i hx (ball_subset_closedBall hy)

private theorem cell_cont (d r : ℕ) (i : cellIndices d r) :
    ContinuousOn (cellMap i) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (closedMap_cont i).congr (fun x => (cellMap_closed i x.property).symm)

private theorem cell_inv_cont (d r : ℕ) (i : cellIndices d r) :
    ContinuousOn (partialCell d r i).symm (partialCell d r i).target := by
  let f := closedMap i
  let P := partialCell d r i
  let g := P.target.restrictPreimage f
  have hf : Continuous f := closedMap_cont i
  have hg : IsQuotientMap g := by
    apply ((hf.isClosedMap).restrictPreimage _).isQuotientMap hf.restrictPreimage
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,he⟩ : ∃ x ∈ ball 0 1, cellMap i x = y := hy
    let z : ↥(closedBall (0 : Fin r → ℝ) 1) := ⟨x,ball_subset_closedBall hx⟩
    have hz : f z = y := (cellMap_closed i z.property).symm.trans he
    exact ⟨⟨z,show f z ∈ P.target by rw [hz]; exact ⟨x,hx,he⟩⟩,Subtype.ext hz⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hg.continuous_iff.mpr
  apply (continuous_subtype_val.comp continuous_subtype_val).congr
  intro x
  obtain ⟨a,ha,hea⟩ : ∃ a ∈ ball 0 1, cellMap i a = f x.val := x.property
  have eqx : a = x.val.val := open_unique i ha x.val.property
    (hea.trans (cellMap_closed i x.val.property).symm)
  subst a
  exact (P.left_inv ha).symm.trans (congrArg P.symm hea)

private theorem open_lift {d r : ℕ} (i : cellIndices d r) {x : Fin r → ℝ} (hx : x ∈ ball 0 1) :
    ∃ u : Fin (d+1) → ℂ, u ≠ 0 ∧ projPt u = cellMap i x ∧ u i.val ≠ 0 ∧
        ∀ t, i.val < t → u t = 0 := by
  let z := param i ⟨x,ball_subset_closedBall hx⟩
  obtain ⟨u,hu,he⟩ := (characteristic _ z).property
  have h := Nat.le_of_lt_succ i.val.isLt
  have hn : ‖z.val‖ < 1 := (cellCoords_norm _ _ i x).trans_lt (mem_ball_zero_iff.mp hx)
  have hl : u (Fin.last i.val.val) ≠ 0 := fun e =>
    hn.ne ((characteristic_on_boundary_iff z).mp ⟨u,hu,he,e⟩)
  refine ⟨pad u,pad_ne (Nat.succ_le_succ h) hu, (proj_pad h u).trans
    ((congrArg padMatrix he).trans (cellMap_closed i (ball_subset_closedBall hx)).symm), ?_, ?_⟩
  · exact (show pad u i.val = u (Fin.last i.val.val) from dif_pos (Nat.lt_succ_self _)).symm ▸ hl
  · intro t ht
    exact dif_neg (by change i.val.val < t.val at ht; omega)

private theorem disjoint_open (d : ℕ) : (univ : Set (Σ r, cellIndices d r)).PairwiseDisjoint
    (fun ni => cellMap ni.2 '' ball 0 1) := by
  rintro ⟨r,i⟩ _ ⟨s,j⟩ _ hne
  apply Set.disjoint_left.mpr
  rintro y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
  obtain ⟨u,hu,eu,hi,hI⟩ := open_lift i ha
  obtain ⟨v,hv,ev,hj,hJ⟩ := open_lift j hb
  have e : projPt u = projPt v := (eu.trans ea).trans (ev.trans eb).symm
  have eq : i.val = j.val := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨c, E⟩ := scalar_multiple_of_projPt_eq hv e
      exact hi (by rw [E]; simp [Pi.smul_apply,hJ _ h])
    · by_contra! h
      obtain ⟨c, E⟩ := scalar_multiple_of_projPt_eq hu e.symm
      exact hj (by rw [E]; simp [Pi.smul_apply,hI _ h])
  have er : r = s := i.property.symm.trans ((congrArg (fun l : Fin (d+1) => 2*l.val) eq).trans j.property)
  subst s
  exact hne (congrArg (Sigma.mk r) (Subtype.ext eq))

private theorem cell_attaches (d r : ℕ) (i : cellIndices d r) :
    MapsTo (cellMap i) (sphere 0 1) (⋃ (m < r) (j : cellIndices d m), cellMap j '' closedBall 0 1) := by
  intro x hx
  let z := param i ⟨x,sphere_subset_closedBall hx⟩
  have hn : ‖z.val‖ = 1 := (cellCoords_norm _ _ i x).trans (mem_sphere_zero_iff_norm.mp hx)
  obtain ⟨u,hu,he,hl⟩ := (characteristic_on_boundary_iff z).mpr hn
  have ip : 0 < i.val.val := by
    by_contra! h
    apply hu
    funext t
    have : t = Fin.last i.val.val := Fin.ext (by have := t.isLt; simp; omega)
    rw [this]
    exact hl
  let j : Fin (d+1) := ⟨i.val.val-1,by have := i.val.isLt; omega⟩
  let J : cellIndices d (2*j.val) := ⟨j,rfl⟩
  refine Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨(show 2*j.val < r by
    have := i.property; dsimp [j]; omega),Set.mem_iUnion.mpr ⟨J,?_⟩⟩⟩
  rw [closed_image,flagDisk_range]
  have h := Nat.le_of_lt_succ i.val.isLt
  refine ⟨pad u,pad_ne (Nat.succ_le_succ h) hu,(proj_pad h u).trans
    ((congrArg padMatrix he).trans (cellMap_closed i (sphere_subset_closedBall hx)).symm),?_⟩
  intro t ht
  change i.val.val - 1 < t.val at ht
  by_cases e : t.val < i.val.val+1
  · rw [pad,dif_pos e]
    exact (congrArg u (Fin.ext (by simp; omega))).trans hl
  · exact dif_neg e

private theorem cells_cover (d : ℕ) : ⋃ (r : ℕ) (i : cellIndices d r), cellMap i '' closedBall 0 1 = points d := by
  ext x
  simp only [Set.mem_iUnion,closed_image,flagDisk_range]
  constructor
  · rintro ⟨_,_,u,hu,e,_⟩
    exact ⟨u,hu,e⟩
  · rintro ⟨u,hu,e⟩
    refine ⟨2*d,⟨Fin.last d,rfl⟩,u,hu,e,?_⟩
    intro t ht
    exact (not_lt_of_ge (Fin.le_last t) ht).elim

private theorem cells_bounded (d : ℕ) : ∀ᶠ r in Filter.atTop, IsEmpty (cellIndices d r) :=
  Filter.eventually_atTop.mpr ⟨2*d+1,fun r hr => ⟨fun ⟨i,hi⟩ => by have := i.isLt; omega⟩⟩

/-- The finite CW structure on the actual projector carrier of complex projective d-space. -/
@[instance_reducible] def projectiveCW (d : ℕ) : CWComplex (points d) :=
  CWComplex.mkFinite _ (cellIndices d) (partialCell d) (cells_bounded d)
    (fun _ => inferInstance) (fun _ _ => rfl) (cell_cont d) (cell_inv_cont d)
    (disjoint_open d) (cell_attaches d) (cells_cover d)

theorem projectiveCW_finite (d : ℕ) :
    letI := projectiveCW d
    CWComplex.Finite (points d) := by
  let _ := projectiveCW d
  exact { eventually_isEmpty_cell := cells_bounded d
          finite_cell := fun r => (inferInstance : Finite (cellIndices d r)) }

/-- The closed 2i-cell is exactly the coordinate flag ℙⁱ in ℙᵈ. -/
theorem closedCell_iff (d r : ℕ) (i : cellIndices d r) (x : HSpace d) :
    letI := projectiveCW d
    x ∈ RelCWComplex.closedCell (C := points d) r i ↔
      ∃ u : Fin (d+1) → ℂ, u ≠ 0 ∧ projPt u = x ∧ ∀ a, i.val < a → u a = 0 := by
  let _ := projectiveCW d
  change x ∈ cellMap i '' closedBall 0 1 ↔ _
  rw [closed_image,flagDisk_range]

theorem closedCell_coordinates (d r : ℕ) (i : cellIndices d r) {x : HSpace d} :
    letI := projectiveCW d
    x ∈ RelCWComplex.closedCell (C := points d) r i →
      ∃ u : Fin (d+1) → ℂ, u ≠ 0 ∧ projPt u = x ∧ ∀ a, i.val < a → u a = 0 :=
  (closedCell_iff d r i x).mp

end
end OMA.ProjectiveCW
