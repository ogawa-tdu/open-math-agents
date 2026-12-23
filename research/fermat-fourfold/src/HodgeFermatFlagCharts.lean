import HodgeFermatFlagChartsAffine

/-! The coordinate flag on the official cubic and its successive relative
groups. After excising the preceding open stratum, a coordinate chart
identifies the deleted pair with the trivial normal bundle of a Fermat fibre. -/
namespace OMA.FermatFourfold.Pham.Flag

open CategoryTheory OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells
open OMA.SingularComparison OMA.HolomorphicSurface AffineSkeleton
noncomputable section

def stage (j : ℕ) : Set (HSpace 5) := {x | x ∈ cubic ∧ ∃ i : Fin 6, j ≤ i.val ∧ x (i,i) ≠ 0}
theorem step (j : ℕ) : stage (j+1) ⊆ stage j :=
  fun _ ⟨hx,i,hi,hd⟩ => ⟨hx,i,(Nat.le_succ j).trans hi,hd⟩

private def tailSet (j : ℕ) : Set (stage j) := (Subtype.val : stage j → HSpace 5) ⁻¹' stage (j+1)

private theorem tail_open (j : ℕ) : IsOpen (tailSet j) := by
  have he : tailSet j = ⋃ i : {i : Fin 6 // j+1 ≤ i.val}, {x : stage j | x.val (i.val,i.val) ≠ 0} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨_,i,hi,hd⟩
      exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hd⟩
    · intro hx
      obtain ⟨i,hd⟩ := Set.mem_iUnion.mp hx
      exact ⟨x.property.1,i.val,i.property,hd⟩
  rw [he]
  exact isOpen_iUnion fun i => isClosed_singleton.isOpen_compl.preimage
    ((continuous_apply (i.val,i.val)).comp continuous_subtype_val)

private abbrev pivot (j k : ℕ) (h : j+k=5) : Fin 6 := ⟨j,by omega⟩
private abbrev swap (j k : ℕ) (h : j+k=5) := Equiv.swap (pivot j k h) (Fin.last 5)
private abbrev perm (j k : ℕ) (h : j+k=5) := StandardPlaneNormal.permCubic (swap j k h)
private def pivotWindow (j k : ℕ) (h : j+k=5) : Set (stage j) :=
  {x | x.val (pivot j k h,pivot j k h) ≠ 0}

theorem lastChart_iff_diag {x : HSpace 5} (hx : x ∈ cubic) :
    x ∈ lastChart ↔ x (Fin.last 5,Fin.last 5) ≠ 0 := by
  obtain ⟨u,hu,rfl,hF⟩ := hx
  have hd := projPt_den_ne_zero hu
  constructor
  · intro h
    have hl : u (Fin.last 5) ≠ 0 := fun hz => h.2.2 ⟨u,hu,rfl,hz⟩
    exact div_ne_zero (mul_ne_zero hl (by simpa using hl)) hd
  · intro h
    refine ⟨⟨u,hu,rfl,hF⟩,⟨u,hu,rfl⟩,?_⟩
    rintro ⟨v,hv,he,hz⟩
    apply h
    rw [← he]
    simp only [projPt,hz,zero_mul,zero_div]

private def toLast (j k : ℕ) (h : j+k=5) : pivotWindow j k h ≃ₜ lastChart := by
  let σ := swap j k h
  let g := perm j k h
  have last (x : cubic) : (g x).val (Fin.last 5,Fin.last 5) = x.val (pivot j k h,pivot j k h) := by
    change x.val (σ (Fin.last 5),σ (Fin.last 5)) = _
    simp [σ,swap]
  have piv (x : cubic) : (g.symm x).val (pivot j k h,pivot j k h) = x.val (Fin.last 5,Fin.last 5) := by
    change x.val (σ.symm (pivot j k h),σ.symm (pivot j k h)) = _
    simp [σ,swap]
  let into (x : pivotWindow j k h) : cubic := ⟨x.val.val,x.val.property.1⟩
  let asCubic (x : lastChart) : cubic := ⟨x.val,x.property.1⟩
  let go (x : pivotWindow j k h) : lastChart := ⟨(g (into x)).val,
    (lastChart_iff_diag (g (into x)).property).mpr ((last (into x)).symm ▸ x.property)⟩
  have back (x : lastChart) : (g.symm (asCubic x)).val (pivot j k h,pivot j k h) ≠ 0 :=
    (piv (asCubic x)).symm ▸ (lastChart_iff_diag x.property.1).mp x.property
  let gi (x : lastChart) : pivotWindow j k h :=
    ⟨⟨(g.symm (asCubic x)).val,(g.symm (asCubic x)).property,pivot j k h,le_rfl,back x⟩,back x⟩
  refine ⟨⟨go,gi,fun x => Subtype.ext (Subtype.ext (congrArg (fun c : cubic => c.val) (g.symm_apply_apply (into x)))),
    fun x => Subtype.ext (congrArg (fun c : cubic => c.val) (g.apply_symm_apply (asCubic x)))⟩,?_,?_⟩
  · have hc : Continuous into := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (g.continuous.comp hc)
  · have hc : Continuous asCubic := continuous_subtype_val.subtype_mk _
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (g.symm.continuous.comp hc)

private theorem last_ratio_zero (x : lastChart) (i : Fin 5) :
    (lastChartEquiv x).val i ≠ 0 ↔ x.val (i.castSucc,i.castSucc) ≠ 0 := by
  obtain ⟨u,hu,he,_⟩ := x.property.1
  have hl : u (Fin.last 5) ≠ 0 := fun hz => x.property.2.2 ⟨u,hu,he,hz⟩
  have hd := projPt_den_ne_zero hu
  change -(x.val (i.castSucc,Fin.last 5)/x.val (Fin.last 5,Fin.last 5)) ≠ 0 ↔ _
  rw [← he]
  have hd' : (∑ j, u j * (starRingEnd ℂ) (u j)) ≠ 0 := hd
  have hl' : u 5 ≠ 0 := hl
  simp [projPt,hd',hl']

private theorem tail_image (j k : ℕ) (h : j+k=5) (i : Fin k) :
    j+1 ≤ ((swap j k h) (indices j k h (.inr i)).castSucc).val := by
  let a := (indices j k h (.inr i)).castSucc
  have ha : a.val = j + i.val := rfl
  have hlast : a ≠ Fin.last 5 := (Fin.castSucc_lt_last _).ne
  change j+1 ≤ ((Equiv.swap (pivot j k h) (Fin.last 5)) a).val
  by_cases hp : a = pivot j k h
  · rw [hp,Equiv.swap_apply_left]
    have hi := i.isLt
    change j+1 ≤ 5
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hp hlast]
    have hn : a.val ≠ j := fun eq => hp (Fin.ext eq)
    omega

private theorem tail_surj (j k : ℕ) (h : j+k=5) (a : Fin 6) (ha : j+1 ≤ a.val) :
    ∃ i : Fin k, (swap j k h) (indices j k h (.inr i)).castSucc = a := by
  by_cases hl : a = Fin.last 5
  · subst a
    have hk : 0 < k := by change j+1 ≤ 5 at ha; omega
    refine ⟨⟨0,hk⟩,?_⟩
    have e : (indices j k h (.inr ⟨0,hk⟩)).castSucc = pivot j k h := Fin.ext (Nat.add_zero j)
    rw [e,Equiv.swap_apply_left]
  · have hp : a ≠ pivot j k h := fun e => by have := congrArg Fin.val e; change a.val = j at this; omega
    have hi : a.val-j < k := by
      have hn : a.val ≠ 5 := fun e => hl (Fin.ext e)
      have := a.isLt
      omega
    refine ⟨⟨a.val-j,hi⟩,?_⟩
    have e : (indices j k h (.inr ⟨a.val-j,hi⟩)).castSucc = a := by
      apply Fin.ext
      change j + (a.val-j) = a.val
      omega
    rw [e,Equiv.swap_apply_of_ne_of_ne hp hl]

private def splitChart (j k : ℕ) (h : j+k=5) : pivotWindow j k h ≃ₜ Split j k :=
  ((toLast j k h).trans lastChartEquiv).trans (grouping j k h)

private theorem split_off (j k : ℕ) (h : j+k=5) (x : pivotWindow j k h) :
    x.val ∈ tailSet j ↔ splitChart j k h x ∈ offSplit j k := by
  have hi (i : Fin k) : (splitChart j k h x).val.2 i ≠ 0 ↔
      x.val.val ((swap j k h) (indices j k h (.inr i)).castSucc,
        (swap j k h) (indices j k h (.inr i)).castSucc) ≠ 0 :=
    last_ratio_zero (toLast j k h x) (indices j k h (.inr i))
  change (_ ∧ ∃ a : Fin 6, j+1 ≤ a.val ∧ x.val.val (a,a) ≠ 0) ↔ (splitChart j k h x).val.2 ≠ 0
  constructor
  · rintro ⟨_,a,ha,hd⟩ hn
    obtain ⟨i,rfl⟩ := tail_surj j k h a ha
    exact ((hi i).mpr hd) (congrFun hn i)
  · intro hn
    obtain ⟨i,hi'⟩ : ∃ i, (splitChart j k h x).val.2 i ≠ 0 := by
      by_contra! hz
      exact hn (funext hz)
    exact ⟨x.val.property.1,_,tail_image j k h i,(hi i).mp hi'⟩

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Limits.HasCoproducts.{0} C]

def relativeFlatIsoWith (M : C) (j k : ℕ) (h : j+k=5) (n : ℕ) :
    (Hatcher.Relative.homologyFunctor M n).obj
      (TopPair.ofSubsets (X := TopCat.of (HSpace 5)) (step j)) ≅
    (Hatcher.Relative.homologyFunctor M n).obj (LinePurity.flatPair (Fibre j) k) := by
  let F := Hatcher.Relative.homologyFunctor M n
  let c := splitChart j k h
  let e := c.trans (Homeomorph.Set.univ (Split j k)).symm
  refine F.mapIso (LinePurity.ambientPairIso (step j)) ≪≫
    LinePurity.chartHomologyIsoWith M (tail_open j) ?_ ?_ (offSplit_open j k) isOpen_univ
      (Set.subset_univ _) e (split_off j k h) n ≪≫ splitFlatIsoWith M j k n
  · exact isClosed_singleton.isOpen_compl.preimage ((continuous_apply _).comp continuous_subtype_val)
  · intro x hx
    obtain ⟨hc,a,ha,hd⟩ := x.property
    by_cases e : a.val = j
    · change x.val (pivot j k h,pivot j k h) ≠ 0
      rwa [← (show a = pivot j k h from Fin.ext e)]
    · exact (hx ⟨hc,a,by omega,hd⟩).elim

abbrev relativeFlatIso (j k : ℕ) (h : j+k=5) (n : ℕ) := relativeFlatIsoWith coeff j k h n

end
end OMA.FermatFourfold.Pham.Flag
