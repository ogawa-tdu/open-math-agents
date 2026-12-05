import HodgeFermatPhamSimplexHomotopy
import HodgeFermatPhamCyclicOrientation

/-! A choice of interior barycentric center does not change the local class. -/
namespace OMA.FermatFourfold.Pham.LocalChamber
open AlgebraicTopology CategoryTheory OMA.S_wp_hodge_conjecture OMA.SegreSkeleton
noncomputable section

abbrev Interior (q : BarySimplex 4) := ∀ i, 0 < q.val i

def blend (s : unitInterval) (x y : BarySimplex 4) : BarySimplex 4 :=
  ⟨fun i => (1-s.val)*x.val i + s.val*y.val i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (x.property.1 i))
      (mul_nonneg s.property.1 (y.property.1 i)), by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.property.2,y.property.2]
    ring⟩

@[simp] theorem blend_zero (x y : BarySimplex 4) : blend 0 x y = x := by
  ext i
  simp [blend]

@[simp] theorem blend_one (x y : BarySimplex 4) : blend 1 x y = y := by
  ext i
  simp [blend]

private theorem continuous_blend : Continuous (fun p : unitInterval × BarySimplex 4 × BarySimplex 4 =>
    blend p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous fun p : unitInterval × BarySimplex 4 × BarySimplex 4 =>
    (1-p.1.val)*p.2.1.val i + p.1.val*p.2.2.val i
  have ht : Continuous fun p : unitInterval × BarySimplex 4 × BarySimplex 4 => p.1.val :=
    continuous_subtype_val.comp continuous_fst
  have ev : Continuous fun x : BarySimplex 4 => x.val i := (continuous_apply i).comp continuous_subtype_val
  exact ((continuous_const.sub ht).mul (ev.comp (continuous_fst.comp continuous_snd))).add
    (ht.mul (ev.comp (continuous_snd.comp continuous_snd)))

private theorem blend_interior (s : unitInterval) (x y : BarySimplex 4) (hx : Interior x) (hy : Interior y) :
    Interior (blend s x y) := by
  intro i
  by_cases h : s.val = 0
  · simpa [blend,h] using hx i
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.property.2) (x.property.1 i))
    (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm h)) (hy i))

def recentered (q : BarySimplex 4) : Simplex 4 (Fin 4 → ℝ) :=
  ⟨fun t i => t.val i.succ - q.val i.succ,continuous_pi fun i =>
    ((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const⟩

theorem recentered_eq_zero (q t : BarySimplex 4) : recentered q t = 0 ↔ t = q := by
  constructor
  · intro e
    have h : affine t = affine q := funext fun j => sub_eq_zero.mp (congrFun e j)
    exact Subtype.ext ((bary_affine t).symm.trans ((congrArg bary h).trans (bary_affine q)))
  · rintro rfl
    funext i
    simp [recentered]

theorem recentered_boundary (q : BarySimplex 4) (hq : Interior q) :
    Set.MapsTo (recentered q) faces ({0}ᶜ : Set (Fin 4 → ℝ)) := by
  rintro t ⟨i,hi⟩ he
  obtain rfl := (recentered_eq_zero _ _).mp he
  exact (hq i).ne' hi

def centeredAt (q : BarySimplex 4) (hq : Interior q) :=
  simplexCycle (recentered q) (recentered_boundary q hq)

theorem centeredSimplexClass_at (q r : BarySimplex 4) (hq : Interior q) (hr : Interior r) :
    LocalChains.ofCycle (Set.subset_univ ({0}ᶜ : Set (Fin 4 → ℝ))) (centeredAt q hq) =
    LocalChains.ofCycle (Set.subset_univ _) (centeredAt r hr) := by
  let H : (recentered q).Homotopy (recentered r) := {
    toFun := fun p => recentered (blend p.1 q r) p.2
    continuous_toFun := by
      apply continuous_pi
      intro i
      change Continuous fun p : unitInterval × BarySimplex 4 =>
        p.2.val i.succ - ((1-p.1.val)*q.val i.succ+p.1.val*r.val i.succ)
      have ht : Continuous fun p : unitInterval × BarySimplex 4 => p.1.val :=
        continuous_subtype_val.comp continuous_fst
      exact (((continuous_apply i.succ).comp continuous_subtype_val).comp continuous_snd).sub
        (((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const))
    map_zero_left := by simp
    map_one_left := by simp }
  exact simplexClass_homotopy _ _ H fun t x =>
    recentered_boundary _ (blend_interior t q r hq hr) x.property

def shrink (q : BarySimplex 4) (s : unitInterval) : C(BarySimplex 4,BarySimplex 4) :=
  ⟨blend s q,continuous_blend.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

/-- A single positive scale puts the whole closed simplex inside any
specified neighborhood of its center. -/
theorem exists_shrink_into (q : BarySimplex 4) {W : Set (BarySimplex 4)} (hW : W ∈ nhds q) :
    ∃ s : unitInterval, 0 < s.val ∧ ∀ t, shrink q s t ∈ W := by
  obtain ⟨O,hOW,hO,hq⟩ := mem_nhds_iff.mp hW
  let F : unitInterval × BarySimplex 4 → BarySimplex 4 := fun p => shrink q p.1 p.2
  have hF : Continuous F := continuous_blend.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hbase : ({0} : Set unitInterval) ×ˢ (Set.univ : Set (BarySimplex 4)) ⊆ F ⁻¹' O := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    simpa only [Set.mem_preimage,F,shrink,ContinuousMap.coe_mk,blend_zero] using hq
  obtain ⟨U,V,hU,_,hu,hv,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hO.preimage hF) hbase
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (Set.mem_singleton 0)))
  let s : unitInterval := ⟨min d 1 / 2,⟨by positivity,by linarith [min_le_right d (1:ℝ)]⟩⟩
  have hs : 0 < s.val := half_pos (lt_min hd zero_lt_one)
  have hd' : s ∈ Metric.ball 0 d := by
    change dist (min d 1 / 2 : ℝ) 0 < d
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]
    change min d 1 / 2 < d
    linarith [min_le_left d (1:ℝ)]
  exact ⟨s,hs,fun t => hOW (hprod (Set.mk_mem_prod (hball hd') (hv (Set.mem_univ t))))⟩

private theorem shrink_boundary_ne {q : BarySimplex 4} (hq : Interior q) (s : unitInterval)
    (hs : 0 < s.val) {x : BarySimplex 4} (hx : x ∈ faces) : shrink q s x ≠ q := by
  obtain ⟨i,hi⟩ := hx
  intro h
  have e := congrArg (fun z : BarySimplex 4 => z.val i) h
  change (1-s.val)*q.val i + s.val*x.val i = q.val i at e
  rw [hi,mul_zero,add_zero] at e
  nlinarith [mul_pos hs (hq i)]

variable {E : Type} [TopologicalSpace E]

/-- A simplex with a unique preimage of the puncture may be shrunk by any
positive factor about that preimage, preserving its actual relative class. -/
theorem simplexClass_shrink (f : Simplex 4 E) (p : E) (q : BarySimplex 4) (hq : Interior q)
    (h : ∀ t, f t = p → t = q) (s : unitInterval) (hs : 0 < s.val) :
    let away : ∀ {t : BarySimplex 4}, t ≠ q → f t ∈ ({p}ᶜ : Set E) := fun {t} hne he => hne (h t he)
    let hf : Set.MapsTo f faces ({p}ᶜ : Set E) := fun _ ⟨i,hi⟩ => away (fun he => (hq i).ne' (he ▸ hi))
    let hg : Set.MapsTo (f.comp (shrink q s)) faces ({p}ᶜ : Set E) :=
      fun _ hx => away (shrink_boundary_ne hq s hs hx)
    LocalChains.ofCycle (Set.subset_univ _) (simplexCycle f hf) =
    LocalChains.ofCycle (Set.subset_univ _) (simplexCycle (f.comp (shrink q s)) hg) := by
  intro away hf hg
  let scale (t : unitInterval) : unitInterval := ⟨(1-t.val)+t.val*s.val,by
    constructor
    · exact add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 s.property.1)
    · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr s.property.2)]⟩
  have hpos (t : unitInterval) : 0 < (scale t).val := by
    by_cases e : t.val = 0
    · simp [scale,e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm e)) hs)
  have hscale : Continuous scale := by unfold scale; fun_prop
  let H : f.Homotopy (f.comp (shrink q s)) := {
    toFun := fun z => f (shrink q (scale z.1) z.2)
    continuous_toFun := f.continuous.comp (continuous_blend.comp ((hscale.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)))
    map_zero_left := fun x => by
      have e : scale 0 = 1 := Subtype.ext (by simp [scale])
      change f (blend (scale 0) q x) = f x
      rw [e,blend_one]
    map_one_left := fun x => by
      have e : scale 1 = s := Subtype.ext (by simp [scale])
      rw [e]; rfl }
  exact simplexClass_homotopy hf hg H fun t x =>
    away (shrink_boundary_ne hq (scale t) (hpos t) x.property)

end
end OMA.FermatFourfold.Pham.LocalChamber
