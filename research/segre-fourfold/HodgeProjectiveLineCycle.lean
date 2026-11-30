import HodgeSurfaceCarriers
import HodgeRulingClasses

namespace OMA.ProjectiveLineCycle

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreProducts
open scoped BigOperators

noncomputable def triangleMin (t : BarySimplex 2) : ℝ := min (t.val 0) (min (t.val 1) (t.val 2))

theorem triangleMin_nonneg (t : BarySimplex 2) : 0 ≤ triangleMin t :=
  le_min (t.property.1 0) (le_min (t.property.1 1) (t.property.1 2))

theorem triangleMin_le (t : BarySimplex 2) (i : Fin 3) : triangleMin t ≤ t.val i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem triangleMin_attained (t : BarySimplex 2) : ∃ i : Fin 3, t.val i = triangleMin t := by
  unfold triangleMin
  rcases le_total (t.val 0) (min (t.val 1) (t.val 2)) with h|h
  · exact ⟨0,(min_eq_left h).symm⟩
  · rw [min_eq_right h]
    rcases le_total (t.val 1) (t.val 2) with k|k
    · exact ⟨1,(min_eq_left k).symm⟩
    · exact ⟨2,(min_eq_right k).symm⟩

theorem triangle_sum (t : BarySimplex 2) : t.val 0 + t.val 1 + t.val 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using t.property.2

noncomputable def lift (t : BarySimplex 2) : Fin 3 → ℂ :=
  ![Complex.mk (t.val 1-t.val 0) (t.val 2-t.val 0), (triangleMin t : ℂ), 0]

theorem lift_ne_zero (t : BarySimplex 2) : lift t ≠ 0 := by
  intro h
  have e : Complex.mk (t.val 1-t.val 0) (t.val 2-t.val 0) = 0 := congrFun h 0
  have m : (triangleMin t : ℂ) = 0 := congrFun h 1
  have m0 : triangleMin t = 0 := Complex.ofReal_eq_zero.mp m
  have ere : t.val 1 - t.val 0 = 0 := congrArg Complex.re e
  have eim : t.val 2 - t.val 0 = 0 := congrArg Complex.im e
  have e1 := sub_eq_zero.mp ere
  have e2 := sub_eq_zero.mp eim
  simp only [triangleMin,e1,e2,min_self] at m0
  linarith [triangle_sum t]

theorem projector_scale_invariant {n : ℕ} (v : Fin (n+1) → ℂ) {a : ℂ} (ha : a ≠ 0) :
    projPt (a • v) = projPt v := by
  have hs : star a ≠ 0 := by simpa using ha
  have hf (i j : Fin (n+1)) : (a*v i)*star (a*v j) = (a*star a)*(v i*star (v j)) := by
    rw [star_mul]; ring
  funext ij
  change (a*v ij.1)*star (a*v ij.2)/(∑ j, (a*v j)*star (a*v j)) = _
  simp only [hf, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_ne_zero ha hs)

private theorem denominator_ne (t : BarySimplex 2) : (∑ j, lift t j * star (lift t j)) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, lift t i ≠ 0 := by by_contra! h; exact lift_ne_zero t (funext h)
  have hp : 0 < ∑ j, Complex.normSq (lift t j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def,Complex.mul_conj, ← Complex.ofReal_sum,
    ne_eq,Complex.ofReal_eq_zero] using hp.ne'

/-- A single singular triangle parametrizes the line. The point at infinity occurs
precisely on the three boundary edges. -/
noncomputable def lineSimplex : Simplex 2 (HSpace 2) := ⟨fun t => projPt (lift t), by
  have coord (i : Fin 3) : Continuous (fun t : BarySimplex 2 => t.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have cont (i : Fin 3) : Continuous (fun t : BarySimplex 2 => lift t i) := by
    fin_cases i
    · change Continuous (fun t : BarySimplex 2 => Complex.mk (t.val 1-t.val 0) (t.val 2-t.val 0))
      have e (a b : ℝ) : Complex.mk a b = (a:ℂ) + (b:ℂ)*Complex.I := by
        apply Complex.ext <;> simp
      simp_rw [e]
      exact (Complex.continuous_ofReal.comp ((coord 1).sub (coord 0))).add
        ((Complex.continuous_ofReal.comp ((coord 2).sub (coord 0))).mul continuous_const)
    · exact Complex.continuous_ofReal.comp ((coord 0).min ((coord 1).min (coord 2)))
    · exact continuous_const
  apply continuous_pi
  intro ij
  exact ((cont ij.1).mul (cont ij.2).star).div
    (continuous_finsetSum _ fun i _ => (cont i).mul (cont i).star) denominator_ne⟩

noncomputable def infinityPoint : HSpace 2 := projPt (![1,0,0] : Fin 3 → ℂ)

theorem lineSimplex_mem (t : BarySimplex 2) : lineSimplex t ∈ planeCoordinates {0,1} := by
  refine ⟨lift t,lift_ne_zero t,rfl,?_⟩
  intro i hi
  fin_cases i <;> simp_all [lift]

theorem lineSimplex_eq_infinity_iff (t : BarySimplex 2) :
    lineSimplex t = infinityPoint ↔ triangleMin t = 0 := by
  have hinf : (![1,0,0] : Fin 3 → ℂ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  constructor
  · intro h
    obtain ⟨r,hr⟩ := scalar_multiple_of_projPt_eq hinf (show projPt (lift t) = _ from h)
    have hm : (triangleMin t : ℂ) = r * 0 := congrFun hr 1
    simpa using hm
  · intro h
    have e : lift t = (lift t 0) • (![1,0,0] : Fin 3 → ℂ) := by
      funext i
      fin_cases i <;> simp [lift,h]
    have hn : lift t 0 ≠ 0 := by
      intro k
      exact lift_ne_zero t (by simpa [k] using e)
    exact (congrArg (projPt (n := 2)) e).trans (projector_scale_invariant _ hn)

theorem lineSimplex_face (i : Fin 3) : simplexFace lineSimplex i = ContinuousMap.const _ infinityPoint := by
  ext u : 1
  apply (lineSimplex_eq_infinity_iff _).mpr
  let t := _root_.stdSimplex.map i.succAbove u
  apply le_antisymm _ (triangleMin_nonneg t)
  apply le_trans (triangleMin_le t i)
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove u.val) i ≤ 0
  simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

/-- Away from the boundary, the projector uniquely determines all three
barycentric coordinates. Two proportional homogeneous lifts have a positive real
scale, and the minimum of the coordinates fixes their additive offset. -/
theorem lineSimplex_inj_of_pos {s t : BarySimplex 2} (hs : 0 < triangleMin s)
    (ht : 0 < triangleMin t) (h : lineSimplex s = lineSimplex t) : s = t := by
  obtain ⟨r,e⟩ := scalar_multiple_of_projPt_eq (lift_ne_zero t) (show projPt (lift s) = _ from h)
  have em : (triangleMin s : ℂ) = r * (triangleMin t : ℂ) := congrFun e 1
  have ei : (0 : ℝ) = r.im * triangleMin t := by
    simpa using congrArg Complex.im em
  have er : triangleMin s = r.re * triangleMin t := by
    simpa using congrArg Complex.re em
  have hi : r.im = 0 := (mul_eq_zero.mp ei.symm).resolve_right ht.ne'
  have hr : 0 ≤ r.re := by
    by_contra! hn
    exact (mul_neg_of_neg_of_pos hn ht).not_gt (er ▸ hs)
  have ec : Complex.mk (s.val 1 - s.val 0) (s.val 2 - s.val 0) =
      r * Complex.mk (t.val 1 - t.val 0) (t.val 2 - t.val 0) := congrFun e 0
  have e₁ : s.val 1 - s.val 0 = r.re * (t.val 1 - t.val 0) := by
    simpa [Complex.mul_re, hi] using congrArg Complex.re ec
  have e₂ : s.val 2 - s.val 0 = r.re * (t.val 2 - t.val 0) := by
    simpa [Complex.mul_im, hi] using congrArg Complex.im ec
  let d := s.val 0 - r.re * t.val 0
  have eqi (i : Fin 3) : s.val i = r.re * t.val i + d := by
    fin_cases i
    · change s.val 0 = r.re * t.val 0 + (s.val 0 - r.re * t.val 0)
      ring
    · change s.val 1 = r.re * t.val 1 + (s.val 0 - r.re * t.val 0)
      linear_combination e₁
    · change s.val 2 = r.re * t.val 2 + (s.val 0 - r.re * t.val 0)
      linear_combination e₂
  obtain ⟨i, eis⟩ := triangleMin_attained s
  obtain ⟨j, ejt⟩ := triangleMin_attained t
  have ei' := eqi i
  have ej' := eqi j
  rw [eis,er] at ei'
  rw [ejt,← er] at ej'
  have d0 : d = 0 := by
    have h₁ := mul_le_mul_of_nonneg_left (triangleMin_le t i) hr
    have h₂ := triangleMin_le s j
    linarith
  have scale (k : Fin 3) : s.val k = r.re * t.val k := by simpa [d0] using eqi k
  have total := triangle_sum s
  rw [scale 0,scale 1,scale 2,← mul_add,← mul_add,triangle_sum,mul_one] at total
  apply Subtype.ext
  funext k
  simpa [total] using scale k

/-- Subtract the constant triangle, whose three faces equal those of lineSimplex.
This is an actual cycle in the unnormalized supported chain convention. -/
noncomputable def explicitLineCycle : twoCycles (planeCoordinates {0,1}) :=
  ⟨unitChain lineSimplex - unitChain (ContinuousMap.const _ infinityPoint),
    (chainsIn _ 2).sub_mem (unitChain_in _ lineSimplex_mem)
      (unitChain_in _ (fun _ => ⟨![1,0,0], fun e => one_ne_zero (congrFun e 0), rfl,
        by intro i hi; fin_cases i <;> simp_all⟩)), by
      change boundary 1 (unitChain lineSimplex - unitChain (ContinuousMap.const _ infinityPoint)) = 0
      rw [map_sub,unit_boundary2,unit_boundary2]
      simp only [lineSimplex_face]
      exact sub_self _⟩

theorem lineSimplex_ne_constant : lineSimplex ≠ ContinuousMap.const _ infinityPoint := by
  let center : BarySimplex 2 := ⟨fun _ => 1/3, fun _ => by norm_num,
    by norm_num [Fin.sum_univ_succ]⟩
  have hp : 0 < triangleMin center := by norm_num [triangleMin,center]
  intro e
  apply hp.ne'
  apply (lineSimplex_eq_infinity_iff center).mp
  rw [e]
  rfl

theorem explicitLineCycle_chain_ne_zero : explicitLineCycle.val ≠ 0 := by
  classical
  intro e
  have z := DFunLike.congr_fun e lineSimplex
  change explicitLineCycle.val lineSimplex = 0 at z
  simp [explicitLineCycle,unitChain,lineSimplex_ne_constant,Ne.symm lineSimplex_ne_constant] at z

/-- The single-factor degree check for this named cycle asks for one normalized
triangle evaluation. The subtracted constant triangle contributes zero. -/
theorem explicitLineCycle_value (φ : Simplex 2 (HSpace 2) → ℚ) :
    OMA.SegreChains.chainValue φ explicitLineCycle.val = OMA.SegreChains.normalizeTwo φ lineSimplex := by
  rw [← OMA.SegreChains.normalization_on_cycle φ explicitLineCycle.val explicitLineCycle.property.2]
  change OMA.SegreChains.chainValue (OMA.SegreChains.normalizeTwo φ)
    (unitChain lineSimplex - unitChain (ContinuousMap.const _ infinityPoint)) = _
  rw [map_sub,unitChain,unitChain,OMA.SegreChains.chainValue_single,OMA.SegreChains.chainValue_single]
  have zeroConst : OMA.SegreChains.normalizeTwo φ (ContinuousMap.const _ infinityPoint) = 0 :=
    sub_self _
  simp [zeroConst]

end OMA.ProjectiveLineCycle
