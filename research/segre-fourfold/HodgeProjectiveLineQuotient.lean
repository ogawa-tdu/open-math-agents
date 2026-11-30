import HodgeProjectiveLineCycle

namespace OMA.ProjectiveLineCycle
open OMA.S_wp_hodge_conjecture OMA.SegreGeometry

/-- Finite affine coordinates have an explicit inverse barycentric parametrization. -/
theorem affinePoint_preimage (z : ℂ) :
    ∃ t : BarySimplex 2, 0 < triangleMin t ∧ lineSimplex t = projPt (![z,1,0] : Fin 3 → ℂ) := by
  let k := min 0 (min z.re z.im)
  let w : Fin 3 → ℝ := ![1-k,1-k+z.re,1-k+z.im]
  have hk0 : k ≤ 0 := min_le_left _ _
  have hkx : k ≤ z.re := (min_le_right _ _).trans (min_le_left _ _)
  have hky : k ≤ z.im := (min_le_right _ _).trans (min_le_right _ _)
  have hw (i : Fin 3) : 1 ≤ w i := by fin_cases i <;> dsimp [w] <;> linarith
  have hmin : ∃ i, w i = 1 := by
    by_cases h : (0 : ℝ) ≤ min z.re z.im
    · exact ⟨0,by simp [w,k,min_eq_left h]⟩
    · have hk : k = min z.re z.im := min_eq_right (le_of_not_ge h)
      rcases le_total z.re z.im with hxy | hyx
      · exact ⟨1,by simp [w,hk,min_eq_left hxy]⟩
      · exact ⟨2,by change 1-k+z.im=1; rw [hk,min_eq_right hyx]; ring⟩
  let D := ∑ i, w i
  have hD : 0 < D := Finset.sum_pos (fun i _ => lt_of_lt_of_le zero_lt_one (hw i))
    Finset.univ_nonempty
  let t : BarySimplex 2 := ⟨fun i => w i / D, fun i => div_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (hw i)) hD.le,
    by rw [← Finset.sum_div]; exact div_self hD.ne'⟩
  have hm : triangleMin t = 1/D := by
    obtain ⟨i,hi⟩ := hmin
    obtain ⟨j,hj⟩ := triangleMin_attained t
    refine le_antisymm ?_ ?_
    · have e := triangleMin_le t i
      change triangleMin t ≤ w i / D at e
      rwa [hi] at e
    · rw [← hj]
      exact div_le_div_of_nonneg_right (hw j) hD.le
  have hn : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hl : lift t = ((D:ℂ)⁻¹) • (![z,1,0] : Fin 3 → ℂ) := by
    funext i
    fin_cases i
    · change Complex.mk ((1-k+z.re)/D-(1-k)/D) ((1-k+z.im)/D-(1-k)/D) = (D:ℂ)⁻¹*z
      rw [← Complex.ofReal_inv]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
    · change (triangleMin t : ℂ) = (D:ℂ)⁻¹*1
      rw [hm]
      simp [one_div]
    · change (0:ℂ) = (D:ℂ)⁻¹*0
      simp
  refine ⟨t, hm ▸ one_div_pos.mpr hD, ?_⟩
  exact (congrArg (projPt (n:=2)) hl).trans (projector_scale_invariant _ (inv_ne_zero hn))

noncomputable def parameterToLine : C(BarySimplex 2, ↥(planeCoordinates {0,1})) :=
  ⟨fun t => ⟨lineSimplex t,lineSimplex_mem t⟩,lineSimplex.continuous.subtype_mk _⟩

theorem parameterToLine_surjective : Function.Surjective parameterToLine := by
  rintro ⟨x, v, hv, rfl, hline⟩
  have hz := hline 2 (by decide)
  by_cases h : v 1 = 0
  · have he : v = v 0 • (![1,0,0] : Fin 3 → ℂ) := by
      funext i
      fin_cases i <;> simp_all
    have hv0 : v 0 ≠ 0 := by intro h0; exact hv (by simpa [h0] using he)
    refine ⟨_root_.stdSimplex.vertex (0 : Fin 3), Subtype.ext ?_⟩
    apply Eq.trans ((lineSimplex_eq_infinity_iff _).mpr (by simp [triangleMin]))
    exact ((congrArg (projPt (n:=2)) he).trans (projector_scale_invariant _ hv0)).symm
  · let z := v 0 / v 1
    obtain ⟨t,_,ht⟩ := affinePoint_preimage z
    have he : v = v 1 • (![z,1,0] : Fin 3 → ℂ) := by
      funext i
      fin_cases i
      · change v 0 = v 1 * (v 0 / v 1)
        field_simp
      · change v 1 = v 1 * 1
        simp
      · change v 2 = v 1 * 0
        simp [hz]
    exact ⟨t, Subtype.ext (ht.trans ((congrArg (projPt (n:=2)) he).trans
      (projector_scale_invariant _ h)).symm)⟩

theorem triangleMin_zero_iff (t : BarySimplex 2) : triangleMin t = 0 ↔ ∃ i, t.val i = 0 := by
  constructor
  · intro h; obtain ⟨i,hi⟩ := triangleMin_attained t; exact ⟨i,hi.trans h⟩
  · rintro ⟨i,hi⟩
    exact le_antisymm ((triangleMin_le t i).trans hi.le) (triangleMin_nonneg t)

theorem lineSimplex_fiber_iff (s t : BarySimplex 2) :
    lineSimplex s = lineSimplex t ↔ s = t ∨ (triangleMin s = 0 ∧ triangleMin t = 0) := by
  constructor
  · intro h
    by_cases hs : triangleMin s = 0
    · exact Or.inr ⟨hs,(lineSimplex_eq_infinity_iff t).mp
        (h.symm.trans ((lineSimplex_eq_infinity_iff s).mpr hs))⟩
    · have ht : triangleMin t ≠ 0 := fun ht => hs ((lineSimplex_eq_infinity_iff s).mp
        (h.trans ((lineSimplex_eq_infinity_iff t).mpr ht)))
      exact Or.inl (lineSimplex_inj_of_pos (lt_of_le_of_ne (triangleMin_nonneg s) (Ne.symm hs))
        (lt_of_le_of_ne (triangleMin_nonneg t) (Ne.symm ht)) h)
  · rintro (rfl | ⟨hs,ht⟩)
    · rfl
    · exact ((lineSimplex_eq_infinity_iff s).mpr hs).trans ((lineSimplex_eq_infinity_iff t).mpr ht).symm

/-- The standard relation defining the closed triangle with its boundary collapsed. -/
def collapseTriangleBoundary : Setoid (BarySimplex 2) where
  r s t := s = t ∨ (triangleMin s = 0 ∧ triangleMin t = 0)
  iseqv := ⟨fun _ => Or.inl rfl, fun h =>
    (lineSimplex_fiber_iff _ _).mp ((lineSimplex_fiber_iff _ _).mpr h).symm,
    fun h k => (lineSimplex_fiber_iff _ _).mp
      (((lineSimplex_fiber_iff _ _).mpr h).trans ((lineSimplex_fiber_iff _ _).mpr k))⟩

noncomputable def fromTriangleQuotient :
    Quotient collapseTriangleBoundary → ↥(planeCoordinates {0,1}) :=
  Quotient.lift parameterToLine (fun s t h => Subtype.ext ((lineSimplex_fiber_iff s t).mpr h))

theorem fromTriangleQuotient_bijective : Function.Bijective fromTriangleQuotient := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ s =>
      induction b using Quotient.inductionOn with | _ t =>
        intro e
        exact Quotient.sound ((lineSimplex_fiber_iff s t).mp (congrArg Subtype.val e))
  · intro x
    obtain ⟨t,e⟩ := parameterToLine_surjective x
    exact ⟨Quotient.mk _ t,e⟩

theorem parameterToLine_isQuotientMap : Topology.IsQuotientMap parameterToLine :=
  .of_surjective_continuous parameterToLine_surjective parameterToLine.continuous

/-- The characteristic map identifies the triangle with its boundary collapsed
with the actual projective line in the official matrix coordinates. -/
noncomputable def triangleQuotientHomeomorph :
    Quotient collapseTriangleBoundary ≃ₜ ↥(planeCoordinates {0,1}) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective fromTriangleQuotient fromTriangleQuotient_bijective)
    (continuous_quot_lift _ parameterToLine.continuous)

theorem triangleQuotientHomeomorph_mk (t : BarySimplex 2) :
    (triangleQuotientHomeomorph (Quotient.mk _ t)).val = lineSimplex t := rfl

end OMA.ProjectiveLineCycle
