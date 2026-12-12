import HodgeFermatChamberGluing
import HodgeFermatPhamChamber
import HodgeFermatAffineDegree
import HodgeFermatRelativeComparison

/-! # The affine chart containing the official Pham cycle -/
namespace OMA.FermatFourfold.Pham

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells OMA.HolomorphicSurface
open AffineSkeleton
noncomputable section

abbrev lastChart := cubic ∩ (points 5 \ hyperplane 5)

private def homogeneous (z : Fin 5 → ℂ) : Fin 6 → ℂ := Fin.snoc z (-1)

private theorem last_hom (z : Fin 5 → ℂ) : homogeneous z (Fin.last 5) = -1 := Fin.snoc_last ..
private theorem cast_hom (z : Fin 5 → ℂ) (i : Fin 5) : homogeneous z i.castSucc = z i := Fin.snoc_castSucc ..
private theorem last_hom_ne (z : Fin 5 → ℂ) : homogeneous z (Fin.last 5) ≠ 0 := by
  rw [last_hom]; norm_num

private theorem last_ne {u : Fin 6 → ℂ} (h : u (Fin.last 5) ≠ 0) : u ≠ 0 :=
  fun e => h (congrFun e _)

private theorem diag_ne {u : Fin 6 → ℂ} (h : u (Fin.last 5) ≠ 0) :
    projPt u (Fin.last 5, Fin.last 5) ≠ 0 :=
  div_ne_zero (mul_ne_zero h (by simpa using h)) (projPt_den_ne_zero (last_ne h))

private def read (x : HSpace 5) (i : Fin 5) : ℂ :=
  -(x (i.castSucc, Fin.last 5) / x (Fin.last 5, Fin.last 5))

private theorem read_proj {u : Fin 6 → ℂ} (h : u (Fin.last 5) ≠ 0) (i : Fin 5) :
    read (projPt u) i = -(u i.castSucc / u (Fin.last 5)) := by
  let l := Fin.last 5
  let d := ∑ j, u j * star (u j)
  have hd : d ≠ 0 := projPt_den_ne_zero (last_ne h)
  have hs : star (u l) ≠ 0 := by simpa [l] using h
  change -((u i.castSucc * star (u l) / d) / (u l * star (u l) / d)) = -(u i.castSucc / u l)
  rw [div_div_div_cancel_right₀ hd, mul_div_mul_right _ _ hs]

private def enter (z : Fibre 5) : lastChart := by
  let u := homogeneous z.val
  have hl : u (Fin.last 5) ≠ 0 := last_hom_ne _
  refine ⟨projPt u, ⟨u, last_ne hl, rfl, ?_⟩, ⟨u, last_ne hl, rfl⟩, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [u, cast_hom, last_hom, z.property]
    norm_num
  · rintro ⟨v,hv,he,hv0⟩
    apply diag_ne hl
    rw [← he]
    change v (Fin.last 5) * star (v (Fin.last 5)) / _ = 0
    rw [hv0, zero_mul, zero_div]

private def leave (x : lastChart) : Fibre 5 := by
  refine ⟨read x.val, ?_⟩
  obtain ⟨u,hu,he,hc⟩ := x.property.1
  have hl : u (Fin.last 5) ≠ 0 := fun h => x.property.2.2 ⟨u,hu,he,h⟩
  rw [Fin.sum_univ_castSucc] at hc
  rw [← he]
  simp only [read_proj hl, show ∀ a : ℂ, (-a)^3 = -(a^3) by intro a; ring, div_pow,
    Finset.sum_neg_distrib, ← Finset.sum_div]
  field_simp [hl]
  linear_combination -hc

def lastChartEquiv : lastChart ≃ₜ Fibre 5 where
  toFun := leave
  invFun := enter
  left_inv x := by
    apply Subtype.ext
    obtain ⟨u,hu,he,hc⟩ := x.property.1
    have hl : u (Fin.last 5) ≠ 0 := fun h => x.property.2.2 ⟨u,hu,he,h⟩
    change projPt (homogeneous (read x.val)) = x.val
    rw [← he]
    have hn : -(u (Fin.last 5))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hl)
    refine Eq.trans ?_ (projector_scale _ hn u)
    apply congrArg projPt
    funext i
    induction i using Fin.lastCases with
    | last => rw [last_hom, Pi.smul_apply, smul_eq_mul, neg_mul, inv_mul_cancel₀ hl]
    | cast i => rw [cast_hom, read_proj hl, Pi.smul_apply, smul_eq_mul, neg_mul, div_eq_mul_inv, mul_comm]
  right_inv z := by
    apply Subtype.ext
    funext i
    change read (projPt (homogeneous z.val)) i = z.val i
    rw [read_proj (last_hom_ne _), last_hom, cast_hom]
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.neg
    apply ((continuous_apply (i.castSucc, Fin.last 5)).comp (continuous_subtype_val (p := (· ∈ lastChart)))).div
      ((continuous_apply (Fin.last 5, Fin.last 5)).comp continuous_subtype_val)
    rintro x
    obtain ⟨u,hu,he,hc⟩ := x.property.1
    change x.val (Fin.last 5, Fin.last 5) ≠ 0
    rw [← he]
    exact diag_ne (u := u) (fun h => x.property.2.2 ⟨u,hu,he,h⟩)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    have hv : Continuous (fun y : Fibre 5 => homogeneous y.val) := by
      apply continuous_pi
      intro i
      induction i using Fin.lastCases with
      | last => simp only [last_hom]; exact continuous_const
      | cast i => simp only [cast_hom]; exact (continuous_apply i).comp continuous_subtype_val
    exact (differentiableAt_projPt (last_ne (last_hom_ne z.val))).continuousAt.comp
      (f := fun y : Fibre 5 => homogeneous y.val) hv.continuousAt

/-- Each simplex of the explicit smooth cycle is carried by the retraction's
fixed locus, in the same affine chart used to define the monomial cycle map. -/
theorem chamber_in_skeleton (s : Finset (Fin 5)) (t : BarySimplex 4) :
    lastChartEquiv ⟨chamber s t, chamber_mem_cubic s t, chamber_affine s t⟩ ∈ skeleton 5 := by
  apply (mem_skeleton_iff _).mpr
  intro i
  let y := realCoordinates (affine t)
  have hy : 0 ≤ y i := by
    change 0 ≤ (height _)⁻¹ * (bary _ i)^2
    exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (mass_pos _).le _)) (sq_nonneg _)
  refine ⟨(y i)^3, pow_nonneg hy _, ?_⟩
  change (read (chamber s t) i)^3 = _
  rw [chamber_coordinate_rep]
  let v := fun j => phase s j * (y j : ℂ)
  change (read (projPt (homogeneous v)) i)^3 = _
  rw [read_proj (last_hom_ne v), cast_hom, last_hom]
  change (-(phase s i * (y i : ℂ) / -1))^3 = _
  rw [div_neg, div_one, neg_neg, mul_pow, Complex.ofReal_pow]
  have h : phase s i ^ 3 = 1 := by unfold phase; split <;> simp [primitive_cubicRoot.pow_eq_one]
  rw [h, one_mul]

def lastChartFourHomologyEquiv : FourHomology lastChart ≃ₗ[ℚ]
    (OMA.SingularComparison.standard (skeleton 5)).homology 4 :=
  (OMA.SingularComparison.supportedHomologyEquiv _).trans
    (Hatcher.Singular.homologyIsoOfHomotopyEquiv
      (lastChartEquiv.toHomotopyEquiv.trans (fibreHomotopyEquiv 5)) OMA.SingularComparison.coeff 4).toLinearEquiv

private abbrev incl := (Set.inter_subset_left : lastChart ⊆ cubic)

theorem affineImage_le_degreeKernel : LinearMap.range (includeFourHomology incl) ≤ LinearMap.ker geometricDegree := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨a,rfl⟩ := (fourBoundaries lastChart).mkQ_surjective x
  exact geometricDegree_zero_of_affine (includeFourCycles incl a) (fun s hs t => (a.property.1 s hs t).2)

/-- The relative group at infinity has an explicit nonzero class of degree one. -/
theorem infinity_plane_ne_zero :
    IntersectionComparison.relativeClass incl (yangYuClass (Fin.last 20)) ≠ 0 := by
  intro h
  have ha := (IntersectionComparison.relativeClass_zero_iff incl _).mp h
  have hz := affineImage_le_degreeKernel ha
  simp [LinearMap.mem_ker] at hz

abbrev infinityHomology :=
  (Hatcher.Relative.homologyFunctor OMA.SingularComparison.coeff 4).obj
    (TopPair.ofSubsets (X := TopCat.of (HSpace 5)) incl)

/-- Computing the relative group at infinity in degree four suffices to prove
that all absolute classes of degree zero come from the affine chart. -/
theorem affineImage_eq_degreeKernel_of_infinity (hd : Module.finrank ℚ infinityHomology = 1) :
    LinearMap.range (includeFourHomology incl) = LinearMap.ker geometricDegree := by
  apply le_antisymm affineImage_le_degreeKernel
  intro x hx
  let r := IntersectionComparison.relativeClass incl
  let p := yangYuClass (Fin.last 20)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (r p) infinity_plane_ne_zero).mp hd (r x)
  have hz : r (x - a • p) = 0 := by rw [map_sub, map_smul, ha, sub_self]
  have hm := (IntersectionComparison.relativeClass_zero_iff incl _).mp hz
  have hd0 := affineImage_le_degreeKernel hm
  change geometricDegree (x - a • p) = 0 at hd0
  change geometricDegree x = 0 at hx
  have hzero : a = 0 := by
    simpa [hx, p] using hd0
  simpa [hzero] using hm

end
end OMA.FermatFourfold.Pham
