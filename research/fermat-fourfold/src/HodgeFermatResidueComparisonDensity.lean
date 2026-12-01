import HodgeFermatPhamChamber

/-! # Positive chamber density of the holomorphic normal correction -/
namespace OMA.FermatFourfold.Pham.CorrectionDensity
open OMA.S_wp_hodge_conjecture MeasureTheory Filter
open scoped Topology
noncomputable section

def weight (y : Fin 5 → ℝ) : ℝ := (1 - ∑ i, y i ^ 5) / (1 + ∑ i, y i ^ 4)^2
def weightedDensity (x : Param 4) := weight (realCoordinates x) * density x

private theorem coord_nonneg (x : Param 4) (i : Fin 5) : 0 ≤ realCoordinates x i := by
  unfold realCoordinates numerators
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (mass_pos x) _).le) (sq_nonneg _)

private theorem coord_pos (x : Param 4) (hb : ∀ i, 0 < bary x i) (i : Fin 5) :
    0 < realCoordinates x i := by
  unfold realCoordinates numerators
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (mass_pos x) _)) (pow_pos (hb i) _)

theorem weight_nonneg (y : Fin 5 → ℝ) (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i^3 = 1) : 0 ≤ weight y := by
  have hle (i : Fin 5) : y i ≤ 1 := by
    have h := Finset.single_le_sum (f := fun j => y j^3) (fun j _ => pow_nonneg (hy j) _) (Finset.mem_univ i)
    rw [hs] at h
    by_contra! hi
    exact (not_lt.mpr h) (one_lt_pow₀ hi (by decide))
  apply div_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  rw [← hs]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_of_le_one (hy i) (hle i) (by decide : 3 ≤ 5))

theorem weight_pos (y : Fin 5 → ℝ) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i^3 = 1) : 0 < weight y := by
  have hlt (i : Fin 5) : y i < 1 := by
    have ht := hs
    rw [Fin.sum_univ_succAbove _ i] at ht
    have hr := Finset.sum_pos (s := Finset.univ) (fun (j : Fin 4) _ => pow_pos (hy (i.succAbove j)) 3)
      Finset.univ_nonempty
    by_contra! hi
    linarith [one_le_pow₀ hi (n := 3)]
  apply div_pos _ (by positivity)
  apply sub_pos.mpr
  rw [← hs]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => pow_lt_pow_right_of_lt_one₀ (hy i) (hlt i) (by decide : 3 < 5))

private theorem weighted_continuous : Continuous weightedDensity := by
  have hc (i : Fin 5) : Continuous (fun x => realCoordinates x i) :=
    ((height_smooth 1).continuous.inv₀ (fun x => (Real.rpow_pos_of_pos (mass_pos x) _).ne')).mul
      ((bary_smooth 1 i).continuous.pow 2)
  have hw : Continuous (fun x => weight (realCoordinates x)) := by
    apply Continuous.div
    · exact continuous_const.sub (continuous_finsetSum _ fun i _ => (hc i).pow 5)
    · exact (continuous_const.add (continuous_finsetSum _ fun i _ => (hc i).pow 4)).pow 2
    · intro x
      positivity
  exact hw.mul density_continuous

/-- The smooth (4,0) correction carries a strictly positive real chamber
factor in the signed Pham period. -/
theorem integral_weightedDensity_pos : 0 < ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 4, weightedDensity x := by
  let S := OMA.S_wp_hodge_conjecture.stdSimplex 4
  have density_nn (x : Param 4) (hx : x ∈ S) : 0 ≤ density x := by
    have h : ∀ i, 0 ≤ bary x i := fun i => Fin.cases (sub_nonneg.mpr hx.2) (fun j => hx.1 j) i
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => h i))
      (pow_nonneg (Real.rpow_pos_of_pos (mass_pos x) _).le _)
  have hw (x : Param 4) (hx : x ∈ S) : 0 ≤ weightedDensity x :=
    mul_nonneg (weight_nonneg _ (coord_nonneg x) (realCoordinates_cubic x)) (density_nn x hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' affine_compact.measurableSet).mpr (Eventually.of_forall hw))
    (weighted_continuous.continuousOn.integrableOn_compact affine_compact)).mpr
  let c : Param 4 := fun _ => 1/8
  apply Measure.measure_pos_of_mem_nhds (volume : Measure (Param 4)) (x := c)
  have hb : ∀ᶠ x in 𝓝 c, ∀ i, 0 < bary x i := by
    apply eventually_all.mpr
    intro i
    apply (bary_smooth 1 i).continuous.continuousAt (Ioi_mem_nhds _)
    cases i using Fin.cases <;> norm_num [bary,c]
  filter_upwards [hb] with x hx
  have hd : 0 < density x := div_pos (mul_pos (by norm_num) (Finset.prod_pos fun i _ => hx i))
    (pow_pos (Real.rpow_pos_of_pos (mass_pos x) _) _)
  exact ⟨(mul_pos (weight_pos _ (coord_pos x hx) (realCoordinates_cubic x)) hd).ne',
    fun i => (hx i.succ).le, sub_nonneg.mp (hx 0).le⟩

end
end OMA.FermatFourfold.Pham.CorrectionDensity
