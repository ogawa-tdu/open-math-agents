import HodgeSurfacePeriods
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Slicing the official oriented simplex for the coordinate proof of Stokes. -/
namespace OMA.SmoothStokes
open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped BigOperators
noncomputable section

private abbrev S := OMA.S_wp_hodge_conjecture.stdSimplex

theorem compact_simplex (n : ℕ) : IsCompact (S n) := by
  let f : BarySimplex n → Param n := fun t i => t.val i.succ
  have he : S n = Set.range f := by
    ext x
    constructor
    · exact OMA.HolomorphicSurface.affineSimplex_barycentric
    · rintro ⟨t,rfl⟩
      have e := t.property.2
      rw [Fin.sum_univ_succ] at e
      exact ⟨fun i => t.property.1 i.succ, by dsimp [f]; linarith [t.property.1 0]⟩
  rw [he]
  exact isCompact_range (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

theorem insert_mem_simplex {n : ℕ} (i : Fin (n+1)) (y : Param n) (t : ℝ) :
    i.insertNth t y ∈ S (n+1) ↔ y ∈ S n ∧ t ∈ Set.Icc 0 (1 - ∑ j, y j) := by
  have he : ∑ j, i.insertNth t y j = t + ∑ j, y j := by
    rw [i.sum_univ_succAbove]
    simp
  change ((∀ j, 0 ≤ (i.insertNth t y : Param (n+1)) j) ∧ _ ≤ 1) ↔
    ((∀ j, 0 ≤ y j) ∧ _ ≤ 1) ∧ (0 ≤ t ∧ t ≤ _)
  rw [i.forall_iff_succAbove,he]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht,hy⟩,h⟩
    exact ⟨⟨hy,by linarith⟩,ht,by linarith⟩
  · rintro ⟨⟨hy,_⟩,ht,h⟩
    exact ⟨⟨ht,hy⟩,by linarith⟩

theorem slice_integral {n : ℕ} (i : Fin (n+1)) (g : Param (n+1) → ℂ)
    (hg : Continuous g) :
    ∫ x in S (n+1), g x =
      ∫ y in S n, ∫ t in Set.Icc 0 (1 - ∑ j, y j), g (i.insertNth t y) := by
  classical
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  let G := (S (n+1)).indicator g
  have hm := (compact_simplex (n+1)).measurableSet
  have hint : Integrable G :=
    (integrable_indicator_iff hm).mpr (hg.continuousOn.integrableOn_compact (compact_simplex _))
  have hi : Integrable (fun x => G (e x)) :=
    (hp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← integral_indicator hm]
  change (∫ x, G x) = _
  rw [← hp.integral_comp']
  change (∫ x, G (e x) ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi,← integral_indicator (compact_simplex n).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ S n
  · rw [Set.indicator_of_mem hy,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    change (S (n+1)).indicator g (i.insertNth t y) = _
    by_cases ht : t ∈ Set.Icc 0 (1 - ∑ j, y j)
    · rw [Set.indicator_of_mem ((insert_mem_simplex i y t).mpr ⟨hy,ht⟩),Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem fun h => ht ((insert_mem_simplex i y t).mp h).2]
  · rw [Set.indicator_of_notMem hy]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    exact Set.indicator_of_notMem (fun h => hy ((insert_mem_simplex i y t).mp h).1) _

private theorem insert_deriv {n : ℕ} (i : Fin (n+1)) (y : Param n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (i.insertNth u y : Param (n+1))) (Pi.single i 1) t := by
  have he : (fun u : ℝ => (i.insertNth u y : Param (n+1))) =
      (fun u : ℝ => u • (Pi.single i 1 : Param (n+1)) + i.insertNth 0 y) := by
    funext u j
    induction j using i.succAboveCases <;> simp
  rw [he]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Param (n+1))).add_const
    (i.insertNth 0 y)

/-- The integral of a coordinate derivative is the difference of the values
on the sloping face and the coordinate face, in their common parameters. -/
theorem integral_partial {n : ℕ} (i : Fin (n+1)) (g : Param (n+1) → ℂ) (hg : ContDiff ℝ 1 g) :
    ∫ x in S (n+1), fderiv ℝ g x (Pi.single i 1) =
      ∫ y in S n, g (i.insertNth (1 - ∑ j, y j) y) - g (i.insertNth 0 y) := by
  have hc : Continuous (fun x => fderiv ℝ g x (Pi.single i 1)) :=
    (hg.continuous_fderiv (by decide)).clm_apply continuous_const
  rw [slice_integral i _ hc]
  apply setIntegral_congr_fun (compact_simplex _).measurableSet
  intro y hy
  have hy' : 0 ≤ 1 - ∑ j, y j := sub_nonneg.mpr hy.2
  dsimp only
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy']
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => g (i.insertNth u y))
  · intro u _
    exact ((hg.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt u (insert_deriv i y u))
  · exact (hc.comp (continuous_id.finInsertNth i continuous_const)).intervalIntegrable _ _

private def mirror {n : ℕ} (i : Fin (n+1)) (y : Param (n+1)) : Param (n+1) :=
  Function.update y i (1 - ∑ j, y j)

private theorem mirror_continuous {n : ℕ} (i : Fin (n+1)) : Continuous (mirror i) := by
  unfold mirror
  exact continuous_id.update i (by fun_prop)

private theorem mirror_insert {n : ℕ} (i : Fin (n+1)) (y : Param n) (t : ℝ) :
    mirror i (i.insertNth t y) = i.insertNth ((1 - ∑ j, y j) - t) y := by
  rw [mirror, i.sum_univ_succAbove]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.update_insertNth]
  congr 1
  ring

/-- Swapping the missing barycentric coordinate with any one of the other
coordinates preserves the unweighted simplex integral. -/
theorem integral_mirror {n : ℕ} (i : Fin (n+1)) (g : Param (n+1) → ℂ) (hg : Continuous g) :
    ∫ x in S (n+1), g (mirror i x) = ∫ x in S (n+1), g x := by
  rw [slice_integral i (fun x => g (mirror i x)) (hg.comp (mirror_continuous i)),slice_integral i g hg]
  apply setIntegral_congr_fun (compact_simplex _).measurableSet
  intro y hy
  dsimp only
  have hy' : 0 ≤ 1 - ∑ j, y j := sub_nonneg.mpr hy.2
  simp_rw [mirror_insert]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy',
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy']
  simpa using intervalIntegral.integral_comp_sub_left (fun t : ℝ => g (i.insertNth t y))
    (a := 0) (b := 1 - ∑ j, y j) (1 - ∑ j, y j)

/-- Coordinate parametrizations of the sloping face. -/
def slope {n : ℕ} (i : Fin (n+1)) (y : Param n) : Param (n+1) := i.insertNth (1 - ∑ j, y j) y

theorem continuous_slope {n : ℕ} (i : Fin (n+1)) : Continuous (slope i) := by
  exact (by fun_prop : Continuous (fun y : Param n => 1 - ∑ j, y j)).finInsertNth i continuous_id

private theorem slope_adjacent {n : ℕ} (i : Fin (n+1)) (y : Param (n+1)) :
    slope i.castSucc (mirror i y) = slope i.succ y := by
  have h (v : Param (n+1)) := i.sum_univ_succAbove v
  have hm : 1 - ∑ j, mirror i y j = y i := by
    rw [h (mirror i y)]
    simp [mirror,h y]
    ring
  unfold slope
  rw [hm]
  funext j
  induction j using i.castSucc.succAboveCases with
  | x =>
    rw [Fin.insertNth_apply_same]
    conv_rhs => rw [← i.succAbove_succ_self]
    rw [Fin.insertNth_apply_succAbove]
  | p j =>
    rw [Fin.insertNth_apply_succAbove]
    by_cases he : j = i
    · subst j
      simp [mirror]
    · have heq : i.castSucc.succAbove j = i.succ.succAbove j := by
        rcases lt_or_gt_of_ne he with hji | hij
        · rw [Fin.succAbove_castSucc_of_lt _ _ hji,Fin.succAbove_succ_of_le _ _ hji.le]
        · rw [Fin.succAbove_castSucc_of_le _ _ hij.le,Fin.succAbove_succ_of_lt _ _ hij]
      rw [heq,Fin.insertNth_apply_succAbove]
      simp [mirror,he]

/-- Changing which barycentric coordinate parametrizes the sloping facet
has unit absolute Jacobian, with no boundary regularity needed. -/
theorem sloping_integral {n : ℕ} (i : Fin (n+2)) (g : Param (n+2) → ℂ) (hg : Continuous g) :
    ∫ y in S (n+1), g (slope i y) = ∫ y in S (n+1), g (slope 0 y) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hm := integral_mirror j (fun y => g (slope j.castSucc y)) (hg.comp (continuous_slope _))
    simp_rw [slope_adjacent] at hm
    exact hm.trans ih

end
end OMA.SmoothStokes
