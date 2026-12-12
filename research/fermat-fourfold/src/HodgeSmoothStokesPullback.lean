import HodgeSmoothStokes
import HodgeSmoothStokesIntegral
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Smooth representatives and their actual boundary faces in the official simplex convention. -/
namespace OMA.SmoothStokes
open OMA.S_wp_hodge_conjecture OMA.HolomorphicSurface MeasureTheory
noncomputable section

variable {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev S := OMA.S_wp_hodge_conjecture.stdSimplex

private theorem extension_agrees {k : ℕ} {σ : Simplex k E} (h : IsSmoothSimplex σ) (b : BarySimplex k) :
    simplexExtension σ (fun i => b.val i.succ) = σ b := by
  simpa only [simplexExtension,dif_pos h] using h.choose_spec.2 b

theorem uniqueDiff_simplex (k : ℕ) : UniqueDiffOn ℝ (S k) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change ∑ i, (a * x i + b * y i) ≤ 1
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      simpa only [mul_one,hab] using
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
  · let c : Param k := fun _ => 1 / ((k : ℝ) + 1)
    refine ⟨c,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hp : ∀ᶠ x in nhds c, ∀ i, 0 < x i := by
      apply Filter.eventually_all.mpr
      intro i
      exact (continuous_apply i).continuousAt (Ioi_mem_nhds (show 0 < c i by dsimp [c]; positivity))
    have hc : (∑ i, c i) < 1 := by
      simp [c,← div_eq_mul_inv,div_lt_one (by positivity : (0:ℝ) < k+1)]
    have ht : ∀ᶠ x in nhds c, ∑ i, x i < 1 :=
      (by fun_prop : Continuous (fun x : Param k => ∑ i, x i)).continuousAt (Iio_mem_nhds hc)
    filter_upwards [hp,ht] with x hx hs using ⟨fun i => (hx i).le,hs.le⟩

def faceParam (k : Fin (d+3)) : Param (d+1) → Param (d+2) :=
  Fin.cases (slope 0) (fun (i : Fin (d+2)) (x : Param (d+1)) => (i.insertNth 0 x : Param (d+2))) k

private theorem push_weights (k : Fin (d+3)) (b : BarySimplex (d+1)) :
    (_root_.stdSimplex.map k.succAbove b).val = k.insertNth 0 b.val := by
  funext j
  induction j using k.succAboveCases with
  | x =>
    simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,Fin.succAbove_ne]
  | p j =>
    simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,k.succAbove_right_injective.eq_iff]
    rw [show (Finset.univ.filter (fun t : Fin (d+2) => t = j)) = {j} by ext t; simp]
    simp
    rfl

theorem faceParam_weights (k : Fin (d+3)) (b : BarySimplex (d+1)) :
    faceParam k (fun i => b.val i.succ) = fun i => (_root_.stdSimplex.map k.succAbove b).val i.succ := by
  rw [push_weights]
  induction k using Fin.cases with
  | zero =>
    change ((0 : Fin (d+2)).insertNth (1 - ∑ j : Fin (d+1), b.val j.succ) (fun j => b.val j.succ) : Param (d+2)) = _
    rw [Fin.insertNth_zero,Fin.insertNth_zero]
    funext j
    induction j using Fin.cases with
    | zero =>
      change 1 - ∑ j : Fin (d+1), b.val j.succ = b.val 0
      have hb := b.property.2
      rw [Fin.sum_univ_succ] at hb
      linarith
    | succ j => rfl
  | succ i =>
    have hb : b.val = Fin.cons (b.val 0) (Fin.tail b.val) := (Fin.cons_self_tail _).symm
    conv_rhs => rw [hb, Fin.insertNth_succ_cons]
    rfl

private def insertZero (i : Fin (d+2)) : Param (d+1) →ₗ[ℝ] Param (d+2) where
  toFun := fun x => i.insertNth 0 x
  map_add' x y := by funext j; induction j using i.succAboveCases <;> simp
  map_smul' c x := by funext j; induction j using i.succAboveCases <;> simp

private def slopeLinear : Param (d+1) →ₗ[ℝ] Param (d+2) where
  toFun := fun x => Fin.cons (-∑ j, x j) x
  map_add' x y := by
    funext j; induction j using Fin.cases <;> simp [Finset.sum_add_distrib,add_comm]
  map_smul' c x := by
    funext j; induction j using Fin.cases <;> simp [← Finset.mul_sum]

def faceLinear (k : Fin (d+3)) : Param (d+1) →L[ℝ] Param (d+2) :=
  Fin.cases slopeLinear.toContinuousLinearMap (fun i => (insertZero i).toContinuousLinearMap) k

theorem faceParam_affine (k : Fin (d+3)) (y : Param (d+1)) :
    faceParam k y = faceLinear k y + faceParam k 0 := by
  induction k using Fin.cases with
  | zero =>
    funext j
    induction j using Fin.cases <;> simp [faceParam,faceLinear,slope,slopeLinear]
    ring
  | succ i =>
    change i.insertNth 0 y = insertZero i y + insertZero i 0
    rw [map_zero,add_zero]
    rfl

theorem faceParam_smooth (k : Fin (d+3)) (r : ℕ) : ContDiff ℝ r (faceParam k) := by
  rw [show faceParam k = fun y => faceLinear k y + faceParam k 0 from funext (faceParam_affine k)]
  exact (faceLinear k).contDiff.add contDiff_const

theorem faceParam_hasFDerivAt (k : Fin (d+3)) (y : Param (d+1)) :
    HasFDerivAt (faceParam k) (faceLinear k) y := by
  rw [show faceParam k = fun x => faceLinear k x + faceParam k 0 from funext (faceParam_affine k)]
  exact (faceLinear k).hasFDerivAt.add_const _

theorem faceLinear_zero_axis (j : Fin (d+1)) :
    faceLinear 0 (Pi.single j 1) = (Pi.single j.succ 1 : Param (d+2)) - Pi.single 0 1 := by
  funext k
  induction k using Fin.cases with
  | zero =>
    change -∑ t : Fin (d+1), Pi.single j (1 : ℝ) t = _
    simp [Pi.single_apply]
  | succ k =>
    change (Pi.single j 1 : Param (d+1)) k = _
    simp [Pi.single_apply]

theorem faceLinear_succ_axis (i : Fin (d+2)) (j : Fin (d+1)) :
    faceLinear i.succ (Pi.single j 1) = (Pi.single (i.succAbove j) 1 : Param (d+2)) := by
  funext k
  induction k using i.succAboveCases with
  | x =>
    change (i.insertNth 0 (Pi.single j 1) : Param (d+2)) i = _
    simp [Ne.symm (i.succAbove_ne j)]
  | p k =>
    change (i.insertNth 0 (Pi.single j 1) : Param (d+2)) (i.succAbove k) = _
    simp [Pi.single_apply,i.succAbove_right_injective.eq_iff]

theorem smooth_face {σ : Simplex (d+2) E} (hσ : IsSmoothSimplex σ) (k : Fin (d+3)) :
    IsSmoothSimplex (simplexFace σ k) := by
  obtain ⟨f,hf,he⟩ := hσ
  exact ⟨f ∘ faceParam k, fun r => (hf r).comp (faceParam_smooth k r), fun b => by
    rw [Function.comp_apply,faceParam_weights]
    exact he _⟩

/-- The official extension selected for a face yields the same integral as the
restriction of the extension of the original simplex. -/
theorem simplexIntegral_face {σ : Simplex (d+2) E} (hσ : IsSmoothSimplex σ)
    (ω : AmbientForm E (d+1)) (k : Fin (d+3)) :
    simplexIntegral ω (simplexFace σ k) =
      ∫ y in S (d+1), ω (simplexExtension σ (faceParam k y))
        (fun j => fderiv ℝ (simplexExtension σ) (faceParam k y) (faceLinear k (Pi.single j 1))) := by
  let e := simplexExtension σ
  let q := simplexExtension (simplexFace σ k)
  have hq := smooth_face hσ k
  have de : Differentiable ℝ e := by
    simpa only [e,simplexExtension,dif_pos hσ] using (hσ.choose_spec.1 1).differentiable (by simp)
  have dq : Differentiable ℝ q := by
    simpa only [q,simplexExtension,dif_pos hq] using (hq.choose_spec.1 1).differentiable (by simp)
  have he : Set.EqOn q (e ∘ faceParam k) (S (d+1)) := by
    intro t ht
    obtain ⟨b,rfl⟩ := affineSimplex_barycentric ht
    simp only [q,e,Function.comp_apply,faceParam_weights,extension_agrees hq b,
      extension_agrees hσ]
    rfl
  apply setIntegral_congr_fun (compact_simplex _).measurableSet
  intro t ht
  have hd := (((de _).hasFDerivAt.comp t (faceParam_hasFDerivAt k t)).hasFDerivWithinAt.congr
    he (he ht)).fderivWithin (uniqueDiff_simplex _ t ht)
  rw [(dq t).fderivWithin (uniqueDiff_simplex _ t ht)] at hd
  change ω (q t) (fun j => fderiv ℝ q t (Pi.single j 1)) = _
  rw [he ht,hd]
  rfl

end
end OMA.SmoothStokes
