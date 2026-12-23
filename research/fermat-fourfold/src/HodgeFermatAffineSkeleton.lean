import HodgeFermatPlaneThom
import HodgeCellularSingular
import Hatcher.Singular.Homology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The real chambers in the affine Fermat fibre

Interpolate each cube towards its nonnegative real part, lift the interpolation
by the cube root in the right half-plane, and renormalize the sum of cubes.
This works simultaneously at all coordinate hyperplanes.
-/
namespace OMA.FermatFourfold.AffineSkeleton

open scoped unitInterval
open Filter Topology

noncomputable section

private def positive (w : ℂ) : ℝ := max w.re 0
private def target (s : I) (w : ℂ) : ℂ :=
  ((1 - s.val : ℝ) : ℂ) * w + (s.val : ℂ) * (positive w : ℂ)
private def ratio (s : I) (w : ℂ) : ℂ :=
  ((1 - s.val : ℝ) : ℂ) + (s.val : ℂ) * ((positive w : ℂ) / w)
private def lifted (s : I) (z : ℂ) : ℂ :=
  z * (ratio s (z ^ 3)) ^ ((3 : ℂ)⁻¹)

private theorem lifted_cube (s : I) (z : ℂ) : lifted s z ^ 3 = target s (z ^ 3) := by
  have hr := Complex.cpow_nat_inv_pow (ratio s (z ^ 3)) (by decide : (3 : ℕ) ≠ 0)
  simp only [Nat.cast_ofNat] at hr
  rw [lifted, mul_pow, hr]
  by_cases h : z = 0
  · simp [h, target, positive]
  · unfold ratio target
    field_simp [h]

private theorem ratio_re (s : I) (w : ℂ) : 0 ≤ (ratio s w).re := by
  have hp : 0 ≤ positive w * w.re := by
    by_cases h : 0 ≤ w.re
    · simp [positive, max_eq_left h, mul_self_nonneg]
    · simp [positive, max_eq_right (le_of_not_ge h)]
  simp only [ratio, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.div_re, zero_div, add_zero]
  exact add_nonneg (sub_nonneg.mpr s.property.2)
    (mul_nonneg s.property.1 (div_nonneg hp (Complex.normSq_nonneg _)))

private theorem positive_cont : Continuous positive := Complex.continuous_re.max continuous_const

private theorem lifted_cont : Continuous (fun p : I × ℂ => lifted p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hs : Continuous (fun q : I × ℂ => q.1.val) := continuous_subtype_val.comp continuous_fst
  have hc : Continuous (fun q : I × ℂ => q.2 ^ 3) := continuous_snd.pow 3
  have ha := Complex.continuous_ofReal.comp (positive_cont.comp hc)
  have ht : Continuous (fun q : I × ℂ => target q.1 (q.2^3)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hs)).mul hc).add
      ((Complex.continuous_ofReal.comp hs).mul ha)
  by_cases hz : p.2 = 0
  · have he (q : I × ℂ) : ‖lifted q.1 q.2‖ = ‖target q.1 (q.2^3)‖ ^ ((3 : ℝ)⁻¹) := by
      rw [← lifted_cube, norm_pow]
      simpa using (Real.pow_rpow_inv_natCast (norm_nonneg (lifted q.1 q.2)) (by decide : (3 : ℕ) ≠ 0)).symm
    change Tendsto _ _ (𝓝 (lifted p.1 p.2))
    rw [show lifted p.1 p.2 = 0 by simp [lifted, hz], tendsto_zero_iff_norm_tendsto_zero]
    have hcNorm : Continuous (fun q : I × ℂ => ‖lifted q.1 q.2‖) := by
      simp_rw [he]
      exact (Real.continuous_rpow_const (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)).comp ht.norm
    simpa only [hz, lifted, zero_mul, norm_zero] using (hcNorm.tendsto p)
  · have hratio : ContinuousAt (fun q : I × ℂ => ratio q.1 (q.2^3)) p :=
      (Complex.continuous_ofReal.comp (continuous_const.sub hs)).continuousAt.add
        ((Complex.continuous_ofReal.comp hs).continuousAt.mul (ha.continuousAt.div hc.continuousAt (pow_ne_zero _ hz)))
    have hp := Complex.continuousAt_cpow_const_of_re_pos
      (Or.inl (ratio_re p.1 (p.2 ^ 3))) (by norm_num : 0 < ((3 : ℂ)⁻¹).re)
    exact continuous_snd.continuousAt.mul (hp.comp (f := fun q : I × ℂ => ratio q.1 (q.2^3)) hratio)

abbrev Fibre (n : ℕ) := {z : Fin n → ℂ // ∑ i, z i ^ 3 = 1}

/-- The chambers over the real barycentric simplex, including all their faces. -/
def skeleton (n : ℕ) : Set (Fibre n) := {z | ∀ i, z.val i ^ 3 = (positive (z.val i ^ 3) : ℂ)}

theorem mem_skeleton_iff {n : ℕ} (z : Fibre n) :
    z ∈ skeleton n ↔ ∀ i, ∃ r : ℝ, 0 ≤ r ∧ z.val i ^ 3 = (r : ℂ) := by
  constructor
  · exact fun h i => ⟨_, le_max_right _ _, h i⟩
  · intro h i
    obtain ⟨r, hr, he⟩ := h i
    simp [he, positive, hr]

private def mass {n : ℕ} (s : I) (z : Fibre n) : ℝ :=
  (1-s.val) + s.val * ∑ i, positive (z.val i ^ 3)

private theorem mass_ge_one {n : ℕ} (s : I) (z : Fibre n) : 1 ≤ mass s z := by
  have hs : ∑ i, (z.val i ^ 3).re = 1 := by
    simpa using congrArg Complex.re z.property
  have hsum : 1 ≤ ∑ i, positive (z.val i ^ 3) := hs ▸
    Finset.sum_le_sum (fun i _ => le_max_left (z.val i ^ 3).re 0)
  unfold mass
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr hsum)]

private def scale {n : ℕ} (s : I) (z : Fibre n) : ℝ := (mass s z) ^ ((3 : ℝ)⁻¹)

private theorem scale_pos {n : ℕ} (s : I) (z : Fibre n) : 0 < scale s z :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (mass_ge_one s z)) _

private theorem scale_cube {n : ℕ} (s : I) (z : Fibre n) : (scale s z : ℂ) ^ 3 = (mass s z : ℂ) := by
  exact_mod_cast Real.rpow_inv_natCast_pow (le_trans zero_le_one (mass_ge_one s z)) (by decide : (3 : ℕ) ≠ 0)

/-- A simultaneous homotopy inside the affine Fermat fibre. -/
def deform {n : ℕ} (s : I) (z : Fibre n) : Fibre n := by
  refine ⟨fun i => lifted s (z.val i) / (scale s z : ℂ), ?_⟩
  simp only [div_pow, lifted_cube, ← Finset.sum_div, scale_cube, target, Finset.sum_add_distrib,
    ← Finset.mul_sum, z.property, mul_one]
  have hm : (mass s z : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (mass_ge_one s z)).ne'
  apply (div_eq_one_iff_eq hm).mpr
  simp [mass]

theorem continuous_deform (n : ℕ) : Continuous (fun q : I × Fibre n => deform q.1 q.2) := by
  have hs : Continuous (fun q : I × Fibre n => q.1.val) := continuous_subtype_val.comp continuous_fst
  have hz (i : Fin n) : Continuous (fun q : I × Fibre n => q.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hm : Continuous (fun q : I × Fibre n => mass q.1 q.2) :=
    (continuous_const.sub hs).add (hs.mul (continuous_finsetSum _ fun i _ => positive_cont.comp ((hz i).pow 3)))
  have hd := Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)).comp hm)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (lifted_cont.comp (continuous_fst.prodMk (hz i))).div hd fun q => by
    exact_mod_cast (scale_pos q.1 q.2).ne'

@[simp] theorem deform_zero {n : ℕ} (z : Fibre n) : deform 0 z = z := by
  ext i
  simp [deform, lifted, ratio, scale, mass]

theorem deform_one_mem {n : ℕ} (z : Fibre n) : deform 1 z ∈ skeleton n := by
  intro i
  change (lifted 1 (z.val i) / (scale 1 z : ℂ)) ^ 3 = _
  simp only [deform, div_pow, lifted_cube, scale_cube, target, show ((1 : I) : ℝ) = 1 from rfl,
    sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add, ← Complex.ofReal_div]
  simp only [positive, Complex.ofReal_re]
  rw [max_eq_left (div_nonneg (le_max_right _ _) (le_trans zero_le_one (mass_ge_one 1 z)))]

theorem deform_fixed {n : ℕ} {z : Fibre n} (hz : z ∈ skeleton n) (s : I) : deform s z = z := by
  have hsum : ∑ i, positive (z.val i ^ 3) = 1 := by
    calc
      _ = ∑ i, (z.val i ^ 3).re := Finset.sum_congr rfl fun i _ => (congrArg Complex.re (hz i)).symm
      _ = 1 := by simpa using congrArg Complex.re z.property
  have hm : mass s z = 1 := by simp [mass, hsum]
  apply Subtype.ext
  funext i
  change lifted s (z.val i) / (scale s z : ℂ) = z.val i
  simp only [scale, hm, Real.one_rpow, Complex.ofReal_one, div_one, lifted]
  by_cases h : z.val i = 0
  · simp [h]
  · have hh := hz i
    have hr : ratio s (z.val i ^ 3) = 1 := by
      unfold ratio
      rw [← hh, div_self (pow_ne_zero _ h)]
      push_cast
      ring
    simp [hr]

/-- The end of the deformation is a retraction onto the chamber skeleton. -/
def retract (n : ℕ) : C(Fibre n, skeleton n) :=
  ⟨fun z => ⟨deform 1 z, deform_one_mem z⟩,
    ((continuous_deform n).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def fibreHomotopyEquiv (n : ℕ) : ContinuousMap.HomotopyEquiv (Fibre n) (skeleton n) where
  toFun := retract n
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨(show ContinuousMap.Homotopy (ContinuousMap.id _) _ from {
    toFun := fun p => deform p.1 p.2
    continuous_toFun := continuous_deform n
    map_zero_left := deform_zero
    map_one_left := fun _ => rfl }).symm⟩
  right_inv := by
    have h : (retract n).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(skeleton n, Fibre n)) =
        ContinuousMap.id _ := by
      ext x : 1
      exact Subtype.ext (deform_fixed x.property 1)
    rw [h]

/-- On the chart where the first coordinate is one, negate the remaining
coordinates to put the cubic equation in the affine form ∑ zᵢ³ = 1. -/
def affineCoordinates : StandardPlaneNormal.AffineCubic ≃ₜ Fibre 5 where
  toFun z := ⟨fun i => -z.val i.succ, by
    have h := z.property.2
    rw [Fin.sum_univ_succ, z.property.1, one_pow] at h
    simp only [show ∀ t : ℂ, (-t)^3 = -(t^3) by intro t; ring, Finset.sum_neg_distrib]
    linear_combination -h⟩
  invFun z := ⟨Fin.cons 1 (fun i => -z.val i), rfl, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_pow, show ∀ t : ℂ, (-t)^3 = -(t^3) by intro t; ring,
      Finset.sum_neg_distrib, z.property, add_neg_cancel]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact z.property.1.symm
    | succ i => simp
  right_inv z := by ext i; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => ((continuous_apply i.succ).comp continuous_subtype_val).neg
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact ((continuous_apply i).comp continuous_subtype_val).neg

def patchHomotopyEquiv :
    ContinuousMap.HomotopyEquiv StandardPlaneNormal.projectorPatch (skeleton 5) :=
  (StandardPlaneNormal.projectorPatchEquiv.trans affineCoordinates).toHomotopyEquiv.trans
    (fibreHomotopyEquiv 5)

/-- The official supported fourth homology of the affine patch is the ordinary
rational singular homology of the chamber skeleton. -/
def patchFourHomologyEquiv :
    OMA.HodgeFourCycles.FourHomology StandardPlaneNormal.projectorPatch ≃ₗ[ℚ]
      (OMA.SingularComparison.standard (skeleton 5)).homology 4 :=
  (OMA.SingularComparison.supportedHomologyEquiv _).trans
    (Hatcher.Singular.homologyIsoOfHomotopyEquiv patchHomotopyEquiv OMA.SingularComparison.coeff 4).toLinearEquiv

end
end OMA.FermatFourfold.AffineSkeleton
