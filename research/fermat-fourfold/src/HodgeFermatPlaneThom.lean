import HodgeFermatPlanes
import HodgeProjectiveLineCycle
import HodgeSurfaceLift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Normal coordinates along the standard plane of the Fermat cubic

In homogeneous coordinates the standard plane is parametrized by
`(u₀,-u₀,u₁,-u₁,u₂,-u₂)`. The three paired sums of a tangent vector
satisfy one equation with coefficients `uᵢ²`. This file identifies the
kernel explicitly on every projective coordinate chart.
-/

namespace OMA.FermatFourfold.StandardPlaneNormal

noncomputable section

abbrev Three := Fin 3 → ℂ
abbrev Six := Fin 6 → ℂ

def plane : PlaneData where
  order := Equiv.refl _
  phase _ := 1
  cube_one _ := one_pow _

def conePoint (u : Three) : Six := ![u 0, -u 0, u 1, -u 1, u 2, -u 2]

theorem embedding_eq_conePoint (u : Three) : plane.embedding u = conePoint u := by
  ext i
  fin_cases i <;> first | rfl | (change (-1 : ℂ) * u _ = -(u _); simp)

/-- Three linear equations cutting out the plane inside the ambient vector space. -/
def pairs : Six →ₗ[ℂ] Three where
  toFun v := ![v 0 + v 1, v 2 + v 3, v 4 + v 5]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add]

theorem ker_pairs : LinearMap.ker pairs = LinearMap.range plane.embedding.toLinearMap := by
  ext v
  change pairs v = 0 ↔ ∃ u, plane.embedding u = v
  constructor
  · intro hv
    refine ⟨![v 0, v 2, v 4], ?_⟩
    rw [embedding_eq_conePoint]
    have h₀ : v 0 + v 1 = 0 := congrFun hv 0
    have h₁ : v 2 + v 3 = 0 := congrFun hv 1
    have h₂ : v 4 + v 5 = 0 := congrFun hv 2
    ext i
    fin_cases i <;> simp [conePoint] <;>
      first | linear_combination -h₀ | linear_combination -h₁ | linear_combination -h₂
  · rintro ⟨u, rfl⟩
    rw [embedding_eq_conePoint]
    ext i
    fin_cases i <;> simp [pairs, conePoint]

/-- The single equation for a normal vector on the affine cone. -/
def equation (u : Three) : Three →ₗ[ℂ] ℂ :=
  u 0 ^ 2 • LinearMap.proj 0 + u 1 ^ 2 • LinearMap.proj 1 + u 2 ^ 2 • LinearMap.proj 2

theorem equation_apply (u w : Three) :
    equation u w = u 0 ^ 2 * w 0 + u 1 ^ 2 * w 1 + u 2 ^ 2 * w 2 := rfl

abbrev fiber (u : Three) := LinearMap.ker (equation u)

theorem equation_rescale (a : ℂ) (u w : Three) :
    equation (a • u) w = a ^ 2 * equation u w := by
  simp [equation_apply]
  ring

theorem fiber_rescale {a : ℂ} (ha : a ≠ 0) (u : Three) : fiber (a • u) = fiber u := by
  ext w
  change equation (a • u) w = 0 ↔ equation u w = 0
  simp [equation_rescale, ha]

/-- The cubic restricted to an affine line through a point of the plane.
Its coefficient of order one is the normal equation in the paired sums. -/
theorem cubic_expansion (u : Three) (v : Six) (t : ℂ) :
    (∑ i, (conePoint u i + t * v i) ^ 3) =
      t * (3 * equation u (pairs v)) +
      t ^ 2 * (3 * (∑ i, conePoint u i * v i ^ 2)) +
      t ^ 3 * (∑ i, v i ^ 3) := by
  simp [Fin.sum_univ_succ, conePoint, equation_apply, pairs]
  ring

theorem cubic_directional_derivative (u : Three) (v : Six) :
    HasDerivAt (fun t : ℂ => ∑ i, (conePoint u i + t * v i) ^ 3)
      (3 * equation u (pairs v)) 0 := by
  simp_rw [cubic_expansion]
  have h₁ := (hasDerivAt_id (0 : ℂ)).mul_const (3 * equation u (pairs v))
  have h₂ := (hasDerivAt_pow 2 (0 : ℂ)).mul_const (3 * ∑ i, conePoint u i * v i ^ 2)
  have h₃ := (hasDerivAt_pow 3 (0 : ℂ)).mul_const (∑ i, v i ^ 3)
  simpa [Pi.add_def] using (h₁.add h₂).add h₃

/-- The linearized cubic equation on the ambient tangent directions. -/
abbrev tangent (u : Three) := LinearMap.ker ((equation u).comp pairs)

def toNormal (u : Three) : tangent u →ₗ[ℂ] fiber u :=
  (pairs.comp (tangent u).subtype).codRestrict (fiber u) fun v => v.property

theorem toNormal_surjective (u : Three) : Function.Surjective (toNormal u) := by
  intro w
  let v : Six := ![0, w.val 0, 0, w.val 1, 0, w.val 2]
  have h : pairs v = w.val := by
    ext i
    fin_cases i <;> simp [pairs, v]
  have ht : v ∈ tangent u := by
    change equation u (pairs v) = 0
    rw [h]
    exact w.property
  exact ⟨⟨v, ht⟩, Subtype.ext h⟩

theorem toNormal_eq_zero_iff (u : Three) (v : tangent u) :
    toNormal u v = 0 ↔ v.val ∈ LinearMap.range plane.embedding.toLinearMap := by
  rw [← ker_pairs]
  change _ ↔ pairs v.val = 0
  exact Subtype.ext_iff

/-- Forget the dependent coordinate on the chart `u j ≠ 0`. -/
def drop (u : Three) (j : Fin 3) : fiber u →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi fun k => (LinearMap.proj (j.succAbove k)).comp (fiber u).subtype

private theorem equation_sum (u w : Three) :
    equation u w = ∑ i, u i ^ 2 * w i := by simp [equation_apply, Fin.sum_univ_succ, add_assoc]

private theorem split_equation (u w : Three) (j : Fin 3) : equation u w =
    u j ^ 2 * w j + ∑ k : Fin 2, u (j.succAbove k) ^ 2 * w (j.succAbove k) := by
  rw [equation_sum, Fin.sum_univ_succAbove _ j]

/-- Restore the coordinate eliminated by the normal equation on the chart. -/
def rebuild (u : Three) (j : Fin 3) (y : Fin 2 → ℂ) : Three :=
  j.insertNth (α := fun _ => ℂ)
    (-(∑ k : Fin 2, u (j.succAbove k) ^ 2 * y k) / u j ^ 2) y

theorem rebuild_mem (u : Three) (j : Fin 3) (hj : u j ≠ 0) (y : Fin 2 → ℂ) :
    rebuild u j y ∈ fiber u := by
  change equation u (rebuild u j y) = 0
  rw [split_equation u _ j]
  simp only [rebuild, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  field_simp [hj]
  ring

theorem rebuild_continuous (j : Fin 3) :
    Continuous (fun p : {u : Three // u j ≠ 0} × (Fin 2 → ℂ) => rebuild p.1.val j p.2) := by
  apply continuous_pi
  intro k
  refine j.succAboveCases ?_ ?_ k
  · simp only [rebuild, Fin.insertNth_apply_same]
    have hu (i : Fin 3) : Continuous (fun p : {u : Three // u j ≠ 0} × (Fin 2 → ℂ) => p.1.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have hy (i : Fin 2) : Continuous (fun p : {u : Three // u j ≠ 0} × (Fin 2 → ℂ) => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    apply Continuous.div
    · exact (continuous_finsetSum _ fun k _ => ((hu _).pow 2).mul (hy k)).neg
    · exact (hu _).pow 2
    · intro p
      exact pow_ne_zero _ p.1.property
  · intro l
    simp only [rebuild, Fin.insertNth_apply_succAbove]
    fun_prop

theorem drop_bijective (u : Three) (j : Fin 3) (hj : u j ≠ 0) :
    Function.Bijective (drop u j) := by
  constructor
  · intro a b hab
    have h k : a.val (j.succAbove k) = b.val (j.succAbove k) := congrFun hab k
    have ha := a.property
    have hb := b.property
    change equation u a.val = 0 at ha
    change equation u b.val = 0 at hb
    rw [split_equation u _ j] at ha hb
    simp only [h] at ha
    apply Subtype.ext
    ext k
    refine j.succAboveCases ?_ (fun t => h t) k
    exact mul_left_cancel₀ (pow_ne_zero 2 hj) (add_right_cancel (ha.trans hb.symm))
  · intro y
    refine ⟨⟨rebuild u j y, rebuild_mem u j hj y⟩, ?_⟩
    ext k
    change rebuild u j y (j.succAbove k) = y k
    simp [rebuild]

def chart (u : Three) (j : Fin 3) (hj : u j ≠ 0) : fiber u ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofBijective (drop u j) (drop_bijective u j hj)

theorem chart_symm_val (u : Three) (j : Fin 3) (hj : u j ≠ 0) (y : Fin 2 → ℂ) :
    ((chart u j hj).symm y).val = rebuild u j y := by
  let w : fiber u := ⟨_, rebuild_mem u j hj y⟩
  suffices (chart u j hj).symm y = w from congrArg Subtype.val this
  apply (chart u j hj).injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  change y k = rebuild u j y (j.succAbove k)
  simp [rebuild]

theorem finrank_fiber (u : Three) (hu : u ≠ 0) : Module.finrank ℂ (fiber u) = 2 := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by simpa [funext_iff] using hu
  simpa using (chart u j hj).finrank_eq

abbrev BaseChart (j : Fin 3) := {u : Three // u j ≠ 0}

/-- Local triviality over all lifts in a coordinate chart. -/
def trivialization (j : Fin 3) :
    {p : BaseChart j × Three // p.2 ∈ fiber p.1.val} ≃ₜ BaseChart j × (Fin 2 → ℂ) where
  toFun p := (p.val.1, fun k => p.val.2 (j.succAbove k))
  invFun q := ⟨(q.1, rebuild q.1.val j q.2), rebuild_mem q.1.val j q.1.property q.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    let w : fiber p.val.1.val := ⟨p.val.2, p.property⟩
    exact (chart_symm_val p.val.1.val j p.val.1.property
      (chart p.val.1.val j p.val.1.property w)).symm.trans
      (congrArg Subtype.val ((chart p.val.1.val j p.val.1.property).symm_apply_apply w))
  right_inv q := by
    apply Prod.ext
    · rfl
    ext k
    simp [rebuild]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk (rebuild_continuous j)

/-- The chart changes are complex linear, including along triple overlaps. -/
def transition (u : Three) (i j : Fin 3) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (chart u i hi).symm.trans (chart u j hj)

theorem transition_comp (u : Three) (i j k : Fin 3)
    (hi : u i ≠ 0) (hj : u j ≠ 0) (hk : u k ≠ 0) (x : Fin 2 → ℂ) :
    transition u j k hj hk (transition u i j hi hj x) = transition u i k hi hk x := by
  simp [transition]

/-! On the normalized slice `z₀ = 1`, cubing is invertible near `z₁ = -1`.
The last four complex coordinates therefore give an actual open chart of the
cubic around the entire portion of the standard plane in this slice. -/

abbrev Four := Fin 4 → ℂ

private theorem cubeDerivative : HasStrictDerivAt (fun z : ℂ => z ^ 3) 3 (-1) := by
  simpa using (hasStrictDerivAt_pow 3 (-1 : ℂ))

private def cubeChart : OpenPartialHomeomorph ℂ ℂ :=
  (cubeDerivative.hasStrictFDerivAt_equiv (by norm_num)).toOpenPartialHomeomorph _

private theorem cubeChart_apply (z : ℂ) : cubeChart z = z ^ 3 := rfl

private theorem minus_one_source : (-1 : ℂ) ∈ cubeChart.source :=
  (cubeDerivative.hasStrictFDerivAt_equiv (by norm_num)).mem_toOpenPartialHomeomorph_source

private theorem minus_one_target : (-1 : ℂ) ∈ cubeChart.target := by
  have h := cubeChart.map_source minus_one_source
  norm_num [cubeChart_apply] at h
  exact h

private theorem minus_one_inverse : cubeChart.symm (-1) = -1 := by
  have h := cubeChart.left_inv minus_one_source
  norm_num [cubeChart_apply] at h
  exact h

def tail (x : Six) : Four := ![x 2, x 3, x 4, x 5]

def rhs (y : Four) : ℂ := -(1 + y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 + y 3 ^ 3)

def fill (y : Four) : Six := ![1, cubeChart.symm (rhs y), y 0, y 1, y 2, y 3]

abbrev AffineCubic := {z : Six // z 0 = 1 ∧ ∑ i, z i ^ 3 = 0}

def sliceSource : Set AffineCubic := {z | z.val 1 ∈ cubeChart.source}
def sliceTarget : Set Four := {y | rhs y ∈ cubeChart.target}

theorem sliceSource_open : IsOpen sliceSource :=
  cubeChart.open_source.preimage ((continuous_apply (1 : Fin 6)).comp continuous_subtype_val)

theorem sliceTarget_open : IsOpen sliceTarget :=
  cubeChart.open_target.preimage (show Continuous rhs by unfold rhs; fun_prop)

theorem plane_slice_mem (x : AffineCubic) (h : x.val ∈ LinearMap.range plane.embedding.toLinearMap) :
    x ∈ sliceSource := by
  rw [← ker_pairs] at h
  have hpair : x.val 0 + x.val 1 = 0 := congrFun (show pairs x.val = 0 from h) 0
  rw [x.property.1] at hpair
  change x.val 1 ∈ cubeChart.source
  rw [show x.val 1 = -1 by linear_combination hpair]
  exact minus_one_source

private theorem rhs_tail (x : AffineCubic) : rhs (tail x.val) = x.val 1 ^ 3 := by
  have h := x.property.2
  simp [Fin.sum_univ_succ, x.property.1] at h
  simp [rhs, tail]
  linear_combination -h

private theorem fill_cubic (y : sliceTarget) : ∑ i, fill y.val i ^ 3 = 0 := by
  have h : (cubeChart.symm (rhs y.val)) ^ 3 = rhs y.val := cubeChart.right_inv y.property
  simp [fill, Fin.sum_univ_succ, h]
  unfold rhs
  ring

private def toSlice (y : sliceTarget) : sliceSource :=
  ⟨⟨fill y.val, rfl, fill_cubic y⟩, cubeChart.map_target y.property⟩

private def fromSlice (x : sliceSource) : sliceTarget :=
  ⟨tail x.val.val, by
    change rhs (tail x.val.val) ∈ cubeChart.target
    rw [rhs_tail]
    exact cubeChart.map_source x.property⟩

/-- A neighborhood in the affine chart of the cubic is homeomorphic to an
open subset of four-dimensional complex affine space. -/
def sliceHomeomorph : sliceSource ≃ₜ sliceTarget where
  toFun := fromSlice
  invFun := toSlice
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change fill (tail x.val.val) = x.val.val
    have h := cubeChart.left_inv x.property
    change cubeChart.symm ((x.val.val 1) ^ 3) = x.val.val 1 at h
    have h' : cubeChart.symm (rhs (tail x.val.val)) = x.val.val 1 := by rw [rhs_tail]; exact h
    ext i
    fin_cases i <;> first | rfl | exact h' | exact x.val.property.1.symm
  right_inv y := by
    apply Subtype.ext
    change tail (fill y.val) = y.val
    ext k
    fin_cases k <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k <;> simp [tail] <;>
      exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    have hc : Continuous (fun y : sliceTarget => rhs y.val) :=
      (show Continuous rhs by unfold rhs; fun_prop).comp continuous_subtype_val
    have hr : Continuous (fun y : sliceTarget => cubeChart.symm (rhs y.val)) :=
      cubeChart.continuousOn_symm.comp_continuous hc (fun y => y.property)
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k <;> first | exact hr | exact continuous_const |
      (simp [fill]; exact (continuous_apply _).comp continuous_subtype_val)

/-- In these cubic coordinates the plane is exactly the common zero set of
two independent *linear* equations. -/
theorem fill_mem_plane_iff (y : Four) :
    fill y ∈ LinearMap.range plane.embedding.toLinearMap ↔
      y 0 + y 1 = 0 ∧ y 2 + y 3 = 0 := by
  rw [← ker_pairs]
  change pairs (fill y) = 0 ↔ _
  constructor
  · intro h
    exact ⟨congrFun h 1, congrFun h 2⟩
  · rintro ⟨h₁, h₂⟩
    have he₁ : y 1 = -y 0 := by linear_combination h₁
    have he₂ : y 3 = -y 2 := by linear_combination h₂
    have h : rhs y = -1 := by simp [rhs, he₁, he₂]; ring
    ext k
    fin_cases k <;> simp [pairs, fill, h, minus_one_inverse, h₁, h₂]

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.HolomorphicSurface

/-- The open patch of the official projector cubic where the first homogeneous
coordinate is nonzero. -/
def projectorPatch : Set cubic := {x | x.val (0, 0) ≠ 0}

theorem projectorPatch_open : IsOpen projectorPatch :=
  isOpen_ne_fun ((continuous_apply _).comp continuous_subtype_val) continuous_const

private def dehom (p : HSpace 5) : Six := fun i => p (i, 0) / p (0, 0)

private theorem diag_nonzero {u : Six} (hu : u ≠ 0) :
    projPt u (0, 0) ≠ 0 ↔ u 0 ≠ 0 := by
  change u 0 * star (u 0) / (∑ k, u k * star (u k)) ≠ 0 ↔ _
  constructor
  · intro h he
    apply h
    simp [he]
  · intro h
    exact div_ne_zero (mul_ne_zero h (by simpa using h)) (projPt_den_ne_zero hu)

private theorem dehom_proj {u : Six} (hu : u ≠ 0) (h₀ : u 0 ≠ 0) :
    dehom (projPt u) = (u 0)⁻¹ • u := by
  funext i
  let d : ℂ := ∑ k, u k * star (u k)
  have hd : d ≠ 0 := projPt_den_ne_zero hu
  change (u i * star (u 0) / d) / (u 0 * star (u 0) / d) = (u 0)⁻¹ * u i
  field_simp [hd, h₀, (by simpa using h₀ : star (u 0) ≠ 0)]

private def affinePoint (p : projectorPatch) : AffineCubic := by
  refine ⟨dehom p.val.val, div_self p.property, ?_⟩
  obtain ⟨u, hu, he, hF⟩ := p.val.property
  have h₀ : u 0 ≠ 0 := (diag_nonzero hu).mp (by rw [he]; exact p.property)
  rw [← he, dehom_proj hu h₀]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hF, mul_zero]

private theorem affine_ne_zero (z : AffineCubic) : z.val ≠ 0 :=
  fun h => one_ne_zero (z.property.1.symm.trans (congrFun h 0))

private def projectorPoint (z : AffineCubic) : projectorPatch :=
  ⟨⟨projPt z.val, z.val, affine_ne_zero z, rfl, z.property.2⟩,
    (diag_nonzero (affine_ne_zero z)).mpr (by rw [z.property.1]; exact one_ne_zero)⟩

/-- Dehomogenization is a homeomorphism for the projector topology in the
official statement. -/
def projectorPatchEquiv : projectorPatch ≃ₜ AffineCubic where
  toFun := affinePoint
  invFun := projectorPoint
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change projPt (dehom p.val.val) = p.val.val
    obtain ⟨u, hu, he, hF⟩ := p.val.property
    have h₀ : u 0 ≠ 0 := (diag_nonzero hu).mp (by rw [he]; exact p.property)
    rw [← he, dehom_proj hu h₀]
    exact OMA.ProjectiveLineCycle.projector_scale_invariant _ (inv_ne_zero h₀)
  right_inv z := by
    apply Subtype.ext
    change dehom (projPt z.val) = z.val
    rw [dehom_proj (affine_ne_zero z) (by rw [z.property.1]; exact one_ne_zero), z.property.1]
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun p : projectorPatch => p.val.val (i, 0) / p.val.val (0, 0))
    exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)).div
      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)) (fun p => p.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun z =>
      (differentiableAt_projPt (affine_ne_zero z)).continuousAt.comp continuous_subtype_val.continuousAt

def projectorSource : Set projectorPatch := projectorPatchEquiv ⁻¹' sliceSource

theorem projectorSource_open : IsOpen projectorSource :=
  sliceSource_open.preimage projectorPatchEquiv.continuous

theorem projectorSource_contains_plane {p : projectorPatch} (hp : p.val.val ∈ plane.carrier) :
    p ∈ projectorSource := by
  apply plane_slice_mem
  have h := congrArg (fun z : projectorPatch => z.val.val) (projectorPatchEquiv.symm_apply_apply p)
  change projPt (affinePoint p).val = p.val.val at h
  apply (projPt_mem_projectivized_iff (affine_ne_zero (affinePoint p))).mp
  rw [h]
  exact hp

/-- A complex four-coordinate chart of the actual cubic, with open source and target. -/
def projectorChart : projectorSource ≃ₜ sliceTarget :=
  (projectorPatchEquiv.subtype (p := fun x => x ∈ projectorSource)
    (q := fun z => z ∈ sliceSource) (fun _ => Iff.rfl)).trans sliceHomeomorph

theorem projectorChart_plane_iff (y : sliceTarget) :
    (projectorChart.symm y).val.val.val ∈ plane.carrier ↔
      y.val 0 + y.val 1 = 0 ∧ y.val 2 + y.val 3 = 0 := by
  change projPt (fill y.val) ∈ projectivized (LinearMap.range plane.embedding.toLinearMap) ↔ _
  have hne : fill y.val ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  exact (projPt_mem_projectivized_iff hne).trans (fill_mem_plane_iff _)

/-- The line of the standard plane missed by its first affine chart. -/
def removedLine : Set (HSpace 5) :=
  projectivized (LinearMap.ker pairs ⊓ LinearMap.ker (LinearMap.proj (0 : Fin 6) : Six →ₗ[ℂ] ℂ))

theorem mem_removedLine_iff {v : Six} (hv : v ≠ 0) :
    projPt v ∈ removedLine ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 + v 3 = 0 ∧ v 4 + v 5 = 0 := by
  rw [removedLine, projPt_mem_projectivized_iff hv]
  change (pairs v = 0 ∧ v 0 = 0) ↔ _
  constructor
  · rintro ⟨h, h₀⟩
    have h₁ : v 0 + v 1 = 0 := congrFun h 0
    exact ⟨h₀, by simpa [h₀] using h₁, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨?_, h₀⟩
    ext i
    fin_cases i <;> simp [pairs, h₀, h₁, h₂, h₃]

private def permAmbient (σ : Equiv.Perm (Fin 6)) (x : HSpace 5) : HSpace 5 :=
  fun p => x (σ p.1, σ p.2)

private theorem permAmbient_proj (σ : Equiv.Perm (Fin 6)) (u : Six) :
    permAmbient σ (projPt u) = projPt (u ∘ σ) := by
  have hd := Equiv.sum_comp σ (fun i => u i * star (u i))
  ext p : 1
  change _ / (∑ i, u i * star (u i)) = _ / (∑ i, u (σ i) * star (u (σ i)))
  rw [hd]
  rfl

private theorem permAmbient_mem (σ : Equiv.Perm (Fin 6)) (x : cubic) : permAmbient σ x.val ∈ cubic := by
  obtain ⟨u, hu, he, hF⟩ := x.property
  refine ⟨u ∘ σ, ?_, by rw [← he, permAmbient_proj], ?_⟩
  · intro h
    apply hu
    funext k
    simpa using congrFun h (σ.symm k)
  · exact (Equiv.sum_comp σ (fun i => u i ^ 3)).trans hF

/-- Coordinate permutations act on the official projector cubic. -/
def permCubic (σ : Equiv.Perm (Fin 6)) : cubic ≃ₜ cubic where
  toFun x := ⟨_, permAmbient_mem σ x⟩
  invFun x := ⟨_, permAmbient_mem σ.symm x⟩
  left_inv x := by ext p : 2; simp [permAmbient]
  right_inv x := by ext p : 2; simp [permAmbient]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    exact (continuous_apply _).comp continuous_subtype_val

def permutedPatch (σ : Equiv.Perm (Fin 6)) : Set cubic := (permCubic σ) ⁻¹' projectorPatch

private def movePatch (σ : Equiv.Perm (Fin 6)) : permutedPatch σ ≃ₜ projectorPatch :=
  (permCubic σ).subtype (fun _ => Iff.rfl)

def permutedSource (σ : Equiv.Perm (Fin 6)) : Set (permutedPatch σ) := (movePatch σ) ⁻¹' projectorSource

theorem permutedPatch_open (σ : Equiv.Perm (Fin 6)) : IsOpen (permutedPatch σ) :=
  projectorPatch_open.preimage (permCubic σ).continuous

theorem permutedSource_open (σ : Equiv.Perm (Fin 6)) : IsOpen (permutedSource σ) :=
  projectorSource_open.preimage (movePatch σ).continuous

def permutedChart (σ : Equiv.Perm (Fin 6)) : permutedSource σ ≃ₜ sliceTarget :=
  ((movePatch σ).subtype (p := fun x => x ∈ permutedSource σ)
    (q := fun z => z ∈ projectorSource) (fun _ => Iff.rfl)).trans projectorChart

theorem permutedChart_inverse (σ : Equiv.Perm (Fin 6)) (y : sliceTarget) :
    ((permutedChart σ).symm y).val.val.val = projPt (fill y.val ∘ σ.symm) :=
  permAmbient_proj σ.symm (fill y.val)

def secondPair : Equiv.Perm (Fin 6) where
  toFun := ![2, 3, 0, 1, 4, 5]
  invFun := ![2, 3, 0, 1, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def thirdPair : Equiv.Perm (Fin 6) where
  toFun := ![4, 5, 2, 3, 0, 1]
  invFun := ![4, 5, 2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- On the second chart, the removed line has three independent complex
normal coordinates `y₀, y₁, y₂ + y₃`. -/
theorem secondChart_line_iff (y : sliceTarget) :
    ((permutedChart secondPair).symm y).val.val.val ∈ removedLine ↔
      y.val 0 = 0 ∧ y.val 1 = 0 ∧ y.val 2 + y.val 3 = 0 := by
  rw [permutedChart_inverse, mem_removedLine_iff (v := fill y.val ∘ secondPair.symm)
    (fun h => one_ne_zero (congrFun h 2))]
  change (_ ∧ _ ∧ 1 + cubeChart.symm (rhs y.val) = 0 ∧ _) ↔ _
  constructor
  · rintro ⟨h₀, h₁, _, h₂⟩
    exact ⟨h₀, h₁, h₂⟩
  · rintro ⟨h₀, h₁, h₂⟩
    have h₃ : y.val 3 = -y.val 2 := by linear_combination h₂
    have h : rhs y.val = -1 := by simp [rhs, h₀, h₁, h₃]; ring
    exact ⟨h₀, h₁, by simp [h, minus_one_inverse], h₂⟩

def lastPoint : HSpace 5 := projPt (![0, 0, 0, 0, 1, -1] : Six)

/-- On the third chart, the remaining point is precisely the origin. -/
theorem thirdChart_point_iff (y : sliceTarget) :
    ((permutedChart thirdPair).symm y).val.val.val = lastPoint ↔ y.val = 0 := by
  rw [permutedChart_inverse]
  constructor
  · intro h
    have hne : (![0, 0, 0, 0, 1, -1] : Six) ≠ 0 := fun h => one_ne_zero (congrFun h 4)
    obtain ⟨r, hr⟩ := scalar_multiple_of_projPt_eq hne h
    ext k
    fin_cases k
    · simpa [fill, thirdPair] using congrFun hr 2
    · simpa [fill, thirdPair] using congrFun hr 3
    · simpa [fill, thirdPair] using congrFun hr 0
    · simpa [fill, thirdPair] using congrFun hr 1
  · intro hy
    have h : fill y.val ∘ thirdPair.symm = (![0, 0, 0, 0, 1, -1] : Six) := by
      rw [hy]
      ext i
      fin_cases i <;> simp [fill, thirdPair, rhs, minus_one_inverse]
    exact congrArg projPt h

/-- Flatten the two nested open chart conditions to an open subset of the cubic. -/
def chartDomain (σ : Equiv.Perm (Fin 6)) : Set cubic := Subtype.val '' permutedSource σ

theorem chartDomain_open (σ : Equiv.Perm (Fin 6)) : IsOpen (chartDomain σ) :=
  (permutedPatch_open σ).isOpenMap_subtype_val _ (permutedSource_open σ)

private def nest (σ : Equiv.Perm (Fin 6)) (z : chartDomain σ) : permutedSource σ := by
  have hp : z.val ∈ permutedPatch σ := by
    obtain ⟨a, _, h⟩ := z.property
    exact h ▸ a.property
  refine ⟨⟨z.val, hp⟩, ?_⟩
  obtain ⟨a, ha, h⟩ := z.property
  exact (Subtype.ext h : a = ⟨z.val, hp⟩) ▸ ha

private def nestedChart (σ : Equiv.Perm (Fin 6)) : chartDomain σ ≃ₜ permutedSource σ where
  toFun := nest σ
  invFun z := ⟨z.val.val, z.val, z.property, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def splitFour : Four ≃ₜ ℂ × Three where
  toFun y := (y 2, ![y 0, y 1, y 2 + y 3])
  invFun z := ![z.2 0, z.2 1, z.1, z.2 2 - z.1]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv z := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> simp
  continuous_toFun := by
    apply Continuous.prodMk (continuous_apply _)
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def lineTarget : Set (ℂ × Three) := splitFour.symm ⁻¹' sliceTarget

theorem lineTarget_open : IsOpen lineTarget := sliceTarget_open.preimage splitFour.symm.continuous

theorem lineTarget_zeroSection (t : ℂ) : (t, (0 : Three)) ∈ lineTarget := by
  change rhs ![0, 0, t, 0 - t] ∈ cubeChart.target
  have h : rhs ![0, 0, t, 0 - t] = -1 := by simp [rhs]; ring
  rw [h]
  exact minus_one_target

private def splitTarget : sliceTarget ≃ₜ lineTarget :=
  splitFour.subtype (fun y => by change y ∈ sliceTarget ↔ splitFour.symm (splitFour y) ∈ sliceTarget; simp)

def lineChart : chartDomain secondPair ≃ₜ lineTarget :=
  ((nestedChart secondPair).trans (permutedChart secondPair)).trans splitTarget

theorem lineChart_mem_iff (z : chartDomain secondPair) :
    z.val.val ∈ removedLine ↔ (lineChart z).val.2 = 0 := by
  let y := permutedChart secondPair (nest secondPair z)
  have h := secondChart_line_iff y
  dsimp only [y] at h
  rw [Homeomorph.symm_apply_apply] at h
  refine h.trans ?_
  change (y.val 0 = 0 ∧ y.val 1 = 0 ∧ y.val 2 + y.val 3 = 0) ↔
    (![y.val 0, y.val 1, y.val 2 + y.val 3] : Three) = 0
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    ext i
    fin_cases i <;> simp [h₀, h₁, h₂]
  · intro e
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩

def lastCubicPoint : cubic := by
  refine ⟨lastPoint, ![0, 0, 0, 0, 1, -1], fun h => one_ne_zero (congrFun h 4), rfl, ?_⟩
  norm_num [Fin.sum_univ_succ]

theorem last_mem_removedLine : lastCubicPoint.val ∈ removedLine := by
  change projPt (![0, 0, 0, 0, 1, -1] : Six) ∈ removedLine
  rw [mem_removedLine_iff (v := (![0, 0, 0, 0, 1, -1] : Six)) (fun h => one_ne_zero (congrFun h 4))]
  simp

def pointChart : chartDomain thirdPair ≃ₜ sliceTarget :=
  (nestedChart thirdPair).trans (permutedChart thirdPair)

theorem zero_mem_sliceTarget : (0 : Four) ∈ sliceTarget := by
  change rhs 0 ∈ cubeChart.target
  simpa [rhs] using minus_one_target

theorem pointChart_eq_iff (z : chartDomain thirdPair) :
    z.val = lastCubicPoint ↔ (pointChart z).val = 0 := by
  have h := thirdChart_point_iff (permutedChart thirdPair (nest thirdPair z))
  rw [Homeomorph.symm_apply_apply] at h
  exact Subtype.ext_iff.trans h

theorem last_mem_pointDomain : lastCubicPoint ∈ chartDomain thirdPair := by
  let y : sliceTarget := ⟨0, zero_mem_sliceTarget⟩
  have h : (pointChart.symm y).val = lastCubicPoint :=
    (pointChart_eq_iff _).mpr (by rw [Homeomorph.apply_symm_apply])
  exact h ▸ (pointChart.symm y).property

theorem lineDomain_ne_last {x : cubic} (hx : x ∈ chartDomain secondPair) : x ≠ lastCubicPoint := by
  rintro rfl
  obtain ⟨a, _, ha⟩ := hx
  have hp : lastCubicPoint ∈ permutedPatch secondPair := ha ▸ a.property
  change projPt (![0, 0, 0, 0, 1, -1] : Six) (2, 2) ≠ 0 at hp
  exact hp (by simp [projPt])

theorem lineDomain_of_line {x : cubic} (hx : x.val ∈ removedLine) (hne : x ≠ lastCubicPoint) :
    x ∈ chartDomain secondPair := by
  obtain ⟨v, hv, he, _⟩ := x.property
  obtain ⟨h₀, h₁, h₂, h₄⟩ := (mem_removedLine_iff hv).mp (he.symm ▸ hx)
  have h₅ : v 5 = -v 4 := by linear_combination h₄
  have hn : v 2 ≠ 0 := by
    intro h
    have h₃ : v 3 = 0 := by simpa [h] using h₂
    have hs : v = v 4 • (![0, 0, 0, 0, 1, -1] : Six) := by
      ext i
      fin_cases i <;> simp [h₀, h₁, h, h₃, h₅]
    have hc : v 4 ≠ 0 := fun hz => hv (by simpa [hz] using hs)
    exact hne (Subtype.ext (he.symm.trans ((congrArg projPt hs).trans
      (OMA.ProjectiveLineCycle.projector_scale_invariant _ hc))))
  have hrep : (permCubic secondPair x).val = projPt (v ∘ secondPair) := by
    change permAmbient secondPair x.val = _
    rw [← he, permAmbient_proj]
  have hv' : v ∘ secondPair ≠ 0 := fun h => hn (congrFun h 0)
  have hp : x ∈ permutedPatch secondPair := by
    change (permCubic secondPair x).val (0, 0) ≠ 0
    rw [hrep, diag_nonzero hv']
    exact hn
  refine ⟨⟨x, hp⟩, ?_, rfl⟩
  apply projectorSource_contains_plane
  change (permCubic secondPair x).val ∈ plane.carrier
  rw [hrep]
  apply (projPt_mem_projectivized_iff hv').mpr
  rw [← ker_pairs]
  change pairs (v ∘ secondPair) = 0
  ext i
  fin_cases i <;> simp [pairs, secondPair, h₀, h₁, h₂, h₄]

def firstChart : chartDomain (Equiv.refl _) ≃ₜ sliceTarget :=
  (nestedChart _).trans (permutedChart _)

theorem firstChart_plane_iff (z : chartDomain (Equiv.refl _)) :
    z.val.val ∈ plane.carrier ↔ (firstChart z).val 0 + (firstChart z).val 1 = 0 ∧
      (firstChart z).val 2 + (firstChart z).val 3 = 0 := by
  have h (y : sliceTarget) : (firstChart.symm y).val.val ∈ plane.carrier ↔
      y.val 0 + y.val 1 = 0 ∧ y.val 2 + y.val 3 = 0 := projectorChart_plane_iff y
  simpa using h (firstChart z)

theorem firstDomain_of_plane {x : cubic} (hx : x.val ∈ plane.carrier) (hl : x.val ∉ removedLine) :
    x ∈ chartDomain (Equiv.refl _) := by
  obtain ⟨v, hv, he, _⟩ := x.property
  have hpairs : pairs v = 0 := by
    apply (show v ∈ LinearMap.ker pairs ↔ pairs v = 0 from Iff.rfl).mp
    rw [ker_pairs]
    exact (projPt_mem_projectivized_iff hv).mp (he.symm ▸ hx)
  have h₀ : v 0 ≠ 0 := by
    intro h
    apply hl
    rw [← he, mem_removedLine_iff hv]
    have e : v 0 + v 1 = 0 := congrFun hpairs 0
    exact ⟨h, by simpa [h] using e, congrFun hpairs 1, congrFun hpairs 2⟩
  have hp : x ∈ permutedPatch (Equiv.refl _) := by
    change x.val (0, 0) ≠ 0
    rw [← he, diag_nonzero hv]
    exact h₀
  exact ⟨⟨x, hp⟩, projectorSource_contains_plane hx, rfl⟩

theorem firstDomain_avoids_line {x : cubic} (hx : x ∈ chartDomain (Equiv.refl _)) :
    x.val ∉ removedLine := by
  rintro hL
  obtain ⟨v, hvL, hv, he⟩ := hL
  obtain ⟨a, _, ha⟩ := hx
  have hp : x ∈ permutedPatch (Equiv.refl _) := ha ▸ a.property
  change x.val (0, 0) ≠ 0 at hp
  rw [← he, diag_nonzero hv] at hp
  exact hp hvL.2

/-- Cycle the three pairs of homogeneous coordinates. -/
def pairCycle : Equiv.Perm (Fin 6) where
  toFun := ![2,3,4,5,0,1]
  invFun := ![4,5,0,1,2,3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def cycleCubic : cubic ≃ₜ cubic := permCubic pairCycle

theorem cycleCubic_rep (x : cubic) {u : Six} (he : projPt u = x.val) :
    (cycleCubic x).val = projPt (u ∘ pairCycle) := by
  change permAmbient pairCycle x.val = _
  rw [← he, permAmbient_proj]

theorem cycleCubic_three (x : cubic) : cycleCubic (cycleCubic (cycleCubic x)) = x := by
  apply Subtype.ext
  ext p : 1
  have rot (i : Fin 6) : pairCycle (pairCycle (pairCycle i)) = i := by fin_cases i <;> rfl
  change x.val (pairCycle (pairCycle (pairCycle p.1)), pairCycle (pairCycle (pairCycle p.2))) = x.val p
  rw [rot, rot]

theorem cycleCubic_plane_iff (x : cubic) : (cycleCubic x).val ∈ plane.carrier ↔ x.val ∈ plane.carrier := by
  obtain ⟨v, hv, he, _⟩ := x.property
  have hn : v ∘ pairCycle ≠ 0 := by
    intro h
    apply hv
    ext i
    simpa using congrFun h (pairCycle.symm i)
  rw [cycleCubic_rep x he, ← he]
  change projPt (v ∘ pairCycle) ∈ projectivized _ ↔ projPt v ∈ projectivized _
  rw [projPt_mem_projectivized_iff hn, projPt_mem_projectivized_iff hv, ← ker_pairs]
  change pairs (v ∘ pairCycle) = 0 ↔ pairs v = 0
  constructor
  · intro h
    ext i
    fin_cases i
    · exact congrFun h 2
    · exact congrFun h 0
    · exact congrFun h 1
  · intro h
    ext i
    fin_cases i
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 0

end
end OMA.FermatFourfold.StandardPlaneNormal
