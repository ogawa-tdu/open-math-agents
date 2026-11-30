import HodgeSegreFourfold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OMA.ProjectorCells
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

/-- All projective points in the problem's Hermitian projector coordinates. -/
def points (n : ℕ) : Set (HSpace n) := {x | ∃ u, u ≠ 0 ∧ projPt u = x}

def hyperplane (n : ℕ) : Set (HSpace n) :=
  {x | ∃ u, u ≠ 0 ∧ projPt u = x ∧ u (Fin.last n) = 0}

abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev disk (n : ℕ) := ↥(Metric.closedBall (0 : V n) 1)

private theorem norm_disk {n : ℕ} (z : disk n) : ‖z.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp z.property

noncomputable def radial {n : ℕ} (z : V n) : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)

noncomputable def liftDisk {n : ℕ} (z : V n) : Fin (n+1) → ℂ :=
  Fin.snoc (fun i => z i) ((radial z : ℝ) : ℂ)

private theorem disk_energy {n : ℕ} (z : disk n) :
    (∑ i, ‖liftDisk z.val i‖ ^ 2) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [liftDisk, Fin.snoc_castSucc, Fin.snoc_last, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), radial, ← EuclideanSpace.norm_sq_eq]
  have h := norm_disk z
  have hn := norm_nonneg z.val
  rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - ‖z.val‖ ^ 2)]
  ring

private theorem complex_energy {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (∑ i, v i * star (v i)) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private theorem disk_denom {n : ℕ} (z : disk n) :
    (∑ i, liftDisk z.val i * star (liftDisk z.val i)) = 1 := by
  rw [complex_energy, disk_energy, Complex.ofReal_one]

private theorem lift_ne_zero {n : ℕ} (z : disk n) : liftDisk z.val ≠ 0 := by
  intro h
  have he := disk_energy z
  simp [h] at he

/-- A map from the ordinary Euclidean real 2n-ball into projective n-space. -/
noncomputable def characteristic (n : ℕ) (z : disk n) : points n :=
  ⟨projPt (liftDisk z.val), _, lift_ne_zero z, rfl⟩

private theorem lift_continuous {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun z : disk n => liftDisk z.val i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [liftDisk, Fin.snoc_last, radial]
    fun_prop
  | cast i =>
    simp only [liftDisk, Fin.snoc_castSucc]
    fun_prop

theorem characteristic_continuous (n : ℕ) : Continuous (characteristic n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ij
  change Continuous (fun z : disk n => liftDisk z.val ij.1 * star (liftDisk z.val ij.2) / _)
  simp only [disk_denom, div_one]
  exact (lift_continuous _).mul ((lift_continuous _).star)

theorem projector_scale {n : ℕ} (c : ℂ) (hc : c ≠ 0) (u : Fin (n+1) → ℂ) :
    projPt (c • u) = projPt u := by
  have h : (∑ i, (c • u) i * star ((c • u) i)) =
      (c * star c) * ∑ i, u i * star (u i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, star_mul]
    ac_rfl
  funext ij
  unfold projPt
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  rw [show c * u ij.1 * (star (u ij.2) * star c) =
      (c * star c) * (u ij.1 * star (u ij.2)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hc (by simpa using hc))

private theorem positive_last_lift {n : ℕ} (u : Fin (n+1) → ℂ) (hu : u ≠ 0) :
    ∃ v : V (n+1), ‖v‖ = 1 ∧ (∃ t : ℝ, 0 ≤ t ∧ v (Fin.last n) = (t : ℂ)) ∧
      projPt v.ofLp = projPt u := by
  classical
  let c : ℂ := if u (Fin.last n) = 0 then 1 else (u (Fin.last n))⁻¹
  have hc : c ≠ 0 := by dsimp [c]; split <;> simp_all
  let w : V (n+1) := WithLp.toLp 2 (c • u)
  have hw : w ≠ 0 := by
    intro hw
    have he : c • u = 0 := congrArg WithLp.ofLp hw
    exact hu ((smul_eq_zero.mp he).resolve_left hc)
  let v : V (n+1) := (‖w‖⁻¹ : ℝ) • w
  refine ⟨v, ?_, ?_, ?_⟩
  · simp [v, norm_smul, hw]
  · by_cases h : u (Fin.last n) = 0
    · exact ⟨0, le_rfl, by simp [v, w, c, h, PiLp.smul_apply]⟩
    · refine ⟨‖w‖⁻¹, inv_nonneg.mpr (norm_nonneg _), ?_⟩
      simp [v, w, c, h, PiLp.smul_apply, Complex.real_smul]
  · have ev : v.ofLp = ((‖w‖⁻¹ : ℝ) : ℂ) • (c • u) := by
      funext i
      change (‖w‖⁻¹ : ℝ) • _ = ((‖w‖⁻¹ : ℝ) : ℂ) * _
      exact Complex.real_smul
    rw [ev, projector_scale _ (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hw)),
      projector_scale c hc]

private noncomputable def truncate {n : ℕ} (v : V (n+1)) : V n :=
  WithLp.toLp 2 (fun i => v i.castSucc)

private theorem truncate_energy {n : ℕ} (v : V (n+1)) :
    ‖truncate v‖ ^ 2 + ‖v (Fin.last n)‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v, Fin.sum_univ_castSucc]
  rfl

theorem characteristic_surjective (n : ℕ) : Function.Surjective (characteristic n) := by
  rintro ⟨x,u,hu,rfl⟩
  obtain ⟨v,hv,⟨t,ht,hlast⟩,hp⟩ := positive_last_lift u hu
  have he := truncate_energy v
  rw [hv,hlast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at he
  have hd : truncate v ∈ Metric.closedBall 0 1 := by
    apply mem_closedBall_zero_iff.mpr
    nlinarith [norm_nonneg (truncate v), sq_nonneg t]
  have hr : radial (truncate v) = t := by
    dsimp [radial]
    rw [show 1 - ‖truncate v‖ ^ 2 = t ^ 2 by nlinarith, Real.sqrt_sq ht]
  refine ⟨⟨truncate v,hd⟩, Subtype.ext ?_⟩
  change projPt (liftDisk (truncate v)) = projPt u
  suffices hh : liftDisk (truncate v) = v.ofLp by rw [hh, hp]
  funext i
  induction i using Fin.lastCases with
  | last => simpa only [liftDisk, Fin.snoc_last, hr] using hlast.symm
  | cast i => simp [liftDisk,truncate]

/-- The characteristic map is a quotient map from the compact Euclidean disk
onto the Hausdorff projector carrier. -/
theorem characteristic_quotient (n : ℕ) : Topology.IsQuotientMap (characteristic n) :=
  Topology.IsQuotientMap.of_surjective_continuous (characteristic_surjective n) (characteristic_continuous n)

theorem characteristic_on_boundary_iff {n : ℕ} (z : disk n) :
    (characteristic n z).val ∈ hyperplane n ↔ ‖z.val‖ = 1 := by
  constructor
  · rintro ⟨v,hv,e,hvlast⟩
    obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hv e.symm
    have hlast : ((radial z.val : ℝ) : ℂ) = 0 := by
      have he := congrFun hc (Fin.last n)
      simpa [liftDisk, hvlast, Pi.smul_apply] using he
    have hz : Real.sqrt (1 - ‖z.val‖ ^ 2) = 0 := Complex.ofReal_eq_zero.mp hlast
    have hn := norm_disk z
    have hn' := norm_nonneg z.val
    have hs := Real.sq_sqrt (by nlinarith : 0 ≤ 1-‖z.val‖ ^ 2)
    rw [hz] at hs
    nlinarith
  · intro hz
    refine ⟨liftDisk z.val,lift_ne_zero z,rfl,?_⟩
    simp [liftDisk,radial,hz]

theorem boundary_image (n : ℕ) :
    (fun z : disk n => (characteristic n z).val) '' {z | ‖z.val‖ = 1} = hyperplane n := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (characteristic_on_boundary_iff z).mpr hz
  · intro hx
    have hx' : x ∈ points n := by obtain ⟨v,hv,e,_⟩ := hx; exact ⟨v,hv,e⟩
    obtain ⟨z,hz⟩ := characteristic_surjective n ⟨x,hx'⟩
    exact ⟨z, (characteristic_on_boundary_iff z).mp (hz.symm ▸ hx), congrArg Subtype.val hz⟩

private def chartRegion (n : ℕ) : Set (points n) := {x | x.val ∉ hyperplane n}

private def openToClosed {n : ℕ} (z : ↥(Metric.ball (0 : V n) 1)) : disk n :=
  ⟨z.val,Metric.ball_subset_closedBall z.property⟩

noncomputable def openCell {n : ℕ} (z : ↥(Metric.ball (0 : V n) 1)) : chartRegion n :=
  ⟨characteristic n (openToClosed z), fun h =>
    ne_of_lt (show ‖z.val‖ < 1 from mem_ball_zero_iff.mp z.property)
      ((characteristic_on_boundary_iff (openToClosed z)).mp h)⟩

private noncomputable def recover {n : ℕ} (x : HSpace n) : V n :=
  WithLp.toLp 2 (fun i => x (i.castSucc,Fin.last n) /
    ((Real.sqrt (x (Fin.last n,Fin.last n)).re : ℝ) : ℂ))

private theorem characteristic_entry {n : ℕ} (z : disk n) (i j : Fin (n+1)) :
    (characteristic n z).val (i,j) = liftDisk z.val i * star (liftDisk z.val j) := by
  change _ / _ = _
  rw [disk_denom, div_one]

private theorem last_diagonal {n : ℕ} (z : disk n) :
    (((characteristic n z).val (Fin.last n,Fin.last n)).re) = (radial z.val)^2 := by
  rw [characteristic_entry]
  simp [liftDisk, pow_two]

private theorem recover_openCell {n : ℕ} (z : ↥(Metric.ball (0 : V n) 1)) :
    recover (openCell z).val.val = z.val := by
  have h : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
  have hr : 0 < radial z.val := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z.val])
  ext i
  change (characteristic n (openToClosed z)).val (i.castSucc,Fin.last n) /
    ((Real.sqrt ((characteristic n (openToClosed z)).val (Fin.last n,Fin.last n)).re : ℝ) : ℂ) = _
  rw [last_diagonal, Real.sqrt_sq (show 0 ≤ radial (openToClosed z).val from hr.le), characteristic_entry]
  change liftDisk z.val i.castSucc * star (liftDisk z.val (Fin.last n)) / (radial z.val : ℂ) = _
  simp [liftDisk, (by exact_mod_cast hr.ne' : (radial z.val : ℂ) ≠ 0)]

private theorem openCell_surj (n : ℕ) : Function.Surjective (openCell (n := n)) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := characteristic_surjective n x
  have hn : ‖z.val‖ < 1 := lt_of_le_of_ne (norm_disk z)
    (fun e => hx ((characteristic_on_boundary_iff z).mpr e))
  exact ⟨⟨z.val,mem_ball_zero_iff.mpr hn⟩,rfl⟩

private theorem recover_in_ball {n : ℕ} (x : chartRegion n) :
    recover x.val.val ∈ Metric.ball 0 1 := by
  obtain ⟨z,rfl⟩ := openCell_surj n x
  rw [recover_openCell]
  exact z.property

/-- The ordinary open real 2n-ball maps homeomorphically onto the complement of
the coordinate hyperplane; the inverse is read directly from the last column. -/
noncomputable def openCellHomeomorph (n : ℕ) :
    ↥(Metric.ball (0 : V n) 1) ≃ₜ {x : points n // x.val ∉ hyperplane n} where
  toFun := openCell
  invFun x := ⟨recover x.val.val, recover_in_ball x⟩
  left_inv z := Subtype.ext (recover_openCell z)
  right_inv := by
    intro x
    obtain ⟨z,rfl⟩ := openCell_surj n x
    exact congrArg openCell (Subtype.ext (recover_openCell z))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (characteristic_continuous _).comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold recover
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
    apply continuous_pi
    intro i
    apply Continuous.div
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (Complex.continuous_re.comp ((continuous_apply _).comp
          (continuous_subtype_val.comp continuous_subtype_val))))
    · intro x
      obtain ⟨z,rfl⟩ := openCell_surj n x
      have hn := mem_ball_zero_iff.mp z.property
      have hr : 0 < radial z.val := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z.val])
      change ((Real.sqrt ((characteristic n (openToClosed z)).val (Fin.last n,Fin.last n)).re : ℝ) : ℂ) ≠ 0
      rw [last_diagonal, Real.sqrt_sq (show 0 ≤ radial (openToClosed z).val from hr.le)]
      exact_mod_cast hr.ne'

private noncomputable def block {n : ℕ} (x : HSpace n) : HSpace (n+1) :=
  fun ij => Fin.lastCases 0 (fun i => Fin.lastCases 0 (fun j => x (i,j)) ij.2) ij.1

private def submatrix {n : ℕ} (x : HSpace (n+1)) : HSpace n :=
  fun ij => x (ij.1.castSucc,ij.2.castSucc)

private theorem projector_snoc_zero {n : ℕ} (u : Fin (n+1) → ℂ) :
    projPt (Fin.snoc u 0) = block (projPt u) := by
  funext ij
  obtain ⟨i,j⟩ := ij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [block, projPt, Fin.sum_univ_castSucc]

private theorem block_mem {n : ℕ} {x : HSpace n} (hx : x ∈ points n) :
    block x ∈ hyperplane (n+1) := by
  obtain ⟨v,hv,rfl⟩ := hx
  refine ⟨Fin.snoc v 0, ?_, projector_snoc_zero v, Fin.snoc_last ..⟩
  intro he
  apply hv
  funext i
  simpa using congrFun he i.castSucc

private theorem block_surj (n : ℕ) {x : HSpace (n+1)} (hx : x ∈ hyperplane (n+1)) :
    ∃ y ∈ points n, block y = x := by
  obtain ⟨v,hv,rfl,hl⟩ := hx
  let u (i : Fin (n+1)) := v i.castSucc
  have h : Fin.snoc u 0 = v := by
    funext i
    induction i using Fin.lastCases <;> simp [u, hl]
  have hu : u ≠ 0 := by
    intro e
    apply hv
    rw [← h,e]
    funext i
    induction i using Fin.lastCases <;> simp
  exact ⟨projPt u, ⟨u,hu,rfl⟩, (projector_snoc_zero u).symm.trans (congrArg projPt h)⟩

private theorem submatrix_block {n : ℕ} (x : HSpace n) : submatrix (block x) = x := by
  funext ij
  simp [submatrix,block]

/-- The skeleton hit by the attaching sphere is a projective space of one lower
complex dimension, in its actual projector coordinates. -/
noncomputable def hyperplaneHomeomorph (n : ℕ) : points n ≃ₜ hyperplane (n+1) where
  toFun x := ⟨block x.val, block_mem x.property⟩
  invFun x := ⟨submatrix x.val, by
    obtain ⟨y,hy,e⟩ := block_surj n x.property
    simpa [← e,submatrix_block] using hy⟩
  left_inv x := Subtype.ext (submatrix_block x.val)
  right_inv x := by
    apply Subtype.ext
    obtain ⟨y,_,e⟩ := block_surj n x.property
    change block (submatrix x.val) = x.val
    rw [← e, submatrix_block]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro ⟨i,j⟩
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [block] <;> first | exact continuous_const | exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro ij
    exact (continuous_apply _).comp continuous_subtype_val

/-- The sphere attachment is projectivization of the boundary vector. For
n=1 this is the map from S³ to the projective line. -/
theorem sphere_attaching_map {n : ℕ} (z : disk (n+1)) (hz : ‖z.val‖ = 1) :
    (characteristic (n+1) z).val = block (projPt z.val.ofLp) := by
  change projPt (liftDisk z.val) = _
  have h : radial z.val = 0 := by simp [radial,hz]
  simpa [liftDisk,h] using projector_snoc_zero z.val.ofLp

/-- Exact equivalence relation for the disk quotient. Distinct disk points are
identified precisely on the attaching sphere, when their complex lines agree. -/
theorem characteristic_eq_iff {n : ℕ} (x y : disk (n+1)) :
    characteristic (n+1) x = characteristic (n+1) y ↔ x = y ∨
      (‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧ projPt x.val.ofLp = projPt y.val.ofLp) := by
  constructor
  · intro e
    have hb : ‖x.val‖ = 1 ↔ ‖y.val‖ = 1 := by
      rw [← characteristic_on_boundary_iff x, ← characteristic_on_boundary_iff y, e]
    by_cases h : ‖x.val‖ = 1
    · refine Or.inr ⟨h,hb.mp h,?_⟩
      have eh := congrArg Subtype.val e
      rw [sphere_attaching_map x h,sphere_attaching_map y (hb.mp h)] at eh
      simpa only [submatrix_block] using congrArg submatrix eh
    · let a : ↥(Metric.ball (0 : V (n+1)) 1) :=
        ⟨x.val, mem_ball_zero_iff.mpr (lt_of_le_of_ne (norm_disk x) h)⟩
      let b : ↥(Metric.ball (0 : V (n+1)) 1) :=
        ⟨y.val, mem_ball_zero_iff.mpr (lt_of_le_of_ne (norm_disk y) (mt hb.mpr h))⟩
      have ee : openCellHomeomorph (n+1) a = openCellHomeomorph (n+1) b := Subtype.ext e
      exact Or.inl (Subtype.ext (congrArg (fun z : ↥(Metric.ball (0 : V (n+1)) 1) => z.val)
        ((openCellHomeomorph _).injective ee)))
  · rintro (rfl | ⟨hx,hy,e⟩)
    · rfl
    · apply Subtype.ext
      rw [sphere_attaching_map x hx,sphere_attaching_map y hy,e]

theorem projective_zero : points 0 = {fun _ => (1 : ℂ)} := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    have h : v 0 ≠ 0 := by
      intro e
      apply hv
      funext i
      fin_cases i
      exact e
    change projPt v = _
    funext ij
    obtain ⟨i,j⟩ := ij
    fin_cases i
    fin_cases j
    simp [projPt, h]
  · rintro rfl
    exact ⟨fun _ => 1, by intro e; exact one_ne_zero (congrFun e 0),
      by funext ij; simp [projPt]⟩

theorem segre_plane_points : points 2 = OMA.SegreGeometry.projectorPlane := rfl

theorem segre_line_hyperplane :
    hyperplane 2 = OMA.SegreGeometry.planeCoordinates ({0,1} : Finset (Fin 3)) := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl,hl⟩
    refine ⟨v,hv,rfl,?_⟩
    intro i hi
    fin_cases i <;> first | exact hl | simp at hi
  · rintro ⟨v,hv,rfl,h⟩
    exact ⟨v,hv,rfl,h (Fin.last 2) (by decide)⟩

/-- The cell of a projective-plane point in the coordinate flag
P⁰ ⊂ P¹ ⊂ P², indexed by complex dimension. -/
noncomputable def planeCellIndex (x : points 2) : Fin 3 := by
  classical
  exact if x.val ∈ hyperplane 2 then if submatrix x.val ∈ hyperplane 1 then 0 else 1 else 2

private noncomputable def includeLower {n : ℕ} (x : points n) : points (n+1) :=
  ⟨block x.val, by obtain ⟨u,hu,e,_⟩ := block_mem x.property; exact ⟨u,hu,e⟩⟩

theorem planeCellIndex_top (z : ↥(Metric.ball (0 : V 2) 1)) :
    planeCellIndex ((openCell z).val) = 2 := by
  classical
  have h : (openCell z).val.val ∉ hyperplane 2 := (openCell z).property
  simp [planeCellIndex,h]

theorem planeCellIndex_line (z : ↥(Metric.ball (0 : V 1) 1)) :
    planeCellIndex (includeLower (openCell z).val) = 1 := by
  classical
  have h : (openCell z).val.val ∉ hyperplane 1 := (openCell z).property
  simp [planeCellIndex, includeLower, block_mem (openCell z).val.property, submatrix_block,h]

theorem planeCellIndex_point (x : points 0) :
    planeCellIndex (includeLower (includeLower x)) = 0 := by
  classical
  have h : block (block x.val) ∈ hyperplane 2 := block_mem (includeLower x).property
  simp [planeCellIndex, includeLower,submatrix_block,block_mem x.property,h]

/-- Every point occurs in one of the three actual charts; the three displayed
index computations ensure that these images are disjoint. -/
theorem planeCell_cover (x : points 2) :
    (∃ z : ↥(Metric.ball (0 : V 2) 1), x = (openCell z).val) ∨
    (∃ z : ↥(Metric.ball (0 : V 1) 1), x = includeLower (openCell z).val) ∨
    (∃ z : points 0, x = includeLower (includeLower z)) := by
  by_cases hx : x.val ∈ hyperplane 2
  · obtain ⟨y,hy,e⟩ := block_surj 1 hx
    let t : points 1 := ⟨y,hy⟩
    have he : x = includeLower t := Subtype.ext e.symm
    by_cases ht : t.val ∈ hyperplane 1
    · obtain ⟨q,hq,eq⟩ := block_surj 0 ht
      refine Or.inr (Or.inr ⟨⟨q,hq⟩,he.trans (congrArg includeLower ?_)⟩)
      exact Subtype.ext eq.symm
    · obtain ⟨z,hz⟩ := openCell_surj 1 ⟨t,ht⟩
      exact Or.inr (Or.inl ⟨z,he.trans (congrArg includeLower (congrArg Subtype.val hz).symm)⟩)
  · obtain ⟨z,hz⟩ := openCell_surj 2 ⟨x,hx⟩
    exact Or.inl ⟨z,(congrArg Subtype.val hz).symm⟩

/-- A product disk parametrizes a product of projective spaces by a quotient
map. On the two disks' interiors the parametrization is a product homeomorphism. -/
theorem productCharacteristic_quotient (n m : ℕ) :
    Topology.IsQuotientMap (Prod.map (characteristic n) (characteristic m)) :=
  Topology.IsQuotientMap.of_surjective_continuous
    ((characteristic_surjective n).prodMap (characteristic_surjective m))
    ((characteristic_continuous n).prodMap (characteristic_continuous m))

noncomputable def productOpenCellHomeomorph (n m : ℕ) :=
  (openCellHomeomorph n).prodCongr (openCellHomeomorph m)

def realCellDimension (ij : Fin 3 × Fin 3) : ℕ := 2 * (ij.1.val + ij.2.val)

/-- The indices select the actual two-factor strata under the Segre
homeomorphism, so each point has a well-defined cell in this enumeration. -/
noncomputable def segreCellIndex (x : OMA.SegreGeometry.segreFourfold) : Fin 3 × Fin 3 :=
  (planeCellIndex (OMA.SegreGeometry.segreHomeomorph.symm x).1,
   planeCellIndex (OMA.SegreGeometry.segreHomeomorph.symm x).2)

theorem planeCellIndex_surjective : Function.Surjective planeCellIndex := by
  let origin (n : ℕ) : ↥(Metric.ball (0 : V n) 1) := ⟨0,by simp⟩
  let p : points 0 := ⟨fun _ => 1, projective_zero ▸ Set.mem_singleton _⟩
  intro i
  fin_cases i
  · exact ⟨_,planeCellIndex_point p⟩
  · exact ⟨_,planeCellIndex_line (origin 1)⟩
  · exact ⟨_,planeCellIndex_top (origin 2)⟩

theorem segreCellIndex_surjective : Function.Surjective segreCellIndex := by
  rintro ⟨i,j⟩
  obtain ⟨x,hx⟩ := planeCellIndex_surjective i
  obtain ⟨y,hy⟩ := planeCellIndex_surjective j
  refine ⟨OMA.SegreGeometry.segreHomeomorph (x,y), ?_⟩
  simp [segreCellIndex,hx,hy]

theorem cell_parameter_real_dimension (n : ℕ) : Module.finrank ℝ (V n) = 2*n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (V n)]
  simp [V,Complex.finrank_real_complex]

theorem product_parameter_real_dimension (i j : Fin 3) :
    Module.finrank ℝ (V i.val × V j.val) = realCellDimension (i,j) := by
  rw [Module.finrank_prod,cell_parameter_real_dimension,cell_parameter_real_dimension]
  exact (Nat.mul_add 2 i.val j.val).symm

abbrev productCellIndices (k : ℕ) := {ij : Fin 3 × Fin 3 // realCellDimension ij = k}

theorem product_cell_counts :
    Fintype.card (productCellIndices 0) = 1 ∧ Fintype.card (productCellIndices 2) = 2 ∧
    Fintype.card (productCellIndices 4) = 3 ∧ Fintype.card (productCellIndices 6) = 2 ∧
    Fintype.card (productCellIndices 8) = 1 ∧ Fintype.card (productCellIndices 3) = 0 ∧
    Fintype.card (productCellIndices 5) = 0 := by decide

/-- Rank computation in the free cellular groups. Identifying these groups'
homology with the problem's singular homology requires the cellular comparison. -/
theorem adjacent_cellular_ranks :
    Module.finrank ℚ (productCellIndices 3 → ℚ) = 0 ∧
    Module.finrank ℚ (productCellIndices 4 → ℚ) = 3 ∧
    Module.finrank ℚ (productCellIndices 5 → ℚ) = 0 := by
  simp only [Module.finrank_fintype_fun_eq_card]
  decide

end OMA.ProjectorCells
