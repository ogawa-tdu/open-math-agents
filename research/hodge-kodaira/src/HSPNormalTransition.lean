import HSPNormalDual

/-! On overlaps the inverse metric changes by conjugate congruence.
This gives an exact unitary transition between normal centers. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open OMA.HodgeFiniteness OMA.HodgeGreen.FrameCalc
open Set Filter Metric
open scoped Topology Manifold
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {p : Finset (Patch L)}
open Complex (I)
open OMA.HodgeGreen.DualFS OMA.HodgeGreen
variable {a b : Patch L} {u : HChartSpace d}
open scoped Matrix
variable (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

def columns (E : Fin d → HChartSpace d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r k => E k r

theorem columns_axes : columns (OMA.HodgeGreen.Normal.axes d) = 1 := by
  ext r k
  simp [columns,OMA.HodgeGreen.Normal.axes,Pi.single_apply,Matrix.one_apply]

theorem Chart.apply_sum (C : Chart a) (h : u ∈ b.U) (hw : b.point u ∈ a.W)
    (v : HChartSpace d) (r : Fin d) :
    let R := fderiv ℝ C.inv (b.point u)
    let D := fderiv ℝ b.point u
    R (D v) r = ∑ l, R (D (axis l)) r * v l := by
  intro R D
  have lin (z : ℂ) (v : HChartSpace d) : R (D (z • v)) = z • R (D v) := by
    rw [OMA.HodgeBlocks.Chart.split_scalar z v, map_add, map_smul D, map_smul D,
      map_add, map_smul R, map_smul R, (C.linear (b := b) h hw v).1,
      OMA.HodgeBlocks.Chart.split_scalar z]
  have sum : ∑ l, v l • axis l = v := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply,mul_ite]
  conv_lhs => rw [← sum]
  rw [map_sum,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [lin,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem inverse_transition (hs : SmoothProj n d Y)
    (hu : u ∈ domain i j) (hw : i.val.point u ∈ i.val.W)
    {E F : Fin d → HChartSpace d}
    (hi : Frame E (fderiv ℝ i.val.point u) (i.val.point u))
    (hj : Frame F (fderiv ℝ j.val.point (coord C i j u)) (j.val.point (coord C i j u))) :
    let D := columns (back C i j u)
    (D * columns F) * (D * columns F)ᴴ = columns E * (columns E)ᴴ := by
  intro D
  let y := coord C i j u
  have h := (C j).right (i.val.point u)
    ⟨i.val.belongs (i.val.sub (interior_subset hu.1)),hu.2⟩
  have he : j.val.point y = i.val.point u := h.2
  have hy : y ∈ j.val.U := j.val.sub (interior_subset h.1)
  have hw' : j.val.point y ∈ i.val.W := he.symm ▸ hw
  let R := fderiv ℝ (C i).inv (j.val.point y)
  let J := fderiv ℝ j.val.point y
  have elem (r k : Fin d) : (D * columns F) r k = R (J (F k)) r := by
    have dy : DifferentiableAt ℝ j.val.point y :=
      ((chart_smooth j.val.hg 1).contDiffAt (j.val.hg.1.mem_nhds hy)).differentiableAt (by simp)
    have dr := ((C i).smooth _ hw' 1).differentiableAt (by simp)
    rw [Matrix.mul_apply,(C i).apply_sum (b := j.val) hy hw' (F k) r]
    apply Finset.sum_congr rfl
    intro l _
    change fderiv ℝ ((C i).inv ∘ j.val.point) y (axis l) r * F k l = _
    rw [fderiv_comp y dr dy]
    rfl
  ext r l
  have eb := inverseRow_frame hs (C i) (b := j.val) hy hw' hj r l
  have ea := inverseRow_frame hs (C i) (b := i.val) (i.val.sub (interior_subset hu.1)) hw hi r l
  have eq : inverseRow hs R (j.val.point y) r l =
      inverseRow hs (fderiv ℝ (C i).inv (i.val.point u)) (i.val.point u) r l := by
    unfold R
    rw [he]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,elem]
  refine eb.symm.trans (eq.trans (ea.trans ?_))
  simp only [(C i).left_deriv (interior_subset hu.1) hw]
  rfl

theorem back_unitary (hs : SmoothProj n d Y)
    (hu : u ∈ domain i j) (hw : i.val.point u ∈ i.val.W)
    (hi : Frame (OMA.HodgeGreen.Normal.axes d) (fderiv ℝ i.val.point u) (i.val.point u))
    (hj : Frame (OMA.HodgeGreen.Normal.axes d) (fderiv ℝ j.val.point (coord C i j u))
      (j.val.point (coord C i j u))) :
    columns (back C i j u) * (columns (back C i j u))ᴴ = 1 := by
  simpa only [columns_axes,mul_one,Matrix.conjTranspose_one] using
    inverse_transition C i j hs hu hw hi hj

end OMA.HodgeKodaira.Pairing
