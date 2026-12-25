import HSPNormalTransition

/-! The Jacobian equals the ratio of the inverse metric densities. -/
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

def frameWeight (E : Fin d → HChartSpace d) : ℝ :=
  Complex.normSq (columns E).det

theorem jac_columns (hu : u ∈ domain i j) :
    jac C i j u = Complex.normSq (columns (fun k => fderiv ℝ (coord C i j) u (axis k))).det := by
  let D := fderiv ℝ (coord C i j) u
  have hu' := i.val.sub (interior_subset hu.1)
  have dy : DifferentiableAt ℝ i.val.point u :=
    ((chart_smooth i.val.hg 1).contDiffAt (i.val.hg.1.mem_nhds hu')).differentiableAt (by simp)
  have dr := ((C j).smooth _ hu.2 1).differentiableAt (by simp)
  have hI (v : HChartSpace d) : D (I • v) = I • D v := by
    unfold D coord
    rw [fderiv_comp _ dr dy]
    exact ((C j).linear (b := i.val) hu' hu.2 v).1
  let A : HChartSpace d →ₗ[ℂ] HChartSpace d := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro z v
      rw [OMA.HodgeBlocks.Chart.split_scalar z v,map_add,map_smul D,map_smul D,hI,RingHom.id_apply,
        OMA.HodgeBlocks.Chart.split_scalar z] }
  have eq : columns (fun k => D (axis k)) = LinearMap.toMatrix' A := by
    ext r k
    rw [LinearMap.toMatrix'_apply]
    rfl
  change |LinearMap.det (A.restrictScalars ℝ)| =
    Complex.normSq (columns (fun k => D (axis k))).det
  rw [eq,LinearMap.det_toMatrix',LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  exact abs_of_nonneg (Complex.normSq_nonneg _)

private theorem weight_formula {D X Y : Matrix (Fin d) (Fin d) ℂ}
    (e : (D * Y) * (D * Y)ᴴ = X * Xᴴ) :
    Complex.normSq D.det * Complex.normSq Y.det = Complex.normSq X.det := by
  have h := congrArg Matrix.det e
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_mul X,Matrix.det_conjTranspose,
    Complex.star_def,Complex.mul_conj,Complex.mul_conj,
    Matrix.det_mul,map_mul] at h
  exact Complex.ofReal_injective h

theorem jac_frame (hs : SmoothProj n d Y)
    (hu : u ∈ domain i j) (hw : i.val.point u ∈ i.val.W)
    {E F : Fin d → HChartSpace d}
    (hi : Frame E (fderiv ℝ i.val.point u) (i.val.point u))
    (hj : Frame F (fderiv ℝ j.val.point (coord C i j u)) (j.val.point (coord C i j u))) :
    jac C i j u * frameWeight E = frameWeight F := by
  let y := coord C i j u
  have h := (C j).right (i.val.point u)
    ⟨i.val.belongs (i.val.sub (interior_subset hu.1)),hu.2⟩
  have he : j.val.point y = i.val.point u := h.2
  have hw' : j.val.point y ∈ i.val.W := he.symm ▸ hw
  have hw'' : j.val.point y ∈ j.val.W := by rw [he]; exact hu.2
  have hv : y ∈ domain j i := ⟨h.1,hw'⟩
  have h' := (C i).right _ ⟨j.val.belongs (j.val.sub (interior_subset h.1)),hw'⟩
  have rev : coord C j i y = u :=
    (C i).inj (interior_subset h'.1) (interior_subset hu.1) (h'.2.trans he)
  have hi' : Frame E (fderiv ℝ i.val.point (coord C j i y)) (i.val.point (coord C j i y)) := by
    rwa [rev]
  have eq := weight_formula (inverse_transition C j i hs hv hw'' hj hi')
  unfold back at eq
  rw [rev] at eq
  rw [jac_columns C i j hu]
  exact eq

end OMA.HodgeKodaira.Pairing
