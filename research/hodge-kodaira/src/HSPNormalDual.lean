import HSPNormal

/-! The inverse Fubini–Study coefficients in two frames can be compared
by evaluating a single ambient Hamiltonian vector field. -/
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

theorem Chart.linear (C : Chart a) (h : u ∈ b.U) (hw : b.point u ∈ a.W)
    (v : HChartSpace d) :
    let D := fderiv ℝ b.point u
    let R := fderiv ℝ C.inv (b.point u)
    R (D (I • v)) = I • R (D v) ∧ fderiv ℝ a.point (C.inv (b.point u)) (R (D v)) = D v := by
  let W := a.W ∩ C.inv ⁻¹' a.U
  have op : IsOpen W :=
    (show ContinuousOn C.inv a.W from
      fun y hy => (C.smooth y hy 0).continuousAt.continuousWithinAt).isOpen_inter_preimage
        a.op a.hg.1
  have hx : b.point u ∈ W :=
    ⟨hw,a.sub (interior_subset (C.right _ ⟨b.belongs h,hw⟩).1)⟩
  exact chart_linear a.hg a.imm op
    (fun k y hy => (C.smooth y hy.1 k).contDiffWithinAt) (fun _ hy => hy.2)
    (fun y hy => (C.right y ⟨hy.1,hy.2.1⟩).2) b.hg h hx v

theorem Chart.left_deriv (C : Chart a) (h : u ∈ a.K) (hw : a.point u ∈ a.W)
    (v : HChartSpace d) :
    fderiv ℝ C.inv (a.point u) (fderiv ℝ a.point u v) = v := by
  have e := C.right _ ⟨a.belongs (a.sub h),hw⟩
  have e' := C.inj (interior_subset e.1) h e.2
  have h' := (C.linear (b := a) (a.sub h) hw v).2
  rw [e'] at h'
  exact a.imm u (a.sub h) h'

def inverseRow (hs : SmoothProj n d Y) (R : HSpace n →L[ℝ] HChartSpace d)
    (x : HSpace n) (r l : Fin d) : ℂ :=
  let α := Complex.imCLM.comp ((ContinuousLinearMap.proj l).comp R)
  R (dualField hs α x) r

theorem inverseRow_frame (hs : SmoothProj n d Y) (C : Chart a)
    (h : u ∈ b.U) (hw : b.point u ∈ a.W)
    {E : Fin d → HChartSpace d} (hf : Frame E (fderiv ℝ b.point u) (b.point u))
    (r l : Fin d) :
    let x := b.point u
    let R := fderiv ℝ C.inv x
    let D := fderiv ℝ b.point u
    inverseRow hs R x r l = ∑ k, R (D (E k)) r * star (R (D (E k)) l) := by
  intro x R D
  let α := Complex.imCLM.comp ((ContinuousLinearMap.proj l).comp R)
  have e : dualField hs α x = vector α E D :=
    dualField_isDual hs α b.hg u h (b.imm u h) E hf
  change R (dualField hs α x) r = _
  rw [e,vector,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub,map_smul R,map_smul R]
  change (R (D (I • E k)) l).im • R (D (E k)) r -
    (R (D (E k)) l).im • R (D (I • E k)) r = _
  have ei : R (D (I • E k)) = I • R (D (E k)) := (C.linear (b := b) h hw _).1
  have conj (z : ℂ) : star z = (z.re : ℂ) - (z.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [ei,conj]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.mul_im,Complex.I_re,
    Complex.I_im,zero_mul,zero_add,one_mul]
  ring

end OMA.HodgeKodaira.Pairing
