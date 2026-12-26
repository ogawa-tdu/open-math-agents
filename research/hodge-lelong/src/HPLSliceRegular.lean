import HPLSliceTransverse
import HMNormalOpen

/-! A regular section need not be transverse. Nevertheless through
every point of its zero set there is a line in chart coordinates with
a finite, strictly positive intersection multiplicity. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira OMA.HodgeLefschetz
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

variable {s : Section L} {x : HSpace n}

theorem Regular.finite_slice (hr : Regular s) (hs : SmoothProj n d Y) (hx : x ∈ Y) :
    ∃ C : Slice Y d, C.pt 0 = x ∧ ∀ i : L.ι, C.pt 0 ∈ L.U i →
      analyticOrderAt (C.equation s i) 0 ≠ ⊤ := by
  obtain ⟨U,V,g,_,hg,_,hxV,hcov,_,_,himm⟩ := hs.2.2 x hx
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [hcov]; exact ⟨hx,hxV⟩)
  obtain ⟨i,hi⟩ := L.cover _ hx
  obtain ⟨r,hrpos,hrsub⟩ := Metric.mem_nhds_iff.mp (lift_near (L.opened i) hg hu hi)
  have hrel := OMA.HodgeGreen.Normal.relative_open hs hg hu (himm _ hu)
    (Metric.ball_mem_nhds u (half_pos hrpos))
  let x₀ : Y := ⟨projPt (g u),hx⟩
  have hnear : ∀ᶠ y : Y in 𝓝 x₀, y.val ∈ (fun t => projPt (g t)) '' ball u (r/2) := by
    have c : ContinuousAt (Subtype.val : Y → HSpace n) x₀ := continuous_subtype_val.continuousAt
    filter_upwards [c.eventually hrel] with y hy
    exact hy y.property
  obtain ⟨y,⟨v,hv,he⟩,hnz⟩ := mem_closure_iff_nhds.mp (hr x₀) _ hnear
  let C := Slice.line hg hu (v-u)
  have hx₀ : C.pt 0 = projPt (g u) := by simp [C,Slice.line,Slice.pt]
  have hx₁ : C.pt 1 = y.val := by
    simpa [C,Slice.line,Slice.pt,add_comm u] using he
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) : C.a z ∈ U ∧ C.pt z ∈ L.U i := by
    apply hrsub
    have hzn : ‖z‖ < 2 := by simpa [Metric.mem_ball] using hz
    have hvn : ‖v-u‖ < r/2 := by simpa [Metric.mem_ball,dist_eq_norm] using hv
    change dist (u + z • (v-u)) u < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
    nlinarith [norm_nonneg z]
  have hd : DifferentiableOn ℂ (C.equation s i) (ball (0 : ℂ) 2) := by
    intro z hz
    have ha : DifferentiableAt ℂ C.a z := by
      change DifferentiableAt ℂ (fun t : ℂ => u + t • (v-u)) z
      fun_prop
    exact ((s.hol i hg _ (hb z hz).1 (hb z hz).2).comp z ha).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_ball
  have h₁ : (1:ℂ) ∈ ball (0 : ℂ) 2 := by norm_num [Metric.mem_ball]
  have h₀ : (0:ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have hne : C.equation s i 1 ≠ 0 :=
    (s.nz_iff (x := C.pt 1) (hx₁.symm ▸ y.property) (hb 1 h₁).2).mp (hx₁.symm ▸ hnz)
  have hfin : analyticOrderAt (C.equation s i) 1 ≠ ⊤ := by
    rw [(ha _ h₁).analyticOrderAt_eq_zero.mpr hne]
    simp
  refine ⟨C,hx₀,?_⟩
  intro j hj
  rw [C.order_eq s hj (hb 0 h₀).2]
  exact ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_ball h₁ h₀ hfin

/-- An arbitrary zero of a non-zero-divisor admits a slice with
positive Dirac mass. Its multiplicity is independent of the frame,
but may depend on the chosen slice. -/
theorem Regular.lelong (hr : Regular s) (hs : SmoothProj n d Y) (M : HermMetric L)
    (hx : x ∈ s.zeros) :
    ∃ (C : Slice Y d) (m : ℕ), C.pt 0 = x ∧ 0 < m ∧ ∀ i : L.ι, C.pt 0 ∈ L.U i →
      analyticOrderAt (C.equation s i) 0 = m ∧
      ∃ V ∈ 𝓝 (0 : ℂ), ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ V →
        (∫ z, logNorm M s (C.pt z) * lap ψ z) =
        (2 * Real.pi : ℂ) * (m : ℂ) * ψ 0 -
        (1/2 : ℂ) * (∫ z, lap (C.potential M i) z * ψ z) := by
  obtain ⟨C,he,hfin⟩ := hr.finite_slice hs hx.1
  obtain ⟨i,hi⟩ := L.cover _ C.mem
  let m := analyticOrderNatAt (C.equation s i) 0
  have ho : analyticOrderAt (C.equation s i) 0 = m :=
    (Nat.cast_analyticOrderNatAt (hfin i hi)).symm
  have hz : C.equation s i 0 = 0 := (s.zeros_iff C.mem hi).mp (he.symm ▸ hx)
  have hpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro e
    apply ((C.equation_analytic s hi).analyticOrderAt_ne_zero.mpr hz)
    rw [ho,e,Nat.cast_zero]
  refine ⟨C,m,he,hpos,?_⟩
  intro j hj
  have hj' := (C.order_eq s hj hi).trans ho
  refine ⟨hj',?_⟩
  simpa only [analyticOrderNatAt,hj',ENat.toNat_natCast] using
    C.lelong M s hj ((C.finite_iff s hj).mp (hfin j hj))

end OMA.HodgeLelong
