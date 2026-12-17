import HodgeFermatKoppelmanJointBound
import HodgeFermatKoppelmanChartCurrent

/-! Source integration followed by the target derivative. Joint absolute
integrability justifies exchanging the source integral with the test pairing. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

theorem weighted_joint_integrable {K : V → V → ℂ} {U W : Set V}
    (hlocal : LocallyIntegrableOn (fun p : V × V => K p.1 p.2) (U ×ˢ W))
    {g h : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ U)
    (hh : Continuous h) (hhs : HasCompactSupport h) (hht : tsupport h ⊆ W) :
    Integrable (fun p : V × V => g p.1 * K p.1 p.2 * h p.2) := by
  let P := tsupport g ×ˢ tsupport h
  have hc : IsCompact P := hgs.prod hhs
  have hI := hlocal.integrableOn_compact_subset (prod_mono hgt hht) hc
  have hw : Continuous (fun p : V × V => g p.1 * h p.2) :=
    (hg.comp continuous_fst).mul (hh.comp continuous_snd)
  have hprod := hI.mul_continuousOn hw.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset (s := P) ?_).mp
  · exact hprod.congr_fun (fun p _ => by ring) hc.measurableSet
  · intro p hp
    have hne : g p.1 * K p.1 p.2 * h p.2 ≠ 0 := hp
    exact ⟨subset_tsupport g (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
      subset_tsupport h (right_ne_zero_of_mul hne)⟩

theorem weighted_chart_fubini {K : V → V → ℂ} {g h : V → ℂ}
    (hI : Integrable (fun p : V × V => g p.1 * K p.1 p.2 * h p.2)) :
    (∫ y : V, (∫ x : V, g x * K x y) * h y) =
      ∫ x : V, g x * ∫ y : V, K x y * h y := by
  let F (p : V × V) := g p.1 * K p.1 p.2 * h p.2
  have hF : Integrable F (volume.prod volume) := hI
  calc
    _ = ∫ y : V, ∫ x : V, F (x,y) := by simp only [F,integral_mul_const]
    _ = ∫ x : V, ∫ y : V, F (x,y) := (integral_integral_swap (f := fun x y => F (x,y)) hF).symm
    _ = _ := by simp only [F,mul_assoc,integral_const_mul]

theorem wirtinger_tsupport (φ : V → ℂ) (i : Fin 4) :
    tsupport (fun y => wirtinger φ y i) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro y hy
  by_contra hn
  exact hy (by simp [wirtinger, fderiv_of_notMem_tsupport ℝ hn])

theorem weighted_weak_of_rows {U W : Set V} (K : Fin 4 → V → V → ℂ)
    (hlocal : ∀ i, LocallyIntegrableOn (fun p : V × V => K i p.1 p.2) (U ×ˢ W))
    {g : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ U)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ W)
    (out : V → ℂ) (hrow : ∀ x ∈ U, (∑ i, ∫ y : V, (1/(Real.pi:ℂ)^4) *
      (K i x y * wirtinger φ y i)) = out x) :
    (∑ i, ∫ y : V, (1/(Real.pi : ℂ)^4) * ((∫ x : V, g x *
      K i x y) * wirtinger φ y i)) =
      ∫ x : V, g x * out x := by
  let d := 1/(Real.pi : ℂ)^4
  let H (i : Fin 4) (y : V) := wirtinger φ y i
  have hc (i : Fin 4) : Continuous (H i) := wirtinger_continuous hφ i
  have hs (i : Fin 4) : HasCompactSupport (H i) := wirtinger_hasCompactSupport hφs i
  have ht (i : Fin 4) : tsupport (H i) ⊆ W := (wirtinger_tsupport φ i).trans hφt
  have hi (i : Fin 4) : Integrable (fun x : V => d * (g x * ∫ y : V, K i x y * H i y)) := by
    have hp : Integrable (fun p : V × V => g p.1 * K i p.1 p.2 * H i p.2) (volume.prod volume) :=
      weighted_joint_integrable (hlocal i) hg hgs hgt (hc i) (hs i) (ht i)
    simpa only [mul_assoc, integral_const_mul] using hp.integral_prod_left.const_mul d
  have hswap (i : Fin 4) : (∫ y : V, d * ((∫ x : V, g x * K i x y) * H i y)) =
      ∫ x : V, d * (g x * ∫ y : V, K i x y * H i y) := by
    rw [integral_const_mul,integral_const_mul]
    exact congrArg (d * ·) (weighted_chart_fubini (weighted_joint_integrable (hlocal i) hg hgs hgt (hc i) (hs i) (ht i)))
  change (∑ i, ∫ y : V, d * ((∫ x : V, g x * K i x y) * H i y)) = _
  simp_rw [hswap]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ U
  · have h := hrow x hx
    calc
      _ = g x * ∑ i, ∫ y : V, d * (K i x y * H i y) := by
        simp only [Finset.mul_sum,integral_const_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = g x * out x := congrArg (g x * ·) h
  · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hx (hgt h))
    simp [hzero]

theorem lerayChartForm_weighted_joint_integrable (A : ProjectiveChart) (b : Fin 3 → V)
    {g h : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ A.target)
    (hh : Continuous h) (hhs : HasCompactSupport h) (hht : tsupport h ⊆ A.target) :
    Integrable (fun p : V × V => g p.1 * lerayChartForm A A p.1 p.2 b * h p.2) :=
  weighted_joint_integrable (K := fun x y => lerayChartForm A A x y b)
    (lerayChartForm_joint_locallyIntegrable A b) hg hgs hgt hh hhs hht

theorem lerayChartForm_fubini (A : ProjectiveChart) (b : Fin 3 → V)
    {g h : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ A.target)
    (hh : Continuous h) (hhs : HasCompactSupport h) (hht : tsupport h ⊆ A.target) :
    (∫ y : V, (∫ x : V, g x * lerayChartForm A A x y b) * h y) =
      ∫ x : V, g x * ∫ y : V, lerayChartForm A A x y b * h y :=
  weighted_chart_fubini (K := fun x y => lerayChartForm A A x y b)
    (lerayChartForm_weighted_joint_integrable A b hg hgs hgt hh hhs hht)

/-- The weak top-degree homotopy identity for the chart integral with the
source integrated first. The minus sign of the primitive and that of integration
by parts cancel. Real volume and the source-first form normalization are used. -/
theorem lerayChart_weak_homotopy (A : ProjectiveChart)
    {g : V → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) (hgt : tsupport g ⊆ A.target)
    {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφt : tsupport φ ⊆ A.target) :
    (∑ i, ∫ y : V, (1/(Real.pi : ℂ)^4) * ((∫ x : V, g x *
      lerayChartForm A A x y (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) * wirtinger φ y i)) =
      ∫ x : V, g x * φ x :=
  weighted_weak_of_rows (fun i x y => lerayChartForm A A x y
    (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) (fun i => lerayChartForm_joint_locallyIntegrable A
    (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) hg hgs hgt hφ hφs hφt φ
    (fun _ hx => lerayChartForm_chart_dirac A hx hφ hφs hφt)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
