import HodgeFermatKoppelmanGlobalPrimitive
import HodgeFermatResiduePotentialExtension
import Mathlib.Analysis.Analytic.CPolynomial

/-! Extension of an intrinsic smooth three-form to the ambient projector
space. The ambient coordinate readout of each graph chart is smooth wherever
its pivot is nonzero. A subordinate partition localizes its pullback. -/
namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture ResidueCharts Martinelli KoppelmanOff Set Filter
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev Tangent := Martinelli.V

private theorem coord_smooth (A : ProjectiveChart) {x : HSpace 5} (hx : x (A.pivot,A.pivot) ≠ 0) :
    ContDiffAt ℝ ∞ A.coord x := by
  have eval (p : Fin 6 × Fin 6) : ContDiffAt ℝ ∞ (fun z : HSpace 5 => z p) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 × Fin 6 => ℂ) p).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro k
  change ContDiffAt ℝ ∞ (fun z : HSpace 5 => z (_,A.pivot) / z (A.pivot,A.pivot)) x
  simp only [div_eq_mul_inv]
  exact (eval _).mul ((eval _).fun_inv hx)

private def coordDomain (A : ProjectiveChart) : Set (HSpace 5) :=
  {x | x (A.pivot,A.pivot) ≠ 0} ∩ A.coord ⁻¹' A.target

private theorem coordDomain_open (A : ProjectiveChart) : IsOpen (coordDomain A) := by
  have ho : IsOpen {x : HSpace 5 | x (A.pivot,A.pivot) ≠ 0} :=
    isOpen_ne_fun (continuous_apply _) continuous_const
  exact (show ContinuousOn A.coord {x : HSpace 5 | x (A.pivot,A.pivot) ≠ 0} from
    fun _ h => (coord_smooth A h).continuousAt.continuousWithinAt).isOpen_inter_preimage ho A.hol.1

private def readPull (A : ProjectiveChart) (f : Tangent → TargetThree) : AmbientForm (HSpace 5) 3 :=
  fun x => (f (A.coord x)).compContinuousLinearMap (fderiv ℝ A.coord x)

private theorem readPull_smooth (A : ProjectiveChart) {f : Tangent → TargetThree}
    (hf : ContDiffOn ℝ ∞ f A.target) {x : HSpace 5} (hx : x ∈ coordDomain A) :
    ContDiffAt ℝ ∞ (readPull A f) x := by
  apply of_finiteFrameEvaluations
  intro v
  let L : TargetThree →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Tangent) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hc := coord_smooth A hx.1
  let p (z : HSpace 5) := (f (A.coord z),fun j => fderiv ℝ A.coord z (v j))
  have hD : ContDiffAt ℝ ∞ (fun z => fun j => fderiv ℝ A.coord z (v j)) x :=
    contDiffAt_pi.mpr fun j => (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hp : ContDiffAt ℝ ∞ p x := ((hf.contDiffAt (A.hol.1.mem_nhds hx.2)).comp x hc).prodMk hD
  exact L.analyticAt_uncurry_of_multilinear.contDiffAt.comp (f := p) x hp

private def weightDomain (P : ChartPartition fermatChart) (i : P.indices) : Set (HSpace 5) :=
  (tsupport (P.weight i))ᶜ ∪ coordDomain i.val

private def weightedPull (P : ChartPartition fermatChart) (i : P.indices)
    (f : Tangent → TargetThree) : AmbientForm (HSpace 5) 3 :=
  fun x => P.weight i x • readPull i.val f x

private theorem weightDomain_contains (P : ChartPartition fermatChart) (i : P.indices) :
    cubic ⊆ weightDomain P i := by
  intro x hx
  by_cases h : x ∈ tsupport (P.weight i)
  · have hs : (⟨x,hx⟩ : cubic) ∈ i.val.source := P.subordinate i h
    apply Or.inr
    change x (i.val.pivot,i.val.pivot) ≠ 0 ∧ i.val.coord x ∈ i.val.target
    exact ⟨hs.1,i.val.coord_mem (x := ⟨x,hx⟩) hs⟩
  · exact Or.inl h

private theorem weightedPull_smooth (P : ChartPartition fermatChart) (i : P.indices)
    {f : Tangent → TargetThree} (hf : ContDiffOn ℝ ∞ f i.val.target)
    {x : HSpace 5} (hx : x ∈ weightDomain P i) : ContDiffAt ℝ ∞ (weightedPull P i f) x := by
  rcases hx with hx|hx
  · apply (contDiffAt_const (c := (0 : (HSpace 5) [⋀^Fin 3]→L[ℝ] ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
    ext v
    simp [weightedPull,show P.weight i z = 0 from hz]
  · exact (P.smooth i).contDiffAt.smul (readPull_smooth i.val hf hx)

private theorem readPull_chart (A B : ProjectiveChart) {f : Tangent → TargetThree} {y : Tangent}
    (hy : y ∈ (B.transition A).source) :
    (readPull A f (B.point y)).compContinuousLinearMap (fderiv ℝ B.point y) =
      B.pullThree A f y := by
  have he : B.transition A =ᶠ[𝓝 y] A.coord ∘ B.point := by
    filter_upwards [(B.transition A).open_source.mem_nhds hy] with z hz using B.transition_eq A hz
  have hp : B.point y (A.pivot,A.pivot) ≠ 0 := by
    rw [← B.symm_coe hy.1]
    exact hy.2.1
  have hc := (coord_smooth A hp).differentiableAt (by simp)
  have hb := ((B.point_smoothOn 1).contDiffAt (B.hol.1.mem_nhds hy.1)).differentiableAt one_ne_zero
  ext v
  unfold readPull ProjectiveChart.pullThree
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def]
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_comp y hc hb,B.transition_eq A hy]
  rfl

/-- Any smooth, compatible family of three-forms on the Fermat graph charts
has a globally smooth ambient extension with the prescribed restrictions. -/
theorem exists_ambient_extension (F : ProjectiveChart → Martinelli.V → TargetThree)
    (hF : ∀ A, ContDiffOn ℝ ∞ (F A) A.target)
    (hover : ∀ (A B : ProjectiveChart) (y : Martinelli.V), y ∈ (A.transition B).source →
      A.pullThree B (F B) y = F A y) :
    ∃ E : AmbientForm (HSpace 5) 3, (∀ k : ℕ, ContDiff ℝ k E) ∧
      ∀ (A : ProjectiveChart) (y : Martinelli.V), y ∈ A.target →
        (E (A.point y)).compContinuousLinearMap (fderiv ℝ A.point y) = F A y := by
  classical
  let P := projectivePartition
  let U := ⋂ i : P.indices, weightDomain P i
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isClosed_tsupport _).isOpen_compl.union (coordDomain_open i.val)
  have hinc : cubic ⊆ U := subset_iInter fun i => weightDomain_contains P i
  let E (x : HSpace 5) := ∑ i : P.indices, weightedPull P i (F i) x
  have hE (k : ℕ) : ContDiffOn ℝ k E U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_infty.mp (weightedPull_smooth P i (hF i) (mem_iInter.mp hx i))) k
  obtain ⟨extF,hs,he⟩ := extend_smooth_germ Infinity.cubic_compact.isClosed hU hinc hE
  refine ⟨extF,hs,?_⟩
  intro B y hy
  let x := B.toOpenPartialHomeomorph.symm y
  have hxy : x.val = B.point y := B.symm_coe hy
  have hx : B.point y ∈ cubic := (B.hol.2.2 y hy).2
  have hpt : extF (B.point y) = E (B.point y) := (he.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hterm (i : P.indices) (v : Fin 3 → Tangent) :
      weightedPull P i (F i) (B.point y) (fun j => fderiv ℝ B.point y (v j)) =
      P.weight i x.val • F B y v := by
    by_cases hw : x.val ∈ tsupport (P.weight i)
    · have hi : y ∈ (B.transition i.val).source := ⟨hy,P.subordinate i hw⟩
      have eq := (readPull_chart i.val B (f := F i) hi).trans (hover B i.val y hi)
      rw [hxy]
      exact congrArg (P.weight i (B.point y) • ·) (congrArg (fun form : TargetThree => form v) eq)
    · have hz := image_eq_zero_of_notMem_tsupport hw
      simp [weightedPull,← hxy,hz]
  ext v
  rw [hpt]
  change (∑ i : P.indices, weightedPull P i (F i) (B.point y)) (fun j => fderiv ℝ B.point y (v j)) = _
  simp only [ContinuousAlternatingMap.sum_apply,hterm,← Finset.sum_smul,P.sum_one,one_smul]

end
end OMA.FermatFourfold.Pham.GlobalResidue
