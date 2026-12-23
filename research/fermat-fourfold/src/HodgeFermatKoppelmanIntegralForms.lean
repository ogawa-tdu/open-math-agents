import HodgeFermatKoppelmanIntegrability
import HodgeFermatKoppelmanSeparated
import HodgeFermatKoppelmanTargetOverlap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Bochner integration of the actual three-form and its antiholomorphic type. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

theorem transition_of_point (A B : ProjectiveChart) {a b : V} (ha : a ∈ A.target)
    (hb : b ∈ B.target) (he : A.point a = B.point b) :
    a ∈ (A.transition B).source ∧ A.transition B a = b := by
  have h : A.toOpenPartialHomeomorph.symm a = B.toOpenPartialHomeomorph.symm b :=
    Subtype.ext ((A.symm_coe ha).trans (he.trans (B.symm_coe hb).symm))
  have hb' : A.toOpenPartialHomeomorph.symm a ∈ B.source := h ▸ B.toOpenPartialHomeomorph.map_target hb
  have hs : a ∈ (A.transition B).source := ⟨ha, hb'⟩
  exact ⟨hs, by rw [A.transition_eq B hs, he, B.coord_point]⟩

theorem integrable_three_of_evaluations {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → TargetThree} (hf : ∀ v, Integrable (fun a => F a v) μ) : Integrable F μ := by
  let b := Module.finBasis ℝ V
  let E := (Fin 3 → Fin (Module.finrank ℝ V)) → ℂ
  let e : TargetThree →ₗ[ℝ] E := LinearMap.pi fun t =>
    (ContinuousAlternatingMap.apply ℝ V ℂ (fun j => b (t j))).toLinearMap
  have hinj : Function.Injective e := by
    intro p q hp
    have h := b.ext_alternating (f := p.toAlternatingMap) (g := q.toAlternatingMap)
      (fun t _ => congrFun hp t)
    ext v
    exact congrArg (fun ω : V [⋀^Fin 3]→ₗ[ℝ] ℂ => ω v) h
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let R : E →L[ℝ] TargetThree := r.toContinuousLinearMap
  have hi : Integrable (fun a => e (F a)) μ := (integrable_pi_iff).mpr fun t => hf _
  have he : (fun a => R (e (F a))) = F := funext fun a => DFunLike.congr_fun hr (F a)
  rw [← he]
  exact R.integrable_comp hi

theorem sameChart_source_test (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {g : V → ℂ} (hg : Continuous g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    (b : Fin 3 → V) : Integrable (fun a => g a * lerayChartForm A A a x b) := by
  let F (a : V) := g a * lerayChartForm A A a x b
  obtain ⟨r,hr,_,hi⟩ := lerayChartForm_source_integrable A hx hg.continuousOn b
  let S := tsupport g
  let C := S \ ball x r
  have hC : IsCompact C := hs.diff isOpen_ball
  have hF : ContinuousOn F C := by
    intro a ha
    have han : a ≠ x := fun he => ha.2 (he ▸ mem_ball_self hr)
    have hn : A.point a ≠ A.point x := fun he => han (by simpa only [A.coord_point] using congrArg A.coord he)
    have h := (lerayChartForm_jointSmooth A A (ht ha.1) hx hn).continuousAt
    have hp : ContinuousAt (fun t : V => (t,x)) a := continuousAt_id.prodMk continuousAt_const
    exact (hg.continuousAt.mul ((h.comp (f := fun t : V => (t,x)) hp).eval_const b)).continuousWithinAt
  have hS : S ⊆ ball x r ∪ C := fun a ha => by by_cases h : a ∈ ball x r; exact Or.inl h; exact Or.inr ⟨ha,h⟩
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left _ _).trans (subset_tsupport g))).mp
    ((hi.union (hF.integrableOn_compact hC)).mono_set hS)

/-- The negative sign converts the scalar test pairing into a weak derivative. -/
def sourcePrimitive (A B : ProjectiveChart) (g : V → ℂ) (y : V) : TargetThree :=
  (-(1 / (Real.pi : ℂ)^4)) • ∫ a : V, g a • lerayChartForm A B a y

theorem sourcePrimitive_eval (A B : ProjectiveChart) (g : V → ℂ) (y : V)
    (hi : Integrable (fun a => g a • lerayChartForm A B a y)) (v : Fin 3 → V) :
    sourcePrimitive A B g y v = -(1 / (Real.pi : ℂ)^4) *
      ∫ a : V, g a * lerayChartForm A B a y v := by
  let e := ContinuousAlternatingMap.apply ℝ V ℂ v
  change _ * e (∫ a : V, g a • lerayChartForm A B a y) = _
  rw [← e.integral_comp_comm hi]
  rfl

theorem lerayChartForm_antiSlot (A B : ProjectiveChart) (a : V) {y : V} (hy : y ∈ B.target)
    (v : Fin 3 → V) (i : Fin 3) (c : ℂ) :
    lerayChartForm A B a y (Function.update v i (c • v i)) = star c * lerayChartForm A B a y v := by
  let S := fderiv ℂ B.lift y
  have hS : fderiv ℝ B.lift y = S.restrictScalars ℝ :=
    (((B.hol.2.1 y hy).differentiableAt (B.hol.1.mem_nhds hy)).hasFDerivAt.restrictScalars ℝ).fderiv
  let F := polarizedKernel A.pivot (A.lift a) (B.lift y) (star (B.lift y))
  let k := -6 * KoppelmanLeray.residueFactor A a
  let u (j : Fin 3) := star (S (v j))
  change k * F (fun j => star (fderiv ℝ B.lift y (Function.update v i (c • v i) j))) =
    star c * (k * F (fun j => star (fderiv ℝ B.lift y (v j))))
  rw [hS]
  have h : (fun j => star (S (Function.update v i (c • v i) j))) =
      Function.update u i (star c • u i) := by
    funext j
    by_cases hj : j=i
    · subst j; simp [u,star_smul]
    · simp [u,Function.update_of_ne hj]
  change k * F (fun j => star (S (Function.update v i (c • v i) j))) = star c * (k * F u)
  rw [h, F.map_update_smul, Function.update_eq_self, smul_eq_mul]
  ring

theorem sourceForm_integrable (A B : ProjectiveChart) {y : V} (hy : y ∈ B.target)
    {g : V → ℂ} (hg : Continuous g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target) :
    Integrable (fun a => g a • lerayChartForm A B a y) := by
  apply integrable_three_of_evaluations
  intro v
  change Integrable (fun a => g a * lerayChartForm A B a y v)
  by_cases h : ∃ a ∈ tsupport g, B.point y = A.point a
  · obtain ⟨b,hb,he⟩ := h
    obtain ⟨hov,hval⟩ := transition_of_point B A hy (ht hb) he
    have eq (a : V) : lerayChartForm A B a y v = lerayChartForm A A a b
        (fun j => fderiv ℝ (B.transition A) y (v j)) := by
      rw [← lerayChartForm_target_overlap A B A a hov]
      unfold ProjectiveChart.pullThree
      rw [hval]
      rfl
    simp_rw [eq]
    exact sameChart_source_test A (ht hb) hg hs ht _
  · have hc : ContinuousOn (fun a => g a * lerayChartForm A B a y v) (tsupport g) := by
      intro a ha
      have hF := (lerayChartForm_jointSmooth A B (ht ha) hy
        (fun he => h ⟨a,ha,he.symm⟩)).continuousAt
      have hp : ContinuousAt (fun t : V => (t,y)) a := continuousAt_id.prodMk continuousAt_const
      exact (hg.continuousAt.mul ((hF.comp (f := fun t : V => (t,y)) hp).eval_const v)).continuousWithinAt
    exact (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left _ _).trans (subset_tsupport g))).mp (hc.integrableOn_compact hs)

theorem sourcePrimitive_overlap (A B C : ProjectiveChart) {g : V → ℂ}
    (hg : Continuous g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    {y : V} (hy : y ∈ (B.transition C).source) :
    B.pullThree C (sourcePrimitive A C g) y = sourcePrimitive A B g y := by
  ext v
  change sourcePrimitive A C g (B.transition C y) (fun i => fderiv ℝ (B.transition C) y (v i)) = _
  rw [sourcePrimitive_eval _ _ _ _ (sourceForm_integrable A C ((B.transition C).map_source hy).1 hg hs ht),
    sourcePrimitive_eval _ _ _ _ (sourceForm_integrable A B hy.1 hg hs ht)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun a => congrArg (g a * ·) ?_
  exact congrArg (fun ω : TargetThree => ω v) (lerayChartForm_target_overlap A B C a hy)

theorem sourcePrimitive_antiSlot (A B : ProjectiveChart) {g : V → ℂ}
    (hg : Continuous g) (hs : HasCompactSupport g) (ht : tsupport g ⊆ A.target)
    {y : V} (hy : y ∈ B.target) (v : Fin 3 → V) (i : Fin 3) (c : ℂ) :
    sourcePrimitive A B g y (Function.update v i (c • v i)) = star c * sourcePrimitive A B g y v := by
  have h := sourceForm_integrable A B hy hg hs ht
  rw [sourcePrimitive_eval _ _ _ _ h, sourcePrimitive_eval _ _ _ _ h]
  simp_rw [lerayChartForm_antiSlot A B _ hy v i c, mul_left_comm (g _) (star c)]
  rw [integral_const_mul]
  ring

end
end OMA.FermatFourfold.Pham.KoppelmanOff
