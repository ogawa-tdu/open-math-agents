import HPLVertex

/-! Away from the vertex, a projective chart with one additional
scalar coordinate parametrizes the cone. The inverse is recovered
from any homogeneous coordinate nonzero at the base point. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeFiniteness OMA.HodgeFourCycles
open Set Filter
variable {n e : ℕ}

theorem cone_param {Z : Set (HSpace n)} (ch : Charts Z e) {z : HomVec n}
    (hz : z ≠ 0) (h : projPt z ∈ Z) :
    ∃ (U : Set (HChartSpace e)) (g : HChartSpace e → HomVec n)
      (W : Set (HomVec n)) (r : HomVec n → ℂ × HChartSpace e),
      HolLiftInto Z U g ∧
      (∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) ∧
      IsOpen W ∧ z ∈ W ∧ (∀ y ∈ W, y ≠ 0) ∧
      (∀ y ∈ W, projPt y ∈ Z → (r y).1 ≠ 0 ∧ (r y).2 ∈ U ∧
        (r y).1 • g (r y).2 = y) ∧
      ContinuousOn r (W ∩ {y | projPt y ∈ Z}) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ u ∈ U, c • g u ∈ W → r (c • g u) = (c,u) := by
  obtain ⟨U,V,g,q,hg,hV,hzV,im,hq,inv,inj⟩ := ch _ h
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
  let D := {y : HomVec n | y i ≠ 0}
  let W := D ∩ projPt ⁻¹' V
  let T := W ∩ {y | projPt y ∈ Z}
  let p := q ∘ projPt
  let r := fun y : HomVec n => (y i / g (p y) i,p y)
  have hn (y : HomVec n) (hy : y ∈ D) : y ≠ 0 := fun e => hy (congrFun e i)
  have cp : ContinuousOn projPt D :=
    fun y hy => (proj_smoothAt 0 (hn y hy)).continuousAt.continuousWithinAt
  have op : IsOpen D := isOpen_ne_fun (continuous_apply i) continuous_const
  have hc : ContinuousOn p T :=
    hq.comp (cp.mono (fun _ hy => hy.1.1)) (fun _ hy => ⟨hy.2,hy.1.2⟩)
  have he (y : HomVec n) (hy : y ∈ T) :
      p y ∈ U ∧ g (p y) i ≠ 0 ∧ (y i / g (p y) i) • g (p y) = y := by
    have hmem : projPt y ∈ (fun u => projPt (g u)) '' U := by
      rw [im]
      exact ⟨hy.2,hy.1.2⟩
    obtain ⟨u,hu,eu⟩ := hmem
    change projPt (g u) = projPt y at eu
    have ep : p y = u := by rw [show p y = q (projPt y) from rfl,← eu,inv u hu]
    obtain ⟨c,ec⟩ := scalar_multiple_of_projPt_eq (hg.2.2 u hu).1 eu.symm
    have ei : y i = c * g u i := congrFun ec i
    have hgi : g u i ≠ 0 := fun h₀ => hy.1.1 (by rw [ei,h₀,mul_zero])
    rw [ep]
    exact ⟨hu,hgi,by rw [(div_eq_iff hgi).mpr ei]; exact ec.symm⟩
  refine ⟨U,g,W,r,hg,inj,cp.isOpen_inter_preimage op hV,⟨hi,hzV⟩,
    fun y hy => hn y hy.1,?_,?_,?_⟩
  · intro y hy hz'
    obtain ⟨hu,hne,hr⟩ := he y ⟨hy,hz'⟩
    exact ⟨div_ne_zero hy.1 hne,hu,hr⟩
  · have cg : ContinuousOn (fun y => g (p y)) T :=
      hg.2.1.continuousOn.comp hc (fun y hy => (he y hy).1)
    exact ((continuous_apply i).continuousOn.div
      ((continuous_apply i).comp_continuousOn cg) (fun y hy => (he y hy).2.1)).prodMk hc
  · intro c hne u hu hw
    have ep : p (c • g u) = u := by
      change q (projPt (c • g u)) = u
      rw [OMA.ProjectorCells.projector_scale c hne,inv u hu]
    have hi' : g u i ≠ 0 := fun h₀ => hw.1 (by simp [h₀])
    simp only [r,ep,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi']

end OMA.HodgeLelong
