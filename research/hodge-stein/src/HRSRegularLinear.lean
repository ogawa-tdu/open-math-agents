import HRSJoint

/-! Almost every linear projection is an isomorphism on a prescribed
three-plane. Apply link avoidance to that plane itself, then rescale
a hypothetical nonzero kernel vector to its link. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.HodgeFiniteness OMA.FS.Projector
open Set Filter MeasureTheory Metric
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)} {r : ℝ}

variable (D : (ℂ × HChartSpace 2) →L[ℂ] HomVec n)

theorem linear_smooth_away (hd : Function.Injective D) : SmoothAway (Set.range D) 2 := by
  let R := D.toLinearMap.leftInverse.toContinuousLinearMap
  have left (u) : R (D u) = u :=
    LinearMap.leftInverse_apply_of_inj (f := D.toLinearMap) (LinearMap.ker_eq_bot.mpr hd) u
  intro z _ hz
  let W : Set (HomVec n) := {0}ᶜ
  have ow : IsOpen W := isClosed_singleton.isOpen_compl
  refine ⟨D ⁻¹' W,W,D,R,ow.preimage D.continuous,ow,hz,fun h => h rfl,
    D.differentiable.differentiableOn,?_,?_,R.continuous.continuousOn,fun x _ => left x⟩
  · intro u _
    rwa [D.fderiv]
  · exact Set.image_preimage_eq_inter_range.trans (inter_comm _ _)

theorem regular_linear_ae (hd : Function.Injective D) :
    ∀ᵐ A : Rows n, Function.Surjective ((project A).comp D) := by
  obtain ⟨r,hr,link⟩ := sphere_charts (linear_smooth_away D hd)
  have h : LinkCharts (Link (Set.range D) r) := link
  filter_upwards [avoid_link h] with A ha
  let L := (project A).comp D
  have inj : Function.Injective L.toLinearMap := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    by_contra ne
    have hp := mass_pos (show D x ≠ 0 from fun e => ne (hd (e.trans D.map_zero.symm)))
    let b := Real.sqrt (r / mass (D x))
    have hb : mass ((b : ℂ) • D x) = r := by
      have he : mass ((b : ℂ) • D x) = Complex.normSq (b : ℂ) * mass (D x) := by
        simp only [mass,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
      rw [he,Complex.normSq_ofReal,← pow_two,show b^2 = r / mass (D x) from
        Real.sq_sqrt (div_pos hr hp).le,div_mul_cancel₀ _ hp.ne']
    apply ha ((b : ℂ) • D x) ⟨⟨(b : ℂ) • x,map_smul D _ _⟩,hb⟩
    change project A (D x) = 0 at hx
    rw [map_smul,hx,smul_zero]
  have dim : Module.finrank ℂ (ℂ × HChartSpace 2) = Module.finrank ℂ Base := by
    simp [HChartSpace,Base,Module.finrank_prod]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj

end OMA.HodgeStein
