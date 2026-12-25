import HSPChangeDomain
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz OMA.HodgeFiniteness
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}
variable (P : WeightedCover p) (C : ∀ i : ↥p, Chart i.val) (i j : ↥p)

/-- One weighted chart integral, transferred to a fixed compact region.
Neither the target chart nor the transition is assumed globally injective. -/
theorem change_component {S : Set (HChartSpace d)} (hc : IsCompact S)
    (ha : S ⊆ Active P i)
    (f g : HChartSpace d → ℂ)
    (hf : ContinuousOn f j.val.K)
    (hz : ∀ y ∈ j.val.K, j.val.point y ∉ i.val.point '' S → f y = 0)
    (he : ∀ x ∈ S, x ∈ domain i j → f (coord C i j x) = g x) :
    IntegrableOn (fun u => (ratio P C i j u : ℂ) * g u) S ∧
    (∫ y in j.val.K, (P.ρ j (j.val.point y) : ℂ) * f y) =
      ∫ u in S, (ratio P C i j u : ℂ) * g u := by
  let U := S ∩ domain i j
  let T := coord C i j
  have hU : MeasurableSet U := hc.measurableSet.inter (open_overlap i j).measurableSet
  have hd : ∀ x ∈ U, HasFDerivWithinAt T (fderiv ℝ T x) U x :=
    fun _ hx => (coord_differentiable C i j hx.2).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn T U := (transport_inj C i j).mono inter_subset_right
  have hs : T '' U ⊆ j.val.K := by
    rintro _ ⟨x,hx,rfl⟩
    exact interior_subset (transport_mem C i j hx.2).1
  let G := j.val.K.indicator (fun y => (P.ρ j (j.val.point y) : ℂ) * f y)
  have ig : Integrable G := by
    apply (integrable_indicator_iff j.val.compact.measurableSet).mpr
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (((P.smooth j 0).continuous.comp_continuousOn j.val.continuous).mono j.val.sub)).mul
        hf).integrableOn_compact j.val.compact
  have gz (y : HChartSpace d) (hy : y ∉ T '' U) : G y = 0 := by
    by_cases hk : y ∈ j.val.K
    · unfold G
      rw [Set.indicator_of_mem hk]
      by_cases e : P.ρ j (j.val.point y) = 0
      · simp [e]
      have w := P.supp j ⟨j.val.belongs (j.val.sub hk),subset_closure
        (show j.val.point y ∈ Function.support (P.ρ j) from e)⟩
      have n : j.val.point y ∉ i.val.point '' S := by
        rintro ⟨x,hx,hxy⟩
        have hx' : x ∈ domain i j :=
          ⟨(ha hx).1,show i.val.point x ∈ j.val.W by rwa [hxy]⟩
        obtain ⟨h₁,h₂⟩ := transport_mem C i j hx'
        exact hy ⟨x,⟨hx,hx'⟩,(C j).inj (interior_subset h₁) hk (h₂.trans hxy)⟩
      rw [hz y hk n, mul_zero]
    · exact Set.indicator_of_notMem hk _
  let A := fun u => |(fderiv ℝ T u).det| • G (T u)
  have eq : S.indicator (fun u => (ratio P C i j u : ℂ) * g u) = U.indicator A := by
    funext u
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      by_cases hd' : u ∈ domain i j
      · have m : u ∈ U := ⟨hu,hd'⟩
        rw [Set.indicator_of_mem m, ratio, if_pos hd']
        simp only [A,G, Set.indicator_of_mem (hs (mem_image_of_mem T m)),Complex.real_smul]
        change _ = (jac C i j u : ℂ) * ((P.ρ j (j.val.point (coord C i j u)) : ℂ) *
          f (coord C i j u))
        rw [(transport_mem C i j hd').2,he u hu hd',Complex.ofReal_mul,mul_assoc]
      · rw [Set.indicator_of_notMem (show u ∉ U from fun hu' => hd' hu'.2),
          ratio,if_neg hd',Complex.ofReal_zero,zero_mul]
    · rw [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem (show u ∉ U from fun hu' => hu hu'.1)]
  constructor
  · rw [← integrable_indicator_iff hc.measurableSet,eq,integrable_indicator_iff hU]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU hd hi G).mp
      ig.integrableOn
  · rw [← integral_indicator hc.measurableSet,eq,integral_indicator hU,
      ← integral_indicator j.val.compact.measurableSet]
    change (∫ y, G y) = ∫ u in U, A u
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero gz]
    exact integral_image_eq_integral_abs_det_fderiv_smul volume hU hd hi G

end OMA.HodgeKodaira.Pairing
