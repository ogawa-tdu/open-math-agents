import HPLJetTwist

/-! On the complement of a nonzero section, divide a jet-spanning family
by that section. The resulting holomorphic map is an immersion. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}
  {ι : Type} [Fintype ι] {t : ι → Section L}

theorem jet_quotient_injective {u : HChartSpace d} {r : ι → HChartSpace d → ℂ}
    {b : HChartSpace d → ℂ} (hb : DifferentiableAt ℂ b u)
    (hn : b u ≠ 0) (hr : ∀ j, DifferentiableAt ℂ (r j) u)
    (h : JetSpanning (fun j => r j u) (fun j => fderiv ℂ (r j) u)) :
    Function.Injective (fderiv ℝ (fun a j => r j a / b a) u) := by
  let f := fun a j => r j a / b a
  have hj (j) : DifferentiableAt ℂ (fun a => f a j) u := by
    simp only [f,div_eq_mul_inv]
    exact (hr j).mul (hb.inv hn)
  have hf : DifferentiableAt ℂ f u := differentiableAt_pi.mpr hj
  change Function.Injective (fderiv ℝ f u)
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change fderiv ℂ f u v = 0 at hv
  have dz (j) : fderiv ℂ (fun a => f a j) u v = 0 := by
    let P : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have eq : fderiv ℂ (fun a => f a j) u v = fderiv ℂ f u v j :=
      DFunLike.congr_fun (P.hasFDerivAt.comp u hf.hasFDerivAt).fderiv v
    rw [eq,hv,Pi.zero_apply]
  refine (h.separates (-(fderiv ℂ b u v) / b u) v (fun j => ?_)).2
  have eq : r j =ᶠ[𝓝 u] fun a => f a j * b a := by
    filter_upwards [hb.continuousAt.eventually_ne hn] with a ha
    exact (div_mul_cancel₀ (r j a) ha).symm
  rw [eq.fderiv_eq,fderiv_fun_mul (hj j) hb,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,smul_eq_mul,smul_eq_mul,dz]
  unfold f
  ring

theorem quotient_injective (h : SpansJets t) (s : Section L)
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)} {u : HChartSpace d}
    (hg : HolLiftInto Y U g) (hu : u ∈ U)
    (hi : Function.Injective (fderiv ℝ (fun a => projPt (g a)) u)) (i : L.ι)
    (hx : projPt (g u) ∈ L.U i) (hn : s.val i (projPt (g u)) ≠ 0) :
    Function.Injective (fderiv ℝ
      (fun a j => (t j).val i (projPt (g a)) / s.val i (projPt (g a))) u) :=
  jet_quotient_injective (s.hol i hg u hu hx) hn
    (fun j => (t j).hol i hg u hu hx) (h hg hu hi i hx)

end OMA.HodgeLelong
