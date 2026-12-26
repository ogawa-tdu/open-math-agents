import HPLFamily

/-! The real C¹ first jet matrix of a family in a projective chart.
Complex first derivatives are recorded by their values on the basis. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {ι : Type} [Fintype ι] (P : Patch L) (s : ι → Section L)

abbrev localEq (P : Patch L) (t : Section L) (u : HChartSpace d) :=
  t.val P.i (projPt (P.g u))

def jetMatrix (u : HChartSpace d) : (ι → ℂ) →L[ℝ] ℂ × HChartSpace d :=
  let col := fun j => (localEq P (s j) u, fun k =>
    fderiv ℂ (localEq P (s j)) u (Pi.basisFun ℂ (Fin d) k))
  let e : (ι → ℂ) →ₗ[ℂ] ℂ × HChartSpace d :=
    { toFun := fun c => ∑ j, c j • col j
      map_add' := by intro c c'; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro r c; simp only [Pi.smul_apply,smul_assoc,Finset.smul_sum,RingHom.id_apply] }
  e.toContinuousLinearMap.restrictScalars ℝ

theorem jetMatrix_apply (u : HChartSpace d) (c : ι → ℂ) :
    jetMatrix P s u c =
      (∑ j, c j * localEq P (s j) u,
        fun k => (∑ j, c j • fderiv ℂ (localEq P (s j)) u) (Pi.basisFun ℂ (Fin d) k)) := by
  change (∑ j, c j • (localEq P (s j) u, fun k =>
    fderiv ℂ (localEq P (s j)) u (Pi.basisFun ℂ (Fin d) k))) = _
  ext k <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]

theorem jetMatrix_surj (h : SpansJets s) {u : HChartSpace d} (hu : u ∈ P.U) :
    Function.Surjective (jetMatrix P s u) := by
  rintro ⟨z,v⟩
  let D := ((Pi.basisFun ℂ (Fin d)).constr ℂ v).toContinuousLinearMap
  obtain ⟨c,hc,hd⟩ := h P.hg hu (P.imm u hu) P.i (P.im u hu).1 z D
  refine ⟨c,?_⟩
  rw [jetMatrix_apply]
  refine Prod.ext hc (funext fun k => ?_)
  change (∑ j, c j • fderiv ℂ (localEq P (s j)) u) (Pi.basisFun ℂ (Fin d) k) = v k
  change (∑ j, c j • fderiv ℂ (localEq P (s j)) u) = D at hd
  rw [hd]
  exact (Pi.basisFun ℂ (Fin d)).constr_basis ℂ v k

theorem jetMatrix_eq (c : ι → ℂ) {u : HChartSpace d} (hu : u ∈ P.U) :
    jetMatrix P s u c = (localEq P (combine s c) u,
      fun k => fderiv ℝ (localEq P (combine s c)) u (Pi.basisFun ℂ (Fin d) k)) := by
  have dh (j : ι) (_ : j ∈ Finset.univ) :
      HasFDerivAt (fun t => c j * localEq P (s j) t)
        (c j • fderiv ℂ (localEq P (s j)) u) u :=
    ((s j).hol P.i P.hg u hu (P.im u hu).1).hasFDerivAt.const_smul (c j)
  have e := ((HasFDerivAt.fun_sum dh).restrictScalars ℝ).fderiv
  change fderiv ℝ (localEq P (combine s c)) u =
    (∑ j, c j • fderiv ℂ (localEq P (s j)) u).restrictScalars ℝ at e
  rw [jetMatrix_apply,e]
  rfl

theorem jetMatrix_smooth : ContDiffOn ℝ 1 (jetMatrix P s) P.U := by
  refine contDiffOn_clm_apply.mpr fun c u hu => ?_
  let f := localEq P (combine s c)
  have h : ContDiffAt ℝ 2 f u := hol_smooth_lift (L.opened P.i) ((combine s c).hol P.i)
    P.hg hu (P.im u hu).1 2
  have hs : ContDiffAt ℝ 1 (fun v => (f v, fun k =>
      fderiv ℝ f v (Pi.basisFun ℂ (Fin d) k))) u :=
    (h.of_le (by decide)).prodMk (contDiffAt_pi.mpr fun _ =>
      (h.fderiv_right (by decide)).clm_apply contDiffAt_const)
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [P.hg.1.mem_nhds hu] with v hv
  exact jetMatrix_eq P s c hv


end OMA.HodgeLelong
