import HPLJetMap
import HPLJetCount
import HPLTransverse
import HPLAvoid

/-! An analytic Bertini theorem. For any finite jet-spanning family,
the coefficients giving a non-transverse zero form a Haar null set. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

open MeasureTheory
variable {ι : Type} [Fintype ι] {s : ι → Section L}

theorem good_patch (P : Patch L) (h : SpansJets s) :
    ∀ᵐ c : ι → ℂ, ∀ u ∈ P.U, jetMatrix P s u c ≠ 0 := by
  have dim : Module.finrank ℝ (HChartSpace d) < Module.finrank ℝ (ℂ × HChartSpace d) := by
    rw [Module.finrank_prod,Complex.finrank_real_complex]
    omega
  have hz := incidence_null P.hg.1 (jetMatrix_smooth P s) dim (fun _ hu => jetMatrix_surj P s h hu)
  rw [ae_iff]
  refine measure_mono_null ?_ hz
  intro c hc
  by_contra hn
  exact hc (fun u hu e => hn ⟨u,hu,e⟩)

theorem transverse_ae (hs : SmoothProj n d Y) (h : SpansJets s) :
    ∀ᵐ c : ι → ℂ, Transverse (combine s c) := by
  classical
  obtain ⟨A,cov⟩ := patches hs L
  have good : ∀ᵐ c : ι → ℂ, ∀ P ∈ (A : Set (Patch L)), ∀ u ∈ P.U, jetMatrix P s u c ≠ 0 :=
    (ae_ball_iff A.countable_toSet).mpr fun P _ => good_patch P h
  filter_upwards [good] with c hc
  intro x hx
  obtain ⟨P,hP,hxP⟩ := cov x hx.1
  obtain ⟨u,hu,rfl⟩ := P.cover ⟨hx.1,hxP⟩
  have hu' := P.sub hu
  have hi := (P.im u hu').1
  refine ⟨P,u,hu',rfl,?_⟩
  intro hz
  have e := (((combine s c).hol P.i P.hg u hu' hi).hasFDerivAt.restrictScalars ℝ).fderiv
  change fderiv ℂ (localEq P (combine s c)) u = 0 at hz
  change fderiv ℝ (localEq P (combine s c)) u =
    (fderiv ℂ (localEq P (combine s c)) u).restrictScalars ℝ at e
  have e₀ : localEq P (combine s c) u = 0 := ((combine s c).zeros_iff hx.1 hi).mp hx
  apply hc P hP u hu'
  rw [jetMatrix_eq P s c hu',e,hz,e₀]
  rfl

theorem analytic_bertini (hs : SmoothProj n d Y) (h : SpansJets s)
    {S : Set Y} (hS : S.Countable) :
    ∃ t : Section L, Transverse t ∧ Regular t ∧ ∀ x ∈ S, x.val ∉ t.zeros := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense Y
  obtain ⟨c,tr,hc⟩ := ((transverse_ae hs h).and (countable_avoid hs h (hD.union hS))).exists
  exact ⟨combine s c,tr,hd.mono (fun x hx => hc x (Or.inl hx)),
    fun x hx he => he.2 (hc x (Or.inr hx))⟩


end OMA.HodgeLelong
