import HRSDetectors
import HRSBounded

/-! The finite-projection method. Coefficients only have to be
holomorphic on the punctured base. Several projections will be used, so
no fiber descriptions are required over the origin itself. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

variable {K : Set (HomVec n)} {P : HomVec n →L[ℂ] Base}

/-- A bound on the number of sheets and equations for their images
under each linear functional. Repetitions at branch points are allowed. -/
def FiberPolynomials (K : Set (HomVec n)) (P : HomVec n →L[ℂ] Base) : Prop :=
  ∃ (k : ℕ) (S : Base → Finset (HomVec n)),
    (∀ᶠ b in 𝓝[≠] (0 : Base), (S b).card ≤ k ∧
      ∀ z, z ∈ S b ↔ z ∈ K ∧ P z = b) ∧
    ∀ L : HomVec n →L[ℂ] ℂ, ∃ a : Fin (k+1) → Base → ℂ,
      (∀ i, ∀ᶠ b in 𝓝[≠] (0 : Base), DifferentiableAt ℂ (a i) b) ∧
      ∀ᶠ b in 𝓝[≠] (0 : Base), ∀ t : ℂ, (∑ i, a i b * t^i.val) = 0 ↔ ∃ y ∈ S b, t = L y

theorem FiberPolynomials.equations (h : FiberPolynomials K P) :
    ∃ (m : ℕ) (F : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (F i) 0) ∧
      ∀ᶠ z in 𝓝 0, P z ≠ 0 → (z ∈ K ↔ ∀ i, F i z = 0) := by
  obtain ⟨k,S,hS,hp⟩ := h
  have dim : 1 < Module.finrank ℂ Base := by simp [Base]
  have coeff (L : HomVec n →L[ℂ] ℂ) :
      ∃ a : Fin (k+1) → Base → ℂ, (∀ i, AnalyticAt ℂ (a i) 0) ∧
        ∀ᶠ b in 𝓝[≠] (0 : Base), ∀ t : ℂ, (∑ i, a i b * t^i.val) = 0 ↔ ∃ y ∈ S b, t = L y := by
    obtain ⟨a,ha,he⟩ := hp L
    choose g hg eg using fun i => hartogs_point dim (ha i)
    refine ⟨g,hg,?_⟩
    filter_upwards [he,eventually_all.mpr eg] with b hb eb
    intro t
    simpa only [eb] using hb t
  obtain ⟨m,F,hF,det⟩ := fiber_detectors S k (hS.mono fun _ h => h.1) coeff
  let T := P.prod (ContinuousLinearMap.id ℂ (HomVec n))
  refine ⟨m,fun i => F i ∘ T,fun i => ?_,?_⟩
  · exact (show AnalyticAt ℂ (F i) (T 0) by rw [map_zero]; exact hF i).comp (T.analyticAt _)
  · have tend : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
    filter_upwards [tend.eventually (eventually_nhdsWithin_iff.mp (hS.and det))] with z hz
    intro hn
    obtain ⟨hs,eq⟩ := hz hn
    exact (show z ∈ K ↔ z ∈ S (P z) by rw [hs.2, and_iff_left rfl]).trans (eq z)

end OMA.HodgeStein
