import HRSProbes
import HRSProjection

/-! Simultaneous analytic equations on the product of the projection
base with the ambient space. The degree bound allows the same finite
list of probes at every nearby nonzero parameter. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong Filter Set
open scoped Topology
variable {n : ℕ}

theorem fiber_detectors (S : Base → Finset (HomVec n)) (k : ℕ)
    (size : ∀ᶠ b in 𝓝[≠] (0 : Base), (S b).card ≤ k)
    (pol : ∀ L : HomVec n →L[ℂ] ℂ, ∃ a : Fin (k+1) → Base → ℂ,
      (∀ i, AnalyticAt ℂ (a i) 0) ∧
      ∀ᶠ b in 𝓝[≠] (0 : Base), ∀ t : ℂ, (∑ i, a i b * t^i.val) = 0 ↔ ∃ y ∈ S b, t = L y) :
    ∃ (m : ℕ) (F : Fin m → Base × HomVec n → ℂ),
      (∀ i, AnalyticAt ℂ (F i) 0) ∧
      ∀ᶠ b in 𝓝[≠] (0 : Base), ∀ z : HomVec n, z ∈ S b ↔ ∀ i, F i (b,z) = 0 := by
  obtain ⟨m,L,probe⟩ := finite_probes n k
  choose a ha he using fun i => pol (L i)
  refine ⟨m,fun i p => ∑ j, a i j p.1 * (L i p.2)^j.val,?_,?_⟩
  · intro i
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    have h₁ : AnalyticAt ℂ (fun p : Base × HomVec n => a i j p.1) 0 :=
      (ha i j).comp (x := (0 : Base × HomVec n)) (f := Prod.fst) analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun p : Base × HomVec n => L i p.2) 0 :=
      ((L i).analyticAt 0).comp (x := (0 : Base × HomVec n)) (f := Prod.snd) analyticAt_snd
    exact h₁.mul (h₂.pow j.val)
  · filter_upwards [size,eventually_all.mpr he] with b hb heq
    intro z
    exact ⟨fun hz i => (heq i _).mpr ⟨z,hz,rfl⟩,
      fun hz => probe z (S b) hb fun i => (heq i _).mp (hz i)⟩

end OMA.HodgeStein
