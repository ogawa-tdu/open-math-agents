import HRSEquationsBase
import HPLVertex
import OAI.NumberTheory.Transcendence.Geo.An.ChowCuts

/-! On a punctured smooth cone, the high-degree jet criterion of
OpenAI/math cuts out all nonzero points by taking tangent vector zero.
Positive degree adds the vertex. Hilbert's basis theorem then selects
a finite subfamily of the very same homogeneous equations. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.HodgeLelong
open OAI.NumberTheory.Transcendence.Analytic.Chow
open MvPolynomial Filter Set
open scoped Topology

variable {n : ℕ} {C : Set (HomVec n)}

theorem cone_equations (h : Cone (C \ {0})) (h0 : 0 ∈ C) :
    ∀ᶠ d : ℕ in atTop, ∃ (m : ℕ) (P : Fin m → MvPolynomial (Fin (n+1)) ℂ),
      (∀ i, (P i).IsHomogeneous d) ∧
      ∀ z : HomVec n, z ∈ C ↔ ∀ i, eval z (P i) = 0 := by
  filter_upwards [h.cuts_high,eventually_gt_atTop 0] with d cuts hd
  obtain ⟨m,P,hP,eq⟩ := finite_equations {Q | Equations (C \ {0}) d Q}
  refine ⟨m,P,fun i => (hP i).1,fun z => ?_⟩
  rw [← eq z]
  constructor
  · intro hz Q hQ
    by_cases hn : z = 0
    · subst z
      exact vanishes_vertex hQ.1 hd
    exact hQ.2 ⟨z,hz,hn⟩
  · intro hz
    by_cases hn : z = 0
    · rwa [hn]
    obtain ⟨y,hy,_⟩ := (cuts z 0 hn).mp fun Q hQ => ⟨hz Q hQ,map_zero _⟩
    rw [← hy]
    exact y.property.1

theorem cone_extension (h : Cone (C \ {0})) (h0 : 0 ∈ C) :
    ∃ (m : ℕ) (f : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) ∧
      ∀ᶠ z in 𝓝 0, z ∈ C ↔ ∀ i, f i z = 0 := by
  obtain ⟨d,m,P,_,e⟩ := (cone_equations h h0).exists
  exact ⟨m,fun i z => eval z (P i),fun i => analyticAt_eval (P i) 0,Eventually.of_forall e⟩

end OMA.HodgeStein
