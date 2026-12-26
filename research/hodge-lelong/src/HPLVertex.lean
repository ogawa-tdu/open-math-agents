import HPLDivisor

/-! The outstanding extension problem at the vertex of the affine cone.
Only finitely many scalar holomorphic equations near zero are needed. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ

def AnalyticCone (Z : Set (HSpace n)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → HomVec n → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) ∧
    ∀ᶠ z in 𝓝 0, (z = 0 ∨ projPt z ∈ Z) ↔ ∀ i, f i z = 0

theorem ray_test {m : ℕ} {f : Fin m → HomVec n → ℂ}
    (germ : ∀ᶠ z in 𝓝 0, (z = 0 ∨ projPt z ∈ Y) ↔ ∀ i, f i z = 0)
    {z : HomVec n} (hz : z ≠ 0) :
    projPt z ∈ Y ↔ ∀ i, ∀ᶠ r : ℂ in 𝓝 0, f i (r • z) = 0 := by
  have ray : Tendsto (fun r : ℂ => r • z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℂ => r • z) by fun_prop).tendsto 0
  have near := ray.eventually germ
  constructor
  · intro hy i
    filter_upwards [near] with r hr
    apply hr.mp _ i
    by_cases h : r = 0
    · exact Or.inl (by simp [h])
    · exact Or.inr (by rwa [OMA.ProjectorCells.projector_scale r h])
  · intro h
    have he : ∀ᶠ r in 𝓝[≠] (0 : ℂ),
        (r • z = 0 ∨ projPt (r • z) ∈ Y) ∧ r ≠ 0 := by
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,
        (eventually_all.mpr h).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hf hn
      exact ⟨hr.mpr hf,hn⟩
    obtain ⟨r,hr,hn⟩ := he.exists
    rw [OMA.ProjectorCells.projector_scale r hn] at hr
    exact hr.resolve_left (smul_ne_zero hn hz)

theorem chart_points {e : ℕ} (ch : Charts Y e) :
    ∀ x ∈ Y, ∃ z : HomVec n, z ≠ 0 ∧ projPt z = x := by
  intro x hx
  obtain ⟨U,V,g,h,hg,_,hv,im,_⟩ := ch x hx
  have hi : x ∈ (fun u => projPt (g u)) '' U := by rw [im]; exact ⟨hx,hv⟩
  obtain ⟨u,hu,hx'⟩ := hi
  exact ⟨g u,(hg.2.2 _ hu).1,hx'⟩

def ConeExtension (X : Set (HSpace n)) : Prop :=
  ∀ Z ⊆ X, IsCompact Z → IsConnected Z → Charts Z 2 → AnalyticCone Z


end OMA.HodgeLelong
