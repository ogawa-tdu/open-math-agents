import HRSManifoldExceptional

/-! An open set of values admitting a local enumeration of all points
of compact fibers, away from the projected boundary. Its complement
meets generic pencils and generic parallel lines in countable sets. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "B" => Fin 3 → ℂ

theorem RegularBranch.nearby {P : HomVec n →L[ℂ] (B)}
    {x : HomVec n} {g : (B) → HomVec n} (h : RegularBranch C P (P x) x g) :
    ∀ᶠ z in 𝓝 x, z ∈ C → RegularBranch C P (P z) z g := by
  obtain ⟨ha,_,hr,hl⟩ := h
  have tp := P.continuous.tendsto x
  filter_upwards [tp.eventually ha.eventually_analyticAt, tp.eventually hr.eventually_nhds,
      hl,hl.eventually_nhds] with z az rz eq lz
  exact fun cz => ⟨az,eq cz,rz,lz⟩

theorem generic_open (h : SmoothAway C 2) (P : HomVec n →L[ℂ] (B))
    {r : ℝ} (hk : IsCompact (C ∩ {x | mass x ≤ r})) :
    ∃ G : Set (B), IsOpen G ∧
      (∀ b ∈ G, b ∉ P '' (C ∩ {x | mass x = r}) →
        ∃ (k : ℕ) (g : Fin k → (B) → HomVec n),
          (∀ i, AnalyticAt ℂ (g i) b) ∧ ∀ᶠ y in 𝓝 b,
            Function.Injective (fun i => g i y) ∧
            (C ∩ {x | mass x ≤ r}) ∩ P ⁻¹' {y} = Set.range (fun i => g i y)) ∧
      (∀ b : B, ∃ d : B, {t : ℂ | b + t • d ∉ G}.Countable) ∧
      ∀ d : B, Dense {b : B | {t : ℂ | b + t • d ∉ G}.Countable} := by
  let K := C ∩ {x | mass x ≤ r}
  let T := {x | x ∈ C → ∃ g, RegularBranch C P (P x) x g}
  let G := (P '' (K \ interior T))ᶜ
  have bad (b : B) (hb : b ∉ G) : b ∈ exceptional C P := by
    intro he
    obtain ⟨x,⟨kx,out⟩,px⟩ := not_not.mp hb
    obtain ⟨g,hg⟩ := he.2 x kx.1 px
    rw [← px] at hg
    apply out
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hg.nearby] with z hz using fun cz => ⟨g,hz cz⟩
  refine ⟨G,((hk.diff isOpen_interior).image P.continuous).isClosed.isOpen_compl,?_,?_,?_⟩
  · intro b hb miss
    refine sections_of_branches hk (Subset.refl _) ?_
      (fun _ _ _ => Eventually.of_forall fun _ => id)
    intro x kx px
    have tx : x ∈ interior T := by
      by_contra hn
      exact hb ⟨x,⟨kx,hn⟩,px⟩
    obtain ⟨g,hg⟩ := interior_subset tx kx.1
    rw [px] at hg
    obtain ⟨ag,eg,rg,lg⟩ := hg
    refine ⟨g,ag,eg,?_,?_⟩
    · have lt : mass (g b) < r := by
        rw [eg]
        exact lt_of_le_of_ne kx.2 (fun e => miss ⟨x,⟨kx.1,e⟩,px⟩)
      have ct := (mass_analytic (g b)).continuousAt.comp ag.continuousAt
      filter_upwards [rg,ct.eventually (gt_mem_nhds lt)] with y hy my
      exact ⟨⟨hy.1,le_of_lt my⟩,hy.2⟩
    · filter_upwards [lg] with z hz using fun kz => hz kz.1
  · intro b
    have dr : Dense {d : B | {t : ℂ | b + t • d ∈ exceptional C P}.Countable} :=
      dense_of_mem_residual (exceptional_radial h P b)
    obtain ⟨d,hd⟩ := dr.nonempty
    exact ⟨d,hd.mono fun _ => bad _⟩
  · intro d
    apply dense_of_mem_residual
    filter_upwards [exceptional_parallel h P d] with b hb
    exact hb.mono fun _ => bad _

end OMA.HodgeStein
