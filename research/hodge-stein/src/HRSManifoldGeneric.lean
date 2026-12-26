import HRSManifoldGenericBase

/-! Compact regular fibers are finite. On avoiding the boundary of a
compact truncation, all points of each nearby fiber are enumerated, with
no repetitions, by analytic sections. This also covers empty fibers. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "B" => Fin 3 → ℂ

theorem finite_of_branches {P : HomVec n →L[ℂ] (B)} {K : Set (HomVec n)}
    (hk : IsCompact K) (sub : K ⊆ C) {b : B}
    (hs : ∀ x ∈ C, P x = b → ∃ g, RegularBranch C P b x g) :
    (K ∩ P ⁻¹' {b}).Finite := by
  apply (hk.inter_right (isClosed_singleton.preimage P.continuous)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨g,_,eg,_,lg⟩ := hs x (sub hx.1) hx.2
  obtain ⟨U,subU,oU,mU⟩ := mem_nhds_iff.mp lg
  refine ⟨U,oU,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mU,hx⟩)⟩
  rintro z ⟨uz,kz,pz⟩
  exact (subU uz (sub kz)).symm.trans ((congrArg g (show P z = b from pz)).trans eg)

theorem generic_finite (h : SmoothAway C 2) (P : HomVec n →L[ℂ] (B))
    {K : Set (HomVec n)} (hk : IsCompact K) (sub : K ⊆ C) :
    ∀ᶠ b in residual (B), (K ∩ P ⁻¹' {b}).Finite := by
  filter_upwards [generic_branches h P] with b hb using finite_of_branches hk sub hb.2

/-- Local regular branches exhaust all nearby fibers by compactness. -/
theorem sections_of_branches {P : HomVec n →L[ℂ] (B)} {K : Set (HomVec n)}
    (hk : IsCompact K) (sub : K ⊆ C) {b : B}
    (hs : ∀ x ∈ C, P x = b → ∃ g, RegularBranch C P b x g)
    (hi : ∀ x ∈ K, P x = b → ∀ᶠ z in 𝓝 x, z ∈ C → z ∈ K) :
    ∃ (k : ℕ) (g : Fin k → (B) → HomVec n),
      (∀ i, AnalyticAt ℂ (g i) b) ∧ ∀ᶠ y in 𝓝 b,
        Function.Injective (fun i => g i y) ∧
        K ∩ P ⁻¹' {y} = Set.range (fun i => g i y) := by
  classical
  let I := ↥(K ∩ P ⁻¹' {b})
  let : Fintype I := (finite_of_branches hk sub hs).fintype
  let e := (Fintype.equivFin I).symm
  choose g a eq rg lg using fun i : I => hs i.val (sub i.property.1) i.property.2
  let T := {z | z ∈ C → ∃ i, g i (P z) = z}
  have cover (i : I) : i.val ∈ interior T := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [lg i] with z hz using fun cz => ⟨i,hz cz⟩
  have miss : b ∉ P '' (K \ interior T) := by
    rintro ⟨x,⟨kx,out⟩,px⟩
    exact out (cover ⟨x,kx,px⟩)
  have near := ((hk.diff isOpen_interior).image P.continuous).isClosed.isOpen_compl.mem_nhds miss
  have mem : ∀ᶠ y in 𝓝 b, ∀ i, g i y ∈ K ∩ P ⁻¹' {y} := by
    rw [eventually_all]
    intro i
    have lim := (a i).continuousAt.tendsto
    rw [eq] at lim
    filter_upwards [rg i, lim.eventually (hi _ i.property.1 i.property.2)] with y hy hy'
    exact ⟨hy' hy.1,hy.2⟩
  have inj : ∀ᶠ y in 𝓝 b, ∀ i j, g i y = g j y → i = j := by
    simp only [eventually_all]
    intro i j
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ _ => he)
    have hn : g i b - g j b ≠ 0 := sub_ne_zero.mpr (by
      rw [eq,eq]
      exact fun h => he (Subtype.ext h))
    filter_upwards [((a i).continuousAt.sub (a j).continuousAt).eventually_ne hn] with y hy
    exact fun h => (hy (sub_eq_zero.mpr h)).elim
  refine ⟨_,fun i => g (e i),fun i => a (e i),?_⟩
  filter_upwards [near,mem,inj] with y hy my iy
  refine ⟨fun i j he => e.injective (iy _ _ he),Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨kz,pz⟩
    change P z = y at pz
    have tz : z ∈ interior T := by
      by_contra hz
      exact hy ⟨z,⟨kz,hz⟩,pz⟩
    obtain ⟨i,gi⟩ := interior_subset tz (sub kz)
    exact ⟨e.symm i,by simpa only [e.apply_symm_apply,pz] using gi⟩
  · rintro _ ⟨i,rfl⟩
    exact my (e i)

theorem generic_sections (h : SmoothAway C 2) (P : HomVec n →L[ℂ] (B))
    {r : ℝ} (hk : IsCompact (C ∩ {x | mass x ≤ r})) :
    ∀ᶠ b in residual (B), b ∉ P '' (C ∩ {x | mass x = r}) →
      ∃ (k : ℕ) (g : Fin k → (B) → HomVec n),
        (∀ i, AnalyticAt ℂ (g i) b) ∧ ∀ᶠ y in 𝓝 b,
          Function.Injective (fun i => g i y) ∧
          (C ∩ {x | mass x ≤ r}) ∩ P ⁻¹' {y} = Set.range (fun i => g i y) := by
  filter_upwards [generic_branches h P] with b hb miss
  refine sections_of_branches hk inter_subset_left hb.2 ?_
  rintro x ⟨cx,mx⟩ px
  have lt : mass x < r := lt_of_le_of_ne mx (fun e => miss ⟨x,⟨cx,e⟩,px⟩)
  filter_upwards [(mass_analytic x).continuousAt.eventually (gt_mem_nhds lt)] with z hz
  exact fun cz => ⟨cz,le_of_lt hz⟩

end OMA.HodgeStein
