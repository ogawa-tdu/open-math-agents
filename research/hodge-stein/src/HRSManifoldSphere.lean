import HRSManifoldLevel

/-! Choose one regular Euclidean radius simultaneously for all points on
the punctured locus using analytic Sard and a countable chart cover. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "A" => ℂ × HChartSpace 2
local notation "K" => Fin 5 → ℝ

theorem sphere_charts_below (h : SmoothAway C 2) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ x ∈ C ∩ {x : HomVec n | mass x = r},
      ∃ (V : Set (HomVec n)) (U : Set (Fin 5 → ℝ)) (f : (Fin 5 → ℝ) → HomVec n),
        IsOpen V ∧ x ∈ V ∧ IsOpen U ∧ ContDiffOn ℝ 1 f U ∧
        C ∩ {x : HomVec n | mass x = r} ∩ V ⊆ f '' U ∧ ∀ u ∈ U, f u ≠ 0 := by
  classical
  let S := C \ {0}
  choose D W f R od ow mem _nw df _inj im cr lf using
    fun y : ↥S => h y.val y.property.1 y.property.2
  obtain ⟨J,count,cov⟩ := TopologicalSpace.isOpen_iUnion_countable W ow
  let F := fun i => mass ∘ f i
  let bad := fun i => F i '' {u | AnalyticAt ℝ (F i) u ∧
    ¬ Function.Surjective (fderiv ℝ (F i) u)}
  have hm : IsMeagre (⋃ i ∈ J, bad i) :=
    isMeagre_biUnion count (fun i _ => AnalyticSard.meagre (𝕜 := ℝ) (F i))
  have ns : ¬ Ioo 0 b ⊆ ⋃ i ∈ J, bad i := fun sub =>
    not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hb) (hm.mono sub)
  obtain ⟨r,hr,good⟩ := Set.not_subset.mp ns
  refine ⟨r,hr.1,hr.2,?_⟩
  rintro x ⟨hx,hrx⟩
  change mass x = r at hrx
  have ne : x ≠ 0 := by
    intro hz
    have he : mass x = 0 := by simp [hz,mass]
    exact hr.1.ne (he.symm.trans hrx)
  have m : x ∈ ⋃ i ∈ J, W i := by
    rw [cov]
    exact mem_iUnion.mpr ⟨⟨x,hx,ne⟩,mem _⟩
  obtain ⟨i,hi,mw⟩ := mem_iUnion₂.mp m
  have reach (y) (hy : y ∈ C ∩ W i) : R i y ∈ D i ∧ f i (R i y) = y := by
    have mem' := (im i).symm ▸ hy
    obtain ⟨u,hu,rfl⟩ := (show y ∈ f i '' D i from mem')
    rw [lf i hu]
    exact ⟨hu,rfl⟩
  obtain ⟨du,eu⟩ := reach x ⟨hx,mw⟩
  have ha := (analyticOnNhd_iff (od i)).mpr (df i) _ du
  have sar : Function.Surjective (fderiv ℝ (F i) (R i x)) := by
    by_contra nh
    have hf : AnalyticAt ℝ (F i) (R i x) :=
      (mass_analytic _).comp ha.restrictScalars
    exact good (mem_iUnion₂.mpr ⟨i,hi,R i x,⟨hf,nh⟩,
      show mass (f i (R i x)) = r by rwa [eu]⟩)
  obtain ⟨U,g,oU,sg,ng,near⟩ := slice_regular ha sar (by rwa [eu])
  obtain ⟨T,ot,mt,sub⟩ := mem_nhdsWithin.mp ((cr i x ⟨hx,mw⟩).tendsto.eventually near)
  refine ⟨T ∩ W i,U,g,ot.inter (ow i),⟨mt,mw⟩,oU,sg,?_,ng⟩
  rintro y ⟨⟨hy,hry⟩,my,wy⟩
  have ey := (reach y ⟨hy,wy⟩).2
  have inc : f i (R i y) ∈ g '' U :=
    sub ⟨my,hy,wy⟩ (by rw [ey,eu,hrx]; exact hry)
  rwa [ey] at inc

theorem sphere_charts (h : SmoothAway C 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ C ∩ {x : HomVec n | mass x = r},
      ∃ (V : Set (HomVec n)) (U : Set (Fin 5 → ℝ)) (f : (Fin 5 → ℝ) → HomVec n),
        IsOpen V ∧ x ∈ V ∧ IsOpen U ∧ ContDiffOn ℝ 1 f U ∧
        C ∩ {x : HomVec n | mass x = r} ∩ V ⊆ f '' U ∧ ∀ u ∈ U, f u ≠ 0 := by
  obtain ⟨r,hp,_,hr⟩ := sphere_charts_below h zero_lt_one
  exact ⟨r,hp,hr⟩

end OMA.HodgeStein
