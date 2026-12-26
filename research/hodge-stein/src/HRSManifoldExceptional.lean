import HRSManifoldLines

/-! Intersections of exceptional projection values with complex lines. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "A" => ℂ × HChartSpace 2
local notation "B" => Fin 3 → ℂ

def exceptional (C : Set (HomVec n)) (P : HomVec n →L[ℂ] (B)) : Set (B) :=
  {b | ¬ (b ≠ 0 ∧ ∀ x ∈ C, P x = b → ∃ g, RegularBranch C P b x g)}

theorem exceptional_lines (h : SmoothAway C 2) (P : HomVec n →L[ℂ] (B))
    (L : (B) → ℂ → (B))
    (test : ∀ f : (A) → (B), ∀ᶠ y in residual (B),
      {t | L y t ∈ criticalValues f}.Countable) :
    ∀ᶠ y in residual (B), {t | L y t ∈ exceptional C P}.Countable := by
  classical
  let S := C \ {0}
  choose D W f R od ow mem _nw df _inj im cr lf using
    fun y : ↥S => h y.val y.property.1 y.property.2
  obtain ⟨J,count,cov⟩ := TopologicalSpace.isOpen_iUnion_countable W ow
  let F := fun i => P ∘ f i
  let times (i) (y : B) := {t | L y t ∈ criticalValues (F i)}
  have hm : IsMeagre (⋃ i ∈ J, {y | ¬(times i y).Countable}) := by
    apply isMeagre_biUnion count
    intro i _
    change ∀ᶠ y in residual (B), ¬ ¬ (times i y).Countable
    exact (test (F i)).mono fun _ ct => not_not.mpr ct
  change ∀ᶠ y in residual (B), y ∉ ⋃ i ∈ J, {z | ¬(times i z).Countable} at hm
  filter_upwards [hm,test (fun _ => 0)] with y hy cy
  have small (i) (hi : i ∈ J) : (times i y).Countable := by
    by_contra hn
    exact hy (mem_iUnion₂.mpr ⟨i,hi,hn⟩)
  apply (cy.union (count.biUnion small)).mono
  intro t ht
  by_contra out
  let b := L y t
  have hb : b ≠ 0 := by
    intro hz
    apply out
    left
    refine ⟨0,⟨analyticAt_const,?_⟩,hz.symm⟩
    intro onto
    obtain ⟨v,hv⟩ := onto 1
    simp at hv
  apply ht
  change b ≠ 0 ∧ ∀ x ∈ C, P x = b → ∃ g, RegularBranch C P b x g
  refine ⟨hb,?_⟩
  intro x hx hpx
  have ne : x ≠ 0 := fun e => hb (by rw [← hpx,e,map_zero])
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
  let u := R i x
  have hu : F i u = b := by change P (f i (R i x)) = b; rwa [eu]
  have hf : AnalyticAt ℂ (F i) u := (P.analyticAt _).comp ha
  have sar : Function.Surjective (fderiv ℂ (F i) u) := by
    by_contra nh
    exact out (Or.inr (mem_iUnion₂.mpr ⟨i,hi,u,⟨hf,nh⟩,hu⟩))
  have dim : Module.finrank ℂ (A) = Module.finrank ℂ (B) := by
    simp [HChartSpace,Module.finrank_prod]
  have inj : Function.Injective (fderiv ℂ (F i) u) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℂ (F i) u).toLinearMap) dim).mpr sar
  obtain ⟨q,hq,left,right⟩ :=
    (HolIsoAt.of_fderiv_bijective (holAt_of_analyticAt hf) ⟨inj,sar⟩).exists_inverse
  have e : q (F i u) = u := left.self_of_nhds
  have tq : Tendsto q (𝓝 (F i u)) (𝓝 u) := by
    have H := hq.continuousAt.tendsto
    rwa [e] at H
  rw [← hu]
  refine ⟨f i ∘ q,ha.comp_of_eq hq.analyticAt e,by rw [Function.comp_apply,e]; exact eu,?_,?_⟩
  · filter_upwards [tq.eventually ((od i).mem_nhds du),right] with y hy py
    have hy' : f i (q y) ∈ f i '' D i := ⟨_,hy,rfl⟩
    rw [im i] at hy'
    exact ⟨hy'.1,py⟩
  · obtain ⟨T,ot,mt,sub⟩ := mem_nhdsWithin.mp ((cr i x ⟨hx,mw⟩).tendsto.eventually left)
    filter_upwards [ot.mem_nhds mt,(ow i).mem_nhds mw] with z hz wz
    intro cz
    have eq := (reach z ⟨cz,wz⟩).2
    have l : q (P (f i (R i z))) = R i z := sub ⟨hz,cz,wz⟩
    rw [eq] at l
    rw [Function.comp_apply,l,eq]

theorem exceptional_parallel (h : SmoothAway C 2) (P : HomVec n →L[ℂ] (B)) (d : B) :
    ∀ᶠ b in residual (B), {t : ℂ | b + t • d ∈ exceptional C P}.Countable :=
  exceptional_lines h P (fun b t => b + t • d) (fun f => line_parallel f d)

theorem exceptional_radial (h : SmoothAway C 2) (P : HomVec n →L[ℂ] (B)) (b : B) :
    ∀ᶠ d in residual (B), {t : ℂ | b + t • d ∈ exceptional C P}.Countable :=
  exceptional_lines h P (fun d t => b + t • d) (fun f => line_radial f b)

end OMA.HodgeStein
