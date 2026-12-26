import HRSManifoldGeneric

/-! One-dimensional critical values on a regular incidence curve. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "A" => ℂ × HChartSpace 2
local notation "B" => Fin 3 → ℂ

open Metric

theorem countable_image_of_local {X Y : Type} [TopologicalSpace X]
    [SecondCountableTopology X] {s : Set X} {f : X → Y}
    (h : ∀ x ∈ s, ∃ t : Set Y, t.Countable ∧ ∀ᶠ z in 𝓝 x, z ∈ s → f z ∈ t) :
    (f '' s).Countable := by
  classical
  choose t ct ht using fun x : s => h x x.property
  choose W hW oW mW using fun x => mem_nhds_iff.mp (ht x)
  obtain ⟨J,count,cov⟩ := TopologicalSpace.isOpen_iUnion_countable W oW
  apply (count.biUnion fun i _ => ct i).mono
  rintro _ ⟨z,hz,rfl⟩
  have m : z ∈ ⋃ i ∈ J, W i := cov.symm ▸ mem_iUnion.mpr ⟨⟨z,hz⟩,mW _⟩
  obtain ⟨i,hi,wi⟩ := mem_iUnion₂.mp m
  exact mem_iUnion₂.mpr ⟨i,hi,hW i wi hz⟩

theorem countable_critical (f : ℂ → ℂ) :
    (f '' {z | AnalyticAt ℂ f z ∧ deriv f z = 0}).Countable := by
  apply countable_image_of_local
  rintro z ⟨hf,_⟩
  refine ⟨{f z},countable_singleton _,?_⟩
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with e|e
  · obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and e)
    filter_upwards [ball_mem_nhds z pos] with y hy
    intro _
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (fun _ h => (sub h).1.differentiableAt.differentiableWithinAt)
      (fun _ h => (sub h).2) hy (mem_ball_self pos)
  · filter_upwards [eventually_nhdsWithin_iff.mp e] with y hy
    intro cy
    have eq : y = z := by_contra fun ne => hy ne cy.2
    exact congrArg f eq

local notation "D" => (A) × ℂ

theorem curve_critical {G : (D) → (B)} {b : B} {v : ℂ → (D)} {a : ℂ}
    (av : AnalyticAt ℂ v a) (hg : AnalyticAt ℂ G (v a))
    (sg : Function.Surjective (fderiv ℂ G (v a)))
    (eq : ∀ᶠ k in 𝓝 a, G (v k) = b)
    (bad : ¬Function.Surjective (fun u => fderiv ℂ G (v a) (u,0))) :
    deriv (fun k => (v k).2) a = 0 := by
  let L := fderiv ℂ G (v a)
  let w := fderiv ℂ v a 1
  have ew : L w = 0 := by
    have h := (hg.differentiableAt.hasFDerivAt.comp a av.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_const b a).congr_of_eventuallyEq eq)
    exact DFunLike.congr_fun h 1
  rw [av.differentiableAt.hasFDerivAt.snd.hasDerivAt.deriv]
  change w.2 = 0
  by_contra ne
  apply bad
  intro y
  obtain ⟨p,hp⟩ := sg y
  let z := p - (p.2 / w.2) • w
  have eqz : (z.1,0) = z := Prod.ext rfl (by simp [z,div_mul_cancel₀ _ ne])
  refine ⟨z.1,?_⟩
  change L (z.1,0) = y
  rw [eqz]
  unfold z
  rw [map_sub,map_smul,ew,smul_zero,sub_zero]
  exact hp

end OMA.HodgeStein
