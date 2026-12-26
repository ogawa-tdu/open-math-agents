import HRSManifoldLocal
import OAI.NumberTheory.Transcendence.Shared.AnalyticSard

/-! Level charts of a regular positive squared Euclidean radius. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "A" => ℂ × HChartSpace 2
local notation "K" => Fin 5 → ℝ

theorem mass_analytic (x : HomVec n) : AnalyticAt ℝ (mass (n := n)) x := by
  have h (i : Fin (n+1)) : AnalyticAt ℝ (fun z : HomVec n => Complex.normSq (z i)) x := by
    let p : HomVec n →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have re := (Complex.reCLM.analyticAt (p x)).comp (p.analyticAt x)
    have im := (Complex.imCLM.analyticAt (p x)).comp (p.analyticAt x)
    simp only [Complex.normSq_apply]
    exact (re.mul re).add (im.mul im)
  have hs := Finset.analyticAt_sum (f := fun i (z : HomVec n) => Complex.normSq (z i))
    Finset.univ (fun i _ => h i)
  convert hs using 1
  ext z
  simp only [mass,Finset.sum_apply]

theorem slice_regular {f : A → HomVec n} {u : A} (ha : AnalyticAt ℂ f u)
    (hs : Function.Surjective (fderiv ℝ (mass ∘ f) u))
    (hn : f u ≠ 0) :
    ∃ (U : Set K) (g : K → HomVec n), IsOpen U ∧ ContDiffOn ℝ 1 g U ∧
      (∀ v ∈ U, g v ≠ 0) ∧ ∀ᶠ t in 𝓝 u, mass (f t) = mass (f u) → f t ∈ g '' U := by
  have h : AnalyticAt ℝ f u := ha.restrictScalars
  have d : Module.finrank ℝ (A) = Module.finrank ℝ ℝ + Module.finrank ℝ (K) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (A)]
    simp [HChartSpace,Module.finrank_prod,Complex.finrank_real_complex]
  obtain ⟨e,mem,lev,_,inv⟩ :=
    AnalyticSard.chart (K) ((mass_analytic _).comp h) hs d
  let v := (e u).2
  let j : (K) → ℝ × (K) := fun k => ((e u).1,k)
  let g : (K) → HomVec n := fun k => f (e.symm (j k))
  have aj : AnalyticAt ℝ j v := analyticAt_const.prod analyticAt_id
  have ag : AnalyticAt ℝ g v := h.comp_of_eq (inv.comp_of_eq aj rfl) (e.left_inv mem)
  have ng : g v ≠ 0 := by
    change f (e.symm (e u)) ≠ 0
    rwa [e.left_inv mem]
  obtain ⟨U,hU,oU,mU⟩ := mem_nhds_iff.mp
    (ag.eventually_analyticAt.and (ag.continuousAt.eventually_ne ng))
  refine ⟨U,g,oU,fun k hk => ((hU hk).1.contDiffAt).contDiffWithinAt,fun k hk => (hU hk).2,?_⟩
  have near : ∀ᶠ t in 𝓝 u, (e t).2 ∈ U :=
    ((e.continuousAt mem).snd).eventually (oU.mem_nhds mU)
  filter_upwards [e.open_source.mem_nhds mem,near] with t ht ht'
  intro he
  have eq : j (e t).2 = e t := Prod.ext
    ((lev u).trans (he.symm.trans (lev t).symm)) rfl
  exact ⟨(e t).2,ht',by simp only [g,eq,e.left_inv ht]⟩

end OMA.HodgeStein
