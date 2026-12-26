import HRSManifoldCritical

/-! A generic fiber of a map in four variables gives at most countably
many critical values of the last coordinate. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.FS.Projector
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)}
local notation "A" => ℂ × HChartSpace 2
local notation "B" => Fin 3 → ℂ
local notation "D" => (A) × ℂ

theorem countable_incidence (G : (D) → (B)) :
    ∀ᶠ b in residual (B),
      (Prod.snd '' {p | AnalyticAt ℂ G p ∧ G p = b ∧
        ¬Function.Surjective (fun u => fderiv ℂ G p (u,0))}).Countable := by
  have hm := AnalyticSard.meagre (𝕜 := ℂ) G
  change ∀ᶠ b in residual (B), b ∉ _ at hm
  filter_upwards [hm] with b hb
  have surj (x) (hx : AnalyticAt ℂ G x) (ex : G x = b) :
      Function.Surjective (fderiv ℂ G x) :=
    by_contra fun hn => hb ⟨x,⟨hx,hn⟩,ex⟩
  apply countable_image_of_local
  rintro x ⟨hx,ex,_⟩
  have d : Module.finrank ℂ (D) = Module.finrank ℂ (B) + Module.finrank ℂ ℂ := by
    simp [HChartSpace,Module.finrank_prod]
  obtain ⟨e,mx,lev,_,inv⟩ := AnalyticSard.chart ℂ hx (surj x hx ex) d
  let k (p : D) := (e p).2
  let j (a : ℂ) := (b,a)
  let v := e.symm ∘ j
  have he (p) (ep : G p = b) : j (k p) = e p := Prod.ext ((lev _).trans ep).symm rfl
  have ct : ContinuousAt k x := (e.continuousAt mx).snd
  have hv : AnalyticAt ℂ v (k x) :=
    inv.comp_of_eq (analyticAt_const.prod analyticAt_id) (he x ex)
  refine ⟨_,countable_critical (fun a => (v a).2),?_⟩
  filter_upwards [e.open_source.mem_nhds mx,ct.eventually hv.eventually_analyticAt] with p mp ap
  rintro ⟨hp,ep,np⟩
  have ev : v (k p) = p := by unfold v; rw [Function.comp_apply,he _ ep,e.left_inv mp]
  have trig : ∀ᶠ a in 𝓝 (k p), G (v a) = b := by
    have cj : Continuous j := continuous_const.prodMk continuous_id
    have tj : j (k p) ∈ e.target := by rw [he _ ep]; exact e.map_source mp
    filter_upwards [cj.continuousAt.eventually (e.open_target.mem_nhds tj)] with a ha
    exact (lev (v a)).symm.trans (congrArg Prod.fst (e.right_inv ha))
  refine ⟨k p,⟨analyticAt_snd.comp ap,?_⟩,congrArg Prod.snd ev⟩
  exact curve_critical ap (by rwa [ev]) (by rw [ev]; exact surj _ hp ep) trig (by rwa [ev])

end OMA.HodgeStein
