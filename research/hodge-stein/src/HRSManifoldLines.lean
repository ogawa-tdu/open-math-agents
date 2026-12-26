import HRSManifoldIncidence

/-! The critical values of an analytic map in three variables meet
generic radial and parallel complex lines in countable sets. -/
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

def criticalValues (f : (A) → (B)) :=
  f '' {x | AnalyticAt ℂ f x ∧ ¬ Function.Surjective (fderiv ℂ f x)}

theorem line_parallel (f : (A) → (B)) (d : B) :
    ∀ᶠ b in residual (B), {t : ℂ | b + t • d ∈ criticalValues f}.Countable := by
  let G (p : D) := f p.1 - p.2 • d
  filter_upwards [countable_incidence G] with b hb
  apply hb.mono
  rintro t ⟨x,⟨ax,nx⟩,fx⟩
  have hG : AnalyticAt ℂ G (x,t) :=
    (ax.comp analyticAt_fst).sub (analyticAt_snd.smul analyticAt_const)
  refine ⟨(x,t),⟨hG,by simp [G,fx],?_⟩,rfl⟩
  intro onto
  apply nx
  have der := hG.differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const t x))
  have h := der.unique (ax.differentiableAt.hasFDerivAt.sub_const (t • d))
  intro y
  obtain ⟨u,hu⟩ := onto y
  exact ⟨u,(DFunLike.congr_fun h u).symm.trans hu⟩

theorem line_radial (f : (A) → (B)) (b : B) :
    ∀ᶠ d in residual (B), {t : ℂ | b + t • d ∈ criticalValues f}.Countable := by
  let G (p : D) := p.2⁻¹ • (f p.1 - b)
  filter_upwards [countable_incidence G] with d hd
  apply (hd.insert 0).mono
  rintro t ⟨x,⟨ax,nx⟩,fx⟩
  by_cases z : t = 0
  · exact Or.inl z
  right
  have hG : AnalyticAt ℂ G (x,t) :=
    (analyticAt_snd.inv z).smul ((ax.comp analyticAt_fst).sub analyticAt_const)
  refine ⟨(x,t),⟨hG,by simp [G,fx,inv_smul_smul₀ z],?_⟩,rfl⟩
  intro onto
  apply nx
  have der := hG.differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const t x))
  have h := der.unique ((ax.differentiableAt.hasFDerivAt.sub_const b).const_smul t⁻¹)
  intro y
  obtain ⟨u,hu⟩ := onto (t⁻¹ • y)
  have e : t⁻¹ • fderiv ℂ f x u = t⁻¹ • y := (DFunLike.congr_fun h u).symm.trans hu
  exact ⟨u,by simpa only [smul_inv_smul₀ z] using congrArg (fun w => t • w) e⟩

end OMA.HodgeStein
