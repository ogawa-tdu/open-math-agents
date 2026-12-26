import HPLSliceBase

/-! Frame-independent Poincaré–Lelong identity on holomorphic curves.
Both the Dirac coefficient and the curvature term are intrinsic. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira OMA.HodgeLefschetz
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

/-- The logarithm of the metric norm. The function is extended by zero
off the variety and at the divisor, with no effect on the slice integral. -/
def logNorm (M : HermMetric L) (s : Section L) (x : HSpace n) : ℂ := by
  classical
  exact if hx : x ∈ Y then
    let i := (L.cover x hx).choose
    (1/2 : ℂ) * (Real.log (M.weight i x * Complex.normSq (s.val i x)) : ℂ)
  else 0

theorem logNorm_frame (M : HermMetric L) (s : Section L) {x : HSpace n} (hx : x ∈ Y)
    {i : L.ι} (hi : x ∈ L.U i) :
    logNorm M s x = (1/2 : ℂ) * (Real.log (M.weight i x * Complex.normSq (s.val i x)) : ℂ) := by
  rw [logNorm,dif_pos hx]
  dsimp only
  rw [M.section_norm_change s _ i x hx (L.cover x hx).choose_spec hi]

theorem logNorm_eq (M : HermMetric L) (s : Section L) {x : HSpace n} (hx : x ∈ Y)
    {i : L.ι} (hi : x ∈ L.U i) (hn : s.val i x ≠ 0) :
    logNorm M s x = (Real.log ‖s.val i x‖ : ℂ) - (1/2 : ℂ) * M.potential i x := by
  rw [logNorm_frame M s hx hi, Real.log_mul (M.pos i x hx hi).ne'
    (Complex.normSq_pos.mpr hn).ne', Complex.normSq_eq_norm_sq, Real.log_pow,
    HermMetric.potential]
  push_cast
  ring

namespace Slice
variable (C : Slice Y d) {i j : L.ι}

theorem lap_potential_eq (M : HermMetric L) (hi : C.pt 0 ∈ L.U i) (hj : C.pt 0 ∈ L.U j) :
    lap (C.potential M i) =ᶠ[𝓝 0] lap (C.potential M j) := by
  let H := fun z => (Real.log ‖L.t i j (C.pt z)‖ : ℂ)
  have hH : HarmonicAt H 0 :=
    ((C.transition_analytic hi hj).harmonicAt_log_norm (L.ne i j _ C.mem hi hj)).comp_CLM
      Complex.ofRealCLM
  have he : C.potential M i - C.potential M j =ᶠ[𝓝 0] H + H := by
    filter_upwards [C.near (L.opened i) hi,C.near (L.opened j) hj] with z hz hz'
    have e := M.potential_change i j (C.pt z) (C.hg.2.2 _ hz.1).2 hz.2 hz'.2
    simp only [Pi.sub_apply,Pi.add_apply,potential,H,e,Complex.normSq_eq_norm_sq,Real.log_pow]
    push_cast
    ring
  have h₁ := C.potential_smooth M hi
  have h₂ := C.potential_smooth M hj
  have he' := (h₁.self_of_nhds.laplacian_sub_nhds h₂.self_of_nhds).symm.trans
    ((laplacian_congr_nhds he).trans (hH.1.laplacian_add_nhds hH.1))
  filter_upwards [h₁,h₂,he',hH.2] with z h₁z h₂z hz hz'
  rw [lap_eq h₁z,lap_eq h₂z]
  apply sub_eq_zero.mp
  exact hz.trans (by simp [hz'])

theorem finite_iff (s : Section L) (hi : C.pt 0 ∈ L.U i) :
    analyticOrderAt (C.equation s i) 0 ≠ ⊤ ↔
    ¬ (∀ᶠ z in 𝓝 0, ¬ s.NZ (C.pt z)) := by
  rw [Ne,analyticOrderAt_eq_top]
  apply not_congr
  apply eventually_congr
  filter_upwards [C.near (L.opened i) hi] with z hz
  rw [s.nz_iff (x := C.pt z) (C.hg.2.2 _ hz.1).2 hz.2,not_not]
  rfl

theorem lelong (M : HermMetric L) (s : Section L) (hi : C.pt 0 ∈ L.U i)
    (hn : ¬ (∀ᶠ z in 𝓝 0, ¬ s.NZ (C.pt z))) :
    ∃ V ∈ 𝓝 (0 : ℂ), ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
      (∫ z, logNorm M s (C.pt z) * lap ψ z) =
      (2 * Real.pi : ℂ) * (analyticOrderNatAt (C.equation s i) 0 : ℂ) * ψ 0 -
      (1/2 : ℂ) * (∫ z, lap (C.potential M i) z * ψ z) := by
  have ha := C.equation_analytic s hi
  have hf := (C.finite_iff s hi).mpr hn
  obtain ⟨U,hU,h⟩ := local_lelong ha hf (C.potential_smooth M hi)
  obtain ⟨u,hu,hu0,e⟩ := ha.analyticOrderAt_ne_top.mp hf
  let V := {z : ℂ | z ≠ 0 → C.pt z ∈ Y ∧ C.pt z ∈ L.U i ∧
    C.equation s i z ≠ 0}
  have hv : V ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [C.near (L.opened i) hi,e,hu.continuousAt.eventually_ne hu0] with z hz he hne
    intro hz0
    refine ⟨(C.hg.2.2 _ hz.1).2,hz.2,?_⟩
    rw [he,sub_zero,smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hz0) hne
  refine ⟨U ∩ V,inter_mem hU hv,?_⟩
  intro ψ hψ hc hs
  refine Eq.trans ?_ (h ψ hψ hc (fun z hz => (hs hz).1))
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
  by_cases hp : z ∈ tsupport ψ
  · obtain ⟨hy,hi',hne⟩ := (hs hp).2 hz
    exact congrArg (· * lap ψ z) (logNorm_eq M s hy hi' hne)
  · have h₀ : lap ψ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp
      (show z ∉ tsupport (lap ψ) from fun h => hp (lap_support ψ h))).eq_of_nhds
    simp [h₀]

/-- The mass of a transverse intersection is +1 after division by 2π. -/
theorem lelong_transverse (M : HermMetric L) (s : Section L) (hi : C.pt 0 ∈ L.U i)
    (hzero : ¬ s.NZ (C.pt 0)) (hd : deriv (C.equation s i) 0 ≠ 0) :
    ∃ V ∈ 𝓝 (0 : ℂ), ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
      (∫ z, logNorm M s (C.pt z) * lap ψ z) =
      (2 * Real.pi : ℂ) * ψ 0 - (1/2 : ℂ) * (∫ z, lap (C.potential M i) z * ψ z) := by
  have hz : C.equation s i 0 = 0 :=
    not_not.mp (fun h => hzero ((s.nz_iff C.mem hi).mpr h))
  have ho := (C.equation_analytic s hi).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd
  have hne : analyticOrderAt (C.equation s i) 0 ≠ ⊤ := by rw [ho]; simp
  simpa only [analyticOrderNatAt,ho,ENat.toNat_one,Nat.cast_one,mul_one] using
    C.lelong M s hi ((C.finite_iff s hi).mp hne)

end Slice
end OMA.HodgeLelong
