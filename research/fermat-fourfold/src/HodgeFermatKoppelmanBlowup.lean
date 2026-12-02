import HodgeFermatKoppelmanSingularity
import HodgeFermatKoppelmanTangent

/-! Directional principal coefficient of the nonlinear determinant at the
diagonal. Both its numerator and its Gram denominator are rescaled here. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Filter ResidueCharts Martinelli KoppelmanGram
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def profileNumerator (k : Fin 6) (w z d : Homogeneous) (u : Fin 3 → Homogeneous) : ℂ :=
  determinant (Fin.cons (affineRow k (Hefer.Projective.weightedHefer w z))
    (Fin.cons (affineNumerator k w d) (fun i => affineNumerator k w (u i))))

private theorem profile_continuous (k : Fin 6) (w : Homogeneous) :
    Continuous (fun p : Homogeneous × Homogeneous × (Fin 3 → Homogeneous) =>
      profileNumerator k w p.1 p.2.1 p.2.2) := by
  apply determinant.cont.comp
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero =>
    apply continuous_pi
    intro j
    exact (Hefer.Projective.weightedHefer_holomorphic w (Pi.single (k.succAbove j) 1)).continuous.comp
      continuous_fst
  | succ i =>
    induction i using Fin.cases with
    | zero => exact (affineNumerator k w).continuous.comp (continuous_fst.comp continuous_snd)
    | succ j =>
      exact (affineNumerator k w).continuous.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))

private theorem profile_scale (k : Fin 6) (w z d : Homogeneous) (u : Fin 3 → Homogeneous) (c : ℂ) :
    profileNumerator k w z (c • d) u = c * profileNumerator k w z d u := by
  change numerator _ (affineNumerator k w (c • d)) _ = _
  rw [map_smul, map_smul]
  rfl

/-- Along any nonzero complex tangent direction, the actual kernel tends
after rescaling to the displayed determinant on the frozen tangent space.
The three inserted conjugate directions may vary continuously as well. -/
theorem ordinaryKernel_blowup (A : ProjectiveChart) {x : V} (hx : x ∈ A.target)
    {v : V} (hv : v ≠ 0) (U : ℂ → Fin 3 → Homogeneous) (hU : ContinuousAt U 0) :
    let w := A.lift x
    let d := fderiv ℂ A.lift x v
    Tendsto (fun t : ℂ => ((‖t‖ : ℂ)^8 / star t) *
      polarizedKernel A.pivot w (A.lift (x+t • v)) (star (A.lift (x+t • v))) (U t))
      (𝓝[≠] 0) (𝓝 (profileNumerator A.pivot w w (star d) (U 0) / (gram w d : ℂ)^4)) := by
  let w := A.lift x
  let d := fderiv ℂ A.lift x v
  let Z (t : ℂ) := A.lift (x+t • v)
  have hD := ((A.hol.2.1 x hx).differentiableAt (A.hol.1.mem_nhds hx)).hasFDerivAt
  have hd : HasDerivAt Z d 0 := by
    have hl := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    simpa [Z,d,Function.comp_def] using hD.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hZ : Tendsto Z (𝓝[≠] 0) (𝓝 w) := by
    simpa [Z,w] using hd.continuousAt.continuousWithinAt (s := {(0 : ℂ)}ᶜ) |>.tendsto
  have hs : Tendsto (fun t : ℂ => star (t⁻¹ • (Z t - w))) (𝓝[≠] 0) (𝓝 (star d)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).star
    simpa [Z,w] using h
  have hg : Tendsto (fun t : ℂ => ((gram w (Z t) / ‖t‖^2 : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (gram w d : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tangent_gram_limit A hx v)
  have hp : 0 < gram w d := by
    have hl := tangent_gram_lower_bound A hx v
    have hr := radiusSq_pos hv
    dsimp [w,d]; linarith
  have hnum := (profile_continuous A.pivot w).continuousAt.tendsto.comp
    (hZ.prodMk_nhds (hs.prodMk_nhds (hU.tendsto.mono_left nhdsWithin_le_nhds)))
  apply (hnum.div (hg.pow 4) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))).congr'
  filter_upwards [self_mem_nhdsWithin, (tangent_gram_limit A hx v).eventually (lt_mem_nhds hp)] with t ht hgt
  have ht' : t ≠ 0 := ht
  have hG : gram w (Z t) ≠ 0 := by
    intro h
    change 0 < gram w (Z t) / ‖t‖^2 at hgt
    simp [h] at hgt
  change profileNumerator A.pivot w (Z t) (star (t⁻¹ • (Z t - w))) (U t) /
    ((gram w (Z t) / ‖t‖^2 : ℝ) : ℂ)^4 = _ * polarizedKernel _ w (Z t) (star (Z t)) _
  have hc : star (t⁻¹ • (Z t - w)) = (star t)⁻¹ • (star (Z t) - star w) := by ext j; simp
  rw [hc, profile_scale, ordinaryKernel_cancel _ _ _ hG]
  change _ = _ * (profileNumerator A.pivot w (Z t) (star (Z t) - star w) (U t) / _)
  push_cast
  have hn : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht')
  have hs' : star t ≠ 0 := by simpa using ht'
  have hg' := Complex.ofReal_ne_zero.mpr hG
  field_simp

end
end OMA.FermatFourfold.Pham.KoppelmanOff
