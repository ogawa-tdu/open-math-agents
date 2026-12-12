import HodgeFermatKoppelmanSecant
import HodgeFermatKoppelmanBlowup

/-! The exact rescaling of the two-point kernel in one cubic graph chart.
The remaining coefficient extends smoothly in both points and in every
nonzero direction, including when the two points coincide. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts KoppelmanLeray KoppelmanGram Martinelli
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def graphProfile (A : ProjectiveChart) (b : Fin 3 → V) (p : V × (V × V)) : ℂ :=
  let y := p.1
  let a := p.2.1
  let d := graphSecant A a y p.2.2
  let U (i : Fin 3) := star (fderiv ℝ A.lift y (b i))
  (-6 * residueFactor A a) * profileNumerator A.pivot (A.lift a) (A.lift y) (-star d) U /
    (gram (A.lift a) d : ℂ)^4

/-- The radius is the norm of the source offset in the target-centered chart. -/
theorem graphProfile_eq (A : ProjectiveChart) (b : Fin 3 → V) {a y : V}
    (ha : a ∈ A.target) (hy : y ∈ A.target) (hden : secantDen A a y ≠ 0) (hne : a ≠ y) :
    lerayChartForm A A a y b = (‖a-y‖^7)⁻¹ •
      graphProfile A b (y,a,‖a-y‖⁻¹ • (a-y)) := by
  let r := ‖a-y‖
  let u : V := r⁻¹ • (a-y)
  let w := A.lift a
  let z := A.lift y
  let d := graphSecant A a y u
  let U (i : Fin 3) := star (fderiv ℝ A.lift y (b i))
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hne)
  have hc : y-a = -(r:ℂ) • u := by
    rw [neg_smul, Complex.coe_smul, ← neg_sub a y]
    simp [u,smul_smul,hr.ne']
  have he : z-w = -(r:ℂ) • d := graphSecant_diff A ha hy hden hc
  have hg : gram w z = r^2 * gram w d := by
    conv_lhs => rw [show z = w + (-(r:ℂ)) • d by rw [← he]; abel, gram_affine_line]
    simp [abs_of_pos hr]
  have hD : 0 < gram w d := graphSecant_gram_pos A a y hu
  have hs : star z-star w = (r:ℂ) • (-star d) := by
    rw [← star_sub, he]
    ext j
    simp
  have hN : profileNumerator A.pivot w z ((r:ℂ) • (-star d)) U =
      (r:ℂ) * profileNumerator A.pivot w z (-star d) U := by
    change numerator _ (affineNumerator _ _ ((r:ℂ) • (-star d))) _ = _
    rw [map_smul, map_smul]
    rfl
  change (-6 * residueFactor A a) * polarizedKernel A.pivot w z (star z) U =
    (r^7)⁻¹ • ((-6 * residueFactor A a) * profileNumerator A.pivot w z (-star d) U / (gram w d : ℂ)^4)
  rw [ordinaryKernel_cancel _ _ _ (hg ▸ (mul_pos (sq_pos_of_pos hr) hD).ne')]
  change _ * (profileNumerator A.pivot w z (star z-star w) U / _) = _
  rw [hs,hN,hg,Complex.real_smul]
  push_cast
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have hD' := Complex.ofReal_ne_zero.mpr hD.ne'
  field_simp

private abbrev Params := V × (V × V)

@[local fun_prop] private theorem star_smooth {n : ℕ} {f : Params → ℂ} {p : Params}
    (hf : ContDiffAt ℝ n f p) : ContDiffAt ℝ n (fun q => star (f q)) p :=
  Complex.conjCLE.contDiff.contDiffAt.comp p hf

private theorem quotient_smooth {n : ℕ} {f g : Params → ℂ} {p : Params}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) (hne : g p ≠ 0) :
    ContDiffAt ℝ n (fun q => f q / g q) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.fun_inv hne)

theorem graphProfile_smoothAt (A : ProjectiveChart) (b : Fin 3 → V) {x u : V}
    (hx : x ∈ A.target) (hu : u ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (graphProfile A b) (x,x,u) := by
  let p := (x,x,u)
  let w (q : Params) := A.lift q.2.1
  let z (q : Params) := A.lift q.1
  let d (q : Params) := graphSecant A q.2.1 q.1 q.2.2
  let U (q : Params) (i : Fin 3) := star (fderiv ℝ A.lift q.1 (b i))
  have ha : ContDiffAt ℝ n (fun q : Params => q.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hw : ContDiffAt ℝ n w p := (lift_smoothAt A hx n).comp p ha
  have hz : ContDiffAt ℝ n z p := (lift_smoothAt A hx n).comp p contDiffAt_fst
  have hd : ContDiffAt ℝ n d p := graphSecant_smoothAt A hx hx (secantDen_self_ne A hx) n
  have hU (i) : ContDiffAt ℝ n (fun q => U q i) p :=
    (KoppelmanDbar.conjugation 6).contDiff.contDiffAt.comp p
      ((((lift_smoothAt A hx (n+1)).fderiv_right (m := n) (by simp)).comp p contDiffAt_fst).clm_apply contDiffAt_const)
  have hc {f : Params → Homogeneous} (hf : ContDiffAt ℝ n f p) (i : Fin 6) :
      ContDiffAt ℝ n (fun q => f q i) p := (contDiffAt_pi.mp hf) i
  let α (q : Params) (t : Homogeneous) := Hefer.Projective.alpha (w q) t
  have hal {t : Params → Homogeneous} (ht : ContDiffAt ℝ n t p) :
      ContDiffAt ℝ n (fun q => α q (t q)) p := by
    simp only [α, Hefer.Projective.alpha_apply]
    apply quotient_smooth _ _ (OMA.HolomorphicSurface.projPt_den_ne_zero (A.hol.2.2 x hx).1)
      <;> fun_prop (disch := first | exact hc hw _ | exact hc ht _)
  have hr (j : Fin 5) : ContDiffAt ℝ n (fun q =>
      affineRow A.pivot (Hefer.Projective.weightedHefer (w q) (z q)) j) p := by
    simp only [affineRow, Hefer.Projective.weightedHefer, _root_.smul_apply, smul_eq_mul,
      Hefer.Projective.heferOne_apply, Hefer.numerator, Pi.smul_apply]
    have haz := hal hz
    have haj := hal (t := fun _ => Pi.single (A.pivot.succAbove j) 1) contDiffAt_const
    dsimp only [α] at haz haj
    fun_prop (disch := first | exact hc hw _ | exact hc hz _ | exact haz | exact haj)
  have hn {t : Params → Homogeneous} (ht : ContDiffAt ℝ n t p) (j : Fin 5) :
      ContDiffAt ℝ n (fun q => affineNumerator A.pivot (w q) (t q) j) p := by
    simp only [affineNumerator_apply, lerayNumerator, dot, Pi.star_apply]
    fun_prop (disch := first | exact hc hw _ | exact hc ht _)
  let M (q : Params) : Matrix (Fin 5) (Fin 5) ℂ :=
    Fin.cons (affineRow A.pivot (Hefer.Projective.weightedHefer (w q) (z q)))
      (Fin.cons (affineNumerator A.pivot (w q) (-star (d q)))
        (fun i => affineNumerator A.pivot (w q) (U q i)))
  have hM (i j : Fin 5) : ContDiffAt ℝ n (fun q => M q i j) p := by
    induction i using Fin.cases with
    | zero => exact hr _
    | succ i =>
      induction i using Fin.cases with
      | zero => exact hn ((KoppelmanDbar.conjugation 6).contDiff.contDiffAt.comp p hd).neg _
      | succ i => exact hn (hU i) _
  have hnum : ContDiffAt ℝ n (fun q => determinant (M q)) p := by
    change ContDiffAt ℝ n (fun q => Matrix.det (M q)) p
    simp_rw [Matrix.det_apply']
    fun_prop (disch := first | exact hM _ _)
  have hres : ContDiffAt ℝ n (fun q : Params => -6 * residueFactor A q.2.1) p := by
    unfold residueFactor
    apply ContDiffAt.mul contDiffAt_const
    exact quotient_smooth contDiffAt_const (contDiffAt_const.mul ((hc hw _).pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (solvedValue_ne A hx)))
  have hG : ContDiffAt ℝ n (fun q => (gram (w q) (d q) : ℂ)) p := by
    simp_rw [gram_complex]
    fun_prop (disch := first | exact hc hw _ | exact hc hd _)
  exact quotient_smooth (hres.mul hnum) (hG.pow 4)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (graphSecant_gram_pos A x x hu).ne'))

end
end OMA.FermatFourfold.Pham.KoppelmanOff
