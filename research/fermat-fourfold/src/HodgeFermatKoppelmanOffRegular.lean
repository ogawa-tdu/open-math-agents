import HodgeFermatKoppelmanSingularity
import HodgeFermatKoppelmanProjective

/-! Smoothness of the determinant coefficient in both projective chart
variables on the complement of the diagonal. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Filter Martinelli ResidueCharts
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

@[local fun_prop] private theorem complexStar_order {n : WithTop ℕ∞} {f : V × V → ℂ} {p : V × V}
    (hf : ContDiffAt ℝ n f p) : ContDiffAt ℝ n (fun q => star (f q)) p :=
  Complex.conjCLE.contDiff.contDiffAt.comp p hf

private theorem complexQuotient {n : WithTop ℕ∞} {f g : V × V → ℂ} {p : V × V}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) (hn : g p ≠ 0) :
    ContDiffAt ℝ n (fun q => f q / g q) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.fun_inv hn)

theorem of_finiteFrameEvaluations {n : WithTop ℕ∞} {D E₀ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {F : D → (E₀ [⋀^Fin 3]→L[ℝ] ℂ)} {p : D}
    (h : ∀ v : Fin 3 → E₀, ContDiffAt ℝ n (fun q => F q v) p) : ContDiffAt ℝ n F p := by
  let b := Module.finBasis ℝ E₀
  let E := (Fin 3 → Fin (Module.finrank ℝ E₀)) → ℂ
  let e : (E₀ [⋀^Fin 3]→L[ℝ] ℂ) →ₗ[ℝ] E := LinearMap.pi fun t =>
    (ContinuousAlternatingMap.apply ℝ E₀ ℂ (fun j => b (t j))).toLinearMap
  have hinj : Function.Injective e := by
    intro f g hfg
    have he : f.toAlternatingMap = g.toAlternatingMap :=
      b.ext_alternating fun t _ => congrFun hfg t
    ext v
    exact congrArg (fun f => (f : E₀ [⋀^Fin 3]→ₗ[ℝ] ℂ) v) he
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let R : E →L[ℝ] (E₀ [⋀^Fin 3]→L[ℝ] ℂ) := r.toContinuousLinearMap
  have he : ContDiffAt ℝ n (fun q => e (F q)) p := contDiffAt_pi.mpr fun t => h _
  have hF : (fun q => R (e (F q))) = F := funext fun q =>
    DFunLike.congr_fun hr (F q)
  rw [← hF]
  exact R.contDiff.contDiffAt.comp p he

theorem of_frameEvaluations_order {n : WithTop ℕ∞} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D → (V [⋀^Fin 3]→L[ℝ] ℂ)} {p : D}
    (h : ∀ v : Fin 3 → V, ContDiffAt ℝ n (fun q => F q v) p) : ContDiffAt ℝ n F p :=
  of_finiteFrameEvaluations h

theorem of_frameEvaluations {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D → (V [⋀^Fin 3]→L[ℝ] ℂ)} {p : D}
    (h : ∀ v : Fin 3 → V, ContDiffAt ℝ 1 (fun q => F q v) p) : ContDiffAt ℝ 1 F p :=
  of_frameEvaluations_order h

def chartNumerator (A B : ProjectiveChart) (v : Fin 3 → V) (p : V × V) : ℂ :=
  let w := A.lift p.1
  let z := B.lift p.2
  let u (i : Fin 3) := star (fderiv ℝ B.lift p.2 (v i))
  (-6 * KoppelmanLeray.residueFactor A p.1) *
    determinant (Fin.cons (affineRow A.pivot (Hefer.Projective.weightedHefer w z))
      (Fin.cons (affineNumerator A.pivot w (star z - star w))
        (fun i => affineNumerator A.pivot w (u i))))

theorem chartNumerator_CN (A B : ProjectiveChart) (n : ℕ) {p : V × V}
    (ha : p.1 ∈ A.target) (hy : p.2 ∈ B.target)
    (v : Fin 3 → V) :
    ContDiffAt ℝ n (chartNumerator A B v) p := by
  let w (q : V × V) := A.lift q.1
  let z (q : V × V) := B.lift q.2
  let u (q : V × V) (i : Fin 3) := star (fderiv ℝ B.lift q.2 (v i))
  have hw : ContDiffAt ℝ n w p := (lift_smoothAt A ha n).comp p contDiffAt_fst
  have hz : ContDiffAt ℝ n z p := (lift_smoothAt B hy n).comp p contDiffAt_snd
  have hu (i) : ContDiffAt ℝ n (fun q => u q i) p :=
    (KoppelmanDbar.conjugation 6).contDiff.contDiffAt.comp p
      ((((lift_smoothAt B hy (n+1)).fderiv_right (m := n) (by norm_cast)).comp p contDiffAt_snd).clm_apply contDiffAt_const)
  have hc {f : V × V → Homogeneous} (hf : ContDiffAt ℝ n f p) (i : Fin 6) :
      ContDiffAt ℝ n (fun q => f q i) p := (contDiffAt_pi.mp hf) i
  let hs := fun (q : V × V) => ∑ i, w q i * star (w q i)
  have hsp : hs p ≠ 0 := OMA.HolomorphicSurface.projPt_den_ne_zero (A.hol.2.2 p.1 ha).1
  let α (q : V × V) (t : Homogeneous) := Hefer.Projective.alpha (w q) t
  have hal {t : V × V → Homogeneous} (ht : ContDiffAt ℝ n t p) :
      ContDiffAt ℝ n (fun q => α q (t q)) p := by
    simp only [α, Hefer.Projective.alpha_apply]
    apply complexQuotient _ _ hsp <;> fun_prop (disch := first | exact hc hw _ | exact hc ht _)
  have hr1 (j : Fin 5) : ContDiffAt ℝ n (fun q =>
      affineRow A.pivot (Hefer.Projective.weightedHefer (w q) (z q)) j) p := by
    simp only [affineRow, Hefer.Projective.weightedHefer, _root_.smul_apply, smul_eq_mul,
      Hefer.Projective.heferOne_apply, Hefer.numerator, Pi.smul_apply]
    have haz := hal hz
    have haj := hal (t := fun _ => Pi.single (A.pivot.succAbove j) 1) contDiffAt_const
    dsimp only [α] at haz haj
    fun_prop (disch := first | exact hc hw _ | exact hc hz _ | exact haz | exact haj)
  have hn {t : V × V → Homogeneous} (ht : ContDiffAt ℝ n t p) (j : Fin 5) :
      ContDiffAt ℝ n (fun q => affineNumerator A.pivot (w q) (t q) j) p := by
    simp only [affineNumerator_apply, lerayNumerator, dot, Pi.star_apply]
    fun_prop (disch := first | exact hc hw _ | exact hc ht _)
  let M (q : V × V) : Matrix (Fin 5) (Fin 5) ℂ := Fin.cons (affineRow A.pivot (Hefer.Projective.weightedHefer (w q) (z q)))
    (Fin.cons (affineNumerator A.pivot (w q) (star (z q) - star (w q)))
      (fun i => affineNumerator A.pivot (w q) (u q i)))
  have hM (i j : Fin 5) : ContDiffAt ℝ n (fun q => M q i j) p := by
    induction i using Fin.cases with
    | zero => exact hr1 _
    | succ i =>
      induction i using Fin.cases with
      | zero => exact hn (((KoppelmanDbar.conjugation 6).contDiff.contDiffAt.comp p hz).sub
          ((KoppelmanDbar.conjugation 6).contDiff.contDiffAt.comp p hw)) _
      | succ i => exact hn (hu i) _
  have hd : ContDiffAt ℝ n (fun q => determinant (M q)) p := by
    change ContDiffAt ℝ n (fun q => Matrix.det (M q)) p
    simp_rw [Matrix.det_apply']
    fun_prop (disch := first | exact hM _ _)
  have hsolved := hc hw (A.pivot.succAbove A.solved)
  have hsource : ContDiffAt ℝ n (fun q : V × V => -6 * KoppelmanLeray.residueFactor A q.1) p := by
    unfold KoppelmanLeray.residueFactor
    apply ContDiffAt.mul contDiffAt_const
    exact complexQuotient contDiffAt_const (contDiffAt_const.mul (hsolved.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (KoppelmanLeray.solvedValue_ne A ha)))
  exact hsource.mul hd

theorem chartNumerator_smooth (A B : ProjectiveChart) {p : V × V}
    (ha : p.1 ∈ A.target) (hy : p.2 ∈ B.target) (v : Fin 3 → V) :
    ContDiffAt ℝ 1 (chartNumerator A B v) p :=
  chartNumerator_CN A B 1 ha hy v

theorem lerayChartForm_quotient (A B : ProjectiveChart) (x y : V) (v : Fin 3 → V) :
    lerayChartForm A B x y v =
      chartNumerator A B v (x,y) / (KoppelmanGram.gram (A.lift x) (B.lift y) : ℂ)^4 := by
  let w := A.lift x
  let z := B.lift y
  let u (i : Fin 3) := star (fderiv ℝ B.lift y (v i))
  change (-6 * KoppelmanLeray.residueFactor A x) * polarizedKernel A.pivot w z (star z) u = _
  by_cases h : KoppelmanGram.gram w z = 0
  · have hb : lerayRow A.pivot w z (star z) = 0 := by
      ext j
      simp [lerayRow,polarizedGram_star,h]
    change _ * (numerator _ (lerayRow A.pivot w z (star z)) _) = _ / (KoppelmanGram.gram w z : ℂ)^4
    simp [hb,h]
  · rw [ordinaryKernel_cancel _ _ _ h]
    unfold chartNumerator
    ring

private theorem kernelEvaluations (A B : ProjectiveChart) (n : ℕ) {p : V × V}
    (ha : p.1 ∈ A.target) (hy : p.2 ∈ B.target) (hne : A.point p.1 ≠ B.point p.2)
    (v : Fin 3 → V) :
    ContDiffAt ℝ n (fun q : V × V => lerayChartForm A B q.1 q.2 v) p := by
  have hGram := (KoppelmanGram.gram_pos (A.hol.2.2 p.1 ha).1 (B.hol.2.2 p.2 hy).1 hne).ne'
  have hw := (lift_smoothAt A ha n).comp p contDiffAt_fst
  have hz := (lift_smoothAt B hy n).comp p contDiffAt_snd
  have hGs : ContDiffAt ℝ n (fun q : V × V => (KoppelmanGram.gram (A.lift q.1) (B.lift q.2) : ℂ)) p := by
    simp_rw [KoppelmanGram.gram_complex]
    fun_prop (disch := first | exact (contDiffAt_pi.mp hw) _ | exact (contDiffAt_pi.mp hz) _)
  simp_rw [lerayChartForm_quotient]
  exact complexQuotient (chartNumerator_CN A B n ha hy v) (hGs.pow 4)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hGram))

theorem lerayChartForm_joint_CN (A B : ProjectiveChart) (n : ℕ) {a y : V}
    (ha : a ∈ A.target) (hy : y ∈ B.target) (hne : A.point a ≠ B.point y) :
    ContDiffAt ℝ n (fun q : V × V => lerayChartForm A B q.1 q.2) (a,y) :=
  of_frameEvaluations_order (kernelEvaluations A B n ha hy hne)

theorem lerayChartForm_jointSmooth (A B : ProjectiveChart) {a y : V}
    (ha : a ∈ A.target) (hy : y ∈ B.target) (hne : A.point a ≠ B.point y) :
    ContDiffAt ℝ 1 (fun q : V × V => lerayChartForm A B q.1 q.2) (a,y) :=
  lerayChartForm_joint_CN A B 1 ha hy hne

end
end OMA.FermatFourfold.Pham.KoppelmanOff
