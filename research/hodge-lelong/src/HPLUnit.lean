import HPLMassBase

/-! Twice integrating by parts in each real coordinate reduces the
contribution of a holomorphic unit to the harmonicity of its log norm.
All assumptions on the coefficient are local to the test support. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff

variable {f g : ℂ → ℂ}

private theorem product_int (hc : HasCompactSupport f)
    (hf : Continuous f) (hg : ∀ x ∈ tsupport f, ContinuousAt g x) :
    Integrable (fun x => g x * f x) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_left
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hg x hx).mul hf.continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

private theorem dir_cont {x : ℂ} (h : ContDiffAt ℝ 2 g x) (v : ℂ) :
    ContDiffAt ℝ 1 (fun y => fderiv ℝ g y v) x :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem second_cont {x : ℂ} (h : ContDiffAt ℝ 2 g x) (v : ℂ) :
    ContinuousAt (second g v) x :=
  (((dir_cont h v).fderiv_right (m := 0) (by norm_num)).clm_apply
    contDiffAt_const).continuousAt

theorem lap_cont (hf : ContDiff ℝ ∞ f) : Continuous (lap f) := by
  have h : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact continuous_iff_continuousAt.mpr fun _ =>
    (second_cont h.contDiffAt 1).add (second_cont h.contDiffAt I)

theorem lap_compact (hc : HasCompactSupport f) : HasCompactSupport (lap f) :=
  ((hc.fderiv_apply ℝ 1).fderiv_apply ℝ 1).add ((hc.fderiv_apply ℝ I).fderiv_apply ℝ I)

theorem lap_support (f : ℂ → ℂ) : tsupport (lap f) ⊆ tsupport f := by
  have h (v : ℂ) : tsupport (second f v) ⊆ tsupport f :=
    (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)
  exact (tsupport_add _ _).trans (union_subset (h 1) (h I))

theorem mul_lap_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ z ∈ tsupport f, ContinuousAt g z) :
    Integrable (fun z : ℂ => g z * lap f z) :=
  product_int (lap_compact hc) (lap_cont hf) fun z hz => hg z (lap_support f hz)

private theorem parts_coordinate (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 2 g z) (v : ℂ) :
    Integrable (fun x => g x * second f v x) ∧
    Integrable (fun x => second g v x * f x) ∧
    (∫ x, g x * second f v x) = ∫ x, second g v x * f x := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let D := fun h : ℂ → ℂ => fun x => fderiv ℝ h x v
  have dc : HasCompactSupport (D f) := hc.fderiv_apply ℝ v
  have dsub : tsupport (D f) ⊆ tsupport f := tsupport_fderiv_apply_subset ℝ v
  have d₂sub : tsupport (second f v) ⊆ tsupport f :=
    (tsupport_fderiv_apply_subset ℝ v).trans dsub
  have cd : Continuous (D f) :=
    continuous_iff_continuousAt.mpr fun _ => (dir_cont hf₂.contDiffAt v).continuousAt
  have c₂ : Continuous (second f v) :=
    continuous_iff_continuousAt.mpr fun _ => second_cont hf₂.contDiffAt v
  have i₀ : Integrable (fun x => g x * second f v x) :=
    product_int (dc.fderiv_apply ℝ v) c₂ fun x hx => (hg x (d₂sub hx)).continuousAt
  have i₁ : Integrable (fun x => D g x * D f x) :=
    product_int dc cd fun x hx => (dir_cont (hg x (dsub hx)) v).continuousAt
  have i₂ : Integrable (fun x => second g v x * f x) :=
    product_int hc hf.continuous fun x hx => second_cont (hg x hx) v
  have e₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := g) (g := D f) (v := v) i₁ i₀
    (product_int dc cd fun x hx => (hg x (dsub hx)).continuousAt)
    (fun x hx => (hg x (dsub hx)).differentiableAt (by norm_num))
    (fun _ _ => (dir_cont hf₂.contDiffAt v).differentiableAt (by simp))
  have e₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := D g) (g := f) (v := v) i₂ i₁
    (product_int hc hf.continuous fun x hx => (dir_cont (hg x hx) v).continuousAt)
    (fun x hx => (dir_cont (hg x hx) v).differentiableAt (by simp))
    (fun x _ => hf.differentiable (by simp) x)
  exact ⟨i₀,i₂,e₁.trans ((congrArg Neg.neg e₂).trans (neg_neg _))⟩

theorem lap_parts (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 2 g z) :
    (∫ z : ℂ, g z * lap f z) = ∫ z : ℂ, lap g z * f z := by
  obtain ⟨ha,hb,e⟩ := parts_coordinate hf hc hg 1
  obtain ⟨ha',hb',e'⟩ := parts_coordinate hf hc hg I
  simp only [lap,mul_add,add_mul]
  rw [integral_add ha ha',integral_add hb hb',e,e']

theorem lap_eq {z : ℂ} (h : ContDiffAt ℝ 2 g z) :
    lap g z = Laplacian.laplacian g z := by
  have e (v : ℂ) : second g v z = fderiv ℝ (fderiv ℝ g) z v v := by
    have hs := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    let A := ContinuousLinearMap.apply ℝ ℂ v
    change fderiv ℝ (A ∘ fderiv ℝ g) z v = _
    rw [fderiv_comp z A.differentiableAt hs,A.fderiv]
    rfl
  rw [lap,laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply,e]

theorem unit_log (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ z ∈ tsupport f, AnalyticAt ℂ g z) (hn : ∀ z ∈ tsupport f, g z ≠ 0) :
    (∫ z : ℂ, (Real.log ‖g z‖ : ℂ) * lap f z) = 0 := by
  let G (z : ℂ) := (Real.log ‖g z‖ : ℂ)
  have h (z) (hz : z ∈ tsupport f) : HarmonicAt G z :=
    ((hg z hz).harmonicAt_log_norm (hn z hz)).comp_CLM Complex.ofRealCLM
  rw [lap_parts (g := G) hf hc (fun z hz => (h z hz).1)]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport f
  · rw [lap_eq (h z hz).1,(h z hz).2.eq_of_nhds]
    simp
  · have h0 : f z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
    simp [h0]

end OMA.HodgeLelong
