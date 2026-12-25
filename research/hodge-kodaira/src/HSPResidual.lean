import HSPRaw

/-! Evaluation of the weak divergence residual on smooth sections. -/
noncomputable section
namespace OMA.HodgeKodaira.Pairing
open OMA.S_wp_hodge_conjecture OMA.FS OMA.FS.Projector OMA.HodgeLefschetz
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
variable {n d : ℕ} {Y : Set (HSpace n)} {L B : HolLine Y d} {p : Finset (Patch L)}

open LocalEnergy
variable {P : WeightedCover p} {i : ↥p} (c : Coefficients P i)
    (F : Frames L B) (M : HermMetric B) (s r : SmoothSec B)

open Complex (I)
variable {φ b : HChartSpace d → ℝ}

theorem weak_test (hb : ContDiff ℝ ∞ b) (j : Fin d) :
    -weakDz b j (c.raised F M (dbL2 P F M r) j) =
      ∫ x in tsupport c.χ, grad b j x * row c F r j x := by
  have di (v : HChartSpace d) :
      IntegrableOn (fun x => (fderiv ℝ b x v : ℂ) * row c F r j x) (tsupport c.χ) := by
    have h : Continuous (fun x => (fderiv ℝ b x v : ℂ)) :=
      Complex.continuous_ofReal.comp ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (h.continuousOn.mul (row_continuous c F r j)).integrableOn_compact c.compactχ
  have e (x v : HChartSpace d) : fderiv ℝ (fun y => (b y : ℂ)) x v = (fderiv ℝ b x v : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ b) x v = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp x (hb.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  rw [weakDz,weakDir,weakDir,row_test,row_test,mul_neg,sub_neg_eq_add,neg_add,neg_neg,
    ← sub_eq_add_neg,← integral_const_mul,
    ← integral_sub (di (axis j)) ((di (I • axis j)).const_mul I)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [grad,dz,e]
  ring

def divTerm (φ b : HChartSpace d → ℝ) (x : HChartSpace d) (j : Fin d) :=
  (grad b j x + (b x : ℂ) * grad φ j x) * row c F r j x

theorem divTerm_int (sm : ∀ k : ℕ, ContDiff ℝ k φ) (hb : ContDiff ℝ ∞ b) (j : Fin d) :
    IntegrableOn (fun x => divTerm c F r φ b x j) (tsupport c.χ) := by
  have h : ∀ k : ℕ, ContDiff ℝ k b := fun _ => hb.of_le (WithTop.coe_le_coe.mpr le_top)
  have cl := ((smooth_grad h j 0).continuous.add
    ((Complex.continuous_ofReal.comp hb.continuous).mul (smooth_grad sm j 0).continuous))
  exact (cl.continuousOn.mul (row_continuous c F r j)).integrableOn_compact c.compactχ

theorem divTerm_test (sm : ∀ k : ℕ, ContDiff ℝ k φ) (hb : ContDiff ℝ ∞ b) (j : Fin d) :
    -weakDz b j (c.raised F M (dbL2 P F M r) j) +
      (∫ x, b x • (grad φ j x * c.raised F M (dbL2 P F M r) j x)) =
        ∫ x in tsupport c.χ, divTerm c F r φ b x j := by
  have h : ∀ k : ℕ, ContDiff ℝ k b := fun _ => hb.of_le (WithTop.coe_le_coe.mpr le_top)
  have c₁ := (smooth_grad h j 0).continuous
  have c₂ := (Complex.continuous_ofReal.comp hb.continuous).mul (smooth_grad sm j 0).continuous
  have hi : IntegrableOn (fun x => grad b j x * row c F r j x) (tsupport c.χ) := (c₁.continuousOn.mul (row_continuous c F r j)).integrableOn_compact (μ := volume) c.compactχ.isCompact
  have hj : IntegrableOn (fun x => (b x : ℂ) * grad φ j x * row c F r j x) (tsupport c.χ) := (c₂.continuousOn.mul (row_continuous c F r j)).integrableOn_compact (μ := volume) c.compactχ.isCompact
  rw [weak_test c F M r hb,show (fun x => divTerm c F r φ b x j) =
    (fun x => grad b j x * row c F r j x + (b x : ℂ) * grad φ j x * row c F r j x)
    from funext fun x => add_mul _ _ _,integral_add hi hj]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport c.χ)
    (f := fun x => b x • (grad φ j x * c.raised F M (dbL2 P F M r) j x)) (by
      intro x hx
      have hz (l) : c.V j l x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (c.V j l) from
          fun hx' => hx (c.Vsub j l hx'))).eq_of_nhds
      simp [Coefficients.raised,hz])]
  apply integral_congr_ae
  filter_upwards [row_eq c F M r j] with x hx
  simp only [hx,Complex.real_smul,mul_assoc]

theorem residual_test (sm : ∀ k : ℕ, ContDiff ℝ k φ) (hb : ContDiff ℝ ∞ b) :
    c.residual F M φ b (embedL2 P F M s,dbL2 P F M r) =
    ∫ x in tsupport c.χ, (b x : ℂ) * forcing c F s r x - ∑ j, divTerm c F r φ b x j := by
  have hi : IntegrableOn (fun x => (b x : ℂ) * forcing c F s r x) (tsupport c.χ) := ((Complex.continuous_ofReal.comp hb.continuous).continuousOn.mul
    (forcing_continuous c F s r)).integrableOn_compact (μ := volume) c.compactχ.isCompact
  have hj (j : Fin d) (_ : j ∈ Finset.univ) := divTerm_int c F r sm hb j
  rw [integral_sub hi (integrable_finsetSum _ hj),integral_finsetSum _ hj]
  simp only [Coefficients.residual,forcing_test,divTerm_test c F M r sm hb]

end OMA.HodgeKodaira.Pairing
