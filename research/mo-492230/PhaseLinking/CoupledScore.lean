import PhaseLinking.OverlapQuantileDef

/-! Pathwise ordering of the triangle score under common scalar inputs. -/

namespace PhaseLinking

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

@[fun_prop] theorem measurable_angleScore : Measurable angleScore := by
  unfold angleScore
  fun_prop

@[fun_prop] theorem measurable_coupledScore (k : ℕ) : Measurable (coupledScore k) := by
  unfold coupledScore shiftedScore overlapShift overlapQuantile
  fun_prop

theorem abs_angleScore_le (w : ℂ) : |angleScore w| ≤ 3 := by
  rw [angleScore, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  nlinarith [Real.abs_cos_le_one (w.arg/3)]

theorem abs_coupledScore_le (k : ℕ) (p : ℝ × ℂ × ℂ) : |coupledScore k p| ≤ 3 :=
  abs_angleScore_le _

private theorem normalized_abscissa_strictMono {y : ℝ} (hy : y ≠ 0) :
    StrictMono (fun x : ℝ => x / Real.sqrt (x^2 + y^2)) := by
  apply strictMono_of_deriv_pos
  intro x
  have hq : 0 < x^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  have hs := Real.sqrt_pos.mpr hq
  have hd : HasDerivAt (fun t : ℝ => t^2+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (y^2)
  have h := (hasDerivAt_id x).div (hd.sqrt hq.ne') hs.ne'
  change 0 < deriv (id / fun t : ℝ => Real.sqrt (t^2+y^2)) x
  rw [h.deriv]
  apply div_pos _ (sq_pos_of_pos hs)
  change 0 < 1 * Real.sqrt (x^2+y^2) - x*(2*x/(2*Real.sqrt (x^2+y^2)))
  field_simp
  nlinarith [Real.sq_sqrt hq.le, sq_pos_of_ne_zero hy]

private theorem abs_arg_shift_strictAnti (w : ℂ) (hw : w.im ≠ 0) :
    StrictAnti (fun t : ℝ => |(w+(t:ℂ)).arg|) := by
  intro a b hab
  have he (t : ℝ) : Real.cos |(w+(t:ℂ)).arg| =
      (w.re+t) / Real.sqrt ((w.re+t)^2+w.im^2) := by
    have hz : w+(t:ℂ) ≠ 0 := fun h => hw (by simpa using congrArg Complex.im h)
    rw [Real.cos_abs, Complex.cos_arg hz, Complex.norm_def]
    simp [Complex.normSq_apply, pow_two]
  have hb (t : ℝ) : |(w+(t:ℂ)).arg| ∈ Icc 0 Real.pi :=
    ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
  apply (Real.strictAntiOn_cos.lt_iff_gt (hb a) (hb b)).mp
  rw [he, he]
  exact normalized_abscissa_strictMono hw (add_lt_add_right hab _)

/-- For a nonreal point, shifting to the right strictly increases the triangle score. -/
theorem angleScore_shift_strictMono (w : ℂ) (hw : w.im ≠ 0) :
    StrictMono (fun t : ℝ => angleScore (w+(t:ℂ))) := by
  intro a b hab
  have ha (z : ℂ) : angleScore z = 3 * Real.cos (|z.arg|/3) := by
    rw [angleScore, ← Real.cos_abs (z.arg/3)]
    simp [abs_div]
  have hb (z : ℂ) : |z.arg|/3 ∈ Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Complex.abs_arg_le_pi z, Real.pi_pos]⟩
  change angleScore (w+(a:ℂ)) < angleScore (w+(b:ℂ))
  rw [ha, ha]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.strictAntiOn_cos (hb _) (hb _)
  linarith [abs_arg_shift_strictAnti w hw hab]

theorem overlapQuantile_strictAnti {u : ℝ} (hu : u ∈ Ioo 0 1) :
    StrictAnti (fun k => overlapQuantile k u) := by
  intro a b hab
  have hinv : ((b:ℝ)+1)⁻¹ < ((a:ℝ)+1)⁻¹ := by
    apply inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
    exact_mod_cast Nat.add_lt_add_right hab 1
  have hr := Real.rpow_lt_rpow_of_exponent_gt hu.1 hu.2 hinv
  apply Real.sqrt_lt_sqrt (sub_nonneg.mpr (Real.rpow_lt_one hu.1.le hu.2 (by positivity)).le)
  linarith

private theorem overlapShift_strictMono : StrictMonoOn overlapShift (Ioo 0 1) := by
  intro a ha b hb hab
  have hden (r : ℝ) (hr : r ∈ Ioo 0 1) : 0 < 1-r^2 := by
    nlinarith [hr.1, hr.2, mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
  have h : Real.sqrt (1-b^2) < Real.sqrt (1-a^2) :=
    Real.sqrt_lt_sqrt (hden b hb).le (sub_lt_sub_left ((sq_lt_sq₀ ha.1.le hb.1.le).mpr hab) 1)
  unfold overlapShift
  apply (div_lt_div_iff₀ (Real.sqrt_pos.mpr (hden a ha)) (Real.sqrt_pos.mpr (hden b hb))).mpr
  exact (mul_lt_mul_of_pos_right hab (Real.sqrt_pos.mpr (hden b hb))).trans (mul_lt_mul_of_pos_left h hb.1)

theorem coupledScore_strictAnti (p : ℝ × ℂ × ℂ) (hu : p.1 ∈ Ioo 0 1)
    (hw : (p.2.2/p.2.1).im ≠ 0) : StrictAnti (fun k => coupledScore k p) := by
  intro a b hab
  apply angleScore_shift_strictMono _ hw
  exact overlapShift_strictMono (overlapQuantile_mem_Ioo _ hu) (overlapQuantile_mem_Ioo _ hu)
    (overlapQuantile_strictAnti hu hab)

theorem coupledScore_lt_three (k : ℕ) (p : ℝ × ℂ × ℂ) (hw : (p.2.2/p.2.1).im ≠ 0) :
    coupledScore k p < 3 := by
  let t := overlapShift (overlapQuantile k p.1)
  have h := angleScore_shift_strictMono _ hw (show t < t+1 by linarith)
  exact h.trans_le ((le_abs_self _).trans (abs_angleScore_le _))

theorem overlapQuantile_tendsto {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Tendsto (fun k => overlapQuantile k u) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpow := (Real.continuousAt_const_rpow hu.1.ne').tendsto.comp hinv
  simpa [overlapQuantile, Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub hpow).sqrt

theorem coupledScore_tendsto (p : ℝ × ℂ × ℂ) (hu : p.1 ∈ Ioo 0 1)
    (hw : (p.2.2/p.2.1).im ≠ 0) :
    Tendsto (fun k => coupledScore k p) atTop (𝓝 (angleScore (p.2.2/p.2.1))) := by
  let w := p.2.2/p.2.1
  have hr := overlapQuantile_tendsto hu
  have hs : ContinuousAt overlapShift 0 := by unfold overlapShift; fun_prop (disch := norm_num)
  have hz : Tendsto (fun k => overlapShift (overlapQuantile k p.1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show overlapShift 0 = 0 by simp [overlapShift]] using hs.tendsto.comp hr
  have ha : ContinuousAt angleScore w := by
    have hc := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (.inr hw))
    unfold angleScore
    fun_prop
  have hwlim : Tendsto (fun k => w + (overlapShift (overlapQuantile k p.1) : ℂ)) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).add (Complex.continuous_ofReal.continuousAt.tendsto.comp hz)
  exact ha.tendsto.comp hwlim

end
end PhaseLinking
