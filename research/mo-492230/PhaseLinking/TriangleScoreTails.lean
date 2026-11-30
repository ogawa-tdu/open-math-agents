import PhaseLinking.TriangleScoreLaw
import PhaseLinking.CoupledScore
import PhaseLinking.RatioAngle

/-! Stochastic ordering and the limiting survival probabilities of the optimized triangle. -/

namespace PhaseLinking

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

/-- Probability of reaching an arbitrary threshold for the observed three-channel score. -/
def triangleScoreTail (m : ℕ) (s : ℝ) : ℝ :=
  (noiseLaw 3 m).real {z | s ≤ optimizedScore (fun _ => 1) z}

private theorem tail_eq_coupled (k : ℕ) (s : ℝ) :
    triangleScoreTail (k+2) s = couplingLaw.real {p | s ≤ coupledScore k p} := by
  have h := congrArg (fun μ : Measure ℝ => μ (Ici s)) (gaussian_triangle_score_law k)
  rw [Measure.map_apply (measurable_optimizedScore _) measurableSet_Ici,
    Measure.map_apply (measurable_coupledScore k) measurableSet_Ici] at h
  exact congrArg ENNReal.toReal h

private theorem tail_eq_one (s : ℝ) :
    triangleScoreTail 1 s = if s ≤ 3 then 1 else 0 := by
  have he : {z : Observations 3 1 | s ≤ optimizedScore (fun _ => 1) z} =ᵐ[noiseLaw 3 1]
      {z | s ≤ (3:ℝ)} := by
    filter_upwards [gaussian_triangle_one_ae] with z hz
    exact propext (by change (_ ≤ _) ↔ (_ ≤ _); rw [hz])
  rw [triangleScoreTail, measureReal_congr he]
  split_ifs with h <;> simp [h]

/-- Increasing the positive sample size can only lower the probability of reaching any threshold. -/
theorem triangleScoreTail_antitone (s : ℝ) : Antitone (fun k => triangleScoreTail (k+1) s) := by
  apply antitone_nat_of_succ_le
  intro k
  cases k with
  | zero =>
    change triangleScoreTail (0+2) s ≤ triangleScoreTail 1 s
    rw [tail_eq_coupled, tail_eq_one]
    split_ifs with hs
    · exact measureReal_le_one
    · have hE : {p | s ≤ coupledScore 0 p} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun p hp => hs (hp.trans ((le_abs_self _).trans (abs_coupledScore_le _ _)))
      simp [hE]
  | succ k =>
    change triangleScoreTail ((k+1)+2) s ≤ triangleScoreTail (k+2) s
    rw [tail_eq_coupled, tail_eq_coupled, measureReal_def, measureReal_def]
    apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono_ae
    filter_upwards [coupling_ae_good] with p hp
    intro h
    exact le_trans h (coupledScore_strictAnti p hp.1 hp.2 (Nat.lt_succ_self k)).le

private theorem coupled_tail_limit (s : ℝ) :
    Tendsto (fun k => couplingLaw.real {p | s ≤ coupledScore k p}) atTop
      (𝓝 (couplingLaw.real {p | s ≤ angleScore (p.2.2/p.2.1)})) := by
  let E := fun k => {p | s ≤ coupledScore k p}
  let B := {p : ℝ × ℂ × ℂ | s ≤ angleScore (p.2.2/p.2.1)}
  have he (k) : MeasurableSet (E k) := measurableSet_le measurable_const (measurable_coupledScore k)
  have hb : MeasurableSet B := by apply measurableSet_le measurable_const; fun_prop
  have hlim : ∀ᵐ p ∂couplingLaw, Tendsto (fun k => (E k).indicator (1 : (ℝ × ℂ × ℂ) → ℝ) p)
      atTop (𝓝 (B.indicator (1 : (ℝ × ℂ × ℂ) → ℝ) p)) := by
    filter_upwards [coupling_ae_good] with p hp
    have h := coupledScore_tendsto p hp.1 hp.2
    by_cases hB : p ∈ B
    · have hE (k) : p ∈ E k :=
        hB.trans ((coupledScore_strictAnti p hp.1 hp.2).antitone.le_of_tendsto h k)
      simp [Set.indicator_of_mem, hB, hE]
    · have hlt : angleScore (p.2.2 / p.2.1) < s := lt_of_not_ge hB
      rw [Set.indicator_of_notMem hB]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.eventually_lt_const hlt] with k hk
      exact (Set.indicator_of_notMem (s := E k) (not_le.mpr hk) _).symm
  have h := tendsto_integral_of_dominated_convergence (μ := couplingLaw) (fun _ => 1)
    (fun k => (measurable_one.indicator (he k)).aestronglyMeasurable)
    (integrable_const (1:ℝ)) (fun k => ae_of_all _ (fun p => by
      by_cases hp : p ∈ E k <;> simp [hp])) hlim
  simpa only [integral_indicator_one (he _), integral_indicator_one hb, E, B] using h

/-- On the full range of limiting scores the survival function has an explicit arccosine form. -/
theorem triangleScoreTail_tendsto (s : ℝ) (hlo : 3/2 ≤ s) (hhi : s ≤ 3) :
    Tendsto (fun m => triangleScoreTail m s) atTop (𝓝 (3 * Real.arccos (s/3) / Real.pi)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  simp_rw [tail_eq_coupled]
  have hset : {p : ℝ × ℂ × ℂ | s ≤ angleScore (p.2.2 / p.2.1)} =
      (Set.univ : Set ℝ) ×ˢ {p : ℂ × ℂ | s ≤ angleScore (p.2/p.1)} := by ext; simp
  have h := coupled_tail_limit s
  have hratio : ((stdGaussian ℂ).prod (stdGaussian ℂ)) {p | s ≤ angleScore (p.2/p.1)} =
      ENNReal.ofReal (3 * Real.arccos (s/3) / Real.pi) := gaussian_ratio_score_tail s hlo hhi
  rw [hset, measureReal_def, Measure.prod_prod, measure_univ, one_mul,
    hratio, ENNReal.toReal_ofReal (by positivity [Real.arccos_nonneg (s/3)])] at h
  exact h

/-- Limiting probability of reaching any real threshold. -/
def limitingTriangleTail (s : ℝ) : ℝ :=
  if s ≤ 3/2 then 1 else if s ≤ 3 then 3 * Real.arccos (s/3) / Real.pi else 0

theorem triangleScoreTail_tendsto_all (s : ℝ) :
    Tendsto (fun m => triangleScoreTail m s) atTop (𝓝 (limitingTriangleTail s)) := by
  have hsmono (m : ℕ) : Antitone (triangleScoreTail m) := by
    intro a b hab
    exact measureReal_mono (fun z hz => hab.trans hz) (by finiteness)
  unfold limitingTriangleTail
  split_ifs with hs h3
  · have h := triangleScoreTail_tendsto (3/2) le_rfl (by norm_num)
    have ha : Real.arccos ((3/2:ℝ)/3) = Real.pi/3 := by
      rw [show (3/2:ℝ)/3 = Real.cos (Real.pi/3) by rw [Real.cos_pi_div_three]; norm_num]
      apply Real.arccos_cos <;> linarith [Real.pi_pos]
    rw [ha, show 3 * (Real.pi/3) / Real.pi = 1 by field_simp] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun m => hsmono m hs) (fun _ => measureReal_le_one)
  · exact triangleScoreTail_tendsto s (le_of_lt (lt_of_not_ge hs)) h3
  · have h := triangleScoreTail_tendsto 3 (by norm_num) le_rfl
    norm_num at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => measureReal_nonneg) (fun m => hsmono m (le_of_lt (lt_of_not_ge h3)))

/-- Inverting the limiting tail gives the threshold for any prescribed null exceedance level. -/
theorem triangleScoreTail_tendsto_level {a : ℝ} (ha : a ∈ Icc 0 1) :
    Tendsto (fun m => triangleScoreTail m (3 * Real.cos (Real.pi * a / 3))) atTop (𝓝 a) := by
  let t := Real.pi * a / 3
  have ht : 0 ≤ t := by dsimp [t]; exact div_nonneg (mul_nonneg Real.pi_pos.le ha.1) (by norm_num)
  have ht' : t ≤ Real.pi/3 := by dsimp [t]; linarith [mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le]
  have htπ : t ≤ Real.pi := by linarith [Real.pi_pos]
  have hc := Real.strictAntiOn_cos.antitoneOn (show t ∈ Icc 0 Real.pi from ⟨ht, htπ⟩)
    (show Real.pi/3 ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) ht'
  rw [Real.cos_pi_div_three] at hc
  have h := triangleScoreTail_tendsto (3 * Real.cos t) (by linarith) (by linarith [Real.cos_le_one t])
  rw [show 3 * Real.cos t / 3 = Real.cos t by ring, Real.arccos_cos ht htπ] at h
  have hval : 3 * t / Real.pi = a := by dsimp [t]; field_simp
  rwa [hval] at h

end
end PhaseLinking
