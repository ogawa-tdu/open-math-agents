import PhaseLinking.TriangleEdges

/-! A hub assignment turns each nonincident edge into a triangle closure. -/

namespace PhaseLinking

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate
noncomputable section

/-- The sum of the weights of all edges incident to a channel. -/
def weightedDegree {n : ℕ} (w : Edge n → ℝ) (h : Fin n) : ℝ :=
  ∑ e, if e.val.1 = h ∨ e.val.2 = h then w e else 0

/-- Cosine of the oriented closure phase, including the principal-angle convention at zero. -/
def triangleCosine {n m : ℕ} (z : Observations n m) (i j k : Fin n) : ℝ :=
  Real.cos ((gram z i j).arg + (gram z j k).arg + (gram z k i).arg)

def triangleMean (m : ℕ) : ℝ :=
  ∫ z, triangleCosine z 0 1 2 ∂noiseLaw 3 m

@[fun_prop] private theorem measurable_observation {n m : ℕ} (i : Fin n) (k : Fin m) :
    Measurable (fun z : Observations n m => observation z i k) := by
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (show Measurable (fun z : Observations n m => (z (i,k,0),z (i,k,1))) by fun_prop)

@[fun_prop] private theorem measurable_gram {n m : ℕ} (i j : Fin n) :
    Measurable (fun z : Observations n m => gram z i j) := by
  unfold gram
  fun_prop

@[fun_prop] theorem measurable_triangleCosine {n m : ℕ} (i j k : Fin n) :
    Measurable (fun z : Observations n m => triangleCosine z i j k) := by
  unfold triangleCosine
  exact Real.continuous_cos.measurable.comp <|
    ((Complex.measurable_arg.comp (measurable_gram i j)).add
      (Complex.measurable_arg.comp (measurable_gram j k))).add
      (Complex.measurable_arg.comp (measurable_gram k i))

private theorem score_bound {n : ℕ} (w φ : Edge n → ℝ) (θ : Fin n → ℝ) :
    |∑ e, w e * Real.cos (φ e - (θ e.val.1 - θ e.val.2))| ≤ ∑ e, |w e| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem measurable_optimizedScore {n m : ℕ} (w : Edge n → ℝ) :
    Measurable (optimizedScore (m := m) w) := by
  let F := fun (θ : Fin n → ℝ) (φ : Edge n → ℝ) =>
    ∑ e, w e * Real.cos (φ e - (θ e.val.1 - θ e.val.2))
  have hsup : LowerSemicontinuous (fun φ => ⨆ θ, F θ φ) := by
    apply lowerSemicontinuous_ciSup
    · intro φ
      refine ⟨∑ e, |w e|, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact (le_abs_self _).trans (score_bound w φ θ)
    · intro θ
      exact (show Continuous (F θ) by dsimp [F]; fun_prop).lowerSemicontinuous
  exact hsup.measurable.comp (measurable_pi_lambda _ fun e =>
    Complex.measurable_arg.comp (measurable_gram (m := m) e.val.1 e.val.2))

private theorem bounded_scores {n m : ℕ} (w : Edge n → ℝ) (z : Observations n m) :
    BddAbove (range (weightedScore w z)) := by
  refine ⟨∑ e, |w e|, ?_⟩
  rintro x ⟨θ, rfl⟩
  exact (le_abs_self _).trans (score_bound w _ θ)

theorem integrable_optimizedScore {n m : ℕ} (w : Edge n → ℝ) :
    Integrable (optimizedScore w) (noiseLaw n m) := by
  apply (integrable_const (μ := noiseLaw n m) (∑ e, |w e|)).mono'
    (measurable_optimizedScore w).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact ((abs_le.mp (score_bound w _ (0 : Fin n → ℝ))).1).trans
      (le_csSup (bounded_scores w z) (mem_range_self (0 : Fin n → ℝ)))
  · apply csSup_le (range_nonempty _)
    rintro x ⟨θ, rfl⟩
    exact (le_abs_self _).trans (score_bound w _ θ)

/-- The hub receives phase zero. All other channels use their observed edge to the hub. -/
private def hubPhases {n m : ℕ} (h : Fin n) (z : Observations n m) (i : Fin n) : ℝ :=
  if i = h then 0 else (gram z i h).arg

private theorem hub_edge_cos {n m : ℕ} (h : Fin n) (z : Observations n m) (e : Edge n) :
    Real.cos ((gram z e.val.1 e.val.2).arg -
      (hubPhases h z e.val.1 - hubPhases h z e.val.2)) =
    if e.val.1 = h ∨ e.val.2 = h then 1 else triangleCosine z e.val.1 e.val.2 h := by
  rcases e with ⟨⟨i,j⟩, hij⟩
  change Real.cos ((gram z i j).arg - (hubPhases h z i - hubPhases h z j)) =
    if i = h ∨ j = h then 1 else triangleCosine z i j h
  by_cases hi : i = h
  · subst i
    have hj : j ≠ h := ne_of_gt hij
    simp only [hubPhases, if_neg hj, true_or, if_true, zero_sub, sub_neg_eq_add]
    have ha : (((gram z h j).arg + (gram z j h).arg : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_add, gram_reverse z h j, Complex.arg_conj_coe_angle, add_neg_cancel]
    simpa only [Real.Angle.cos_coe, Real.Angle.cos_zero] using congrArg Real.Angle.cos ha
  · by_cases hj : j = h
    · subst j
      simp [hubPhases, hi]
    · simp only [hubPhases, hi, hj, or_self, if_false, triangleCosine]
      have ha : (((gram z i j).arg - ((gram z i h).arg - (gram z j h).arg) : ℝ) : Real.Angle) =
          (((gram z i j).arg + (gram z j h).arg + (gram z h i).arg : ℝ) : Real.Angle) := by
        simp only [Real.Angle.coe_add, Real.Angle.coe_sub, gram_reverse z i h,
          Complex.arg_conj_coe_angle]
        abel
      exact congrArg Real.Angle.cos ha

/-- Restricting independent Gaussian coordinates to any list of distinct channels
reproduces their original product law. -/
theorem noiseLaw_select_rows {n l m : ℕ} (r : Fin l ↪ Fin n) :
    MeasurePreserving (fun z : Observations n m => fun p : Fin l × Fin m × Fin 2 =>
      z (r p.1, p.2)) (noiseLaw n m) (noiseLaw l m) := by
  let f := fun (p : Fin l × Fin m × Fin 2) => (r p.1, p.2)
  have hf : Function.Injective f := by
    rintro ⟨i,t⟩ ⟨j,s⟩ h
    exact Prod.ext (r.injective (congrArg Prod.fst h))
      (congrArg (fun a : Fin n × Fin m × Fin 2 => a.2) h)
  have hi : iIndepFun (fun p (z : Observations n m) => z p) (noiseLaw n m) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hsel := hi.precomp hf
  refine ⟨by fun_prop, ?_⟩
  change (noiseLaw n m).map (fun z p => z (f p)) = noiseLaw l m
  rw [hsel.map_fun_eq_pi_map (fun p => (measurable_pi_apply (f p)).aemeasurable)]
  unfold noiseLaw
  congr 1
  funext p
  exact (measurePreserving_eval _ (f p)).map_eq

theorem integral_triangleCosine_eq {n m : ℕ} {i j h : Fin n}
    (hij : i ≠ j) (hjh : j ≠ h) (hih : i ≠ h) :
    ∫ z, triangleCosine z i j h ∂noiseLaw n m = triangleMean m := by
  let r : Fin 3 ↪ Fin n := ⟨![i,j,h], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have hpres := noiseLaw_select_rows (m := m) r
  unfold triangleMean
  rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable
    (measurable_triangleCosine _ _ _).aestronglyMeasurable]
  rfl

private theorem integrable_triangleCosine {n m : ℕ} (i j k : Fin n) :
    Integrable (fun z => triangleCosine z i j k) (noiseLaw n m) := by
  apply (integrable_const (μ := noiseLaw n m) (1 : ℝ)).mono'
    (measurable_triangleCosine i j k).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Each edge outside the hub contributes the same expected closure cosine.
No independence assumption between triangles is needed. -/
theorem expected_optimizedScore_ge_star {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : Fin n) {b : ℝ} (hb : b ≤ triangleMean m) :
    weightedDegree w h + b * ((∑ e, w e) - weightedDegree w h) ≤
      ∫ z, optimizedScore w z ∂noiseLaw n m := by
  let I := fun e : Edge n => e.val.1 = h ∨ e.val.2 = h
  let term := fun (e : Edge n) (z : Observations n m) =>
    if I e then w e else w e * triangleCosine z e.val.1 e.val.2 h
  have hint (e) : Integrable (term e) (noiseLaw n m) := by
    by_cases he : I e
    · simp [term, he]
    · simpa [term, he] using (integrable_triangleCosine (m := m) e.val.1 e.val.2 h).const_mul (w e)
  have hpt (z : Observations n m) : (∑ e, term e z) ≤ optimizedScore w z := by
    calc
      _ = weightedScore w z (hubPhases h z) := by
        unfold weightedScore
        apply Finset.sum_congr rfl
        intro e _
        rw [hub_edge_cos h z e]
        by_cases he : I e <;> simp_all [term,I]
      _ ≤ _ := le_csSup (bounded_scores w z) (mem_range_self _)
  calc
    _ = ∑ e, ((if I e then w e else 0) + b * (w e - (if I e then w e else 0))) := by
      simp [weightedDegree, I, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ e, ∫ z, term e z ∂noiseLaw n m := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : I e
      · simp [term, he]
      · have hi : e.val.1 ≠ h := fun hi => he (Or.inl hi)
        have hj : e.val.2 ≠ h := fun hj => he (Or.inr hj)
        simp only [term, if_neg he, zero_add, sub_zero, integral_const_mul]
        rw [integral_triangleCosine_eq e.property.ne hj hi, mul_comm b]
        exact mul_le_mul_of_nonneg_left hb (hw e)
    _ = ∫ z, ∑ e, term e z ∂noiseLaw n m := (integral_finsetSum _
      (fun e _ => hint e)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun e _ => hint e)
      (integrable_optimizedScore w) hpt

/-- Largest weighted degree among the channels. -/
def maxWeightedDegree {n : ℕ} [NeZero n] (w : Edge n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (weightedDegree w)

/-- A hub of largest weighted degree gives a bound entirely in terms of the
weights and the mean of one three-channel closure. -/
theorem expected_optimizedScore_ge_max_star {n m : ℕ} [NeZero n]
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) {b : ℝ} (hb : b ≤ triangleMean m) :
    maxWeightedDegree w + b * ((∑ e, w e) - maxWeightedDegree w) ≤
      ∫ z, optimizedScore w z ∂noiseLaw n m := by
  obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image Finset.univ (weightedDegree w) Finset.univ_nonempty
  have heq : maxWeightedDegree w = weightedDegree w h := le_antisymm
    (Finset.sup'_le _ _ hmax) (Finset.le_sup' _ hh)
  rw [heq]
  exact expected_optimizedScore_ge_star w hw h hb

end
end PhaseLinking
