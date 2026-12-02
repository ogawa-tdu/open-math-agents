import JointDiagonalization.Basic

/-! A vanishing off-diagonal loss gives a diagonal limit of simultaneous conjugates. -/

namespace JointDiagonalization

open Filter
open scoped Topology Matrix.Norms.Elementwise
variable {n : ℕ}

private theorem continuous_offEnergy : Continuous (offEnergy (n := n)) := by
  unfold offEnergy
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases h : i = j
  · simpa only [if_pos h] using (continuous_const : Continuous (fun _ : Mat n => (0 : ℝ)))
  · simp only [if_neg h]
    fun_prop

private theorem offEnergy_smul (s : ℝ) (M : Mat n) :
    offEnergy (s • M) = s ^ 2 * offEnergy M := by
  simp only [offEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem det_shift_scaled_conjugate (a : ℂ) (s : ℝ) (V : BasisChange n) (A : Mat n) :
    (a • (1 : Mat n) - s • conjugate V A).det = (a • (1 : Mat n) - s • A).det := by
  have he : a • (1 : Mat n) - s • conjugate V A = conjugate V (a • (1 : Mat n) - s • A) := by
    simp [conjugate, Matrix.mul_sub, Matrix.sub_mul]
  rw [he, conjugate, Matrix.det_mul, Matrix.det_mul, mul_comm (V : Mat n).det, mul_assoc,
    ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one]

private theorem diagonal_zero_of_det (X : Mat n) (hX : X.IsDiag)
    (hdet : ∀ a : ℂ, (a • (1 : Mat n) - X).det = (a • (1 : Mat n)).det) : X = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    change X i i = 0
    by_contra hi
    have he : X i i • (1 : Mat n) - X = Matrix.diagonal (fun j => X i i - X j j) := by
      ext k l
      by_cases hh : k = l
      · subst l
        simp
      · simp [Matrix.diagonal, hh, hX hh]
    have hd := hdet (X i i)
    rw [he, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),
      Matrix.det_smul, Matrix.det_one, mul_one] at hd
    exact (pow_ne_zero _ hi) hd.symm
  · exact hX h

/-- With a fixed similarity class, bounding the off-diagonal entries also bounds
the diagonal. Otherwise normalization gives a nonzero diagonal matrix with
the characteristic polynomial of zero. -/
private theorem norm_bound_of_offEnergy_le_one (A : Mat n) :
    ∃ R : ℝ, ∀ V : BasisChange n, offEnergy (conjugate V A) ≤ 1 → ‖conjugate V A‖ ≤ R := by
  by_contra! h
  choose V henergy hnorm using fun k : ℕ => h ((k : ℝ) + 1)
  let M := fun k => conjugate (V k) A
  let s := fun k => ‖M k‖⁻¹
  have hpos (k) : 0 < ‖M k‖ := lt_trans (by positivity : (0 : ℝ) < (k:ℝ)+1) (hnorm k)
  have ht : Tendsto (fun k => ‖M k‖) atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (by linarith : (k:ℝ) ≤ (k:ℝ)+1) (hnorm k).le)
      tendsto_natCast_atTop_atTop
  have hs : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hmem (k) : s k • M k ∈ Metric.sphere (0 : Mat n) 1 := by
    simp [s, norm_smul, (hpos k).ne']
  obtain ⟨X,hX,φ,hφ,hlim⟩ := (isCompact_sphere (0 : Mat n) 1).tendsto_subseq hmem
  have hE : Tendsto (fun k => offEnergy (s k • M k)) atTop (𝓝 0) := by
    have hsq := hs.pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at hsq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
    · exact fun k => offEnergy_nonneg _
    · intro k
      change offEnergy (s k • M k) ≤ s k ^ 2
      rw [offEnergy_smul]
      exact mul_le_of_le_one_right (sq_nonneg _) (henergy k)
  have hxdiag : X.IsDiag := (offEnergy_eq_zero_iff X).mp
    (tendsto_nhds_unique (continuous_offEnergy.continuousAt.tendsto.comp hlim) (hE.comp hφ.tendsto_atTop))
  have hdet (a : ℂ) : (a • (1 : Mat n) - X).det = (a • (1 : Mat n)).det := by
    have hc : Continuous (fun Y : Mat n => (a • (1 : Mat n) - Y).det) := by fun_prop
    have hl := hc.continuousAt.tendsto.comp hlim
    have hsa : Tendsto (fun k => s (φ k) • A) atTop (𝓝 (0 : Mat n)) := by
      simpa using (hs.comp hφ.tendsto_atTop).smul (tendsto_const_nhds (x := A))
    have hr := hc.continuousAt.tendsto.comp hsa
    change Tendsto (fun k => (a • (1 : Mat n) - s (φ k) • conjugate (V (φ k)) A).det) _ _ at hl
    simp_rw [det_shift_scaled_conjugate] at hl
    simpa using tendsto_nhds_unique hl hr
  have hz := diagonal_zero_of_det X hxdiag hdet
  simp [hz] at hX

/-- Simultaneous conjugates of a pair with arbitrarily small loss converge,
along a suitable sequence of basis changes, to a pair of diagonal matrices. -/
theorem exists_diagonal_limit {A B : Mat n} (h : ArbitrarilySmall A B) :
    ∃ (V : ℕ → BasisChange n) (X Y : Mat n), X.IsDiag ∧ Y.IsDiag ∧
      Tendsto (fun k => conjugate (V k) A) atTop (𝓝 X) ∧
      Tendsto (fun k => conjugate (V k) B) atTop (𝓝 Y) := by
  choose V hV using fun k : ℕ => h (1 / ((k : ℝ)+1)) (by positivity)
  have hsmall (k : ℕ) : loss (V k) A B ≤ 1 := (hV k).le.trans
    ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have henergies (k : ℕ) : offEnergy (conjugate (V k) A) ≤ 1 ∧ offEnergy (conjugate (V k) B) ≤ 1 := by
    have h₁ := hsmall k
    unfold loss at h₁
    constructor <;> apply Real.sqrt_le_one.mp <;>
      linarith [Real.sqrt_nonneg (offEnergy (conjugate (V k) A)),
        Real.sqrt_nonneg (offEnergy (conjugate (V k) B))]
  obtain ⟨R,hR⟩ := norm_bound_of_offEnergy_le_one A
  obtain ⟨S,hS⟩ := norm_bound_of_offEnergy_le_one B
  let Z := fun k => (conjugate (V k) A, conjugate (V k) B)
  have hmem (k) : Z k ∈ (Metric.closedBall (0 : Mat n) R) ×ˢ (Metric.closedBall (0 : Mat n) S) := by
    simpa [Z, Metric.mem_closedBall] using And.intro (hR _ (henergies k).1) (hS _ (henergies k).2)
  obtain ⟨q,_,φ,hφ,hlim⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq hmem
  have hzero : Tendsto (fun k => loss (V k) A B) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k => loss_nonneg _ _ _) (fun k => (hV k).le)
  have hc : Continuous (fun p : Mat n × Mat n => Real.sqrt (offEnergy p.1) + Real.sqrt (offEnergy p.2)) :=
    (Real.continuous_sqrt.comp (continuous_offEnergy.comp continuous_fst)).add
      (Real.continuous_sqrt.comp (continuous_offEnergy.comp continuous_snd))
  have hq := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hlim) (hzero.comp hφ.tendsto_atTop)
  change Real.sqrt (offEnergy q.1) + Real.sqrt (offEnergy q.2) = 0 at hq
  rw [add_eq_zero_iff_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_eq_zero (offEnergy_nonneg _), Real.sqrt_eq_zero (offEnergy_nonneg _)] at hq
  exact ⟨fun k => V (φ k), q.1, q.2, (offEnergy_eq_zero_iff _).mp hq.1,
    (offEnergy_eq_zero_iff _).mp hq.2, continuous_fst.continuousAt.tendsto.comp hlim,
    continuous_snd.continuousAt.tendsto.comp hlim⟩

end JointDiagonalization
