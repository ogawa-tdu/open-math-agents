import PhaseLinking.FourWalk
import PhaseLinking.ChannelContinuity

/-! A fourth-moment bound for phase fitting, by two applications of Cauchy–Schwarz. -/

namespace PhaseLinking

open scoped ComplexConjugate
noncomputable section

private def cis (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩

private theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  apply Complex.ext <;> simp [cis, Real.cos_add, Real.sin_add, Complex.mul_re, Complex.mul_im]
  ring

private theorem cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  apply Complex.ext <;> simp [cis]

private theorem cis_congr {x y : ℝ} (h : (x:Real.Angle) = (y:Real.Angle)) : cis x = cis y := by
  exact Complex.ext (congrArg Real.Angle.cos h) (congrArg Real.Angle.sin h)

private def entry {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ) (i j : Fin n) : ℂ :=
  if i = j then 0 else cis ((gram z i j).arg - (θ i - θ j))

private theorem conj_entry {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ) (i j : Fin n) :
    conj (entry z θ i j) = entry z θ j i := by
  by_cases h : i = j
  · subst j
    simp [entry]
  simp only [entry, if_neg h, if_neg (Ne.symm h), ← cis_neg]
  apply cis_congr
  rw [gram_reverse z i j]
  simp only [Real.Angle.coe_neg, Real.Angle.coe_sub, Complex.arg_conj_coe_angle]
  abel

private theorem cycle_entry {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ)
    (i j k l : Fin n) :
    (entry z θ i j * entry z θ j k * entry z θ k l * entry z θ l i).re = fourWalk z i j k l := by
  by_cases ha : i = j
  · subst j; simp [entry, fourWalk]
  by_cases hb : j = k
  · subst k; simp [entry, fourWalk]
  by_cases hc : k = l
  · subst l; simp [entry, fourWalk]
  by_cases hd : l = i
  · subst l; simp [entry, fourWalk]
  simp only [fourWalk, entry, ha, hb, hc, hd, or_self, if_false, ← cis_add]
  change Real.cos _ = Real.cos _
  congr 1
  ring

private theorem square_re_sum_le {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, (f i).re)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (f i) := by
  calc
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, (f i).re ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (f i).re))
    _ ≤ _ := by
      gcongr with i
      simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg (f i).im]

private theorem normSq_sum_expand {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    Complex.normSq (∑ i, f i) = ∑ i, ∑ j, (f i * conj (f j)).re := by
  have h := congrArg Complex.re (Complex.mul_conj (∑ i, f i))
  rw [Finset.sum_comm (f := fun i j => (f i * conj (f j)).re)]
  simpa only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Complex.ofReal_re] using h.symm

private theorem box_bound {n : ℕ} (a : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, (a i j).re)^4 ≤ (n:ℝ)^4 *
      ∑ i, ∑ j, ∑ k, ∑ l, ((a i j * conj (a k j)) * conj (a i l * conj (a k l))).re := by
  let col := fun j => ∑ i, a i j
  let g := fun (p : Fin n × Fin n) => ∑ j, a p.1 j * conj (a p.2 j)
  have h₁ : (∑ i, ∑ j, (a i j).re)^2 ≤ (n:ℝ) * ∑ j, Complex.normSq (col j) := by
    rw [Finset.sum_comm]
    simpa [col, Complex.re_sum] using square_re_sum_le col
  have hid : (∑ j, Complex.normSq (col j)) = ∑ p, (g p).re := by
    simp only [col, normSq_sum_expand, g, Fintype.sum_prod_type, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have h₂ := square_re_sum_le g
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h₂
  have hfinal : (∑ p, Complex.normSq (g p)) =
      ∑ i, ∑ j, ∑ k, ∑ l, ((a i j * conj (a k j)) * conj (a i l * conj (a k l))).re := by
    simp only [g, Fintype.sum_prod_type, normSq_sum_expand]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have hsq := (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n)
    (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (col j))))).mpr h₁
  rw [mul_pow, hid] at hsq
  rw [← hfinal]
  calc
    _ = ((∑ i, ∑ j, (a i j).re)^2)^2 := by ring
    _ ≤ _ := hsq
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (n:ℝ))]

private theorem sum_entry_re {n m : ℕ} (z : Observations n m) (θ : Fin n → ℝ) :
    (∑ i, ∑ j, (entry z θ i j).re) = 2 * weightedScore (fun _ => 1) z θ := by
  classical
  let a := fun i j => if i < j then (entry z θ i j).re else 0
  have hs (i j : Fin n) : (entry z θ i j).re = a i j + a j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [a, h, h.not_gt]
    · simp [a, entry]
    · simpa [a, h, h.not_gt] using congrArg Complex.re (conj_entry z θ i j)
  have hupper : (∑ i, ∑ j, a i j) = weightedScore (fun _ => 1) z θ := by
    rw [← Fintype.sum_prod_type' a]
    change (∑ p : Fin n × Fin n, if p.1 < p.2 then (entry z θ p.1 p.2).re else 0) = _
    rw [← Finset.sum_filter]
    unfold weightedScore
    simp only [one_mul]
    apply Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : Edge n))
    · simp
    · intro x _ y _ h
      exact congrArg Subtype.val h
    · intro e _
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
    · intro p hp
      simp [entry, (Finset.mem_filter.mp hp).2.ne, cis]
  simp_rw [hs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j i), hupper]
  ring

/-- Four-edge closed walks bound the fourth power of the optimized complete-graph score. -/
theorem optimizedScore_fourth_bound {n m : ℕ} (z : Observations n m) :
    (2 * optimizedScore (fun _ => 1) z)^4 ≤ (n:ℝ)^4 *
      ∑ i, ∑ j, ∑ k, ∑ l, fourWalk z i j k l := by
  obtain ⟨θ, hθ⟩ := exists_weightedScore_eq_optimizedScore (fun _ => 1) z
  rw [← hθ, ← sum_entry_re]
  have hb (i j k l : Fin n) :
      ((entry z θ i j * conj (entry z θ k j)) * conj (entry z θ i l * conj (entry z θ k l))).re =
        fourWalk z i j k l := by
    rw [map_mul]
    simp only [conj_entry]
    rw [mul_comm (entry z θ l i) (entry z θ k l), ← mul_assoc, cycle_entry]
  simpa only [hb] using box_bound (entry z θ)

end
end PhaseLinking
