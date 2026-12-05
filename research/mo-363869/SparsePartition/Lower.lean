import SparsePartition.Basic
import Mathlib.Tactic

namespace SparsePartition

private abbrev Plane := Fin 2 → ℝ

private def det₂ (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- A relation with exactly three nonzero coefficients. -/
private def TripleRelation (u v w : Plane) : Prop :=
  ∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ ∀ t, a * u t + b * v t + c * w t = 0

private theorem det_indices_ne {v : Fin 5 → Plane} {i j : Fin 5}
    (h : det₂ (v i) (v j) ≠ 0) : i ≠ j := by
  rintro rfl
  exact h (by unfold det₂; ring)

private theorem relation_of_directions {u v w : Plane}
    (huv : det₂ u v ≠ 0) (huw : det₂ u w ≠ 0) (hvw : det₂ v w ≠ 0) :
    TripleRelation u v w := by
  refine ⟨det₂ v w, -det₂ u w, det₂ u v, hvw, neg_ne_zero.mpr huw, huv, ?_⟩
  intro t
  fin_cases t
  · change det₂ v w * u 0 + -(det₂ u w) * v 0 + det₂ u v * w 0 = 0
    unfold det₂
    ring
  · change det₂ v w * u 1 + -(det₂ u w) * v 1 + det₂ u v * w 1 = 0
    unfold det₂
    ring

private theorem multiple_of_det_zero {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : det₂ u v = 0) : ∃ a : ℝ, a ≠ 0 ∧ ∀ t, v t = a * u t := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ t, v t = a * u t := by
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1
        apply hu
        funext t
        fin_cases t <;> simp [h0, h1]
      have hp : u 1 * v 0 = 0 := by simpa [det₂, h0] using hd
      have hz : v 0 = 0 := (mul_eq_zero.mp hp).resolve_left h1
      refine ⟨v 1 / u 1, ?_⟩
      intro t
      fin_cases t
      · simp [h0, hz]
      · change v 1 = (v 1 / u 1) * u 1
        field_simp [h1]
    · refine ⟨v 0 / u 0, ?_⟩
      intro t
      fin_cases t
      · change v 0 = (v 0 / u 0) * u 0
        field_simp [h0]
      · change v 1 = (v 0 / u 0) * u 1
        unfold det₂ at hd
        field_simp [h0]
        nlinarith only [hd]
  refine ⟨a, ?_, ha⟩
  intro h
  apply hv
  funext t
  simpa [h] using ha t

/- Labels are zero, a first direction, and a possible second direction.
   Of five labels, two agree and a third is either the same label or zero. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem five_labels (f : Fin 5 → Fin 3) :
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      f i = f j ∧ (f k = f i ∨ f k = 0) := by
  let good (g : Fin 5 → Fin 3) : Prop :=
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      g i = g j ∧ (g k = g i ∨ g k = 0)
  have h : ∀ a b c d e : Fin 3, good ![a,b,c,d,e] := by
    dsimp only [good]
    decide
  have hf : f = ![f 0, f 1, f 2, f 3, f 4] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg good hf).mpr (h (f 0) (f 1) (f 2) (f 3) (f 4))

private theorem five_columns_relation (v : Fin 5 → Plane) :
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ TripleRelation (v i) (v j) (v k) := by
  classical
  by_contra no
  by_cases hbase : ∃ i, v i ≠ 0
  · obtain ⟨base, hb⟩ := hbase
    let L (i : Fin 5) : Fin 3 := if v i = 0 then 0 else if det₂ (v base) (v i) = 0 then 1 else 2
    have hz (i : Fin 5) : L i = 0 ↔ v i = 0 := by
      dsimp [L]
      split_ifs <;> simp_all
    have hs (i j : Fin 5) (hl : L i = L j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
        det₂ (v i) (v j) = 0 := by
      by_cases di : det₂ (v base) (v i) = 0
      · have dj : det₂ (v base) (v j) = 0 := by
          by_contra dj
          simp [L, hi, hj, di, dj] at hl
        obtain ⟨a, _, ha⟩ := multiple_of_det_zero hb hi di
        obtain ⟨b, _, hb'⟩ := multiple_of_det_zero hb hj dj
        unfold det₂
        rw [ha 0, ha 1, hb' 0, hb' 1]
        ring
      · have dj : det₂ (v base) (v j) ≠ 0 := by
          intro dj
          simp [L, hi, hj, di, dj] at hl
        by_contra dij
        exact no ⟨base, i, j, det_indices_ne di, det_indices_ne dj, det_indices_ne dij,
          relation_of_directions di dj dij⟩
    obtain ⟨i, j, k, hij, hik, hjk, lij, lk⟩ := five_labels L
    apply no
    refine ⟨i, j, k, hij, hik, hjk, ?_⟩
    by_cases hi : v i = 0
    · have li : L i = 0 := (hz i).mpr hi
      have hj : v j = 0 := (hz j).mp (lij.symm.trans li)
      have hk : v k = 0 := (hz k).mp (lk.elim (fun h => h.trans li) id)
      exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by simp [hi, hj, hk]⟩
    · have hj : v j ≠ 0 := fun h => hi ((hz i).mp (lij.trans ((hz j).mpr h)))
      obtain ⟨a, ha, ea⟩ := multiple_of_det_zero hi hj (hs i j lij hi hj)
      by_cases hk : v k = 0
      · refine ⟨-a, 1, 1, neg_ne_zero.mpr ha, one_ne_zero, one_ne_zero, ?_⟩
        intro t
        rw [ea t, hk]
        simp
      · have lki : L k = L i := lk.resolve_right (fun h => hk ((hz k).mp h))
        obtain ⟨b, hb', eb⟩ := multiple_of_det_zero hi hk (hs i k lki.symm hi hk)
        refine ⟨-(2 * a * b), b, a, ?_, hb', ha, ?_⟩
        · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb')
        · intro t
          rw [ea t, eb t]
          ring
  · push Not at hbase
    apply no
    exact ⟨0, 1, 2, by decide, by decide, by decide, 1, 1, 1,
      one_ne_zero, one_ne_zero, one_ne_zero, by simp [hbase]⟩

/-- Two nonadaptive real measurements never suffice for five coordinates. -/
theorem not_feasible_five_two : ¬ Feasible 5 2 := by
  rintro ⟨A, color, hcolor⟩
  obtain ⟨i, j, k, hij, hik, hjk, a, b, c, ha, hb, hc, h⟩ := five_columns_relation A
  let y := obs A i j (2 * a) b
  have hik' : obs A i k a (-c) = y := by
    funext t
    dsimp [y, obs]
    nlinarith only [h t]
  have hjk' : obs A j k (-b) (-(2 * c)) = y := by
    funext t
    dsimp [y, obs]
    nlinarith only [h t]
  have eij : color y i ≠ color y j :=
    hcolor i j (2 * a) b hij (mul_ne_zero (by norm_num) ha) hb
  have eik := hcolor i k a (-c) hik ha (neg_ne_zero.mpr hc)
  have ejk := hcolor j k (-b) (-(2 * c)) hjk (neg_ne_zero.mpr hb)
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc))
  rw [hik'] at eik
  rw [hjk'] at ejk
  cases ci : color y i <;> cases cj : color y j <;> cases ck : color y k <;>
    simp_all

end SparsePartition
