import OMAStatements.S_mo_363869
import Mathlib.Tactic

namespace SparsePartition

/-- A linear measurement restricted to a signal with entries a and b at i and j. -/
def obs {d m : ℕ} (A : Fin d → Fin m → ℝ) (i j : Fin d) (a b : ℝ) : Fin m → ℝ :=
  fun t => a * A i t + b * A j t

/-- A fixed sensing matrix and an observation-dependent two-coloring work
uniformly over both support locations and both nonzero real amplitudes. -/
def Feasible (d m : ℕ) : Prop :=
  ∃ A : Fin d → Fin m → ℝ, ∃ color : (Fin m → ℝ) → Fin d → Bool,
    ∀ (i j : Fin d) (a b : ℝ), i ≠ j → a ≠ 0 → b ≠ 0 →
      color (obs A i j a b) i ≠ color (obs A i j a b) j

theorem restrict_coordinates {d D m : ℕ} (hd : d ≤ D) (h : Feasible D m) :
    Feasible d m := by
  obtain ⟨A, c, hc⟩ := h
  let e (i : Fin d) : Fin D := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩
  refine ⟨fun i => A (e i), fun y i => c y (e i), ?_⟩
  intro i j a b hij ha hb
  apply hc (e i) (e j) a b _ ha hb
  exact fun eq => hij (Fin.ext (congrArg (fun k : Fin D => k.val) eq))

theorem extra_rows {d m M : ℕ} (hm : m ≤ M) (h : Feasible d m) : Feasible d M := by
  obtain ⟨A, c, hc⟩ := h
  let B (i : Fin d) (t : Fin M) : ℝ := if ht : t.val < m then A i ⟨t.val, ht⟩ else 0
  let takeRows (y : Fin M → ℝ) (t : Fin m) := y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩
  refine ⟨B, fun y => c (takeRows y), ?_⟩
  intro i j a b hij ha hb
  have eq : takeRows (obs B i j a b) = obs A i j a b := by
    funext t
    simp [takeRows, obs, B, t.isLt]
  change c (takeRows (obs B i j a b)) i ≠ c (takeRows (obs B i j a b)) j
  rw [eq]
  exact hc i j a b hij ha hb

end SparsePartition

namespace SparsePartition

/-- The three rows measure the zeroth, first, and second moments of the signal. -/
def momentColumns {d : ℕ} (i : Fin d) (t : Fin 3) : ℝ :=
  if t = 0 then 1 else if t = 1 then i.val else (i.val : ℝ) ^ 2

/-- On a candidate pair, the sign of this expression tells which endpoint
has the smaller coordinate. It is defined on every observation and coordinate. -/
noncomputable def momentColor {d : ℕ} (y : Fin 3 → ℝ) (i : Fin d) : Bool :=
  let p : ℝ := i.val
  decide (0 < (y 1 - p * y 0) * (y 2 - 2 * p * y 1 + p ^ 2 * y 0))

private theorem coord_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    (i.val : ℝ) ≠ (j.val : ℝ) := by
  intro h'
  apply h
  apply Fin.ext
  exact_mod_cast h'

/-- The test at the first endpoint factors as a strictly positive square
times the signed distance to the second endpoint. -/
private theorem moment_sign (p q a b : ℝ) (hpq : p ≠ q) (hb : b ≠ 0) :
    0 < (a * p + b * q - p * (a + b)) *
      (a * p ^ 2 + b * q ^ 2 - 2 * p * (a * p + b * q) + p ^ 2 * (a + b))
      ↔ p < q := by
  have hfactor :
      (a * p + b * q - p * (a + b)) *
          (a * p ^ 2 + b * q ^ 2 - 2 * p * (a * p + b * q) + p ^ 2 * (a + b))
        = (b * (q - p)) ^ 2 * (q - p) := by ring
  rw [hfactor]
  have hpos : 0 < (b * (q - p)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hpq.symm))
  constructor
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle))) h
  · intro h
    exact mul_pos hpos (sub_pos.mpr h)

/-- On the occupied pair the color at the first endpoint is exactly the
truth value of the comparison of the two coordinate indices. -/
theorem momentColor_at_first {d : ℕ} (i j : Fin d) (a b : ℝ)
    (hij : i ≠ j) (hb : b ≠ 0) :
    momentColor (obs momentColumns i j a b) i =
      decide ((i.val : ℝ) < (j.val : ℝ)) := by
  let p : ℝ := i.val
  let q : ℝ := j.val
  change decide (0 < (a * p + b * q - p * (a * 1 + b * 1)) *
    (a * p ^ 2 + b * q ^ 2 - 2 * p * (a * p + b * q) + p ^ 2 * (a * 1 + b * 1))) =
    decide (p < q)
  simp only [mul_one, moment_sign p q a b (coord_ne hij) hb]

/-- A fixed three-row matrix and a single decoder work for all signals
with exactly two nonzero entries, in every finite signal dimension. -/
theorem feasible_three (d : ℕ) : Feasible d 3 := by
  refine ⟨momentColumns, momentColor, ?_⟩
  intro i j a b hij ha hb
  have hswap : obs momentColumns i j a b = obs momentColumns j i b a := by
    funext t
    exact add_comm _ _
  rw [momentColor_at_first i j a b hij hb, hswap, momentColor_at_first j i b a hij.symm ha]
  rcases lt_or_gt_of_ne (coord_ne hij) with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

end SparsePartition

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

namespace SparsePartition

/-- The coordinates with nonzero real amplitude. -/
noncomputable def supportFin {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- A decoder sees only the ordinary matrix-vector product. Its Boolean
fibers partition all coordinates, with one active coordinate in each fiber. -/
def MatrixFeasible (d m : ℕ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin d) ℝ, ∃ color : (Fin m → ℝ) → Fin d → Bool,
    ∀ x : Fin d → ℝ, (supportFin x).card = 2 →
      ∀ i ∈ supportFin x, ∀ j ∈ supportFin x, i ≠ j →
        color (A.mulVec x) i ≠ color (A.mulVec x) j

private theorem pair_mulVec {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j)
    (hs : supportFin x = {i, j}) :
    A.mulVec x = obs (fun q t => A t q) i j (x i) (x j) := by
  classical
  funext t
  change (∑ q, A t q * x q) = x i * A t i + x j * A t j
  calc
    _ = ∑ q ∈ supportFin x, A t q * x q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      have hz : x q = 0 := by simpa [supportFin] using hq
      simp [hz]
    _ = _ := by rw [hs]; simp [hij, mul_comm]

theorem matrixFeasible_iff (d m : ℕ) : MatrixFeasible d m ↔ Feasible d m := by
  classical
  constructor
  · rintro ⟨A, c, hc⟩
    refine ⟨fun i t => A t i, c, ?_⟩
    intro i j a b hij ha hb
    let x (q : Fin d) : ℝ := if q = i then a else if q = j then b else 0
    have hi : x i = a := by simp [x]
    have hj : x j = b := by simp [x, Ne.symm hij]
    have hs : supportFin x = {i, j} := by
      ext q
      by_cases h : q = i
      · subst q; simp [supportFin, hi, ha]
      by_cases h' : q = j
      · subst q; simp [supportFin, hj, hb]
      · simp [supportFin, x, h, h']
    have he := hc x (by simp [hs, hij]) i (by simp [hs]) j (by simp [hs]) hij
    simpa only [pair_mulVec A x i j hij hs, hi, hj] using he
  · rintro ⟨A, c, hc⟩
    let B : Matrix (Fin m) (Fin d) ℝ := fun t i => A i t
    refine ⟨B, c, ?_⟩
    intro x hcard i hi j hj hij
    obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hcard
    have hp : x p ≠ 0 := by
      have h : p ∈ supportFin x := by simp [hs]
      simpa [supportFin] using h
    have hq : x q ≠ 0 := by
      have h : q ∈ supportFin x := by simp [hs]
      simpa [supportFin] using h
    have he : c (B.mulVec x) p ≠ c (B.mulVec x) q := by
      rw [pair_mulVec B x p q hpq hs]
      exact hc p q (x p) (x q) hpq hp hq
    rw [hs] at hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact he | exact he.symm | contradiction

end SparsePartition

namespace SparsePartition

/-- For each observation, the two Boolean fibers partition all coordinates.
    Each fiber must contain exactly one nonzero entry of every consistent signal. -/
def GroupsFeasible (d m : ℕ) : Prop :=
  ∃ (A : Matrix (Fin m) (Fin d) ℝ) (c : (Fin m → ℝ) → Fin d → Bool),
    ∀ x : Fin d → ℝ, (supportFin x).card = 2 →
      ∀ b : Bool, ∃! i, x i ≠ 0 ∧ c (A.mulVec x) i = b

private theorem two_colors_cover (p q b : Bool) (hpq : p ≠ q) : p = b ∨ q = b := by
  cases p <;> cases q <;> cases b <;> simp_all

theorem groupsFeasible_iff_matrixFeasible (d m : ℕ) :
    GroupsFeasible d m ↔ MatrixFeasible d m := by
  classical
  constructor
  · rintro ⟨A, c, hc⟩
    refine ⟨A, c, ?_⟩
    intro x hcard i hi j hj hij hcolor
    obtain ⟨p, _, unique⟩ := hc x hcard (c (A.mulVec x) i)
    have hi' : x i ≠ 0 := by simpa [supportFin] using hi
    have hj' : x j ≠ 0 := by simpa [supportFin] using hj
    exact hij ((unique i ⟨hi', rfl⟩).trans (unique j ⟨hj', hcolor.symm⟩).symm)
  · rintro ⟨A, c, hc⟩
    refine ⟨A, c, ?_⟩
    intro x hcard b
    obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hcard
    have hp : p ∈ supportFin x := by simp [hs]
    have hq : q ∈ supportFin x := by simp [hs]
    have hdiff := hc x hcard p hp q hq hpq
    have ex : ∃ i, x i ≠ 0 ∧ c (A.mulVec x) i = b := by
      rcases two_colors_cover _ _ b hdiff with h | h
      · exact ⟨p, by simpa [supportFin] using hp, h⟩
      · exact ⟨q, by simpa [supportFin] using hq, h⟩
    obtain ⟨i, hi, ci⟩ := ex
    refine ⟨i, ⟨hi, ci⟩, ?_⟩
    rintro j ⟨hj, cj⟩
    by_contra hne
    exact hc x hcard j (by simpa [supportFin] using hj)
      i (by simpa [supportFin] using hi) hne (cj.trans ci.symm)

end SparsePartition

namespace SparsePartition

/- A kernel vector on at most four coordinates can be expressed as the
difference of two signals that each have *exactly* two active coordinates.
The two pairs can overlap: their common entries supply the necessary padding. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem pair_cover :
    ∀ S : Finset (Fin 5), S.card ≤ 4 →
      ∃ P Q : Finset (Fin 5), P.card = 2 ∧ Q.card = 2 ∧
        (∀ i ∈ S, i ∈ P ∨ i ∈ Q) ∧
        (∀ i ∈ P, i ∉ Q → i ∈ S) ∧ (∀ i ∈ Q, i ∉ P → i ∈ S) := by
  decide

private theorem split_kernel (h : Fin 5 → ℝ) (hs : (supportFin h).card ≤ 4) :
    ∃ x z : Fin 5 → ℝ, (supportFin x).card = 2 ∧ (supportFin z).card = 2 ∧ x = h + z := by
  classical
  obtain ⟨P, Q, hP, hQ, cover, onlyP, onlyQ⟩ := pair_cover (supportFin h) hs
  let z (i : Fin 5) : ℝ := if i ∈ Q then (if i ∈ P then |h i| + 1 else -h i) else 0
  have ne_at {i : Fin 5} (hi : i ∈ supportFin h) : h i ≠ 0 := by
    simpa [supportFin] using hi
  have hPx : supportFin (h + z) = P := by
    ext i
    by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q
    · have pos : 0 < h i + (|h i| + 1) := by linarith [neg_abs_le (h i)]
      simp [supportFin, z, hp, hq, pos.ne']
    · simp [supportFin, z, hp, hq, ne_at (onlyP i hp hq)]
    · simp [supportFin, z, hp, hq]
    · have hn : i ∉ supportFin h := fun hi => (cover i hi).elim hp hq
      have hz : h i = 0 := by simpa [supportFin] using hn
      simp [supportFin, z, hp, hq, hz]
  have hQz : supportFin z = Q := by
    ext i
    by_cases hq : i ∈ Q
    · by_cases hp : i ∈ P
      · have pos : 0 < |h i| + 1 := by positivity
        simp [supportFin, z, hp, hq, pos.ne']
      · simp [supportFin, z, hp, hq, ne_at (onlyQ i hq hp)]
    · simp [supportFin, z, hq]
  exact ⟨h + z, z, by rw [hPx, hP], by rw [hQz, hQ], rfl⟩

/-- Every three-row sensing matrix in dimension five identifies two different
signals with exactly two nonzero entries. This includes matrices with zero or
proportional columns. -/
theorem recovery_impossible_five_three (A : Matrix (Fin 3) (Fin 5) ℝ) :
    ∃ x z : Fin 5 → ℝ, (supportFin x).card = 2 ∧ (supportFin z).card = 2 ∧
      x ≠ z ∧ A.mulVec x = A.mulVec z := by
  classical
  let lastCoord : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 4
  let L := A.mulVecLin.prod lastCoord
  have hk : L.ker ≠ ⊥ := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    norm_num [Module.finrank_prod, Module.finrank_pi] at hd
  obtain ⟨h, hh, hn⟩ := (Submodule.ne_bot_iff _).mp hk
  have he : L h = 0 := hh
  have ha : A.mulVec h = 0 := congrArg Prod.fst he
  have h4 : h 4 = 0 := congrArg Prod.snd he
  have h4' : (4 : Fin 5) ∉ supportFin h := by simp [supportFin, h4]
  have hs : (supportFin h).card ≤ 4 := by
    have hlt := Finset.card_lt_univ_of_notMem h4'
    simpa only [Fintype.card_fin, Nat.lt_succ_iff] using hlt
  obtain ⟨x, z, hx, hz, rfl⟩ := split_kernel h hs
  refine ⟨h + z, z, hx, hz, ?_, ?_⟩
  · intro eq
    exact hn (add_right_cancel (show h + z = 0 + z by simpa using eq))
  · simp [Matrix.mulVec_add, ha]

end SparsePartition

namespace SparsePartition

/-- For d ≥ 5, a matrix and a uniform two-color decoder exist precisely
when at least three noiseless real linear measurements are available. -/
theorem two_sparse_partition_iff {d m : ℕ} (hd : 5 ≤ d) :
    MatrixFeasible d m ↔ 3 ≤ m := by
  rw [matrixFeasible_iff]
  constructor
  · intro h
    by_contra hm
    exact not_feasible_five_two (extra_rows (by omega : m ≤ 2) (restrict_coordinates hd h))
  · intro hm
    exact extra_rows hm (feasible_three d)

/-- The minimum is attained at three measurements. -/
theorem least_measurements {d : ℕ} (hd : 5 ≤ d) :
    IsLeast {m : ℕ | MatrixFeasible d m} 3 :=
  ⟨(two_sparse_partition_iff hd).2 le_rfl, fun _ hm => (two_sparse_partition_iff hd).1 hm⟩

/-- Literal partition formulation: in each of the two groups there is
exactly one active coordinate, for every signal with support of size two. -/
theorem group_measurements_iff {d m : ℕ} (hd : 5 ≤ d) :
    GroupsFeasible d m ↔ 3 ≤ m :=
  (groupsFeasible_iff_matrixFeasible d m).trans (two_sparse_partition_iff hd)

theorem least_group_measurements {d : ℕ} (hd : 5 ≤ d) :
    IsLeast {m : ℕ | GroupsFeasible d m} 3 :=
  ⟨(group_measurements_iff hd).2 le_rfl, fun _ hm => (group_measurements_iff hd).1 hm⟩

end SparsePartition

namespace OMA

open SparsePartition S_mo_363869

private theorem support_card {d : ℕ} (x : Fin d → ℝ) :
    (Function.support x).ncard = (supportFin x).card := by
  classical
  have h : (↑(supportFin x) : Set (Fin d)) = Function.support x := by
    ext i
    simp [supportFin, Function.mem_support]
  rw [← h]
  simp

private theorem partition_witness :
    ∃ A : Matrix (Fin 3) (Fin 5) ℝ, AllowsPartition 2 A := by
  obtain ⟨A, c, hc⟩ := (least_group_measurements (d := 5) le_rfl).1
  let encode (b : Bool) : Fin 2 := if b then 1 else 0
  have hencode : Function.Bijective encode := by
    constructor
    · intro a b hab
      cases a <;> cases b <;> simp_all [encode]
    · intro t
      fin_cases t
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  refine ⟨A, fun y i => encode (c y i), ?_⟩
  intro x hx t
  obtain ⟨b, rfl⟩ := hencode.2 t
  have hcard : (supportFin x).card = 2 := (support_card x).symm.trans hx
  obtain ⟨i, ⟨hi, ci⟩, hu⟩ := hc x hcard b
  refine ⟨i, ⟨hi, congrArg encode ci⟩, ?_⟩
  rintro j ⟨hj, cj⟩
  exact hu j ⟨hj, hencode.1 cj⟩

private theorem recovery_lower {r : ℕ} (hr : r ≤ 3) (B : Matrix (Fin r) (Fin 5) ℝ) :
    ¬ AllowsRecovery 2 B := by
  let e (t : Fin r) : Fin 3 := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hr⟩
  let A : Matrix (Fin 3) (Fin 5) ℝ :=
    fun t j => if h : t.val < r then B ⟨t.val, h⟩ j else 0
  have row (t : Fin r) : A (e t) = B t := by
    funext j
    simp [A, e, t.isLt]
  have crop (x : Fin 5 → ℝ) (t : Fin r) : A.mulVec x (e t) = B.mulVec x t := by
    change A (e t) ⬝ᵥ x = B t ⬝ᵥ x
    rw [row]
  obtain ⟨x, z, hx, hz, hne, heq⟩ := recovery_impossible_five_three A
  intro hinj
  apply hne
  apply hinj ((support_card x).trans hx) ((support_card z).trans hz)
  funext t
  rw [← crop x t, ← crop z t, heq]

end OMA

/-- A common three-measurement partition exists for all two-sparse real
    signals of length five. Every recovery matrix with at most three rows fails. -/
theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  exact ⟨2, 5, 3, by decide, by decide, by decide, OMA.partition_witness,
    fun _ hr B => OMA.recovery_lower hr B⟩
