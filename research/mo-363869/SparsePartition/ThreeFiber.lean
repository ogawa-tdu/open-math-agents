import SparsePartition.ThreeBasic

namespace SparsePartition

/-- Parameterize the common fiber by three times. For a marked coordinate,
this gives its unique time of vanishing; all other coordinates use time 3. -/
private noncomputable def rootTime {d : ℕ} (mark : Fin 3 ↪ Fin d) (i : Fin d) : ℕ :=
  if h : i ∈ Set.range mark then (Classical.choose h).val else 3

private theorem rootTime_eq {d : ℕ} (mark : Fin 3 ↪ Fin d) (i : Fin d) (t : Fin 3) :
    rootTime mark i = t.val ↔ mark t = i := by
  classical
  unfold rootTime
  split
  next ht =>
    have hmark := Classical.choose_spec ht
    constructor
    · intro he
      exact (congrArg mark (Fin.ext he)).symm.trans hmark
    · intro he
      exact congrArg Fin.val (mark.injective (hmark.trans he.symm))
  next ht =>
    exact iff_of_false (by omega) (fun he => ht ⟨t, he⟩)

/-- One of three distinct marked coordinates avoids any two given coordinates. -/
private theorem third_time {d : ℕ} (mark : Fin 3 ↪ Fin d) (i j : Fin d) :
    ∃ t, mark t ≠ i ∧ mark t ≠ j := by
  have h01 := mark.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := mark.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := mark.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  by_contra! hall
  have h0 := hall (0 : Fin 3)
  have h1 := hall (1 : Fin 3)
  have h2 := hall (2 : Fin 3)
  grind

/-- Three points on one kernel line have exactly k active coordinates each.
Every pair among a fixed set of k+1 coordinates occurs together in some
point, so these coordinates would need k+1 distinct colors. -/
theorem sparse_fiber_obstruction {k d m : ℕ} (hd : k + 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℝ) (c : (Fin m → ℝ) → Fin d → Fin k) (h : Fin d → ℝ)
    (hz : A.mulVec h = 0) (hs3 : 3 ≤ (supportFin h).card)
    (hs : (supportFin h).card ≤ k + 1) : ¬ SparseDecoder k A c := by
  classical
  intro decode
  obtain ⟨Q, hsub, _, hQ⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (supportFin h)) hs (by simpa using hd : k + 1 ≤ (Finset.univ : Finset (Fin d)).card)
  obtain ⟨mark, hmark⟩ := Function.Embedding.exists_of_card_le_finset
    (by simpa using hs3 : Fintype.card (Fin 3) ≤ (supportFin h).card)
  have hmem (t : Fin 3) : mark t ∈ supportFin h := hmark ⟨t, rfl⟩
  let u (i : Fin d) : ℝ :=
    if h i = 0 then (if i ∈ Q then 1 else 0) else -(rootTime mark i : ℝ) * h i
  let x (t : Fin 3) := u + (t.val : ℝ) • h
  have same (t : Fin 3) : A.mulVec (x t) = A.mulVec u := by
    simp [x, Matrix.mulVec_add, Matrix.mulVec_smul, hz]
  have supp (t : Fin 3) : supportFin (x t) = Q.erase (mark t) := by
    ext i
    simp only [supportFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hn : h i = 0
    · have hne : i ≠ mark t := by
        rintro rfl
        have ha : h (mark t) ≠ 0 := by simpa [supportFin] using hmem t
        exact ha hn
      by_cases hi : i ∈ Q <;> simp [x, u, hn, hi, hne]
    · have hi : i ∈ Q := hsub (by simp [supportFin, hn])
      have exp : x t i = ((t.val : ℝ) - (rootTime mark i : ℝ)) * h i := by
        simp [x, u, hn]; ring
      have eq : (t.val : ℝ) = (rootTime mark i : ℝ) ↔ i = mark t := by
        exact_mod_cast (eq_comm.trans ((rootTime_eq mark i t).trans eq_comm) :
          t.val = rootTime mark i ↔ i = mark t)
      simp only [exp, mul_ne_zero_iff, sub_ne_zero, ne_eq, eq, hn, hi, and_true,
        not_false_eq_true]
  have card (t : Fin 3) : (supportFin (x t)).card = k := by
    rw [supp, Finset.card_erase_of_mem (hsub (hmem t)), hQ]
    omega
  have inject : Function.Injective (fun i : Q => c (A.mulVec u) i.val) := by
    intro i j hij
    obtain ⟨t, hi, hj⟩ := third_time mark i.val j.val
    have active (q : Q) (hq : mark t ≠ q.val) : x t q.val ≠ 0 := by
      have hm : q.val ∈ supportFin (x t) := by
        rw [supp]
        exact Finset.mem_erase.mpr ⟨Ne.symm hq, q.property⟩
      simpa [supportFin] using hm
    obtain ⟨p, _, unique⟩ := decode (x t) (card t) (c (A.mulVec u) i.val)
    apply Subtype.ext
    exact (unique i.val ⟨active i hi, by rw [same]⟩).trans
      (unique j.val ⟨active j hj, by rw [same]; exact hij.symm⟩).symm
  have small := Fintype.card_le_of_injective _ inject
  simp [hQ] at small

/-- A kernel vector supported at three or four coordinates obstructs a
three-color decoder on exactly-three-sparse signals. -/
theorem three_fiber_obstruction (A : Matrix (Fin 3) (Fin 6) ℝ)
    (c : (Fin 3 → ℝ) → Fin 6 → Fin 3) (h : Fin 6 → ℝ)
    (hz : A.mulVec h = 0) (hs3 : 3 ≤ (supportFin h).card) (hs4 : (supportFin h).card ≤ 4) :
    ¬ ThreeDecoder A c :=
  sparse_fiber_obstruction (by decide) A c h hz hs3 hs4

end SparsePartition
