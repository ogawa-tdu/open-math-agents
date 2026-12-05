import SparsePartition.ThreeKernel
import SparsePartition.ThreeFiber

namespace SparsePartition

/-- With more than k active kernel coordinates, three disjoint blocks can be
canceled at three different times whenever twice the support size is at most
3k. Every two coordinates of the original support survive together once. -/
theorem sparse_kernel_block_obstruction {k d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (c : (Fin m → ℝ) → Fin d → Fin k)
    (h : Fin d → ℝ) (hz : A.mulVec h = 0) (hk : k < (supportFin h).card)
    (hsize : 2 * (supportFin h).card ≤ 3 * k) : ¬ SparseDecoder k A c := by
  classical
  intro decode
  let S := supportFin h
  let q := S.card - k
  have room : 3 * q ≤ S.card := by dsimp [q, S]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using room : Fintype.card (Fin 3 × Fin q) ≤ Fintype.card S)
  let mark := e.trans (Function.Embedding.subtype (fun j => j ∈ S))
  let row (t : Fin 3) : Fin q ↪ Fin d :=
    ⟨fun a => mark (t, a), fun a b hab => congrArg Prod.snd (mark.injective hab)⟩
  let block (t : Fin 3) := Finset.univ.map (row t)
  have inS (t : Fin 3) : block t ⊆ S := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
    exact (e (t, a)).property
  let time (j : Fin d) : ℕ :=
    if hj : j ∈ Set.range mark then (Classical.choose hj).1.val else 3
  have time_iff (j : Fin d) (t : Fin 3) : time j = t.val ↔ j ∈ block t := by
    unfold time
    split
    next hj =>
      have he := Classical.choose_spec hj
      constructor
      · intro ht
        have hp : (Classical.choose hj).1 = t := Fin.ext ht
        exact Finset.mem_map.mpr ⟨(Classical.choose hj).2, Finset.mem_univ _, by
          change mark (t, _) = j
          simpa [← hp] using he⟩
      · intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        change mark (t, a) = j at ha
        exact congrArg (fun p : Fin 3 × Fin q => p.1.val) (mark.injective (he.trans ha.symm))
    next hj =>
      constructor
      · intro he
        omega
      · intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        exact (hj ⟨(t, a), ha⟩).elim
  let u (j : Fin d) : ℝ := -(time j : ℝ) * h j
  let x (t : Fin 3) := u + (t.val : ℝ) • h
  have same (t : Fin 3) : A.mulVec (x t) = A.mulVec u := by
    simp [x, Matrix.mulVec_add, Matrix.mulVec_smul, hz]
  have active (t : Fin 3) (j : Fin d) : x t j ≠ 0 ↔ j ∈ S ∧ time j ≠ t.val := by
    have value : x t j = ((t.val : ℝ) - (time j : ℝ)) * h j := by
      simp [x, u]; ring
    have eq : (t.val : ℝ) = (time j : ℝ) ↔ time j = t.val := by
      exact_mod_cast (eq_comm : t.val = time j ↔ time j = t.val)
    rw [value, mul_ne_zero_iff, sub_ne_zero]
    simp only [S, supportFin, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ne_eq, eq, and_comm]
  have card (t : Fin 3) : (supportFin (x t)).card = k := by
    have supp : supportFin (x t) = S \ block t := by
      ext j
      simp only [supportFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      rw [active]
      exact and_congr Iff.rfl (not_congr (time_iff j t))
    rw [supp, Finset.card_sdiff_of_subset (inS t)]
    have hq : (block t).card = q := by simp [block]
    rw [hq]
    dsimp [q, S]
    omega
  have avoid (a b : ℕ) : ∃ t : Fin 3, a ≠ t.val ∧ b ≠ t.val := by
    by_contra! hall
    have h0 := hall (0 : Fin 3)
    have h1 := hall (1 : Fin 3)
    have h2 := hall (2 : Fin 3)
    norm_num at h0 h1 h2
    omega
  have inject : Function.Injective (fun i : S => c (A.mulVec u) i.val) := by
    intro i j hij
    obtain ⟨t, hi, hj⟩ := avoid (time i.val) (time j.val)
    obtain ⟨p, _, unique⟩ := decode (x t) (card t) (c (A.mulVec u) i.val)
    apply Subtype.ext
    exact (unique i.val ⟨(active t _).mpr ⟨i.property, hi⟩, by rw [same]⟩).trans
      (unique j.val ⟨(active t _).mpr ⟨j.property, hj⟩, by rw [same]; exact hij.symm⟩).symm
  have small := Fintype.card_le_of_injective _ inject
  exact (Nat.not_le_of_lt hk) (by simpa [S] using small)

/-- Taking the signal length into account gives a lower bound even when
there are fewer than floor(3k/2) + 2 coordinates. -/
theorem sparse_requires_min_three_halves {k d m : ℕ} (hk : 3 ≤ k) (hkd : k < d)
    (scheme : SparseGroupsFeasible k d m) : min (d - 2) (3 * k / 2) ≤ m := by
  by_contra hn
  let n := min (d - 2) (3 * k / 2) - 1
  have hn1 : n + 1 = min (d - 2) (3 * k / 2) := by dsimp [n]; omega
  have hrows : m ≤ n := by omega
  have hdim : n + 3 ≤ d := by omega
  obtain ⟨A, c, hc⟩ := sparse_restrict_coordinates hdim (sparse_extra_rows hrows scheme)
  obtain ⟨h, hz, hs3, hs⟩ := kernel_support_three_to_max A
  by_cases hsmall : (supportFin h).card ≤ k + 1
  · exact sparse_fiber_obstruction (by omega) A c h hz hs3 hsmall hc
  · exact sparse_kernel_block_obstruction A c h hz (by omega) (by omega) hc

/-- For any sparsity k at least three, sufficiently long signals need at least
floor(3k/2) noiseless real linear measurements for uniform partitioning. -/
theorem sparse_requires_three_halves {k d m : ℕ} (hk : 3 ≤ k) (hd : 3 * k / 2 + 2 ≤ d)
    (scheme : SparseGroupsFeasible k d m) : 3 * k / 2 ≤ m := by
  have bound := sparse_requires_min_three_halves hk (by omega) scheme
  simpa [min_eq_right (by omega : 3 * k / 2 ≤ d - 2)] using bound

end SparsePartition
