import H2SeedVisitsNodup
import H2ForestExponentGap

/-! Shared valuation and row-count bounds for three actual repeated owners.
The forward root set may be any subset of the simple factors of the w row. -/
namespace Erdos1052DirectBudget
open Erdos1052SeedCut Erdos1052H2Supply Erdos1052H2Supply.Support
open Erdos1052SeedFactors Erdos1052SeedActual Erdos1052SeedRecursion Erdos1052H2SeedForest

noncomputable def rows (n z : ℕ) (T : Finset ℕ) : List ℕ :=
  visits (kids n) T ++ (simpleVisits n z ++ simpleVisits n 3967)

theorem forward_subset {n w : ℕ} {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1)) :
    visits (kids n) T ⊆ simpleVisits n w := by
  intro x hx
  obtain ⟨p, hp, xp⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (roots (Finset.mem_toList.mp hp)), xp⟩

private theorem rows_subset {n w z : ℕ} {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1)) :
    (rows n z T).toFinset ⊆ simple n := by
  intro x hx
  rcases List.mem_append.mp (List.mem_toFinset.mp hx) with h | h
  · exact simpleVisits_subset n w (List.mem_toFinset.mpr (forward_subset roots h))
  · rcases List.mem_append.mp h with h | h
    · exact simpleVisits_subset n z (List.mem_toFinset.mpr h)
    · exact simpleVisits_subset n 3967 (List.mem_toFinset.mpr h)

theorem repeated_data {n r : ℕ} {S : Finset ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (m : r ∈ S) :
    r ∈ n.primeFactors ∧ 2 ≤ n.factorization r := by
  obtain ⟨pp,_,sq⟩ := (sup r).mp m
  exact ⟨Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans sq,
    perf.2.ne'⟩, (pp.pow_dvd_iff_le_factorization perf.2.ne').mp sq⟩

theorem rows_nodup {n w z : ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1)) : (rows n z T).Nodup := by
  obtain ⟨wm, wr⟩ := repeated_data (r := w) perf sup (by simp)
  obtain ⟨zm, zr⟩ := repeated_data (r := z) perf sup (by simp)
  obtain ⟨rm, rr⟩ := repeated_data (r := 3967) perf sup (by simp)
  have zw := simpleVisits_disjoint perf wm zm wr zr hz.ne
  have rw' := simpleVisits_disjoint perf wm rm wr rr hw.ne'
  have rz := simpleVisits_disjoint perf zm rm zr rr (hw.trans hz).ne'
  refine List.nodup_append'.mpr ⟨visits_nodup_of_roots perf wm wr roots, ?_, ?_⟩
  · exact List.nodup_append'.mpr ⟨simpleVisits_nodup perf zm zr, simpleVisits_nodup perf rm rr, rz⟩
  · intro p hp ht
    exact (List.mem_append.mp ht).elim (zw (forward_subset roots hp)) (rw' (forward_subset roots hp))

theorem sum_distinct (l : List ℕ) (f : ℕ → ℕ) (nd : l.Nodup) :
    (l.map f).sum = ∑ p ∈ l.toFinset, f p := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp [List.toFinset_cons, Finset.sum_insert (show p ∉ l.toFinset by simpa using fresh), ih tail]

/-- All three actual traversals draw on one copy of the global r-valuation. -/
theorem valuation_budget {n w z r : ℕ} (perf : ByUnitaryProduct n)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1)) (hr : r ≠ 2) :
    ((rows n z T).map (k r)).sum ≤ n.factorization r := by
  rw [sum_distinct _ _ (rows_nodup perf sup hw hz roots)]
  exact partial_budget perf hr _ (rows_subset roots)

private theorem simple_budgets {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) :
    (simple n).card + 24 ≤ n.factorization 2 ∧
    (∑ p ∈ simple n, (1+p).factorization 2) + 8 ≤ n.factorization 2 := by
  obtain ⟨perf, hs, _⟩ := candidate_data cand
  have oddR : Odd (n.factorization 3967) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ho,_⟩ := cand
    exact ho
  have budget := Erdos1052FermatShallow.simple_budget perf sup hs oddR hw hz
  have count : (simple n \ seven).card ≤ ∑ p ∈ simple n \ seven, (1+p).factorization 2 := by
    calc
      _ = ∑ _p ∈ simple n \ seven, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        exact Nat.prime_two.factorization_pos_of_dvd (by omega)
          (by simpa only [Nat.add_comm 1] using simple_shift_even (Finset.mem_sdiff.mp hp).1)
  have card := Finset.card_sdiff_add_card_eq_card hs
  have seven_card : seven.card = 7 := by decide
  have cost := Finset.sum_sdiff (f := fun p => (1+p).factorization 2) hs
  have seven_cost : (∑ p ∈ seven, (1+p).factorization 2) = 23 := by decide +kernel
  omega

/-- The total number of simple row visits is at most a - 24. -/
theorem candidate_length_budget {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1)) :
    (rows n z T).length + 24 ≤ n.factorization 2 := by
  have total := Finset.card_le_card (rows_subset (z := z) roots)
  rw [List.toFinset_card_of_nodup (rows_nodup (candidate_data cand).1 sup hw hz roots)] at total
  exact (Nat.add_le_add_right total 24).trans (simple_budgets cand sup hw hz).1

theorem candidate_binary_budget {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1)) :
    ((rows n z T).map (k 2)).sum + 8 ≤ n.factorization 2 := by
  rw [sum_distinct _ _ (rows_nodup (candidate_data cand).1 sup hw hz roots)]
  have portion := Finset.sum_le_sum_of_subset (f := k 2) (rows_subset (z := z) roots)
  exact (Nat.add_le_add_right portion 8).trans
    (by simpa only [k, Nat.add_comm 1] using (simple_budgets cand sup hw hz).2)

private theorem cancel_marked {w C a m j s : ℕ} (hw : 0 < w)
    (budget : m+s+24 ≤ a) (used : j ≤ m)
    (span : w^(2^(a-1)) ≤ C^(2^j)) :
    w^(2^(23+(m-j)+s)) ≤ C := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) (Nat.zero_le C)
  rw [← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_right hw (Nat.pow_le_pow_right (by decide) (by omega))).trans span

/-- Nonresidue-scale primitive root identity; the exponent counts every
unmarked forward row plus every row of the seed and reverse forests.
The caller supplies the row factorizations only at forward vertices. -/
theorem candidate_primitive_gap {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (sup : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hw : 3967 < w) (hz : w < z) {T : Finset ℕ}
    (roots : T ⊆ children n (w^n.factorization w+1))
    (split : ∀ p ∈ (visits (kids n) T).toFinset,
      p+1 = (2^(k 2 p)*3967^(k 3967 p))*w^(k w p)*(∏ q ∈ kids n p, q))
    (root : 2*z*(∏ p ∈ T, p) = w^(2^(n.factorization 2-1))+1) :
    let ps := visits (kids n) T
    let j := ((ps.map (k w)).filter (· != 0)).length
    w^(2^(23+(ps.length-j)+((simpleVisits n z).length+(simpleVisits n 3967).length))) ≤
      1+2*z*(2^(ps.length+(ps.map (k 2)).sum) * 3967^(ps.map (k 3967)).sum) := by
  let ps := visits (kids n) T
  have simple_mem {p : ℕ} (h : p ∈ ps.toFinset) : p ∈ simple n :=
    simpleVisits_subset n w (List.mem_toFinset.mpr (forward_subset roots (List.mem_toFinset.mp h)))
  have span := roots_valuation_bound (b := k 2) (i := k 3967) (j := k w) (kids := kids n)
    (show 0 < w by omega) (by decide : 0 < 3967)
    (roots_subset_visits n T)
    (fun p hp => ⟨Nat.prime_two.factorization_pos_of_dvd (by omega : p+1 ≠ 0)
      (simple_shift_even (simple_mem hp)), split p hp⟩)
    (fun p hp q hq => ⟨visits_closed (fun _ h => child_simple (roots h)) hp hq,
      child_lt (simple_mem hp) hq⟩) root
  have budget := candidate_length_budget cand sup hw hz roots
  simp only [rows, List.length_append] at budget
  apply cancel_marked (by omega) budget _ span
  exact (List.length_filter_le ..).trans (by simp)

end Erdos1052DirectBudget
