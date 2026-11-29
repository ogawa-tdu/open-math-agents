import Std

/-! Bounds for gaps between degrees in a signed integer polynomial.
Terms may be unsorted, repeated, or zero. -/

namespace Erdos1052ExponentGap

abbrev Term := Nat × Int

def value (b : Nat) : List Term → Int
  | [] => 0
  | (d, c) :: ts => c * (b : Int) ^ d + value b ts

def coeffNorm : List Term → Nat
  | [] => 0
  | (_, c) :: ts => c.natAbs + coeffNorm ts

/-- Split the evaluated sum at an empty interval of degrees. -/
private theorem split_gap {b u v : Nat} (hb : 0 < b) (ts : List Term)
    (hterms : ∀ t ∈ ts, (2 : Int) ∣ t.2 ∧ (t.1 ≤ u ∨ v ≤ t.1)) :
    ∃ lo hi : Int, value b ts = lo + (b : Int)^v * hi ∧
      (2 : Int) ∣ lo ∧ lo.natAbs ≤ b^u * coeffNorm ts := by
  induction ts with
  | nil => exact ⟨0, 0, by simp [value], by simp, by simp [coeffNorm]⟩
  | cons t ts ih =>
    obtain ⟨d, c⟩ := t
    obtain ⟨hc, hd⟩ := hterms (d,c) (by simp)
    obtain ⟨lo, hi, heq, heven, hsize⟩ :=
      ih (fun t ht => hterms t (List.mem_cons_of_mem _ ht))
    rcases hd with hd | hd
    · refine ⟨c * (b : Int)^d + lo, hi, ?_, ?_, ?_⟩
      · simp only [value, heq, Int.add_assoc]
      · exact Int.dvd_add (Int.dvd_mul_of_dvd_left hc) heven
      · calc
          _ ≤ (c * (b : Int)^d).natAbs + lo.natAbs := Int.natAbs_add_le _ _
          _ ≤ b^u * c.natAbs + b^u * coeffNorm ts := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            exact Nat.add_le_add (by
              rw [Nat.mul_comm c.natAbs]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hd)) hsize
          _ = _ := (Nat.mul_add ..).symm
    · have hpow : (b : Int)^d = (b : Int)^v * (b : Int)^(d-v) := by
        rw [← Int.pow_add, Nat.add_sub_of_le hd]
      refine ⟨lo, c * (b : Int)^(d-v) + hi, ?_, heven, ?_⟩
      · simp only [value, heq, hpow, Int.mul_add]
        ac_rfl
      · exact Nat.le_trans hsize (Nat.mul_le_mul_left _ (by simp [coeffNorm]))

/-- If the coefficients are even and the polynomial evaluates to M(b^D+1)
with M odd, an empty interval (u,v) below D has b^(v-u) ≤ M + coeffNorm. -/
theorem gap_bound {b D M u v : Nat} (ts : List Term)
    (hb : 0 < b) (hM : ¬ (2 : Int) ∣ (M : Int)) (huv : u ≤ v) (hvD : v ≤ D)
    (heval : value b ts = (M : Int) * ((b : Int)^D + 1))
    (hterms : ∀ t ∈ ts, (2 : Int) ∣ t.2 ∧ (t.1 ≤ u ∨ v ≤ t.1)) :
    b^(v-u) ≤ M + coeffNorm ts := by
  obtain ⟨lo, hi, hsum, heven, hsize⟩ := split_gap hb ts hterms
  have hne : (M : Int) - lo ≠ 0 := by
    intro hz
    have h : (M : Int) = lo := by omega
    exact hM (h ▸ heven)
  have hpow : (b : Int)^D = (b : Int)^v * (b : Int)^(D-v) := by
    rw [← Int.pow_add, Nat.add_sub_of_le hvD]
  have hdvd : (b : Int)^v ∣ (M : Int) - lo := by
    refine ⟨hi - (M : Int) * (b : Int)^(D-v), ?_⟩
    rw [heval, hpow, Int.mul_add, Int.mul_one] at hsum
    rw [Int.mul_sub, ← Int.mul_left_comm (M : Int)]
    omega
  have hlow : b^v ≤ ((M : Int)-lo).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hu : 0 < b^u := Nat.pow_pos hb
  apply Nat.le_of_mul_le_mul_left (c := b^u) _ hu
  calc
    b^u * b^(v-u) = b^v := by rw [← Nat.pow_add, Nat.add_sub_of_le huv]
    _ ≤ ((M : Int)-lo).natAbs := hlow
    _ ≤ M + lo.natAbs := Int.natAbs_sub_le _ _
    _ ≤ b^u * M + b^u * coeffNorm ts := by
      apply Nat.add_le_add _ hsize
      simpa using Nat.mul_le_mul_right M hu
    _ = b^u * (M + coeffNorm ts) := (Nat.mul_add ..).symm


/-- Multiply the bounds for consecutive gaps. Only interior degrees need to be listed. -/
private theorem span_sorted {b D M : Nat} (ts : List Term)
    (hb : 0 < b) (hM : ¬ (2 : Int) ∣ (M : Int))
    (heval : value b ts = (M : Int) * ((b : Int)^D + 1))
    (heven : ∀ t ∈ ts, (2 : Int) ∣ t.2) (marks : List Nat)
    (hs : marks.Pairwise (· ≤ ·)) (u : Nat) (hu : u ≤ D)
    (cover : ∀ t ∈ ts, u < t.1 → t.1 < D → t.1 ∈ marks) :
    b^(D-u) ≤ (M + coeffNorm ts)^(marks.length+1) := by
  have hpos : 0 < M + coeffNorm ts := by
    by_cases hz : M = 0
    · simp [hz] at hM
    · omega
  induction marks generalizing u with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.pow_one]
    apply gap_bound ts hb hM hu (Nat.le_refl _) heval
    intro t ht
    refine ⟨heven t ht, ?_⟩
    by_cases h : t.1 ≤ u
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_not_gt (fun hD =>
        List.not_mem_nil (cover t ht (by omega) hD)))
  | cons a rest ih =>
    obtain ⟨hmin, hrest⟩ := List.pairwise_cons.mp hs
    by_cases hmid : u < a ∧ a < D
    · have hleft : b^(a-u) ≤ M + coeffNorm ts := by
        apply gap_bound ts hb hM (by omega) (by omega) heval
        intro t ht
        refine ⟨heven t ht, ?_⟩
        by_cases h : u < t.1 ∧ t.1 < a
        · have hm := List.mem_cons.mp (cover t ht h.1 (by omega))
          rcases hm with he | hx
          · omega
          · have := hmin _ hx
            omega
        · omega
      have hright := ih hrest a (by omega) (fun t ht ha hD => by
        rcases List.mem_cons.mp (cover t ht (by omega) hD) with he | hx
        · omega
        · exact hx)
      calc
        b^(D-u) = b^(D-a) * b^(a-u) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        _ ≤ (M + coeffNorm ts)^(rest.length+1) * (M + coeffNorm ts) :=
          Nat.mul_le_mul hright hleft
        _ = _ := (Nat.pow_succ ..).symm
    · have htail := ih hrest u hu (fun t ht hlo hhi => by
        rcases List.mem_cons.mp (cover t ht hlo hhi) with he | hx
        · omega
        · exact hx)
      exact Nat.le_trans htail (Nat.pow_le_pow_right hpos (by simp))

/-- Signed evaluation with an odd constant forces a bound on the full power.
The supplied list covers interior degrees and need not be sorted or duplicate-free. -/
theorem span_bound {b D M : Nat} (ts : List Term)
    (hb : 0 < b) (hM : ¬ (2 : Int) ∣ (M : Int))
    (heval : value b ts = (M : Int) * ((b : Int)^D + 1))
    (heven : ∀ t ∈ ts, (2 : Int) ∣ t.2) (degrees : List Nat)
    (cover : ∀ t ∈ ts, 0 < t.1 → t.1 < D → t.1 ∈ degrees) :
    b^D ≤ (M + coeffNorm ts)^(degrees.length+1) := by
  let cmp := fun x y : Nat => decide (x ≤ y)
  have sorted : (degrees.mergeSort cmp).Pairwise (· ≤ ·) := by
    have hs := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp [cmp]; omega) (by intro a b; simp [cmp]; omega) degrees
    simpa [cmp] using hs
  have h := span_sorted ts hb hM heval heven (degrees.mergeSort cmp) sorted 0
    (Nat.zero_le D) (fun t ht hp hD => List.mem_mergeSort.mpr (cover t ht hp hD))
  simpa using h


/-- Nonempty subset sums, one entry per choice of positions. -/
private def sums : List Nat → List Nat
  | [] => []
  | a :: as => a :: (sums as ++ (sums as).map (a + ·))

private theorem sums_count (as : List Nat) :
    (sums as).length + 1 = 2^as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [sums, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
    omega

private theorem sublist_sum {xs as : List Nat} (h : xs.Sublist as) :
    xs.sum = 0 ∨ xs.sum ∈ sums as := by
  induction h with
  | slnil => exact Or.inl rfl
  | cons a h ih =>
    rcases ih with hzero | hmem
    · exact Or.inl hzero
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ hmem))
  | cons_cons a h ih =>
    right
    rcases ih with hzero | hmem
    · simp [sums, hzero]
    · apply List.mem_cons_of_mem
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩

/-- When each exponent is the sum of a sublist of k marked row valuations,
the full span is bounded by the coefficient budget to the power 2^k. -/
theorem marked_span_bound {b D M : Nat} (ts : List Term)
    (hb : 0 < b) (hM : ¬ (2 : Int) ∣ (M : Int))
    (heval : value b ts = (M : Int) * ((b : Int)^D + 1))
    (heven : ∀ t ∈ ts, (2 : Int) ∣ t.2) (marks : List Nat)
    (support : ∀ t ∈ ts, ∃ xs : List Nat, xs.Sublist marks ∧ xs.sum = t.1) :
    b^D ≤ (M + coeffNorm ts)^(2^marks.length) := by
  rw [← sums_count marks]
  apply span_bound ts hb hM heval heven
  intro t ht hp _
  obtain ⟨xs, hs, hsum⟩ := support t ht
  rcases sublist_sum hs with hzero | hmem
  · omega
  · simpa only [hsum] using hmem

end Erdos1052ExponentGap
