import H2ActualPath

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual Erdos1052H2SeedForest

/-- The visited vertices with the very same ordered edge quotients as the trace. -/
inductive PathVertices (n q : ℕ) : ℕ → List ℕ → Finset ℕ → Prop
  | start : PathVertices n q q [] {q}
  | extend {x y : ℕ} {cs : List ℕ} {V : Finset ℕ} (before : PathVertices n q x cs V)
      (step : upstream n x y) : PathVertices n q y (((y + 1) / x) :: cs) (insert y V)

private abbrev row (n x : ℕ) := 1 + x ^ n.factorization x

private theorem trace_rows {n z q r c₀ : ℕ} {cs : List ℕ} (qs : q ∈ simple n)
    (path : Trace (upstream n) q r cs) (start : q + 1 = c₀ * z) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧ V ⊆ simple n ∧
      (∀ x ∈ V, x ≤ r) ∧ V.card = cs.length + 1 ∧ q ∈ V ∧ r ∈ V ∧
      (∏ x ∈ V, row n x) * r = prodCoeff c₀ cs * z * (∏ x ∈ V, x) := by
  induction path with
  | nil =>
    refine ⟨{q}, .start, Finset.singleton_subset_iff.mpr qs, by simp, by simp,
      by simp, by simp, ?_⟩
    simp only [Finset.prod_singleton, prodCoeff, row, (mem_simple qs).2.2, pow_one]
    rw [Nat.add_comm 1 q, start]
  | @snoc x y cs pre step ih =>
    obtain ⟨V, trace, sub, prior, size, qV, xV, balance⟩ := ih
    have xy := step.2.1
    have fresh : y ∉ V := fun h => (Nat.not_le_of_lt xy) (prior y h)
    have ys := step.1
    have fac := (upstream_quotient x y step).1
    have ry : row n y = ((y + 1) / x) * x := by
      simpa only [row, (mem_simple ys).2.2, pow_one, Nat.add_comm 1 y] using fac
    refine ⟨insert y V, trace.extend step, Finset.insert_subset ys sub, ?_, ?_,
      Finset.mem_insert_of_mem qV, Finset.mem_insert_self _ _, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with e | old
      · exact e.le
      · exact (prior k old).trans xy.le
    · simp [fresh, size]
    · rw [Finset.prod_insert fresh, Finset.prod_insert fresh, ry]
      change ((y + 1) / x * x * (∏ k ∈ V, row n k)) * y =
        ((y + 1) / x * prodCoeff c₀ cs) * z * (y * ∏ k ∈ V, k)
      calc
        _ = ((y + 1) / x * y) * ((∏ k ∈ V, row n k) * x) := by ac_rfl
        _ = _ := by rw [balance]; ac_rfl

/-- Exact main and complementary rows. In particular the whole product of
all path primes and the initial z has already been spent in the selected rows. -/
theorem ActualCoefficients.row_packing {n z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J) (perf : ByUnitaryProduct n)
    (qs : q ∈ simple n) (bs : b ∈ n.primeFactors) (bns : b ∉ simple n) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧ V ⊆ simple n ∧ V.card = cs.length + 1 ∧
      q ∈ V ∧ r ∈ V ∧
      (∏ p ∈ insert b V, (1 + p ^ n.factorization p)) = A * z * (∏ p ∈ V, p) ∧
      (A * z * (∏ p ∈ V, p)) * (∏ p ∈ n.primeFactors \ insert b V, (1 + p ^ n.factorization p)) = 2 * n := by
  obtain ⟨V, visits, sub, _, card, qV, rV, balance⟩ := trace_rows qs cert.path cert.initial_eq
  have hb : b ∉ V := fun h => bns (sub h)
  have sub' : insert b V ⊆ n.primeFactors := Finset.insert_subset bs (fun p hp => (mem_simple (sub hp)).1)
  have eq : (∏ p ∈ insert b V, row n p) = A * z * (∏ p ∈ V, p) := by
    rw [Finset.prod_insert hb]
    have term : row n b = d * r := (Nat.add_comm _ _).trans cert.terminal_eq
    calc
      _ = d * ((∏ k ∈ V, row n k) * r) := by rw [term]; ac_rfl
      _ = _ := by rw [balance, cert.product]; ac_rfl
  refine ⟨V, visits, sub, card, qV, rV, eq, ?_⟩
  rw [← eq, Nat.mul_comm, Finset.prod_sdiff sub']
  exact perf.1


/-- Vertices increase from the actual initial donor, even for the empty edge list. -/
theorem PathVertices.lower {n q r : ℕ} {cs : List ℕ} {V : Finset ℕ}
    (v : PathVertices n q r cs V) : q ≤ r ∧ ∀ p ∈ V, q ≤ p := by
  induction v with
  | start => simp
  | @extend x y cs V old step ih =>
    have top := ih.1.trans step.2.1.le
    refine ⟨top, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact top
    · exact ih.2 _ h

/-- The binary source and all seven prescribed small primes lie outside the
selected rows. Their shifted rows contribute a second seed and an exact
fixed factor; division by the leading 2 of the unitary-perfect identity is exact. -/
theorem ActualCoefficients.small_row_budget {n w z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧ V ⊆ simple n ∧ V.card = cs.length + 1 ∧
      q ∈ V ∧ r ∈ V ∧ (2 ^ 22 * 3 * 5 * 7 * 19) * A * z ^ 2 * (∏ p ∈ V, p) ∣ n := by
  obtain ⟨perf, small, _, _⟩ := candidate_data cand
  obtain ⟨zp, z2, zsq⟩ := (hS z).mp (by simp)
  have zlarge : 7756 ≤ z := by
    obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gap,_⟩ := cand
    exact (gap z ((sup z).mpr ⟨zp, z2, zsq⟩) (by rintro rfl; norm_num at zm)).1
  have large : 607 < q := by
    have h := Nat.mul_le_mul_right z cert.initial_ge
    have eq := cert.initial_eq
    omega
  have bsS : b ∈ ({3967, w, z} : Finset ℕ) := by
    rcases choice with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  obtain ⟨bp, b2, bsq⟩ := (hS b).mp bsS
  have bs := Nat.mem_primeFactors.mpr ⟨bp, dvd_trans (dvd_pow_self b (by decide : 2 ≠ 0)) bsq,perf.2.ne'⟩
  have bns : b ∉ simple n := by
    intro sm
    have h := (bp.pow_dvd_iff_le_factorization perf.2.ne').mp bsq
    have e := (mem_simple sm).2.2
    omega
  obtain ⟨V, visits, sub, card, qV, rV, _, balance⟩ := cert.row_packing perf qs bs bns
  refine ⟨V, visits, sub, card, qV, rV, ?_⟩
  have twoD : 2 ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero] at hz
    omega
  have rem : insert 2 seven ⊆ n.primeFactors \ insert b V := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | sm
    · exact Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoD,perf.2.ne'⟩,
        fun h => (Finset.mem_insert.mp h).elim (fun eq => b2 eq.symm)
          (fun inside => (mem_simple (sub inside)).2.1 rfl)⟩
    · refine Finset.mem_sdiff.mpr ⟨(mem_simple (small sm)).1, ?_⟩
      rintro hi
      rcases Finset.mem_insert.mp hi with rfl | v
      · exact bns (small sm)
      · have lower := visits.lower.2 p v
        simp [seven] at sm
        omega
  have sevenprod : (∏ p ∈ seven, row n p) = 16735272960 := by
    calc
      _ = ∏ p ∈ seven, (1 + p) := Finset.prod_congr rfl (fun p hp => by
        simp only [row, (mem_simple (small hp)).2.2, pow_one])
      _ = _ := by decide
  have twonot : 2 ∉ seven := by decide
  have fixeddiv := Finset.prod_dvd_prod_of_subset _ _ (row n) rem
  rw [Finset.prod_insert twonot, sevenprod, show row n 2 = z from (Nat.add_comm _ _).trans hz.symm] at fixeddiv
  obtain ⟨k, h⟩ := fixeddiv
  refine ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
  rw [← balance]
  change A * z * (∏ p ∈ V, p) * (∏ p ∈ n.primeFactors \ insert b V, row n p) = _
  rw [h]
  ring

#print axioms ActualCoefficients.row_packing
#print axioms ActualCoefficients.small_row_budget

private theorem even_coefficients {c₀ : ℕ} (e₀ : Even c₀) (cs : List ℕ)
    (even : ∀ k ∈ cs, Even k) : 2 ^ (cs.length + 1) ∣ prodCoeff c₀ cs := by
  induction cs with
  | nil => simpa [prodCoeff] using even_iff_two_dvd.mp e₀
  | cons c cs ih =>
    have leg := ih (fun k hk => even k (List.mem_cons_of_mem _ hk))
    have curr := even_iff_two_dvd.mp (even c List.mem_cons_self)
    change 2 ^ ((cs.length + 1) + 1) ∣ c * prodCoeff c₀ cs
    rw [pow_succ, Nat.mul_comm (2 ^ _)]
    exact Nat.mul_dvd_mul curr leg

/-- Each genuine edge and the initial quotient already contribute a factor of
2. The full terminal multiplier L can be retained without estimating its size. -/
theorem ActualCoefficients.path_power_divisor {n z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J) :
    L * 2 ^ (cs.length + 1) ∣ A := by
  rw [cert.product]
  exact Nat.mul_dvd_mul cert.terminal_multiple
    (even_coefficients cert.initial_even cs (fun k hk => (cert.members k hk).1))

/-- Quantitative form for path length and the terminal branch. In the 3967
case k=7; in the w case k=1. -/
theorem ActualCoefficients.path_length_budget {n w z q r b L c₀ d A J k : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2))
    (kL : 2 ^ k ∣ L) :
    22 + A.factorization 2 ≤ n.factorization 2 ∧ cs.length + 23 + k ≤ n.factorization 2 := by
  obtain ⟨V, _, _, _, _, _, packed⟩ := cert.small_row_budget cand hS zm hz qs choice
  have npos := (candidate_data cand).1.2
  have first : 2 ^ 22 * A ∣ n := by
    apply dvd_trans _ packed
    refine ⟨3 * 5 * 7 * 19 * z ^ 2 * (∏ p ∈ V, p), ?_⟩
    ac_rfl
  have Apos : A ≠ 0 := by
    intro zero
    rw [zero, mul_zero, zero_dvd_iff] at first
    omega
  have hnow : 2 ^ A.factorization 2 ∣ A :=
    (Nat.prime_two.pow_dvd_iff_le_factorization Apos).mpr le_rfl
  have hlen : 2 ^ k * 2 ^ (cs.length + 1) ∣ A :=
    dvd_trans (Nat.mul_dvd_mul kL dvd_rfl) cert.path_power_divisor
  have hk : 2 ^ (k + (cs.length + 1)) ∣ A := by rwa [pow_add]
  have bound (j : ℕ) (hj : 2 ^ j ∣ A) : 22 + j ≤ n.factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization npos.ne').mp
    rw [pow_add]
    exact dvd_trans (Nat.mul_dvd_mul dvd_rfl hj) first
  have hb := bound _ hk
  exact ⟨bound _ hnow, by omega⟩

#print axioms ActualCoefficients.path_power_divisor
#print axioms ActualCoefficients.path_length_budget
end Erdos1052H2Path
