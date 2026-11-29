import H2CofactorSupport

/-! Charge the shifted rows of the prime divisors of the actual A, in addition
to A itself and the seven fixed rows. All supplier rows are distinct. -/

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual Erdos1052H2SeedForest

def simpleCofactors (n A : ℕ) : Finset ℕ := (simple n \ seven).filter (· ∣ A)

private abbrev budgetRow (n p : ℕ) := 1 + p ^ n.factorization p

private def terminalFrom (q : ℕ) : List ℕ → ℕ
  | [] => q
  | c :: cs => c * terminalFrom q cs - 1

private def verticesFrom (q : ℕ) : List ℕ → Finset ℕ
  | [] => {q}
  | c :: cs => insert (terminalFrom q (c :: cs)) (verticesFrom q cs)

private theorem PathVertices.canonical {n q r : ℕ} {cs : List ℕ} {V : Finset ℕ}
    (path : PathVertices n q r cs V) : r = terminalFrom q cs ∧ V = verticesFrom q cs := by
  induction path with
  | start => exact ⟨rfl,rfl⟩
  | @extend x y cs V pre step ih =>
    have eq := (upstream_quotient x y step).1
    have yend : y = terminalFrom q (((y+1)/x) :: cs) := by
      change y = (y+1)/x * terminalFrom q cs - 1
      rw [←ih.1, ←eq]
      omega
    exact ⟨yend, by
      change insert y V = insert (terminalFrom q (((y+1)/x) :: cs)) (verticesFrom q cs)
      exact congrArg₂ Insert.insert yend ih.2⟩

theorem PathVertices.set_unique {n q r : ℕ} {cs : List ℕ} {V W : Finset ℕ}
    (v : PathVertices n q r cs V) (w : PathVertices n q r cs W) : V=W :=
  v.canonical.2.trans w.canonical.2.symm

private theorem simpleCofactors_spec {n A p : ℕ} (hp : p ∈ simpleCofactors n A) :
    p ∈ simple n ∧ p ∉ seven ∧ p ∣ A := by
  obtain ⟨mem, div⟩ := Finset.mem_filter.mp hp
  obtain ⟨ps, not7⟩ := Finset.mem_sdiff.mp mem
  exact ⟨ps,not7,div⟩

/-- The rows of any group of genuine simple vertices outside the selected
path and seven can be charged simultaneously. -/
theorem ActualCoefficients.off_path_row_divisor {n w z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2))
    (C : Finset ℕ) (spec : ∀ s ∈ C, s ∈ simple n ∧ s ∉ seven)
    (avoids : ∀ V, PathVertices n q r cs V → ∀ s ∈ C, s ∉ V) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧
      (2^22 * 3 * 5 * 7 * 19) * A * z^2 * (∏ x ∈ V, x) *
        (∏ s ∈ C, (s+1)) ∣ n := by
  classical
  obtain ⟨perf, sm, _, _⟩ := candidate_data cand
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  have zlarge : 7756 ≤ z := by
    obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gap,_⟩ := cand
    exact (gap z ((sup z).mpr ⟨zp,z2,zsq⟩) (by rintro rfl; norm_num at zm)).1
  have large : 607 < q := by
    have step := Nat.mul_le_mul_right z cert.initial_ge
    have eq := cert.initial_eq
    omega
  have bmem : b ∈ ({3967,w,z} : Finset ℕ) := by
    rcases choice with h|h <;> simp [h.1]
  obtain ⟨bp,b2,bsq⟩ := (hS b).mp bmem
  have bs := Nat.mem_primeFactors.mpr
    ⟨bp,(dvd_pow_self b (by decide : 2 ≠ 0)).trans bsq,perf.2.ne'⟩
  have brep := (bp.pow_dvd_iff_le_factorization perf.2.ne').mp bsq
  have bns : b ∉ simple n := by
    intro s
    have one := (mem_simple s).2.2
    omega
  obtain ⟨V, visits, _, _, sim, _, rows, _, _, _⟩ := cert.supplier_rows cand qs bs brep
  let P := insert b V
  let K := insert 2 seven
  have psub : P ⊆ n.primeFactors :=
    Finset.insert_subset bs (fun p hp => (mem_simple (sim hp)).1)
  have tdiv : 2 ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero] at hz
    omega
  have km : K ⊆ n.primeFactors \ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | small
    · exact Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,tdiv,perf.2.ne'⟩,
        fun h => (Finset.mem_insert.mp h).elim (fun e => b2 e.symm)
          (fun v => (mem_simple (sim v)).2.1 rfl)⟩
    · refine Finset.mem_sdiff.mpr ⟨(mem_simple (sm small)).1, ?_⟩
      intro h
      rcases Finset.mem_insert.mp h with eb | v
      · exact bns (eb ▸ sm small)
      · have lo := visits.lower.2 p v
        simp [seven] at small
        omega
  have cm : C ⊆ n.primeFactors \ P := by
    intro s hs
    have ss := spec s hs
    refine Finset.mem_sdiff.mpr ⟨(mem_simple ss.1).1, ?_⟩
    intro h
    rcases Finset.mem_insert.mp h with eb | v
    · exact bns (eb ▸ ss.1)
    · exact avoids V visits s hs v
  have disj : Disjoint K C := Finset.disjoint_left.mpr (by
    intro s sk sc
    have ss := spec s sc
    exact (Finset.mem_insert.mp sk).elim (mem_simple ss.1).2.1 ss.2)
  have sub : K ∪ C ⊆ n.primeFactors \ P := Finset.union_subset km cm
  have sevenprod : (∏ p ∈ seven, budgetRow n p) = 16735272960 := by
    calc
      _ = ∏ p ∈ seven, (1 + p) := Finset.prod_congr rfl
            (fun p hp => by simp only [budgetRow, (mem_simple (sm hp)).2.2, pow_one])
      _ = _ := by decide
  have fixedprod : (∏ p ∈ K, budgetRow n p) = z * 16735272960 := by
    rw [show K = insert 2 seven from rfl, Finset.prod_insert (by decide : 2 ∉ seven), sevenprod]
    exact congrArg (· * 16735272960) ((Nat.add_comm _ _).trans hz.symm)
  have simpleprod : (∏ p ∈ C, budgetRow n p) = ∏ p ∈ C, (p+1) :=
    Finset.prod_congr rfl (fun p hp => by simp only [budgetRow, (mem_simple (spec p hp).1).2.2,
      pow_one, Nat.add_comm 1 p])
  have remDiv := Finset.prod_dvd_prod_of_subset _ _ (budgetRow n) sub
  rw [Finset.prod_union disj, fixedprod, simpleprod] at remDiv
  obtain ⟨k,hk⟩ := remDiv
  have balance : (A*z*(∏ x ∈ V,x)) * (∏ p ∈ n.primeFactors \ P, budgetRow n p) = 2*n := by
    rw [← rows, Nat.mul_comm, Finset.prod_sdiff psub]
    exact perf.1
  refine ⟨V, visits, k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
  rw [← balance, hk]
  change _ = 2 * ((2 ^ 22 * 3 * 5 * 7 * 19) * A * z ^ 2 * (∏ x ∈ V, x) *
    (∏ p ∈ C, (p + 1)) * k)
  ring

theorem ActualCoefficients.cofactor_row_divisor {n w z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) :
    ∃ V : Finset ℕ, PathVertices n q r cs V ∧
      (2^22 * 3 * 5 * 7 * 19) * A * z^2 * (∏ x ∈ V, x) *
        (∏ s ∈ simpleCofactors n A, (s+1)) ∣ n := by
  have bmem : b ∈ ({3967,w,z} : Finset ℕ) := by
    rcases choice with h|h <;> simp [h.1]
  obtain ⟨bp,_,bsq⟩ := (hS b).mp bmem
  have nn := (candidate_data cand).1.2.ne'
  have bm := Nat.mem_primeFactors.mpr
    ⟨bp,(dvd_pow_self b (by decide : 2 ≠ 0)).trans bsq,nn⟩
  obtain ⟨T,vt,_,_,_,_,_,_,off,_⟩ := cert.supplier_rows cand qs bm
    ((bp.pow_dvd_iff_le_factorization nn).mp bsq)
  apply cert.off_path_row_divisor cand hS zm hz qs choice (simpleCofactors n A)
    (fun p hp => ⟨(simpleCofactors_spec hp).1,(simpleCofactors_spec hp).2.1⟩)
  intro V vv s hs
  rw [vv.set_unique vt]
  exact fun h => off s h (simpleCofactors_spec hs).2.2

/-- The full valuation charge is at least the number of distinct additional
simple cofactor primes, since each simple prime is odd. -/
theorem cofactor_count_le_weight (n A : ℕ) :
    (simpleCofactors n A).card ≤ ∑ p ∈ simpleCofactors n A, (p+1).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  have s := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) (Erdos1052SeedFactors.simple_shift_even s)

/-- Two-adic consequence of the integral disjoint-row divisor. -/
theorem binary_budget_of_row_divisor {n z A : ℕ} {V C : Finset ℕ} (nn : n ≠ 0)
    (full : (2^22 * 3 * 5 * 7 * 19) * A * z^2 * (∏ x ∈ V,x) *
      (∏ s ∈ C, (s+1)) ∣ n) :
    A.factorization 2 + (∑ p ∈ C, (p+1).factorization 2) + 22 ≤ n.factorization 2 := by
  let prod := ∏ p ∈ C, (p+1)
  have reduced : 2^22 * A * prod ∣ n := by
    apply dvd_trans _ full
    refine ⟨(3*5*7*19)*z^2*(∏ p ∈ V,p), ?_⟩
    dsimp only [prod]
    ring
  have positive := Nat.pos_of_dvd_of_pos reduced (Nat.pos_of_ne_zero nn)
  have pn : prod ≠ 0 := by intro eq; simp [eq] at positive
  have an : A ≠ 0 := by intro eq; simp [eq] at positive
  have wt := (Nat.factorization_le_iff_dvd positive.ne' nn).mpr reduced 2
  have pexp : prod.factorization 2 = ∑ p ∈ C, (p+1).factorization 2 := by
    dsimp only [prod]
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have two : (2^22 : ℕ).factorization 2 = 22 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self]
    norm_num
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) an) pn, Finsupp.add_apply,
    Nat.factorization_mul (by decide) an, Finsupp.add_apply, two, pexp] at wt
  omega

theorem ActualCoefficients.cofactor_binary_budget {n w z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) :
    A.factorization 2 + (∑ p ∈ simpleCofactors n A, (p+1).factorization 2) + 22
        ≤ n.factorization 2 ∧
    A.factorization 2 + (simpleCofactors n A).card + 22 ≤ n.factorization 2 := by
  obtain ⟨V, _, full⟩ := cert.cofactor_row_divisor cand hS zm hz qs choice
  have wt := binary_budget_of_row_divisor (candidate_data cand).1.2.ne' full
  have le := cofactor_count_le_weight n A
  omega

/-- Substituting the forced power of two in A charges the path length
and the off-path simple cofactor rows without counting either twice. -/
theorem ActualCoefficients.cofactor_path_budget {n w z q r b L c₀ d A J k : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zm : z % 3 = 2) (hz : z = 2 ^ n.factorization 2 + 1)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2))
    (kL : 2^k ∣ L) :
    cs.length + 23 + k + (∑ p ∈ simpleCofactors n A, (p+1).factorization 2) ≤ n.factorization 2 := by
  have wt := (cert.cofactor_binary_budget cand hS zm hz qs choice).1
  have an : A ≠ 0 := by
    obtain ⟨V, _, full⟩ := cert.cofactor_row_divisor cand hS zm hz qs choice
    intro eq
    have nn := (candidate_data cand).1.2.ne'
    simp [eq, nn] at full
  have hlen : 2 ^ k * 2 ^ (cs.length+1) ∣ A :=
    dvd_trans (Nat.mul_dvd_mul kL dvd_rfl) cert.path_power_divisor
  have hpow : 2 ^ (k + (cs.length+1)) ∣ A := by rwa [pow_add]
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization an).mp hpow
  omega

end Erdos1052H2Path

#print axioms Erdos1052H2Path.ActualCoefficients.cofactor_row_divisor
#print axioms Erdos1052H2Path.ActualCoefficients.cofactor_binary_budget

#print axioms Erdos1052H2Path.ActualCoefficients.cofactor_path_budget
