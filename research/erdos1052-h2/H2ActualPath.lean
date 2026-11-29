import H2PathArithmetic
import H2SeedReceiver

/-! Recover the ordered list of actual quotients from the exterior prime path
in the distribution. The most recent quotient is at the head of the list. -/

namespace Erdos1052H2Path

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual
open Erdos1052H2SeedForest

theorem upstream_quotient {n : ℕ} (x y : ℕ) (h : upstream n x y) :
    y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x := by
  obtain ⟨_, lt, dv⟩ := h
  have eq := (Nat.div_mul_cancel dv).symm
  refine ⟨eq, ?_⟩
  have nonzero : (y + 1) / x ≠ 0 := by
    intro zero
    rw [zero, Nat.zero_mul] at eq
    omega
  have notOne : (y + 1) / x ≠ 1 := by
    intro one
    rw [one, Nat.one_mul] at eq
    omega
  generalize he : (y + 1) / x = k at nonzero notOne ⊢
  omega

private theorem quotient_even {x y c : ℕ} (xo : Odd x) (yo : Odd y)
    (eq : y + 1 = c * x) : Even c := by
  obtain ⟨u, hu⟩ := xo
  obtain ⟨v, hv⟩ := yo
  have xm : x % 2 = 1 := by omega
  have ym : (y + 1) % 2 = 0 := by omega
  rw [eq, Nat.mul_mod, xm, mul_one, Nat.mod_mod] at ym
  exact Nat.even_iff.mpr ym

private theorem simple_prime {n p : ℕ} (hs : p ∈ simple n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_simple hs).1

private theorem simple_odd {n p : ℕ} (hs : p ∈ simple n) : Odd p :=
  (simple_prime hs).odd_of_ne_two (mem_simple hs).2.1

/-- Every recorded edge quotient lies strictly below the prime at the end
of the current prefix. This also covers a zero-length path. -/
theorem trace_cofactors {n q r : ℕ} {cs : List ℕ} (qs : q ∈ simple n)
    (hp : Trace (upstream n) q r cs) :
    r ∈ simple n ∧ q ≤ r ∧ ∀ c ∈ cs, Even c ∧ 2 ≤ c ∧ c < r := by
  induction hp with
  | nil => exact ⟨qs, le_rfl, by simp⟩
  | @snoc x y cs path step ih =>
    obtain ⟨xs, qx, previous⟩ := ih
    have ys := step.1
    have xy := step.2.1
    let c := (y + 1) / x
    have eq : y + 1 = c * x := (upstream_quotient x y step).1
    have c2 : 2 ≤ c := (upstream_quotient x y step).2
    have x2 := (simple_prime xs).two_le
    have cy : c < y := by
      have h := Nat.mul_le_mul_left c x2
      omega
    refine ⟨ys, qx.trans xy.le, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with e | old
    · subst k
      exact ⟨quotient_even (simple_odd xs) (simple_odd ys) eq, c2, cy⟩
    · obtain ⟨evenK, lo, hi⟩ := previous k old
      exact ⟨evenK, lo, hi.trans xy⟩

private theorem prime_avoids_product {r c₀ : ℕ} (rp : r.Prime)
    (firstPos : 0 < c₀) (firstLt : c₀ < r) (cs : List ℕ)
    (small : ∀ c ∈ cs, 0 < c ∧ c < r) : ¬ r ∣ prodCoeff c₀ cs := by
  induction cs with
  | nil => exact fun h => (Nat.not_le_of_lt firstLt) (Nat.le_of_dvd firstPos h)
  | cons c cs ih =>
    have hc := small c List.mem_cons_self
    intro h
    rcases rp.dvd_mul.mp h with head | tail
    · exact (Nat.not_le_of_lt hc.2) (Nat.le_of_dvd hc.1 head)
    · exact ih (fun k hk => small k (List.mem_cons_of_mem _ hk)) tail

/-- Before multiplication by the terminal quotient, the numerator and
denominator of the normalized defect are relatively prime. -/
theorem reduced_defect {n q r z c₀ : ℕ} {cs : List ℕ}
    (qs : q ∈ simple n) (hp : Trace (upstream n) q r cs)
    (hq : q + 1 = c₀ * z) (firstPos : 0 < c₀) (firstLt : c₀ < q) :
    (prodCoeff c₀ cs).Coprime (defect cs) ∧ (prodCoeff c₀ cs).Coprime r := by
  obtain ⟨rs, qr, small⟩ := trace_cofactors qs hp
  have rp := simple_prime rs
  have havoid := prime_avoids_product rp firstPos (firstLt.trans_le qr) cs
    (fun c hc => ⟨by have h := (small c hc).2.1; omega, (small c hc).2.2⟩)
  have co : (prodCoeff c₀ cs).Coprime r := (rp.coprime_iff_not_dvd.mpr havoid).symm
  refine ⟨?_, co⟩
  have identity := hp.invariant hq (fun x y h => (upstream_quotient x y h).1)
  let g := (prodCoeff c₀ cs).gcd (defect cs)
  have gP : g ∣ prodCoeff c₀ cs := Nat.gcd_dvd_left _ _
  have gD : g ∣ defect cs := Nat.gcd_dvd_right _ _
  have gr : g ∣ r := by
    have hs := Nat.dvd_sub (dvd_mul_of_dvd_left gP z) gD
    rwa [← identity, Nat.add_sub_cancel] at hs
  have gOne := Nat.dvd_gcd gP gr
  rw [co.gcd_eq_one] at gOne
  exact Nat.eq_one_of_dvd_one gOne

/-- All numerical fields are tied to the same trace; changing the list or
terminal cannot silently change just one coefficient. -/
structure ActualCoefficients (n z q r b L : ℕ) (cs : List ℕ)
    (c₀ d A J : ℕ) : Prop where
  path : Trace (upstream n) q r cs
  initial : c₀ = (q + 1) / z
  initial_eq : q + 1 = c₀ * z
  initial_ge : 4 ≤ c₀
  initial_even : Even c₀
  members : ∀ c ∈ cs, Even c ∧ 2 ≤ c ∧ c < r
  terminal : d = (b ^ n.factorization b + 1) / r
  terminal_eq : b ^ n.factorization b + 1 = d * r
  terminal_multiple : L ∣ d
  terminal_even : Even d
  terminal_pos : 0 < d
  product : A = d * prodCoeff c₀ cs
  correction : J = d * defect cs
  additive : b ^ n.factorization b + 1 + J = A * z
  subtractive : b ^ n.factorization b + 1 = A * z - J
  normalized : (J : ℚ) / (A : ℚ) = reciprocalSum c₀ cs
  bounds : A ≤ c₀ * J ∧ c₀ * J < 2 * A
  gcd_AJ : A.gcd J = d
  gcd_Ashift : A.gcd (b ^ n.factorization b + 1) = d

private theorem assemble {n z q r b L : ℕ} {cs : List ℕ}
    (qs : q ∈ simple n) (zp : z.Prime) (z2 : z ≠ 2)
    (start : z ∣ q + 1) (large : 4 * z ≤ q + 1)
    (hp : Trace (upstream n) q r cs) (L_even : Even L)
    (stop : L * r ∣ b ^ n.factorization b + 1) :
    ∃ c₀ d A J, ActualCoefficients n z q r b L cs c₀ d A J := by
  let c₀ := (q + 1) / z
  have hq : q + 1 = c₀ * z := (Nat.div_mul_cancel start).symm
  have firstGe : 4 ≤ c₀ := by
    by_contra! bad
    have h := (Nat.mul_lt_mul_right zp.pos).mpr bad
    omega
  have firstLt : c₀ < q := by
    have h := Nat.mul_le_mul_left c₀ zp.two_le
    omega
  have firstEven := quotient_even (zp.odd_of_ne_two z2) (simple_odd qs) hq
  obtain ⟨rs, _, members⟩ := trace_cofactors qs hp
  have rp := simple_prime rs
  obtain ⟨s, hs⟩ := stop
  let d := L * s
  have hd : b ^ n.factorization b + 1 = d * r := hs.trans (by dsimp [d]; ac_rfl)
  have dpos : 0 < d := by
    by_contra! h
    have hd0 : d = 0 := by omega
    simp [hd0] at hd
  have hterm : d = (b ^ n.factorization b + 1) / r := by
    rw [hd, Nat.mul_div_cancel _ rp.pos]
  have dv : L ∣ d := ⟨s, rfl⟩
  have de : Even d := L_even.mul_right s
  obtain ⟨heq, hsub⟩ := endpoint hp hq upstream_quotient hd
  obtain ⟨cD, cr⟩ := reduced_defect qs hp hq (by omega) firstLt
  refine ⟨c₀, d, d * prodCoeff c₀ cs, d * defect cs,
    ⟨hp, rfl, hq, firstGe, firstEven, members, hterm, hd, dv, de, dpos,
      rfl, rfl, heq, hsub, endpoint_ratio (by omega) dpos cs
        (fun c hc => (members c hc).2.1), endpoint_bounds hp upstream_quotient
        (by omega) dpos, ?_, ?_⟩⟩
  · rw [Nat.gcd_mul_left, cD.gcd_eq_one, Nat.mul_one]
  · rw [hd, Nat.gcd_mul_left, cr.gcd_eq_one, Nat.mul_one]

/-- Candidate-to-coefficients bridge for the non-direct Fermat branch. All
additional hypotheses match the archived candidate_fermat_terminal theorem.
In particular the path construction itself needs neither H=2 nor a bound on
the simple suppliers' valuations. -/
theorem candidate_actual_coefficients {n w z : ℕ}
    (candidate : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (zmod : z % 3 = 2) (hz : z = 2 ^ (n.factorization 2) + 1)
    (wz : ¬z ∣ 1 + w ^ n.factorization w) :
    ∃ q r b L cs c₀ d A J,
      q ∈ simple n ∧ q ∉ inside n z ∧ r ∈ simple n ∧ r ∉ inside n z ∧ q ≤ r ∧
      ((b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) ∧
      ActualCoefficients n z q r b L cs c₀ d A J := by
  obtain ⟨zp, z2, _⟩ := (hS z).mp (by simp)
  obtain ⟨q, qs, qo, start, large, r, rs, ro, qr, reach, terminal⟩ :=
    candidate_fermat_terminal candidate hS zmod hz wz
  obtain ⟨cs, path⟩ := Trace.of_reflTransGen reach
  rcases terminal with first | second
  · obtain ⟨c₀, d, A, J, cert⟩ :=
      assemble (b := 3967) qs zp z2 start large path (by decide : Even 3968) first
    exact ⟨q, r, 3967, 3968, cs, c₀, d, A, J, qs, qo, rs, ro, qr,
      Or.inl ⟨rfl, rfl⟩, cert⟩
  · obtain ⟨c₀, d, A, J, cert⟩ :=
      assemble (b := w) qs zp z2 start large path (by decide : Even 2) second
    exact ⟨q, r, w, 2, cs, c₀, d, A, J, qs, qo, rs, ro, qr,
      Or.inr ⟨rfl, rfl⟩, cert⟩

/-- Each actual simple prime occurs with multiplicity at most one in each
shift of a support prime. Hence the terminal cannot occur again in its
own quotient, even when the size comparison with that quotient is unknown. -/
theorem terminal_not_dvd_quotient {n r b d : ℕ}
    (perf : ByUnitaryProduct n) (rs : r ∈ simple n) (bs : b ∈ n.primeFactors)
    (terminal : b ^ n.factorization b + 1 = d * r) : ¬ r ∣ d := by
  have info := mem_simple rs
  have rp := simple_prime rs
  let weight := fun p : ℕ => (1 + p ^ n.factorization p).factorization r
  have total : (∑ p ∈ n.primeFactors, weight p) = 1 := by
    change (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r) = 1
    rw [Erdos1052SeedFactors.valuation_sum perf info.2.1, info.2.2]
  have sub : ({b} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr bs
  have single : weight b ≤ 1 := by
    simpa only [Finset.sum_singleton, total] using
      (Finset.sum_le_sum_of_subset (f := weight) sub)
  rintro ⟨k, hk⟩
  have square : r ^ 2 ∣ 1 + b ^ n.factorization b := by
    refine ⟨k, ?_⟩
    rw [Nat.add_comm 1, terminal, hk, pow_two]
    ac_rfl
  have high : 2 ≤ weight b :=
    (rp.pow_dvd_iff_le_factorization (by omega : 1 + b ^ n.factorization b ≠ 0)).mp square
  omega

theorem ActualCoefficients.avoids_terminal {n w z q r b L c₀ d A J : ℕ}
    {cs : List ℕ} (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (candidate : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967, w, z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (qs : q ∈ simple n) (choice : (b = 3967 ∧ L = 3968) ∨ (b = w ∧ L = 2)) :
    ¬ r ∣ d ∧ ¬ r ∣ A := by
  have perf := (candidate_data candidate).1
  have mb : b ∈ ({3967, w, z} : Finset ℕ) := by
    rcases choice with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  obtain ⟨bp, _, bsquare⟩ := (hS b).mp mb
  have bdiv : b ∣ n := dvd_trans (show b ∣ b ^ 2 by simp [pow_two]) bsquare
  have bs := Nat.mem_primeFactors.mpr ⟨bp, bdiv, perf.2.ne'⟩
  have rs := (trace_cofactors qs cert.path).1
  have nrd := terminal_not_dvd_quotient perf rs bs cert.terminal_eq
  have zp := ((hS z).mp (by simp)).1
  have firstLt : c₀ < q := by
    have ge := cert.initial_ge
    have h := Nat.mul_le_mul_left c₀ zp.two_le
    have eq := cert.initial_eq
    omega
  have cop := (reduced_defect qs cert.path cert.initial_eq (by have h := cert.initial_ge; omega)
    firstLt).2
  refine ⟨nrd, ?_⟩
  rw [cert.product]
  intro bad
  rcases (simple_prime rs).dvd_mul.mp bad with h | h
  · exact nrd h
  · exact ((simple_prime rs).coprime_iff_not_dvd.mp cop.symm) h

/-- The separate direct-supply branch has exactly zero correction. -/
theorem direct_actual_coefficients {z w f : ℕ} (div : z ∣ 1+w^f) :
    ∃ A J : ℕ, A = (w^f+1)/z ∧ J = 0 ∧ w^f+1+J = A*z ∧ w^f+1 = A*z-J := by
  have divides : z ∣ w^f+1 := by simpa only [Nat.add_comm 1] using div
  have eq := (Nat.div_mul_cancel divides).symm
  exact ⟨_, 0, rfl, rfl, by simpa only [Nat.add_zero] using eq,
    by simpa only [Nat.sub_zero] using eq⟩

end Erdos1052H2Path
