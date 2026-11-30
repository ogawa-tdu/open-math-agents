import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cut at active simple rows of a Fermat-seed forest.  The root and
individual rows retain their exact cofactors.  A permutation records that
every retained row and every boundary prime is supplied with its original
multiplicity.  The candidate classification and choice of active rows are
outside this module. -/

namespace Erdos1052FermatBoundary

/-- Factorizations at the root and all active rows, with the edge multiset
split into the active vertices and the boundary upon multiplication. -/
structure Cut (z g : ℕ) where
  rows : List ℕ
  roots : List ℕ
  boundary : List ℕ
  children : ℕ → List ℕ
  label : ℕ → ℕ
  cofactor : ℕ → ℕ
  rootCofactor : ℕ
  rootRow : z ^ g + 1 = rootCofactor * roots.prod
  simpleRow : ∀ p ∈ rows, p + 1 = cofactor p * z ^ label p * (children p).prod
  ownership : (roots ++ rows.flatMap children).Perm (rows ++ boundary)

def Cut.mass {z g : ℕ} (cut : Cut z g) : ℕ := (cut.rows.map cut.label).sum

def Cut.coeff {z g : ℕ} (cut : Cut z g) : ℕ :=
  cut.rootCofactor * (cut.rows.map cut.cofactor).prod * cut.boundary.prod

private theorem rows_product {z : ℕ} (xs : List ℕ)
    (c k : ℕ → ℕ) (ch : ℕ → List ℕ)
    (rows : ∀ p ∈ xs, p + 1 = c p * z ^ k p * (ch p).prod) :
    (xs.map (fun p => p + 1)).prod =
      (xs.map c).prod * z ^ (xs.map k).sum * (xs.flatMap ch).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have head := rows p (by simp)
    have tail := ih (fun q hq => rows q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.flatMap_cons,
      List.prod_append, pow_add]
    rw [head, tail]
    ring

/-- Exact integral cancellation, including all unselected simple factors. -/
theorem Cut.balance {z g : ℕ} (cut : Cut z g) :
    z ^ cut.mass * (cut.coeff * cut.rows.prod) =
      (z ^ g + 1) * (cut.rows.map (fun p => p + 1)).prod := by
  have edges := cut.ownership.prod_eq
  simp only [List.prod_append] at edges
  rw [cut.rootRow, rows_product cut.rows cut.cofactor cut.label cut.children cut.simpleRow]
  unfold Cut.coeff Cut.mass
  calc
    _ = (cut.rootCofactor * (cut.rows.map cut.cofactor).prod *
        z ^ (cut.rows.map cut.label).sum) * (cut.rows.prod * cut.boundary.prod) := by ring
    _ = _ := by rw [← edges]; ring

private theorem products_positive (xs : List ℕ) (pos : ∀ q ∈ xs, 0 < q) :
    0 < xs.prod ∧ xs.prod ≤ (xs.map (fun q => q + 1)).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    obtain ⟨hh, hle⟩ := ih (fun y hy => pos y (by simp [hy]))
    have hq := pos q (by simp)
    exact ⟨Nat.mul_pos hq hh, Nat.mul_le_mul (show q ≤ q + 1 by omega) hle⟩

/-- A product version of the union bound, without division or rounding. -/
private theorem product_gap (p : ℕ) (xs : List ℕ) (low : ∀ q ∈ xs, p ≤ q) :
    p * (xs.map (fun q => q + 1)).prod ≤
      p * xs.prod + xs.length * (xs.map (fun q => q + 1)).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    let P := (xs.map (fun y => y + 1)).prod
    have tail := ih (fun y hy => low y (by simp [hy]))
    change p * P ≤ p * xs.prod + xs.length * P at tail
    have hq := low q (by simp)
    change p * ((q + 1) * P) ≤ p * (q * xs.prod) + (xs.length + 1) * ((q + 1) * P)
    calc
      _ = q * (p * P) + p * P := by ring
      _ ≤ q * (p * xs.prod + xs.length * P) + q * P :=
        Nat.add_le_add (Nat.mul_le_mul_left q tail) (Nat.mul_le_mul_right P hq)
      _ ≤ q * (p * xs.prod + xs.length * P) + q * P + (xs.length + 1) * P := by omega
      _ = _ := by ring

private theorem one_add_pow_witness (M t : ℕ) : ∃ u, (M + 1)^t = M * u + 1 := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨(M + 1) * u + 1, by rw [pow_succ, hu]; ring⟩

private theorem succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem even_product (xs : List ℕ) (c : ℕ → ℕ)
    (even : ∀ p ∈ xs, 2 ∣ c p) : 2 ^ xs.length ∣ (xs.map c).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨u, hu⟩ := even p (by simp)
    obtain ⟨v, hv⟩ := ih (fun q hq => even q (by simp [hq]))
    refine ⟨u*v, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [hu, hv]
    ring

/-- The retained rows and the root cofactor each contribute one dyadic
unit, irrespective of the odd boundary factors. -/
theorem Cut.dyadic_cost {z g : ℕ} (cut : Cut z g) (root_even : 2 ∣ cut.rootCofactor)
    (rows_even : ∀ p ∈ cut.rows, 2 ∣ cut.cofactor p) :
    2 ^ (cut.rows.length + 1) ∣ cut.coeff := by
  obtain ⟨u, hu⟩ := root_even
  obtain ⟨v, hv⟩ := even_product cut.rows cut.cofactor rows_even
  refine ⟨u * v * cut.boundary.prod, ?_⟩
  unfold Cut.coeff
  rw [hu, hv, pow_succ]
  ring

/-- The strictly positive gap above a Fermat power reaches the next dyadic
multiple. The divisibility is that of the actual retained coefficient. -/
theorem dyadic_gap {a B t L : ℕ} (hB : B ≤ a) (div : 2 ^ B ∣ L)
    (hlt : (2 ^ a + 1) ^ t < L) : (2 ^ a + 1) ^ t + 2 ^ B ≤ L + 1 := by
  obtain ⟨u, hu⟩ := one_add_pow_witness (2 ^ a) t
  obtain ⟨v, hv⟩ := div
  have split : (2 : ℕ) ^ a = 2 ^ B * 2 ^ (a - B) := by
    rw [← pow_add]
    congr 1
    omega
  have form : (2 ^ a + 1) ^ t = 2 ^ B * (2 ^ (a-B) * u) + 1 := by
    calc
      _ = 2 ^ a * u + 1 := hu
      _ = _ := by rw [split, Nat.mul_assoc]
  rw [form, hv] at hlt ⊢
  have h : 2 ^ (a - B) * u < v := by
    by_contra! bad
    have := Nat.mul_le_mul_left (2 ^ B) bad
    omega
  have next := Nat.mul_le_mul_left (2 ^ B) (show 2 ^ (a - B) * u + 1 ≤ v by omega)
  rw [Nat.mul_add, Nat.mul_one] at next
  omega

/-- Bound the least active row from actual row factorizations and ownership.
Here t is the total seed valuation omitted by the cut. -/
theorem Cut.least_lt_twice {a g t B p : ℕ} (cut : Cut (2 ^ a + 1) g)
    (hg : g = cut.mass + t) (ht : 0 < t) (mass_pos : 0 < cut.mass)
    (hp : 0 < p) (low : ∀ q ∈ cut.rows, p ≤ q)
    (cost : cut.rows.length + 1 ≤ B) (budget : B ≤ a)
    (coeff_dvd : 2 ^ B ∣ cut.coeff) : p + 1 < 2 * (2 ^ a + 1) ^ t := by
  let z := (2 : ℕ) ^ a + 1
  let x := z ^ t
  let s := z ^ cut.mass
  let P := (cut.rows.map (fun q => q + 1)).prod
  let Q := cut.rows.prod
  let L := cut.coeff
  let m := cut.rows.length
  have hz : 2 ≤ z := by
    have h : 0 < (2 : ℕ) ^ a := by positivity
    dsimp [z]
    omega
  have hs : 1 < s := by
    have h := Nat.pow_le_pow_right (show 0 < z by omega) (show 1 ≤ cut.mass by omega)
    rw [pow_one] at h
    exact lt_of_lt_of_le (by omega : 1 < z) h
  have hzx : z ≤ x := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < z by omega) ht
  have msmall : m + 2 ≤ x := by
    have h := succ_le_two_pow a
    change m + 1 ≤ B at cost
    have ma : m + 2 ≤ z := by
      change m + 2 ≤ 2^a + 1
      omega
    exact ma.trans hzx
  obtain ⟨hQ, hQP⟩ := products_positive cut.rows (fun q hq => lt_of_lt_of_le hp (low q hq))
  change 0 < Q at hQ
  change Q ≤ P at hQP
  have hP : 0 < P := by omega
  have bal := cut.balance
  change s * (L * Q) = (z ^ g + 1) * P at bal
  have hzg : z ^ g = s * x := by rw [hg, pow_add]
  rw [hzg] at bal
  have bot : x < L := by
    by_contra! bad
    have back : (s*x+1)*P ≤ (s*x)*P := by
      calc
        _ = s*(L*Q) := bal.symm
        _ ≤ s*(x*Q) := Nat.mul_le_mul_left s (Nat.mul_le_mul_right Q bad)
        _ = (s*x)*Q := by ring
        _ ≤ _ := Nat.mul_le_mul_left (s*x) hQP
    exact (Nat.not_lt_of_ge back) (Nat.mul_lt_mul_of_pos_right (show s*x < s*x+1 by omega) hP)
  have gap := dyadic_gap budget coeff_dvd bot
  change x + 2^B ≤ L + 1 at gap
  have exp := succ_le_two_pow B
  have lower : x + m + 1 ≤ L := by
    change m + 1 ≤ B at cost
    omega
  have top : L * Q < (x+1) * P := by
    have hh : s*x+1 < s*(x+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have upper := Nat.mul_lt_mul_of_pos_right hh hP
    rw [Nat.mul_assoc s (x+1) P] at upper
    by_contra! bad
    have opposite := Nat.mul_le_mul_left s bad
    omega
  have inside := product_gap p cut.rows low
  change p * P ≤ p * Q + m * P at inside
  have strict : (p * L) * P < (p*(x+1) + m*L)*P := by
    calc
      _ = L * (p * P) := by ring
      _ ≤ L * (p * Q + m * P) := Nat.mul_le_mul_left L inside
      _ = p * (L * Q) + m * L * P := by ring
      _ < p * ((x+1) * P) + m * L * P :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left top hp) _
      _ = _ := by ring
  have tiny : p*L < p*(x+1) + m*L := by
    by_contra! bad
    exact strict.not_ge (Nat.mul_le_mul_right P bad)
  have bound : p < x + m + 1 := by
    by_contra! bad
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le bad
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le lower
    have contradiction : p*(x+1) + m*L ≤ p*L := by
      rw [he, hd]
      set w := (x + m + 1 + e)*(x+1) + m*(x + m + 1 + d)
      calc
        w ≤ w + e*m + (x+1+e)*d := by omega
        _ = _ := by dsimp [w]; ring
    omega
  change p + 1 < 2*x
  omega

/-- In the cut retaining all seed donors (two exterior units), any least
active row with positive seed valuation has valuation exactly one. -/
theorem Cut.least_donor_unit {a g p k d : ℕ} (cut : Cut (2 ^ a + 1) g)
    (hg : g = cut.mass + 2) (mass_pos : 0 < cut.mass)
    (hp : 0 < p) (low : ∀ q ∈ cut.rows, p ≤ q)
    (budget : cut.rows.length + 1 ≤ a) (root_even : 2 ∣ cut.rootCofactor)
    (rows_even : ∀ q ∈ cut.rows, 2 ∣ cut.cofactor q) (hk : 0 < k) (hd : 0 < d)
    (hshift : p + 1 = 2 * d * (2 ^ a + 1)^k) : k = 1 := by
  have bound := cut.least_lt_twice hg (by decide) mass_pos hp low (le_refl _) budget
    (cut.dyadic_cost root_even rows_even)
  by_contra! bad
  have htwo : 2 ≤ k := by omega
  have zpos : 0 < (2 : ℕ)^a + 1 := by positivity
  have powers := Nat.pow_le_pow_right zpos htwo
  have prod_le := Nat.mul_le_mul_left 2 powers
  have factor := Nat.mul_le_mul_right ((2^a+1)^k) (show 2 ≤ 2*d by omega)
  omega

#print axioms Cut.balance
#print axioms Cut.dyadic_cost
#print axioms dyadic_gap
#print axioms Cut.least_lt_twice
#print axioms Cut.least_donor_unit


/-- Absolute-value majorant for a signed path, listed from its top row to
the terminal donor. Each multiplier includes the majorants of side branches. -/
def prefixMajorant : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prefixMajorant xs + 1

/-- The majorant divided by the multiplier product is at most
2 - 1/2^length. The integer form retains the endpoint correction. -/
theorem prefixMajorant_bound (xs : List ℕ) (h : ∀ x ∈ xs, 2 ≤ x) :
    2 ^ xs.length ≤ xs.prod ∧
    2 ^ xs.length * prefixMajorant xs + xs.prod ≤ 2 * (2 ^ xs.length * xs.prod) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : 2 ≤ x := h x (by simp)
    obtain ⟨hp, hy⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have grow : 2 ^ xs.length * 2 ≤ x * xs.prod := by
      rw [Nat.mul_comm (2 ^ xs.length) 2]
      exact Nat.mul_le_mul hx hp
    simp only [List.length_cons, List.prod_cons, pow_succ, prefixMajorant]
    refine ⟨grow, ?_⟩
    calc
      _ = 2*x*(2^xs.length * prefixMajorant xs) +
          (2^xs.length*2 + x*xs.prod) := by ring
      _ ≤ 2*x*(2^xs.length * prefixMajorant xs) +
          (x*xs.prod + x*xs.prod) :=
        Nat.add_le_add_left (Nat.add_le_add_right grow _) _
      _ = (2*x)*(2^xs.length * prefixMajorant xs + xs.prod) := by ring
      _ ≤ (2*x)*(2*(2^xs.length * xs.prod)) := Nat.mul_le_mul_left _ hy
      _ = _ := by ring

#print axioms prefixMajorant_bound

/-- Eliminate the constant term of the even-label forest from the first
two seed digits. Here `o` and `d` are the constant and linear coefficients
of the complementary forest. They are respectively odd and even. -/
theorem first_order_forest_carry {z e o d h : ℤ} (hz : z ≠ 0)
    (ho : Odd o) (hd : Even d) (constant : 2 * e * o = 1 + z * h)
    (truncation : z ^ 2 ∣ 2 * e * (o + z * d) - 1) :
    z ∣ h * o + d ∧ z.natAbs ≤ (h * o + d).natAbs := by
  obtain ⟨t, ht⟩ := truncation
  have lift : h + 2 * e * d = z * t := by
    apply mul_left_cancel₀ hz
    linear_combination ht - constant
  have divides : z ∣ h * o + d := by
    refine ⟨t * o - h * d, ?_⟩
    linear_combination o * lift - d * constant
  have prodOdd : Odd (z * h) := by
    refine ⟨e * o - 1, ?_⟩
    linear_combination -constant
  have sumOdd := (((Int.odd_mul.mp prodOdd).2).mul ho).add_even hd
  have nonzero : h * o + d ≠ 0 := by
    obtain ⟨k, hk⟩ := sumOdd
    omega
  exact ⟨divides, Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero)
    (Int.natAbs_dvd_natAbs.mpr divides)⟩

#print axioms first_order_forest_carry

/-- Apply the first-order obstruction to actual evaluations: the even factor
has no linear term, and the odd-bearing factor has coefficients `o,d`. -/
theorem forest_evaluations_force_carry {z e u o d v h k : ℤ} (hz : z ≠ 0)
    (ho : Odd o) (hd : Even d) (constant : 2 * e * o = 1 + z * h)
    (root : 2 * (e + z^2 * u) * (o + z*d + z^2*v) = 1 + z^2 * k) :
    z ∣ h * o + d ∧ z.natAbs ≤ (h * o + d).natAbs := by
  apply first_order_forest_carry hz ho hd constant
  refine ⟨k - 2 * (e*v + u*(o + z*d + z^2*v)), ?_⟩
  linear_combination root

#print axioms forest_evaluations_force_carry

end Erdos1052FermatBoundary
