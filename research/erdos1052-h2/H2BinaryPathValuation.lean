import H2PathArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic of a genuine simple-prime path under the binary row. -/

namespace Erdos1052BinaryPath

/-- Transfer the divisibility of the binary shift through an exact affine path. -/
theorem complementary_dvd {a s P K C : ℕ} (hs : s ≤ a)
    (hP : P ∣ 2 ^ a + 1) (hrow : P + C = 2 ^ s * K) :
    P ∣ K + C * 2 ^ (a - s) := by
  have hpowers : (2 : ℕ) ^ s * 2 ^ (a - s) = 2 ^ a := by
    rw [← pow_add]
    congr 1
    omega
  have heq : (K + C * 2 ^ (a - s)) + P * 2 ^ (a - s) = (2 ^ a + 1) * K := by
    calc
      _ = K + (P + C) * 2 ^ (a - s) := by ring
      _ = K + (2 ^ s * K) * 2 ^ (a - s) := by rw [hrow]
      _ = (2 ^ s * 2 ^ (a - s) + 1) * K := by ring
      _ = _ := by rw [hpowers]
  have htotal : P ∣ (K + C * 2 ^ (a - s)) + P * 2 ^ (a - s) := by
    rw [heq]
    exact Nat.dvd_mul_right_of_dvd hP K
  simpa using Nat.dvd_sub htotal (Nat.dvd_mul_right P (2 ^ (a - s)))

private theorem power_bound {h r P C D K : ℕ} (hK : 0 < K) (hKD : K ≤ D)
    (hC : C < 2 * D) (hrow : P + C = 2 ^ h * D)
    (hdiv : P ∣ K + C * 2 ^ r) : 2 ^ h < 3 + 2 * 2 ^ r := by
  have hp := Nat.le_of_dvd (show 0 < K + C * 2 ^ r by omega) hdiv
  have hlt : 2 ^ h * D < (3 + 2 * 2 ^ r) * D := by
    calc
      2 ^ h * D = P + C := hrow.symm
      _ ≤ (K + C * 2 ^ r) + C := Nat.add_le_add_right hp C
      _ = K + C * (2 ^ r + 1) := by ring
      _ ≤ D + C * (2 ^ r + 1) := Nat.add_le_add_right hKD _
      _ < D + (2 * D) * (2 ^ r + 1) := by
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hC (by positivity)) _
      _ = _ := by ring
  by_contra! hge
  exact hlt.not_ge (Nat.mul_le_mul_right D hge)

private theorem exponent_bound {h r : ℕ} (hside : 0 < r ∨ 3 ≤ h)
    (hp : (2 : ℕ) ^ h < 3 + 2 * 2 ^ r) : h ≤ r + 1 := by
  by_contra! hbad
  by_cases hr : r = 0
  · subst r
    have hh : 3 ≤ h := by omega
    have h8 := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    norm_num at hp h8
    omega
  · have h2 : 2 ≤ (2 : ℕ) ^ r := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r by omega)
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 2 ≤ h by omega)
    rw [pow_add] at hm
    norm_num at hm
    omega

private theorem path_row {P p A J h d : ℕ}
    (hpath : P + J = A * p) (hshift : p + 1 = 2 ^ h * d) :
    P + (A + J) = 2 ^ h * (A * d) := by
  calc
    _ = (P + J) + A := by omega
    _ = A * (p + 1) := by rw [hpath] <;> ring
    _ = _ := by rw [hshift] <;> ring

/-- Control the valuation at a vertex together with the powers of two along
the strict ancestor path, given by the factorization A = 2^j b of its multiplier. -/
theorem cumulative_bound {a j h P p A b d J : ℕ}
    (hcost : h + j < a) (hP : P ∣ 2 ^ a + 1)
    (hpath : P + J = A * p) (hJ : J < A)
    (hshift : p + 1 = 2 ^ h * d) (hd : 0 < d)
    (hA : A = 2 ^ j * b) (hb : 0 < b) : 2 * h + j ≤ a + 1 := by
  have hrow := path_row hpath hshift
  have hsplit : P + (A + J) = 2 ^ (h + j) * (b * d) := by
    rw [hrow, hA, pow_add]
    ring
  have hdiv := complementary_dvd hcost.le hP hsplit
  have hleA : A ≤ A * d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left A (show 1 ≤ d by omega)
  have hbA : b ≤ A := by
    rw [hA]
    have hpos : 0 < (2 : ℕ) ^ j := by positivity
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (show 1 ≤ (2 : ℕ) ^ j by omega)
  have hlt := power_bound (Nat.mul_pos hb hd) (Nat.mul_le_mul_right d hbA)
    (show A + J < 2 * (A * d) by omega) hrow hdiv
  have hx := exponent_bound (Or.inl (show 0 < a - (h + j) by omega)) hlt
  omega

/-- For an even binary exponent at least four, each individual shifted vertex
on a genuine affine path contributes at most half the binary exponent. -/
theorem half_bound {a h P p A d J : ℕ}
    (ha : 4 ≤ a) (heven : a % 2 = 0) (hh : h ≤ a) (hP : P ∣ 2 ^ a + 1)
    (hpath : P + J = A * p) (hJ : J < A)
    (hshift : p + 1 = 2 ^ h * d) (hd : 0 < d) : 2 * h ≤ a := by
  have hrow := path_row hpath hshift
  have hdiv := complementary_dvd hh hP hrow
  have hleA : A ≤ A * d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left A (show 1 ≤ d by omega)
  have hlt := power_bound (Nat.mul_pos (show 0 < A by omega) hd) (le_refl _)
    (show A + J < 2 * (A * d) by omega) hrow hdiv
  have hx := exponent_bound (show 0 < a - h ∨ 3 ≤ h by omega) hlt
  omega

#print axioms complementary_dvd
#print axioms cumulative_bound
#print axioms half_bound

/-- Read the multiplier and the correction directly from the list of genuine
supplier edges, including the possible empty path. -/
theorem trace_affine {edge : ℕ → ℕ → Prop} {p P : ℕ} {cs : List ℕ}
    (path : Erdos1052H2Path.Trace edge p P cs)
    (edges : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x) :
    let A := Erdos1052H2Path.prodCoeff 1 cs
    let J := Erdos1052H2Path.defect cs - A
    P + J = A * p ∧ J < A := by
  dsimp only
  have row := path.invariant (c₀ := 1) (z := p + 1) (by simp)
    (fun x y h => (edges x y h).1)
  rw [Nat.mul_add, Nat.mul_one] at row
  obtain ⟨lo, hi⟩ := Erdos1052H2Path.geometric_bounds 1 cs
    (path.all_coeffs (fun x y h => (edges x y h).2))
  simp only [Nat.one_mul] at lo hi
  constructor <;> omega

/-- Every shifted vertex of an actual trace satisfies the half-exponent bound. -/
theorem trace_half_bound {edge : ℕ → ℕ → Prop} {p P a h d : ℕ} {cs : List ℕ}
    (path : Erdos1052H2Path.Trace edge p P cs)
    (edges : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x)
    (ha : 4 ≤ a) (heven : a % 2 = 0) (hh : h ≤ a) (hP : P ∣ 2 ^ a + 1)
    (hshift : p + 1 = 2 ^ h * d) (hd : 0 < d) : 2 * h ≤ a := by
  obtain ⟨row, small⟩ := trace_affine path edges
  exact half_bound ha heven hh hP row small hshift hd

/-- Include the multiplicity of two in the product of all actual ancestor quotients. -/
theorem trace_cumulative_bound {edge : ℕ → ℕ → Prop} {p P a h j b d : ℕ} {cs : List ℕ}
    (path : Erdos1052H2Path.Trace edge p P cs)
    (edges : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x)
    (hcost : h + j < a) (hP : P ∣ 2 ^ a + 1)
    (hshift : p + 1 = 2 ^ h * d) (hd : 0 < d)
    (hA : Erdos1052H2Path.prodCoeff 1 cs = 2 ^ j * b) (hb : 0 < b) :
    2 * h + j ≤ a + 1 := by
  obtain ⟨row, small⟩ := trace_affine path edges
  exact cumulative_bound hcost hP row small hshift hd hA hb

#print axioms trace_half_bound
#print axioms trace_cumulative_bound

/-- A complementary binary cofactor controls the dyadic contribution of an
actual vertex through the odd part of its ancestor multiplier. -/
theorem trace_complement_cost {edge : ℕ → ℕ → Prop} {p P a h j b d D₀ : ℕ}
    {cs : List ℕ} (path : Erdos1052H2Path.Trace edge p P cs)
    (edges : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x)
    (hroot : 2 ^ a + 1 = D₀ * P) (hcost : h + j ≤ a)
    (hA : Erdos1052H2Path.prodCoeff 1 cs = 2 ^ j * b)
    (hshift : p + 1 = 2 ^ h * d) : 2 ^ h ≤ 2 * D₀ * b := by
  let A := Erdos1052H2Path.prodCoeff 1 cs
  let J := Erdos1052H2Path.defect cs - A
  obtain ⟨row, small⟩ := trace_affine path edges
  have hrow := path_row row hshift
  change P + (A + J) = 2 ^ h * (A * d) at hrow
  change J < A at small
  change A = 2 ^ j * b at hA
  have hD : 1 ≤ D₀ := by
    by_contra! hz
    have hzero : D₀ = 0 := by omega
    simp [hzero] at hroot
  have hsum : 2 ^ (h + j) ∣ (1 + D₀ * (A + J)) + 2 ^ a := by
    refine ⟨D₀ * b * d, ?_⟩
    calc
      _ = (2 ^ a + 1) + D₀ * (A + J) := by omega
      _ = D₀ * (P + (A + J)) := by rw [hroot]; ring
      _ = _ := by rw [hrow, hA, pow_add]; ring
  have hpow : (2 : ℕ) ^ (h + j) ∣ 2 ^ a := by
    refine ⟨2 ^ (a - (h + j)), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  have hdiv : 2 ^ (h + j) ∣ 1 + D₀ * (A + J) := by
    simpa using Nat.dvd_sub hsum hpow
  have bound : (2 : ℕ) ^ h * 2 ^ j ≤ (2 * D₀ * b) * 2 ^ j := by
    calc
      _ = 2 ^ (h + j) := (pow_add (2 : ℕ) h j).symm
      _ ≤ 1 + D₀ * (A + J) := Nat.le_of_dvd (by omega) hdiv
      _ ≤ D₀ + D₀ * (A + J) := Nat.add_le_add_right hD _
      _ = D₀ * ((A + J) + 1) := by ring
      _ ≤ D₀ * (2 * A) := Nat.mul_le_mul_left D₀ (by omega)
      _ = _ := by rw [hA]; ring
  by_contra! hbad
  exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right hbad (by positivity))

#print axioms trace_complement_cost

end Erdos1052BinaryPath
