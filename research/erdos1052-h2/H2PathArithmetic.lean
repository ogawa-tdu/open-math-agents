import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cofactors along a path of prime suppliers

An edge is oriented from the smaller divisor to its supplying parent.
The list in `Trace` stores the most recent quotient first. The initial
quotient `c₀` and the terminal quotient `d` are kept separately.
-/

namespace Erdos1052H2Path

inductive Trace (edge : ℕ → ℕ → Prop) (q : ℕ) : ℕ → List ℕ → Prop
  | nil : Trace edge q q []
  | snoc {x y : ℕ} {cs : List ℕ} (path : Trace edge q x cs) (step : edge x y) :
      Trace edge q y (((y + 1) / x) :: cs)

theorem Trace.of_reflTransGen {edge : ℕ → ℕ → Prop} {q r : ℕ}
    (h : Relation.ReflTransGen edge q r) : ∃ cs, Trace edge q r cs := by
  induction h with
  | refl => exact ⟨[], .nil⟩
  | tail _ step ih =>
    obtain ⟨cs, path⟩ := ih
    exact ⟨_, .snoc path step⟩

theorem Trace.all_coeffs {edge : ℕ → ℕ → Prop} {q r : ℕ} {cs : List ℕ}
    (path : Trace edge q r cs) {F : ℕ → Prop}
    (step_ok : ∀ x y, edge x y → F ((y + 1) / x)) :
    ∀ c ∈ cs, F c := by
  induction path with
  | nil => simp
  | snoc _ step ih =>
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c
      exact step_ok _ _ step
    · exact ih _ h

def prodCoeff (c₀ : ℕ) : List ℕ → ℕ
  | [] => c₀
  | c :: cs => c * prodCoeff c₀ cs

def defect : List ℕ → ℕ
  | [] => 1
  | c :: cs => c * defect cs + 1

theorem prodCoeff_eq (c₀ : ℕ) (cs : List ℕ) :
    prodCoeff c₀ cs = cs.prod * c₀ := by
  induction cs with
  | nil => simp [prodCoeff]
  | cons c cs ih => simp [prodCoeff, ih, Nat.mul_assoc]

theorem not_dvd_actualProduct {p c₀ d : ℕ} (hp : p.Prime) (cs : List ℕ)
    (hd : ¬ p ∣ d) (h₀ : ¬ p ∣ c₀) (hc : ∀ c ∈ cs, ¬ p ∣ c) :
    ¬ p ∣ d * prodCoeff c₀ cs := by
  have hP : ¬ p ∣ prodCoeff c₀ cs := by
    induction cs with
    | nil => exact h₀
    | cons c cs ih =>
      intro h
      change p ∣ c * prodCoeff c₀ cs at h
      rcases hp.dvd_mul.mp h with hfirst | hrest
      · exact hc c (by simp) hfirst
      · exact ih (fun k hk => hc k (List.mem_cons_of_mem _ hk)) hrest
  exact fun h => hP ((hp.dvd_mul.mp h).resolve_left hd)

theorem Trace.invariant {edge : ℕ → ℕ → Prop} {q r z c₀ : ℕ} {cs : List ℕ}
    (path : Trace edge q r cs) (hq : q + 1 = c₀ * z)
    (step_ok : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x) :
    r + defect cs = prodCoeff c₀ cs * z := by
  induction path with
  | nil => simpa [prodCoeff, defect] using hq
  | @snoc x y cs _ step ih =>
    let c := (y + 1) / x
    have hy : y + 1 = c * x := step_ok _ _ step
    change y + (c * defect cs + 1) = c * prodCoeff c₀ cs * z
    calc
      y + (c * defect cs + 1) = (y + 1) + c * defect cs := by omega
      _ = c * (x + defect cs) := by rw [hy, Nat.mul_add]
      _ = c * (prodCoeff c₀ cs * z) := by rw [ih]
      _ = c * prodCoeff c₀ cs * z := by rw [Nat.mul_assoc]

/-- Multiplying the invariant by the terminal quotient gives the exact identity;
the additive version also witnesses that natural subtraction is exact. -/
theorem endpoint {edge : ℕ → ℕ → Prop} {q r z c₀ X d : ℕ} {cs : List ℕ}
    (hp : Trace edge q r cs) (hq : q + 1 = c₀ * z)
    (hedge : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x)
    (hd : X = d * r) :
    X + d * defect cs = (d * prodCoeff c₀ cs) * z ∧
      X = (d * prodCoeff c₀ cs) * z - d * defect cs := by
  have hr := hp.invariant hq (fun x y h => (hedge x y h).1)
  have heq : X + d * defect cs = (d * prodCoeff c₀ cs) * z := by
    rw [hd, ← Nat.mul_add, hr, Nat.mul_assoc]
  exact ⟨heq, by omega⟩

/-- The positive margin in the upper bound is at least the initial coefficient. -/
theorem geometric_bounds (c₀ : ℕ) (cs : List ℕ) (hc : ∀ c ∈ cs, 2 ≤ c) :
    prodCoeff c₀ cs ≤ c₀ * defect cs ∧
      c₀ * defect cs + c₀ ≤ 2 * prodCoeff c₀ cs := by
  induction cs with
  | nil => simp [prodCoeff, defect, two_mul]
  | cons c cs ih =>
    obtain ⟨lo, hi⟩ := ih (fun k hk => hc k (List.mem_cons_of_mem _ hk))
    have hmin := hc c (by simp)
    have h₁ := Nat.mul_le_mul_left c lo
    have h₂ := Nat.mul_le_mul_left c hi
    have h₃ := Nat.mul_le_mul_right c₀ hmin
    change c * prodCoeff c₀ cs ≤ c₀ * (c * defect cs + 1) ∧
      c₀ * (c * defect cs + 1) + c₀ ≤ 2 * (c * prodCoeff c₀ cs)
    constructor
    · nlinarith only [h₁, Nat.zero_le c₀]
    · nlinarith only [h₂, h₃]

theorem endpoint_bounds {edge : ℕ → ℕ → Prop} {q r c₀ d : ℕ} {cs : List ℕ}
    (hp : Trace edge q r cs)
    (hedge : ∀ x y, edge x y → y + 1 = ((y + 1) / x) * x ∧ 2 ≤ (y + 1) / x)
    (hc₀ : 0 < c₀) (hd : 0 < d) :
    d * prodCoeff c₀ cs ≤ c₀ * (d * defect cs) ∧
      c₀ * (d * defect cs) < 2 * (d * prodCoeff c₀ cs) := by
  obtain ⟨lo, hi⟩ := geometric_bounds c₀ cs (hp.all_coeffs (fun x y h => (hedge x y h).2))
  have strict : c₀ * defect cs < 2 * prodCoeff c₀ cs := by omega
  constructor
  · simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
      (Nat.mul_le_mul_left d lo)
  · simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
      (Nat.mul_lt_mul_of_pos_left strict hd)

def reciprocalSum (c₀ : ℕ) : List ℕ → ℚ
  | [] => 1 / (c₀ : ℚ)
  | c :: cs => reciprocalSum c₀ cs + 1 / (prodCoeff c₀ (c :: cs) : ℚ)

theorem prodCoeff_pos {c₀ : ℕ} (hc₀ : 0 < c₀) (cs : List ℕ)
    (hc : ∀ c ∈ cs, 2 ≤ c) : 0 < prodCoeff c₀ cs := by
  induction cs with
  | nil => exact hc₀
  | cons c cs ih =>
    have hmin := hc c (by simp)
    exact Nat.mul_pos (by omega) (ih (fun k hk => hc k (List.mem_cons_of_mem _ hk)))

theorem normalized_defect {c₀ : ℕ} (hc₀ : 0 < c₀) (cs : List ℕ)
    (hc : ∀ c ∈ cs, 2 ≤ c) :
    (defect cs : ℚ) / (prodCoeff c₀ cs : ℚ) = reciprocalSum c₀ cs := by
  induction cs with
  | nil => simp [defect, prodCoeff, reciprocalSum]
  | cons c cs ih =>
    have htail : ∀ k ∈ cs, 2 ≤ k := fun k hk => hc k (List.mem_cons_of_mem _ hk)
    have hmin := hc c (by simp)
    have hpos := prodCoeff_pos hc₀ cs htail
    have hC : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    have hP : (prodCoeff c₀ cs : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
    rw [reciprocalSum, ← ih htail]
    simp only [defect, prodCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    field_simp [hC, hP]

theorem endpoint_ratio {c₀ d : ℕ} (hc₀ : 0 < c₀) (hd : 0 < d) (cs : List ℕ)
    (hc : ∀ c ∈ cs, 2 ≤ c) :
    ((d * defect cs : ℕ) : ℚ) / ((d * prodCoeff c₀ cs : ℕ) : ℚ) =
      reciprocalSum c₀ cs := by
  rw [← normalized_defect hc₀ cs hc]
  have hD : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hP : (prodCoeff c₀ cs : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (prodCoeff_pos hc₀ cs hc))
  push_cast
  field_simp [hD, hP]

end Erdos1052H2Path
