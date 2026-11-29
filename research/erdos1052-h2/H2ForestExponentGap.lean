import SeedForestRecursion
import H2ExponentGap

/-! Signed expansion of the existing seed forest. Each occurrence of a positive
row exponent is recorded once, even when several rows have the same exponent. -/
namespace Erdos1052SeedForest.Forest

open Erdos1052ExponentGap (Term coeffNorm)

private def shiftTerms (d : ℕ) (c : ℤ) (ts : List Term) : List Term :=
  ts.map fun t => (d + t.1, c * t.2)

private def mulTerms (ts us : List Term) : List Term :=
  ts.flatMap fun t => shiftTerms t.1 t.2 us

private theorem eval_append (x : ℕ) (ts us : List Term) :
    Erdos1052ExponentGap.value x (ts ++ us) =
      Erdos1052ExponentGap.value x ts + Erdos1052ExponentGap.value x us := by
  induction ts with
  | nil => simp [Erdos1052ExponentGap.value]
  | cons t ts ih => rcases t with ⟨d,c⟩; simp [Erdos1052ExponentGap.value, ih, add_assoc]

private theorem norm_append (ts us : List Term) :
    coeffNorm (ts ++ us) = coeffNorm ts + coeffNorm us := by
  induction ts with
  | nil => simp [coeffNorm]
  | cons t ts ih => rcases t with ⟨d,c⟩; simp [coeffNorm, ih, add_assoc]

private theorem eval_shift (x d : ℕ) (c : ℤ) (ts : List Term) :
    Erdos1052ExponentGap.value x (shiftTerms d c ts) =
      c * (x : ℤ)^d * Erdos1052ExponentGap.value x ts := by
  induction ts with
  | nil => simp [shiftTerms, Erdos1052ExponentGap.value]
  | cons t ts ih =>
    rcases t with ⟨e,f⟩
    simp only [shiftTerms, List.map_cons, Erdos1052ExponentGap.value, pow_add] at *
    rw [ih]
    ring

private theorem norm_shift (d : ℕ) (c : ℤ) (ts : List Term) :
    coeffNorm (shiftTerms d c ts) = c.natAbs * coeffNorm ts := by
  induction ts with
  | nil => simp [shiftTerms, coeffNorm]
  | cons t ts ih =>
    rcases t with ⟨e,f⟩
    simp only [shiftTerms, List.map_cons, coeffNorm, Int.natAbs_mul] at *
    rw [ih, Nat.mul_add]

private theorem eval_mul (x : ℕ) (ts us : List Term) :
    Erdos1052ExponentGap.value x (mulTerms ts us) =
      Erdos1052ExponentGap.value x ts * Erdos1052ExponentGap.value x us := by
  induction ts with
  | nil => simp [mulTerms, Erdos1052ExponentGap.value]
  | cons t ts ih =>
    rcases t with ⟨d,c⟩
    simp only [mulTerms, List.flatMap_cons, eval_append, eval_shift, Erdos1052ExponentGap.value] at *
    rw [ih, add_mul]

private theorem norm_mul (ts us : List Term) :
    coeffNorm (mulTerms ts us) = coeffNorm ts * coeffNorm us := by
  induction ts with
  | nil => simp [mulTerms, coeffNorm]
  | cons t ts ih =>
    rcases t with ⟨d,c⟩
    simp only [mulTerms, List.flatMap_cons, norm_append, norm_shift, coeffNorm] at *
    rw [ih, Nat.add_mul]

private def terms : Forest → List Term
  | .unit => [(0,1)]
  | .join l r => mulTerms (terms l) (terms r)
  | .node c k l => (0,-1) :: shiftTerms k (↑(c+2) : ℤ) (terms l)

/-- Positive row exponents, one entry per supplying vertex. -/
def marks : Forest → List ℕ
  | .unit => []
  | .join l r => marks l ++ marks r
  | .node _ k l => if k = 0 then marks l else k :: marks l

/-- Coefficient norm before collecting like terms. -/
def coeffBudget : Forest → ℕ
  | .unit => 1
  | .join l r => coeffBudget l * coeffBudget r
  | .node c _ l => (c+2) * coeffBudget l + 1

private theorem eval_terms (s : Forest) (x : ℕ) (hx : 0 < x) :
    Erdos1052ExponentGap.value x (terms s) = (s.value x : ℤ) := by
  induction s with
  | unit => simp [terms, Erdos1052ExponentGap.value, value]
  | join l r hl hr => simp [terms, eval_mul, value, hl, hr]
  | node c k l hl =>
    have hp := value_pos x hx l
    have hn : 1 ≤ (c+2) * x^k * l.value x :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hx)) hp
    simp [terms, Erdos1052ExponentGap.value, eval_shift, hl, value, Nat.cast_sub hn]
    ring

private theorem norm_terms (s : Forest) : coeffNorm (terms s) = s.coeffBudget := by
  induction s with
  | unit => simp [terms, coeffNorm, coeffBudget]
  | join l r hl hr => simp [terms, norm_mul, coeffBudget, hl, hr]
  | node c k l hl =>
    simp only [terms, coeffNorm, norm_shift, hl, Int.natAbs_natCast, coeffBudget]
    omega

private theorem support_terms (s : Forest) (t : Term) (ht : t ∈ terms s) :
    ∃ xs : List ℕ, xs.Sublist s.marks ∧ xs.sum = t.1 := by
  induction s generalizing t with
  | unit =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    exact ⟨[], .slnil, rfl⟩
  | join l r hl hr =>
    obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp ht
    obtain ⟨j, hmem, rfl⟩ := List.mem_map.mp hj
    obtain ⟨xs, hs, hx⟩ := hl i hi
    obtain ⟨ys, hy, he⟩ := hr j hmem
    exact ⟨xs ++ ys, hs.append hy, by simp [hx, he]⟩
  | node c k l hl =>
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact ⟨[], List.nil_sublist _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨xs, hs, he⟩ := hl j hj
      by_cases hk : k = 0
      · exact ⟨xs, by simpa [marks, hk] using hs, by simp [hk, he]⟩
      · exact ⟨k :: xs, by simpa [marks, hk] using hs.cons_cons k, by simp [he]⟩

/-- The evaluated forest identity bounds the full power using the number of
positive-exponent rows and the explicit recursive coefficient budget. -/
theorem marked_power_bound (s : Forest) {w D z M : ℕ} (hw : 0 < w)
    (hM : Odd M) (root : 2*z*s.value w = M*(w^D+1)) :
    w^D ≤ (M + 2*z*s.coeffBudget)^(2^s.marks.length) := by
  let ts := shiftTerms 0 ((2*z : ℕ) : ℤ) (terms s)
  have heval : Erdos1052ExponentGap.value w ts = (M : ℤ)*((w : ℤ)^D+1) := by
    simpa [ts, eval_shift, eval_terms s w hw] using congrArg (fun n : ℕ => (n : ℤ)) root
  have heven (t : Term) (ht : t ∈ ts) : (2 : ℤ) ∣ t.2 := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨(z : ℤ)*j.2, by simp [mul_assoc]⟩
  have hsupp (t : Term) (ht : t ∈ ts) : ∃ xs : List ℕ, xs.Sublist s.marks ∧ xs.sum = t.1 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    simpa using support_terms s j hj
  have hn : ¬(2 : ℤ) ∣ (M : ℤ) := by
    obtain ⟨m, hm⟩ := hM
    omega
  simpa only [ts, norm_shift, norm_terms, Int.natAbs_natCast] using
    Erdos1052ExponentGap.marked_span_bound ts hw hn heval heven s.marks hsupp

end Erdos1052SeedForest.Forest

namespace Erdos1052SeedRecursion
open Erdos1052SeedForest

/-- Quantities attached to the same list of row occurrences. -/
private structure RowData (c k : ℕ → ℕ) (w v : ℕ) (s : Forest) (ps : List ℕ) : Prop where
  eval_eq : s.value w = v
  marks_eq : s.marks = (ps.map k).filter (· != 0)
  budget_le : s.coeffBudget ≤ (ps.map (fun p => 2*c p)).prod

private theorem pack_data {c k : ℕ → ℕ} {w : ℕ} (ps : List ℕ)
    (tree : ℕ → Forest) (visit : ℕ → List ℕ)
    (data : ∀ p ∈ ps, RowData c k w p (tree p) (visit p)) :
    RowData c k w ps.prod (pack (ps.map tree)) (ps.flatMap visit) := by
  induction ps with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | cons p ps ih =>
    have h := data p (by simp)
    have t := ih (fun q hq => data q (List.mem_cons_of_mem _ hq))
    constructor
    · simp [pack, Forest.value, h.eval_eq, t.eval_eq]
    · simp [pack, Forest.marks, h.marks_eq, t.marks_eq]
    · simpa [pack, Forest.coeffBudget] using Nat.mul_le_mul h.budget_le t.budget_le

private theorem unroll_data {S : Finset ℕ} {c k : ℕ → ℕ} {kids : ℕ → Finset ℕ} {w : ℕ}
    (split : ∀ p ∈ S, 2 ≤ c p ∧ p+1 = c p*w^(k p)*(∏ q ∈ kids p, q))
    (child : ∀ p ∈ S, ∀ q ∈ kids p, q ∈ S ∧ q < p)
    (fuel p : ℕ) (hp : p ∈ S) (enough : p < fuel) :
    RowData c k w p (unroll c k kids fuel p) (occurrences kids fuel p) := by
  induction fuel generalizing p with
  | zero => omega
  | succ f ih =>
    have t := pack_data (kids p).toList (unroll c k kids f) (occurrences kids f)
      (fun q hq => by
        have h := child _ hp _ (Finset.mem_toList.mp hq)
        exact ih q h.1 (by omega))
    obtain ⟨hc, he⟩ := split p hp
    constructor
    · simp only [unroll, Forest.value, Nat.sub_add_cancel hc, t.eval_eq,
         Finset.prod_toList, ←he, Nat.add_sub_cancel]
    · by_cases h : k p = 0 <;> simp [unroll, Forest.marks, occurrences, t.marks_eq, h]
    · have pos : ∀ s : Forest, 0 < s.coeffBudget := by
        intro s
        induction s with
        | unit => decide
        | join l r hl hr => exact Nat.mul_pos hl hr
        | node c k l hl => exact Nat.zero_lt_succ _
      have positive := Nat.mul_pos (show 0 < c p by omega) (pos (pack ((kids p).toList.map (unroll c k kids f))))
      have le := Nat.mul_le_mul_left (c p) t.budget_le
      simp only [unroll, Forest.coeffBudget, Nat.sub_add_cancel hc, occurrences,
        List.map_cons, List.prod_cons, Nat.mul_assoc]
      omega

/-- Bound using the actual roots, their strictly decreasing factorizations,
and the coefficient and exponent of every visited row. A shared descendant,
if allowed by the data, is counted on every visit. -/
theorem roots_power_bound {S start : Finset ℕ} {c k : ℕ → ℕ} {kids : ℕ → Finset ℕ}
    {w z M D : ℕ} (hw : 0 < w) (hM : Odd M) (inside : start ⊆ S)
    (split : ∀ p ∈ S, 2 ≤ c p ∧ p+1 = c p*w^(k p)*(∏ q ∈ kids p, q))
    (child : ∀ p ∈ S, ∀ q ∈ kids p, q ∈ S ∧ q < p)
    (root : 2*z*(∏ p ∈ start, p) = M*(w^D+1)) :
    w^D ≤ (M + 2*z*((visits kids start).map (fun p => 2*c p)).prod)^
      (2^(((visits kids start).map k).filter (· != 0)).length) := by
  have h := pack_data start.toList (fun p => unroll c k kids (p+1) p)
    (fun p => occurrences kids (p+1) p)
    (fun p hp => unroll_data split child _ p (inside (Finset.mem_toList.mp hp)) (by omega))
  have eqv : (roots c k kids start).value w = ∏ p ∈ start, p := by
    simpa [roots] using h.eval_eq
  have gap := (roots c k kids start).marked_power_bound hw hM (by simpa [eqv] using root)
  rw [show (roots c k kids start).marks = _ from h.marks_eq] at gap
  exact gap.trans (Nat.pow_le_pow_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ h.budget_le) _) _)

private theorem row_product (ps : List ℕ) (b i : ℕ → ℕ) (R : ℕ) :
    (ps.map (fun p => 2*(2^(b p)*R^(i p)))).prod =
      2^(ps.length + (ps.map b).sum) * R^(ps.map i).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih]
    rw [show ps.length + 1 + (b p + (ps.map b).sum) =
      1 + b p + (ps.length + (ps.map b).sum) by omega]
    simp only [pow_add, pow_one]
    ring

/-- Specialization to rows whose unmarked coefficient is 2^b * R^i. -/
theorem roots_valuation_bound {S start : Finset ℕ} {b i j : ℕ → ℕ} {kids : ℕ → Finset ℕ}
    {w z R D : ℕ} (hw : 0 < w) (hR : 0 < R) (inside : start ⊆ S)
    (split : ∀ p ∈ S, 0 < b p ∧
      p+1 = (2^(b p)*R^(i p))*w^(j p)*(∏ q ∈ kids p, q))
    (child : ∀ p ∈ S, ∀ q ∈ kids p, q ∈ S ∧ q < p)
    (root : 2*z*(∏ p ∈ start, p) = w^D+1) :
    let ps := visits kids start
    w^D ≤ (1 + 2*z*(2^(ps.length + (ps.map b).sum) * R^(ps.map i).sum))^
      (2^((ps.map j).filter (· != 0)).length) := by
  have split' (p : ℕ) (hp : p ∈ S) : 2 ≤ 2^(b p)*R^(i p) ∧
      p+1 = (2^(b p)*R^(i p))*w^(j p)*(∏ q ∈ kids p, q) := by
    obtain ⟨hb, he⟩ := split p hp
    refine ⟨?_, he⟩
    calc
      2 = 2^1 := by decide
      _ ≤ 2^(b p) := Nat.pow_le_pow_right (by decide) hb
      _ ≤ 2^(b p)*R^(i p) := Nat.le_mul_of_pos_right _ (Nat.pow_pos hR)
  simpa only [row_product] using
    (roots_power_bound (z := z) hw (show Odd 1 from ⟨0,rfl⟩) inside split'
      child (by simpa only [one_mul] using root))

end Erdos1052SeedRecursion
