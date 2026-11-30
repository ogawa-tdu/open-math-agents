import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace Erdos1052SparseResidues

/-- Order the four nonzero residues along the possible forward transitions. -/
def rank5 (r : ℕ) : ℕ :=
  if r = 4 then 3 else if r = 1 then 2 else if r = 2 then 1 else 0

theorem transition :
    ∀ (r s : Fin 5) (h : Fin 9),
    r.val ≠ 0 → s.val ≠ 0 → (h.val = 2 ∨ h.val = 8) →
    (s.val+1)%5 = (h.val*r.val)%5 →
    rank5 s.val ≤ rank5 r.val ∧
    (rank5 s.val = rank5 r.val → h.val = if rank5 r.val = 2 then 2 else 8) := by decide

private theorem eventual_rank {f : ℕ → ℕ} (h : ∀ i, f (i+1) ≤ f i) :
    ∃ j, ∀ i, f (j+i) = f j := by
  classical
  let witness : ∃ k, ∃ j, f j = k := ⟨f 0, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec witness
  refine ⟨j, fun i => le_antisymm ?_ ?_⟩
  · induction i with
    | zero => simp
    | succ i ih => exact (h (j+i)).trans ih
  · rw [hj]
    exact Nat.find_min' witness ⟨j+i, rfl⟩

/-- A fixed multiplier cannot produce an infinite increasing prime path once
it is positive and less than the first prime. -/
theorem constant_impossible (r : ℕ → ℕ) (hprime : ∀ i, (r i).Prime)
    (hinc : StrictMono r) (c : ℕ) (hc : 0 < c) (hc' : c < r 0)
    (hs : ∀ i, r (i+1) + 1 = c*r i) : False := by
  let q := r 0
  let : Fact q.Prime := ⟨hprime 0⟩
  have hcz : (c : ZMod q) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hc hc') ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let F : ZMod q → ZMod q := fun x => (c : ZMod q)*x - 1
  have hinj : Function.Injective F := by
    intro x y h
    exact mul_left_cancel₀ hcz (sub_left_inj.mp h)
  let t := Function.minimalPeriod F (0 : ZMod q)
  have ht : 0 < t := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts 0)
  have horbit (i : ℕ) : (r i : ZMod q) = (F^[i]) 0 := by
    induction i with
    | zero => exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    | succ i ih =>
      have e := congrArg (fun a : ℕ => (a : ZMod q)) (hs i)
      push_cast at e
      rw [Function.iterate_succ_apply', ← ih]
      exact eq_sub_of_add_eq e
  have hz : (r t : ZMod q) = 0 := (horbit t).trans (Function.isPeriodicPt_minimalPeriod F 0)
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have he := (Nat.prime_dvd_prime_iff_eq (hprime 0) (hprime t)).mp hd
  exact (hinc ht).ne he

/-- No infinite tail of increasing primes above eight has every edge multiplier
in {2,8}. The residues modulo five eventually force a single multiplier. -/
theorem no_infinite_two_eight (p c : ℕ → ℕ) (hp : ∀ i, (p i).Prime)
    (hbig : ∀ i, 8 < p i) (hinc : StrictMono p)
    (hc : ∀ i, c i = 2 ∨ c i = 8) (hs : ∀ i, p (i+1)+1 = c i*p i) : False := by
  let f := fun i => rank5 (p i % 5)
  have hn (i : ℕ) : p i % 5 ≠ 0 := by
    intro hz
    have hd := Nat.dvd_of_mod_eq_zero hz
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hp i)).mp hd
    have := hbig i
    omega
  have htrans (i : ℕ) : f (i+1) ≤ f i ∧
      (f (i+1) = f i → c i = if f i = 2 then 2 else 8) := by
    have hi := hc i
    apply transition ⟨p i % 5, Nat.mod_lt _ (by decide)⟩
      ⟨p (i+1) % 5, Nat.mod_lt _ (by decide)⟩ ⟨c i, by omega⟩ (hn i) (hn _) hi
    change (p (i+1) % 5 + 1) % 5 = (c i * (p i % 5)) % 5
    rw [Nat.mod_add_mod, Nat.mul_mod_mod, hs]
  obtain ⟨j, hj⟩ := eventual_rank (fun i => (htrans i).1)
  let C := if f j = 2 then 2 else 8
  have hC : C = 2 ∨ C = 8 := by dsimp [C]; split <;> simp
  apply constant_impossible (fun i => p (j+i)) (fun i => hp _) (fun i k hik =>
    hinc (Nat.add_lt_add_left hik j)) C (by omega) (by have := hbig j; simpa using (show C < p j by omega))
  intro i
  have he := (htrans (j+i)).2 ((hj (i+1)).trans (hj i).symm)
  rw [hj i] at he
  simpa only [C, he, Nat.add_assoc] using hs (j+i)

/-- A purely dyadic unary row outside the 32-divisibility class has only two
possible multipliers when both primes are one modulo three. -/
theorem short_dyadic_step {p q h : ℕ} (hp : p % 3 = 1) (hq : q % 3 = 1)
    (hpos : 1 ≤ h) (hs : q+1 = 2^h*p) (h32 : ¬32 ∣ q+1) :
    2^h = 2 ∨ 2^h = 8 := by
  have hh : h < 5 := by
    by_contra! hlarge
    apply h32
    rw [hs]
    exact (pow_dvd_pow 2 hlarge).trans (dvd_mul_right _ _)
  interval_cases h <;> first | decide | (norm_num at hs; omega)

/-- An infinite purely dyadic unary prime tail with vertices 1 mod 3 must have
32 dividing a shifted prime above every index. -/
theorem large_dyadic_rows (p h : ℕ → ℕ) (hp : ∀ i, (p i).Prime)
    (hbig : ∀ i, 8 < p i) (hinc : StrictMono p) (hmod : ∀ i, p i % 3 = 1)
    (hpos : ∀ i, 1 ≤ h i) (hs : ∀ i, p (i+1)+1 = 2^(h i)*p i) (N : ℕ) :
    ∃ j, N < j ∧ 32 ∣ p j+1 := by
  by_contra! hno
  apply no_infinite_two_eight (fun i => p (N+i)) (fun i => 2^(h (N+i)))
    (fun i => hp _) (fun i => hbig _) (fun i k hik => hinc (Nat.add_lt_add_left hik N))
  · intro i
    exact short_dyadic_step (hmod _) (hmod _) (hpos _) (hs (N+i)) (hno _ (by omega))
  · intro i
    simpa only [Nat.add_assoc] using hs (N+i)

#print axioms no_infinite_two_eight
#print axioms large_dyadic_rows
end Erdos1052SparseResidues
