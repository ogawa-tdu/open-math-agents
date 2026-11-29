import H2WTerminal
import H2JointForestBudget
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Int.NatAbs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace Erdos1052H2Leaves
open Polynomial

noncomputable def cyclotomicFactor (x i : ℕ) : ℕ := ((cyclotomic i ℤ).eval (x : ℤ)).natAbs
private def indices (u : ℕ) := (2*u).divisors \ u.divisors

/-- The cyclotomic block left by dividing X^(2u)-1 by X^u-1. -/
private theorem block_product {x u : ℕ} (xl : 3 ≤ x) (up : 0 < u) :
    ∏ i ∈ indices u, cyclotomicFactor x i = x^u+1 := by
  classical
  let E := fun i => (cyclotomic i ℤ).eval (x : ℤ)
  have prod (v : ℕ) (vp : 0 < v) : (∏ i ∈ v.divisors, E i) = (x:ℤ)^v-1 := by
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, E] using
      congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one vp ℤ)
  have sub : u.divisors ⊆ (2*u).divisors := fun _ h => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors h).trans (dvd_mul_left _ _), by positivity⟩
  have pp := Finset.prod_sdiff (f:=E) sub
  rw [prod u up, prod (2*u) (by positivity), Nat.mul_comm 2 u, pow_mul, pow_two] at pp
  have huge : 1 < x^u := lt_of_lt_of_le (by omega : 1<x) (Nat.le_self_pow up.ne' x)
  have hugeI : (1:ℤ) < (x:ℤ)^u := by exact_mod_cast huge
  have hne : (x:ℤ)^u - 1 ≠ 0 := by omega
  have ei : (∏ i ∈ indices u, E i) = (x : ℤ)^u+1 := by
    apply mul_right_cancel₀ hne
    change (∏ i ∈ (2*u).divisors \ u.divisors, E i) * _ = _
    rw [Nat.mul_comm 2 u, pp]
    ring
  calc
    _ = Int.natAbs (∏ i ∈ indices u, E i) := (map_prod Int.natAbsHom E (indices u)).symm
    _ = _ := by rw [ei]; exact_mod_cast (Int.natAbs_natCast (x^u + 1))

private theorem doubled_mem {u m : ℕ} (ou : Odd u) (h : m ∈ u.divisors) : 2*m ∈ indices u := by
  have up := Nat.ne_zero_of_mem_divisors h
  apply Finset.mem_sdiff.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors h), by positivity⟩, ?_⟩
  exact fun hin => ou.not_two_dvd_nat ((dvd_mul_right 2 m).trans (Nat.dvd_of_mem_divisors hin))

private theorem odd_prime_of_large_squarefree {v : ℕ} (large : 2 < v) (sq : Squarefree v) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ v := by
  by_cases even : 2 ∣ v
  · obtain ⟨k, hk⟩ := even
    obtain ⟨p, pp, pk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    refine ⟨p, pp, ?_, pk.trans (hk ▸ dvd_mul_left _ _)⟩
    rintro rfl
    apply (Nat.squarefree_iff_prime_squarefree.mp sq) 2 Nat.prime_two
    rw [hk]
    exact Nat.mul_dvd_mul_left 2 pk
  · obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
    exact ⟨p, pp, fun eq => even (eq ▸ pd), pd⟩

/-- Each odd divisor of the exponent labels a distinct odd prime divisor of
the squarefree shift. No primitive-divisor theorem or finite search is used. -/
theorem odd_divisor_injection {x u : ℕ} (xl : 3 ≤ x) (ou : Odd u) (sq : Squarefree (x^u+1)) :
    ∃ π : ℕ → ℕ, Set.InjOn π (↑u.divisors : Set ℕ) ∧ ∀ m ∈ u.divisors,
      (π m).Prime ∧ π m ≠ 2 ∧ π m ∣ x^u+1 ∧ π m ∣ cyclotomicFactor x (2*m) := by
  classical
  have up : 0 < u := by obtain ⟨k,h⟩ := ou; omega
  have total := block_product xl up
  have factor {i : ℕ} (hi : i ∈ indices u) : cyclotomicFactor x i ∣ x^u+1 := by
    rw [← total]
    exact Finset.dvd_prod_of_mem (cyclotomicFactor x) hi
  have witness (m : ℕ) (hm : m ∈ u.divisors) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ cyclotomicFactor x (2*m) := by
    have pos := Nat.pos_of_mem_divisors hm
    have lower := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := 2*m) (q := x) (by omega) (by omega)
    exact odd_prime_of_large_squarefree (show 2 < cyclotomicFactor x (2*m) by dsimp [cyclotomicFactor]; omega)
      (sq.squarefree_of_dvd (factor (doubled_mem ou hm)))
  let π := fun m => if h : m ∈ u.divisors then (witness m h).choose else 0
  have spec (m : ℕ) (hm : m ∈ u.divisors) : (π m).Prime ∧ π m ≠ 2 ∧ π m ∣ cyclotomicFactor x (2*m) := by
    simpa only [π, dif_pos hm] using (witness m hm).choose_spec
  refine ⟨π, ?_, fun m hm => ⟨(spec m hm).1, (spec m hm).2.1,
    (spec m hm).2.2.trans (factor (doubled_mem ou hm)), (spec m hm).2.2⟩⟩
  intro i hi j hj eq
  by_contra ne
  have ne' : 2*i ≠ 2*j := by omega
  have sub : ({2*i,2*j}:Finset ℕ) ⊆ indices u := Finset.insert_subset (doubled_mem ou hi)
    (Finset.singleton_subset_iff.mpr (doubled_mem ou hj))
  have inc := Finset.prod_dvd_prod_of_subset _ _ (cyclotomicFactor x) sub
  rw [Finset.prod_pair ne', total] at inc
  have dh : π i ∣ cyclotomicFactor x (2*j) := eq ▸ (spec j hj).2.2
  exact (Nat.squarefree_iff_prime_squarefree.mp sq) _ (spec i hi).1
    ((Nat.mul_dvd_mul (spec i hi).2.2 dh).trans inc)


open Erdos1052H2Path Erdos1052H2WTerminal Erdos1052H2Supply.Support Erdos1052H2SeedForest

/-- The prime representatives of the odd exponent divisors consume separate
side-forest vertices, with at most the terminal prime r as an exception. -/
theorem terminal_divisor_count {n w z q r L c₀ d A J u : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ t, t ∈ ({3967,w,z} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (noz : ¬ z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (qs : q ∈ simple n) (ou : Odd u) (uf : u ∣ n.factorization w) :
    u.divisors.card ≤ (sideForest n A).card + 1 ∧
      u.divisors.card ≤ (d.primeFactors.erase 2).card + 1 := by
  classical
  obtain ⟨wp, wn, w2⟩ := (hs w).mp (by simp)
  have perf := (candidate_data cand).1
  have fpos := (wp.pow_dvd_iff_le_factorization perf.2.ne').mp w2
  obtain ⟨k, fk⟩ := uf
  have kpos : k ≠ 0 := by rintro rfl; simp at fk; omega
  have xlarge : 3 ≤ w^k := (by have h := wp.two_le; omega : 3 ≤ w).trans (Nat.le_self_pow kpos w)
  have rowEq : (w^k)^u+1=1+w^n.factorization w := by rw [← pow_mul,fk,Nat.mul_comm k u,Nat.add_comm]
  have sq := row_squarefree cand hs noz evenf
  obtain ⟨π, inj, spec⟩ := odd_divisor_injection xlarge ou (rowEq ▸ sq)
  have maps (m : ℕ) (hm : m ∈ u.divisors) :
      π m = r ∨ (π m ∈ sideForest n A ∧ π m ∈ d.primeFactors.erase 2) := by
    obtain ⟨pp,p2,pW,_⟩ := spec m hm
    rw [rowEq] at pW
    have ps := (odd_divisor_simple cand hs noz evenf pp p2 pW).1
    have mod12 := (odd_divisor_sieve cand hs noz evenf pp p2 pW).2
    have notseven : π m ∉ seven := by
      intro mem
      simp only [seven, Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with e|e|e|e|e|e|e <;> rw [e] at mod12 <;> norm_num at mod12
    rw [Nat.add_comm 1, cert.terminal_eq] at pW
    rcases pp.dvd_mul.mp pW with pd | pr
    · right
      have pA : π m ∣ A := by rw [cert.product]; exact dvd_mul_of_dvd_left pd _
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ps,notseven⟩,
        π m, ps, pA, Relation.ReflTransGen.refl⟩,
        Finset.mem_erase.mpr ⟨p2, Nat.mem_primeFactors.mpr ⟨pp,pd,cert.terminal_pos.ne'⟩⟩⟩
    · have rs := (trace_cofactors qs cert.path).1
      have rp := Nat.prime_of_mem_primeFactors (mem_simple rs).1
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp rp).mp pr)
  have count (F : Finset ℕ) (send : ∀ m ∈ u.divisors, π m = r ∨ π m ∈ F) :
      u.divisors.card ≤ F.card + 1 := by
    have h := Finset.card_le_card_of_injOn (t := insert r F) π
      (fun m hm => Finset.mem_insert.mpr (send m hm)) inj
    exact h.trans (Finset.card_insert_le _ _)
  exact ⟨count _ (fun m hm => (maps m hm).imp_right And.left),
    count _ (fun m hm => (maps m hm).imp_right And.right)⟩


/-- A side-forest vertex consumes at least one binary valuation unit. -/
private theorem forest_size (n A : ℕ) :
    (sideForest n A).card ≤ ∑ p ∈ sideForest n A, (p+1).factorization 2 := by
  classical
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  have s := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) (Erdos1052SeedFactors.simple_shift_even s)

/-- Every odd divisor forces a separate binary cost in the shallow H=2 row
budget, apart from the one prime that can be the selected terminal. -/
theorem shallow_divisor_budget {n w z q r c₀ d A J u : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w 2 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (wm : w%3 = 1) (zm : z%3 = 2) (hz : z = 2^n.factorization 2+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (sh : ∀ p ∈ inside n z, (p+1).factorization z ≤ 2)
    (noz : ¬z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (ou : Odd u) (uf : u ∣ n.factorization w) :
    2 * A.factorization 2 + 2 * u.divisors.card + 40 ≤ n.factorization 2 := by
  have count := (terminal_divisor_count cert cand hS noz evenf qs ou uf).1
  have size := forest_size n A
  have budget := cert.candidate_shallow_joint_forest_budget cand hS wm zm hz H qs qo (Or.inr ⟨rfl,rfl⟩) sh
  omega

/-- The same accounting for any depth of the seed tree keeps its entire
binary charge as a separate summand. -/
theorem arbitrary_depth_divisor_budget {n w z q r c₀ d A J u : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r w 2 cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (wm : w%3 = 1) (zm : z%3 = 2) (hz : z = 2^n.factorization 2+1)
    (H : ∑ x ∈ n.primeFactors \ inside n z, shiftWeight n z x = 2)
    (qs : q ∈ simple n) (qo : q ∉ inside n z)
    (noz : ¬z ∣ 1+w^n.factorization w) (evenf : Even (n.factorization w))
    (ou : Odd u) (uf : u ∣ n.factorization w) :
    A.factorization 2 + u.divisors.card +
      (∑ p ∈ inside n z \ seven, (p+1).factorization 2) + 21 ≤ n.factorization 2 := by
  have count := (terminal_divisor_count cert cand hS noz evenf qs ou uf).1
  have size := forest_size n A
  have budget := cert.joint_forest_binary_budget cand hS wm zm hz H qs qo (Or.inr ⟨rfl,rfl⟩)
  omega

/-- In a squarefree shift each cyclotomic representative is primitive: an odd
prime dividing the exponent would occur twice, so it cannot divide the index. -/
theorem representative_order {x u m p : ℕ} (sq : Squarefree (x^u+1))
    (du : m ∈ u.divisors) (pp : p.Prime) (p2 : p ≠ 2) (pr : p ∣ x^u+1)
    (pc : p ∣ cyclotomicFactor x (2*m)) :
    orderOf (x : ZMod p) = 2*m ∧ 2*m ∣ p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have pu : ¬ p ∣ u := by
    intro bad
    have twice := square_dvd_shift_of_dvd_exponent pp p2 bad pr
    exact (Nat.squarefree_iff_prime_squarefree.mp sq) p pp (by simpa only [pow_two] using twice)
  have np2 : ¬ p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have pi : ¬ p ∣ 2*m := fun h => (pp.dvd_mul.mp h).elim np2
    (fun pm => pu (pm.trans (Nat.dvd_of_mem_divisors du)))
  let : NeZero ((2*m : ℕ) : ZMod p) := ⟨fun h => pi ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have root : IsRoot (cyclotomic (2*m) (ZMod p)) (x : ZMod p) := by
    have zd : (p:ℤ) ∣ (cyclotomic (2*m) ℤ).eval (x:ℤ) := Int.dvd_natAbs.mp (by exact_mod_cast pc)
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zd
    have compat := Polynomial.cyclotomic.eval_apply (x : ℤ) (2*m) (Int.castRingHom (ZMod p))
    simpa only [Int.coe_castRingHom, Int.cast_natCast, zero, IsRoot.def] using compat
  have primitive := isRoot_cyclotomic_iff.mp root
  have px : ¬p ∣ x := by
    intro dx
    have up := Nat.ne_zero_of_mem_divisors du
    have xp := dx.trans (dvd_pow_self x up)
    exact pp.not_dvd_one ((Nat.dvd_add_right xp).mp pr)
  have bound := ZMod.orderOf_dvd_card_sub_one (show (x:ZMod p) ≠ 0 from fun h => px ((ZMod.natCast_eq_zero_iff _ _).mp h))
  exact ⟨primitive.eq_orderOf.symm, primitive.eq_orderOf ▸ bound⟩


private theorem lift_square {M : Type*} [Monoid M] (x : M) {m : ℕ}
    (h : orderOf (x^2) = 2*m) : orderOf x = 2*(2*m) := by
  have g := orderOf_pow' x (by decide : 2 ≠ 0)
  have even : 2 ∣ orderOf x := by
    by_contra bad
    have co := (Nat.prime_two.coprime_iff_not_dvd.mpr bad).symm.gcd_eq_one
    rw [co, Nat.div_one] at g
    exact bad (g ▸ h ▸ dvd_mul_right _ _)
  rw [Nat.gcd_eq_right even] at g
  have rebuild := Nat.div_mul_cancel even
  rw [←g, h] at rebuild
  omega

private theorem lift_square_iter {M : Type*} [Monoid M] (j : ℕ) (x : M) {m : ℕ}
    (h : orderOf (x ^ (2^j)) = 2*m) : orderOf x = 2^(j+1)*m := by
  induction j generalizing x with
  | zero => simpa using h
  | succ j ih =>
    have hh : orderOf ((x^2)^(2^j)) = 2*m := by
      simpa only [← pow_mul, pow_succ' 2 j] using h
    have hsq := ih (x^2) hh
    rw [pow_succ' (2:ℕ) j, Nat.mul_assoc] at hsq
    have hfull := lift_square x hsq
    rw [pow_succ' (2:ℕ) (j+1), pow_succ' (2:ℕ) j, Nat.mul_assoc, Nat.mul_assoc]
    exact hfull

/-- If u is the full odd part of the exponent, each labelled representative
has exact order 2^(s+1)*m in the original base, not only in its powered base. -/
theorem odd_part_primitive_roots {w s u : ℕ} (wl : 3 ≤ w) (ou : Odd u)
    (sq : Squarefree (w^(2^s*u)+1)) : ∃ π : ℕ → ℕ,
    Set.InjOn π (↑u.divisors : Set ℕ) ∧ ∀ m ∈ u.divisors,
      (π m).Prime ∧ π m ≠ 2 ∧ π m ∣ w^(2^s*u)+1 ∧
      orderOf (w : ZMod (π m)) = 2^(s+1)*m ∧ 2^(s+1)*m ∣ π m - 1 := by
  let x := w^(2^s)
  have xp : 3 ≤ x := wl.trans (Nat.le_self_pow (by positivity : (2:ℕ)^s ≠ 0) w)
  have eq : x^u+1=w^(2^s*u)+1 := by dsimp [x]; rw [pow_mul]
  obtain ⟨π,inj,spec⟩ := odd_divisor_injection xp ou (eq ▸ sq)
  refine ⟨π,inj,?_⟩
  intro m hm
  obtain ⟨pp,p2,dv,dc⟩ := spec m hm
  let : Fact (π m).Prime := ⟨pp⟩
  have order := (representative_order (eq ▸ sq) hm pp p2 dv dc).1
  have lifted := lift_square_iter s (w : ZMod (π m)) (m:=m) (by simpa only [x, Nat.cast_pow] using order)
  rw [eq] at dv
  have ndiv : ¬π m ∣ w := by
    intro bad
    have up := Nat.ne_zero_of_mem_divisors hm
    have q := bad.trans (dvd_pow_self w (by positivity : 2^s*u ≠ 0))
    exact pp.not_dvd_one ((Nat.dvd_add_right q).mp dv)
  have wnz : (w : ZMod (π m)) ≠ 0 := fun h => ndiv ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact ⟨pp,p2,dv,lifted, lifted ▸ ZMod.orderOf_dvd_card_sub_one wnz⟩

/-- A single prime terminal can remove at most one primitive representative.
Deleting the largest divisor gives an explicit lower bound independent of
which representative the terminal actually consumes. -/
theorem primitive_product_lower {w s u d r : ℕ} (wl : 3 ≤ w) (ou : Odd u)
    (sq : Squarefree (w^(2^s*u)+1)) (rp : r.Prime)
    (eq : w^(2^s*u)+1=d*r) :
    (∏ m ∈ u.divisors.erase u, (2^(s+1)*m+1)) ≤ d := by
  classical
  obtain ⟨π, inj, spec⟩ := odd_part_primitive_roots wl ou sq
  have un : u ≠ 0 := by obtain ⟨j,hj⟩ := ou; omega
  have um := Nat.mem_divisors_self u un
  have dn : d ≠ 0 := by rintro rfl; simp at eq
  obtain ⟨t,tm,excluded⟩ : ∃ t ∈ u.divisors, ∀ m ∈ u.divisors.erase t, π m ≠ r := by
    by_cases hr : ∃ t ∈ u.divisors, π t = r
    · obtain ⟨t, ht, tr⟩ := hr
      exact ⟨t, ht, fun m hm mr => (Finset.mem_erase.mp hm).1
        (inj (Finset.mem_of_mem_erase hm) ht (mr.trans tr.symm))⟩
    · exact ⟨u, um, fun m hm mr => hr ⟨m, Finset.mem_of_mem_erase hm, mr⟩⟩
  let T := u.divisors.erase t
  have sub : T.image π ⊆ d.primeFactors := by
    intro p pin
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp pin
    obtain ⟨pp,_,dv,_,_⟩ := spec m (Finset.mem_of_mem_erase hm)
    rw [eq] at dv
    have pd := (pp.dvd_mul.mp dv).resolve_right (fun pr => excluded m hm ((Nat.prime_dvd_prime_iff_eq pp rp).mp pr))
    exact Nat.mem_primeFactors.mpr ⟨pp,pd,dn⟩
  have factors := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd d)
  have ip : Set.InjOn π (↑T : Set ℕ) := fun m hm l hl => inj (Finset.mem_of_mem_erase hm) (Finset.mem_of_mem_erase hl)
  rw [Finset.prod_image ip] at factors
  let F := fun m : ℕ => 2^(s+1)*m+1
  have estimates : (∏ m ∈ T, F m) ≤ d := by
    apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero dn) factors)
    apply Finset.prod_le_prod'
    intro m hm
    obtain ⟨pp,_,_,_,ord⟩ := spec m (Finset.mem_of_mem_erase hm)
    have hi := pp.two_le
    have lower := Nat.le_of_dvd (by omega : 0 < π m - 1) ord
    dsimp [F]
    simpa only [id_eq] using (by omega : 2^(s+1)*m+1 ≤ π m)
  have totalU := Finset.mul_prod_erase u.divisors F um
  have totalT := Finset.mul_prod_erase u.divisors F tm
  have tu : t ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero un) (Nat.dvd_of_mem_divisors tm)
  have coeff : F t ≤ F u := Nat.add_le_add_right (Nat.mul_le_mul_left _ tu) _
  have monot := Nat.mul_le_mul_right (∏ m ∈ T, F m) coeff
  change F t * (∏ m ∈ u.divisors.erase t, F m) ≤ F u * (∏ m ∈ T, F m) at monot
  rw [totalT, ←totalU] at monot
  exact (Nat.le_of_mul_le_mul_left monot (by dsimp [F]; omega)).trans estimates

#print axioms primitive_product_lower
#print axioms odd_part_primitive_roots
#print axioms odd_divisor_injection
#print axioms terminal_divisor_count
#print axioms shallow_divisor_budget
#print axioms arbitrary_depth_divisor_budget
#print axioms representative_order
end Erdos1052H2Leaves
