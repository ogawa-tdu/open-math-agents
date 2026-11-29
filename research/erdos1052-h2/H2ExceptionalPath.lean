import H2RTerminalGap
import H2EndpointShape
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace Erdos1052H2Path
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052SeedActual Erdos1052H2SeedForest

/-- The actual terminal row, including a zero-length path. -/
private theorem top_edge {n z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J) (qs : q ∈ simple n) (zo : Odd z) :
    ∃ x : ℕ, Odd x ∧ r+1 = cs.head?.getD c₀ * x := by
  have path := cert.path
  cases path with
  | nil => exact ⟨z,zo,cert.initial_eq⟩
  | @snoc x y tail prev step =>
    have xs := (trace_cofactors qs prev).1
    exact ⟨x,(Nat.prime_of_mem_primeFactors (mem_simple xs).1).odd_of_ne_two (mem_simple xs).2.1,
      (upstream_quotient _ _ step).1⟩

/-- At minimal R quotient, the uppermost cofactor carries exactly the
2-part of e+1 up to the precision 2^7 of the fixed divisor 3968.
The global unique supplier of 31 excludes the residue -1 mod 31 for e. -/
theorem ActualCoefficients.exceptional_R_top {n z q r L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (zo : Odd z) (d0 : d=3968) :
    r ≡ n.factorization 3967 [MOD 3968] ∧ ¬31 ∣ n.factorization 3967+1 ∧
      ∀ j : ℕ, 2^j ∣ 3968 → (2^j ∣ cs.head?.getD c₀ ↔ 2^j ∣ n.factorization 3967+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_,_,unique,el,_⟩ := cand
  obtain ⟨N,hn,mod⟩ := R_geometric_cofactor oddR
  have term := cert.terminal_eq
  rw [d0] at term
  have eq : r=N := Nat.eq_of_mul_eq_mul_left (by decide : 0<3968) (term.symm.trans hn)
  have congr : r+1 ≡ n.factorization 3967+1 [MOD 3968] := (show r ≡ _ [MOD 3968] by simpa [eq] using mod).add_right 1
  have rs := (trace_cofactors qs cert.path).1
  have info := mem_simple rs
  have ne : r≠3967 := by
    intro eq
    have e3 : 3 ≤ n.factorization 3967 := el
    have one : n.factorization r = 1 := info.2.2
    rw [eq] at one
    clear * - one e3
    omega
  have nd := unique r info.1 ne
  rw [info.2.2,pow_one,Nat.add_comm 1 r] at nd
  refine ⟨by simpa [eq] using mod, fun bad => nd ((congr.dvd_iff (by decide : 31 ∣ 3968)).mpr bad), ?_⟩
  intro j jd
  obtain ⟨x,xo,edge⟩ := top_edge cert qs zo
  rw [← congr.dvd_iff jd, edge]
  exact ((Nat.coprime_two_left.mpr xo).pow_left j).dvd_mul_right.symm

private instance primeR : Fact (Nat.Prime 3967) := ⟨by norm_num⟩

/-- The Euler test uses two bounded modular exponentiations. The index is
reduced modulo 660 and the exponent of 2 modulo 1983. -/
def exceptionalRIndex (t : ℕ) : Bool :=
  (((2 : ZMod 3967)^((2 : ZMod 1983)^(t%660)).val + 1)^1983 == 1)

private theorem reduce_pow {M : Type*} [Monoid M] (x : M) (m k : ℕ) (one : x^m=1) :
    x^k = x^(k%m) := by
  calc x^k = x^(k%m+m*(k/m)) := by rw [Nat.mod_add_div]
       _ = x^(k%m) := by rw [pow_add, pow_mul, one, one_pow, mul_one]

private theorem periodic_seed (t : ℕ) :
    ((2:ZMod 3967)^(2^t) + 1)^1983 =
      ((2:ZMod 3967)^((2:ZMod 1983)^(t%660)).val + 1)^1983 := by
  have red := reduce_pow (2 : ZMod 3967) 1983 (2^t) (by reduce_mod_char)
  have red' := reduce_pow (2 : ZMod 1983) 660 t (by reduce_mod_char)
  have val : ((2 : ZMod 1983)^(t%660)).val = (2^t)%1983 := by
    rw [←red', ←ZMod.val_natCast]
    norm_cast
  rw [val, ←red]

/-- A zero-length actual path at d=3968 makes 3967^e congruent to -63²
modulo z. Reciprocity at the fixed prime then gives a finite, periodic
necessary test on the Fermat index. -/
theorem ActualCoefficients.exceptional_R_empty_test {n z q r L c₀ d A J t : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (zp : z.Prime) (big : 3967 < z) (z4 : z%4=1) (he : Odd (n.factorization 3967))
    (F : z=2^(2^t)+1) (d0 : d=3968) (empty : cs=[]) :
    legendreSym 3967 z = 1 ∧ exceptionalRIndex t = true := by
  let instZ : Fact z.Prime := ⟨zp⟩
  have qr : q=r := by
    have path := cert.path
    subst cs
    cases path
    rfl
  have extra : z ∣ 3967^(n.factorization 3967)+3969 := by
    refine ⟨3968*c₀, ?_⟩
    have hq := cert.initial_eq
    rw [qr] at hq
    have row := cert.terminal_eq
    rw [d0] at row
    nlinarith only [row,congrArg (3968*·) hq]
  have Fzero := (ZMod.natCast_eq_zero_iff _ _).mpr extra
  push_cast at Fzero
  have powEq : (3967 : ZMod z)^(n.factorization 3967) = (-1)*(63 : ZMod z)^2 := by
    linear_combination Fzero
  have nonzero (m : ℕ) (pos : 0 < m) (lt : m<z) : ((m:ℤ):ZMod z) ≠ 0 := by
    intro bad
    have d := (ZMod.natCast_eq_zero_iff m z).mp (by exact_mod_cast bad)
    exact lt.not_ge (Nat.le_of_dvd pos d)
  have rn : (((3967:ℤ):ZMod z)) ≠ 0 := by simpa using nonzero 3967 (by decide) big
  have sn : (((63:ℤ):ZMod z)) ≠ 0 := by simpa using nonzero 63 (by decide) (by omega)
  have chars : legendreSym z (3967:ℤ)^(n.factorization 3967) =
      legendreSym z (-1) * legendreSym z 63 ^ 2 := by
    have out := congrArg (quadraticChar (ZMod z)) powEq
    simpa only [map_pow, map_mul, legendreSym, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using out
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_succ,pow_mul,legendreSym.sq_one z rn, one_pow, one_mul,
    legendreSym.sq_one z sn, mul_one, legendreSym.at_neg_one (by omega : z≠2),
    ZMod.χ₄_nat_one_mod_four z4] at chars
  have sym : legendreSym 3967 z = 1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four z4 (by decide : (3967:ℕ)≠2)).trans chars
  refine ⟨sym, ?_⟩
  have zr : (z:ZMod 3967) ≠ 0 := by
    intro zero
    have dz := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have eq := (Nat.prime_dvd_prime_iff_eq primeR.out zp).mp dz
    omega
  have square := (legendreSym.eq_one_iff' 3967 zr).mp sym
  have euler := (ZMod.euler_criterion 3967 zr).mp square
  change (z : ZMod 3967)^1983 = 1 at euler
  rw [F] at euler
  push_cast at euler
  apply beq_iff_eq.mpr
  rwa [← periodic_seed t]

/-- Fixed recursion depth permits checking the complete 660-index period in
the kernel. One step consumes one binary digit of the exponent. -/
private def binPow {M : Type*} [Monoid M] : ℕ → M → ℕ → M
  | 0, _, _ => 1
  | f+1, x, e =>
    let y := binPow f (x*x) (e/2)
    if e%2=0 then y else y*x

private theorem binPow_eq {M : Type*} [Monoid M] (f : ℕ) (x : M) (e : ℕ)
    (bound : e < 2^f) : binPow f x e = x^e := by
  induction f generalizing x e with
  | zero =>
    have zero : e=0 := by simpa using bound
    simp [zero,binPow]
  | succ f ih =>
    rw [pow_succ] at bound
    have smaller : e/2 < 2^f := by omega
    rw [binPow, ih _ _ smaller, ←pow_two, ←pow_mul]
    split_ifs with h
    · congr 1; omega
    · rw [←pow_succ]; congr 1; omega

/-- Power bounded Boolean evaluator, equivalent to the general Euler test. -/
private def fastRIndex (t : ℕ) : Bool :=
  binPow 11 (binPow 11 (2 : ZMod 3967) (binPow 10 (2 : ZMod 1983) (t%660)).val + 1)
    1983 == 1

private theorem index_eq_fast (t : ℕ) : exceptionalRIndex t = fastRIndex t := by
  have low : t%660 < 2^10 := (Nat.mod_lt t (by decide : 0<660)).trans_le (by decide)
  have low' : ((2 : ZMod 1983)^(t%660)).val < 2^11 :=
    (ZMod.val_lt _).trans_le (by decide)
  rw [exceptionalRIndex, fastRIndex, binPow_eq 10 _ _ low, binPow_eq 11 _ _ low',
    binPow_eq 11 _ _ (by decide : 1983 < 2^11)]

theorem exceptional_R_index_count :
    (List.range 660).countP (fun t => !(exceptionalRIndex t)) = 336 := by
  simp only [index_eq_fast]
  decide +kernel

private theorem oddPart_one {n w z c r : ℕ} (perf : ByUnitaryProduct n)
    (hS : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (wm : w%3=1) (sevenIn : seven ⊆ simple n)
    (rs : r ∈ simple n) (big : 607 < r) (noz : ¬ z ∣ c) (cDiv : c ∣ r+1) :
    (ordCompl[2] c) % 3 = 1 := by
  let m := ordCompl[2] c
  have cn := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos cDiv (by omega))
  have md : m ∣ c := Nat.ordCompl_dvd c 2
  have row : r%3=1 := simple_mod_three perf sevenIn rs (by omega) (by omega)
  have n3 : m%3 ≠ 0 := by
    intro zero
    have div := (Nat.dvd_of_mod_eq_zero zero).trans (md.trans cDiv)
    omega
  have n2 : m%3 ≠ 2 := by
    intro two
    obtain ⟨p,pp,pm,p3⟩ := Erdos1052H2PairModThree.witness_prime two
    have p2 : p≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two cn pm
    have pr := pm.trans (md.trans cDiv)
    have five : p≠5 := by
      intro eq
      have owner := source_unique perf (sevenIn (by decide : 5 ∈ seven)) rs
        (sevenIn (by decide : 19 ∈ seven)) (eq ▸ pr) (by decide)
      omega
    have pn := (pp.dvd_mul.mp (pr.trans (Erdos1052SeedFactors.simple_shift_dvd perf rs))).resolve_left
      (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
    have eq := Erdos1052H2PairModThree.only_seed perf hS rfl wm sevenIn pp pn p2 five p3
    exact noz (eq ▸ pm.trans md)
  change m%3=1
  omega

private theorem even_exponent_iff_mod_one {c : ℕ} (oddPart : (ordCompl[2] c)%3=1) :
    Even (c.factorization 2) ↔ c%3=1 := by
  have eq : (2^(c.factorization 2))%3 = c%3 := by
    conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self c 2]
    rw [Nat.mul_mod, oddPart, mul_one, Nat.mod_mod]
  have hpow (k : ℕ) : (2^(2*k))%3=1 := by
    have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    rw [pow_mul]
    simpa [Nat.ModEq] using h.pow k
  constructor
  · rintro ⟨k,hk⟩
    rw [←eq, show c.factorization 2=2*k by omega]
    exact hpow k
  · intro cm
    rcases Nat.even_or_odd (c.factorization 2) with h|⟨k,hk⟩
    · exact h
    · rw [hk,pow_succ,Nat.mul_mod,hpow] at eq
      omega

private theorem top_mod_three {n z q r c₀ : ℕ} {cs : List ℕ}
    (perf : ByUnitaryProduct n) (sevenIn : seven ⊆ simple n) (qs : q ∈ simple n)
    (qm : 607 < q) (zm : z%3=2) (start : q+1=c₀*z)
    (path : Trace (upstream n) q r cs) : (cs.head?.getD c₀)%3=1 ↔ cs=[] := by
  cases path with
  | nil =>
    have q3 := simple_mod_three perf sevenIn qs (by omega) (by omega)
    have h := congrArg (·%3) start
    change (q+1)%3=(c₀*z)%3 at h
    rw [Nat.mul_mod,zm] at h
    simp only [List.head?, Option.getD_none, iff_true]
    omega
  | @snoc x y tail prev step =>
    obtain ⟨xs, qx, _⟩ := trace_cofactors qs prev
    have ys := step.1
    have xy := step.2.1
    have x3 := simple_mod_three perf sevenIn xs (by omega) (by omega)
    have y3 := simple_mod_three perf sevenIn ys (by omega) (by omega)
    have h := congrArg (·%3) (upstream_quotient _ _ step).1
    change (_+1)%3=(_*x)%3 at h
    rw [Nat.mul_mod,x3,mul_one,Nat.mod_mod] at h
    simp only [List.head?, Option.getD_some, List.cons_ne_nil, iff_false]
    omega

/-- In the seed-free product of a minimum-weight path, the parity of the
two-adic valuation of the outermost quotient detects whether the path is
empty. This part does not require the exceptional value of d. -/
theorem ActualCoefficients.top_even_iff_empty {n w z q r b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (qs : q ∈ simple n) (large : 607<q) (af : ¬ z ∣ A) :
    Even ((cs.head?.getD c₀).factorization 2) ↔ cs=[] := by
  obtain ⟨perf, sevenIn, _⟩ := candidate_data cand
  obtain ⟨zp,z2,_⟩ := (hS z).mp (by simp)
  obtain ⟨rs,qr,_⟩ := trace_cofactors qs cert.path
  obtain ⟨x,_,endrow⟩ := top_edge cert qs (zp.odd_of_ne_two z2)
  have cP : cs.head?.getD c₀ ∣ prodCoeff c₀ cs := by
    cases cs with
    | nil => exact dvd_rfl
    | cons c tail => exact dvd_mul_right _ _
  have ca : cs.head?.getD c₀ ∣ A := cert.product ▸ dvd_mul_of_dvd_right cP _
  have cr : cs.head?.getD c₀ ∣ r+1 := ⟨x,endrow⟩
  have oddPart := oddPart_one perf hS wm sevenIn rs (large.trans_le qr)
    (fun div => af (div.trans ca)) cr
  exact (even_exponent_iff_mod_one oddPart).trans
    (top_mod_three perf sevenIn qs large zm cert.initial_eq cert.path)

/-- The two independent obstructions close the exceptional value of d when the
Fermat-index test fails and v₂(e+1) is even and below seven. The surviving
alternative is the explicit lower bound 3968(2e+1). -/
theorem ActualCoefficients.exceptional_R_cross_gap {n w z q r L c₀ d A J t : ℕ} {cs : List ℕ}
    (cert : ActualCoefficients n z q r 3967 L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hS : ∀ p, p ∈ ({3967,w,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (wm : w%3=1) (zm : z%3=2) (qs : q ∈ simple n) (af : ¬ z ∣ A)
    (F : z=2^(2^t)+1) (failed : exceptionalRIndex t = false)
    (small : (n.factorization 3967+1).factorization 2 < 7)
    (even : Even ((n.factorization 3967+1).factorization 2)) :
    3968*(2*n.factorization 3967+1) ≤ d := by
  obtain ⟨zp,z2,zsq⟩ := (hS z).mp (by simp)
  have zl : 7756 ≤ z := by
    obtain ⟨_,_,S,sup,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gap,_⟩ := cand
    exact (gap z ((sup z).mpr ⟨zp,z2,zsq⟩) (by rintro rfl; norm_num at zm)).1
  have ql : 607 < q := by
    have h := Nat.mul_le_mul_right z cert.initial_ge
    have eq := cert.initial_eq
    omega
  have z4 : z%4=1 := by
    cases t with
    | zero => simp at F; omega
    | succ t =>
      rw [F, pow_succ 2 t, pow_mul]
      have ev : Even ((2:ℕ)^(2^t)) :=
        (by decide : Even 2).pow_of_ne_zero (by positivity)
      obtain ⟨k,hk⟩ := ev
      rw [hk, sq]
      have eq : (k+k)*(k+k)+1 = 4*(k*k)+1 := by ring
      rw [eq]
      omega
  have he : Odd (n.factorization 3967) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oddR,_⟩ := cand
    exact oddR
  rcases cert.R_terminal_quotient_gap cand qs zp z2 zsq zm with ⟨d0,_⟩ | done
  · have top := (cert.exceptional_R_top cand qs (zp.odd_of_ne_two z2) d0).2.2
    let k := (n.factorization 3967+1).factorization 2
    let c := cs.head?.getD c₀
    have cn : c ≠ 0 := by
      obtain ⟨x,_,edge⟩ := top_edge cert qs (zp.odd_of_ne_two z2)
      change r+1=c*x at edge
      intro eq
      simp [eq] at edge
    have e0 : n.factorization 3967+1 ≠ 0 := by omega
    have test (j : ℕ) (hj : j≤7) : j ≤ c.factorization 2 ↔ j ≤ k := by
      have dv : 2^j ∣ 3968 :=
        (pow_dvd_pow 2 hj).trans (by decide : (2:ℕ)^7 ∣ 3968)
      exact (Nat.prime_two.pow_dvd_iff_le_factorization cn).symm.trans
        ((top j dv).trans (Nat.prime_two.pow_dvd_iff_le_factorization e0))
    have sk : k<7 := small
    have low := (test k sk.le).mpr le_rfl
    have high := (test (k+1) (by omega)).not.mpr (by omega)
    have value : c.factorization 2 = k := by omega
    have par : Even (c.factorization 2) := value ▸ even
    have empty := (cert.top_even_iff_empty cand hS wm zm qs ql af).mp par
    have pass := (cert.exceptional_R_empty_test zp (by omega) z4 he F d0 empty).2
    exact False.elim (Bool.noConfusion (pass.symm.trans failed))
  · exact done

end Erdos1052H2Path
#print axioms Erdos1052H2Path.ActualCoefficients.exceptional_R_top
#print axioms Erdos1052H2Path.ActualCoefficients.exceptional_R_empty_test

#print axioms Erdos1052H2Path.exceptional_R_index_count

#print axioms Erdos1052H2Path.ActualCoefficients.top_even_iff_empty

#print axioms Erdos1052H2Path.ActualCoefficients.exceptional_R_cross_gap
