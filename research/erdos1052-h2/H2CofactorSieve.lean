import H2EndpointShape
import H2CofactorSupport

/-! An exact small-prime screen for the full H2 family. The finite table
contains 15 * 8 trial shifted powers, after the recursive restriction on
their odd parts. Its four survivors are necessary possibilities. -/

namespace Erdos1052H2Sieve
set_option maxRecDepth 24000
set_option maxHeartbeats 260000

open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest

def extra : Finset ℕ := {7933, 8191, 16381, 19423}
def smallSimple : Finset ℕ := seven ∪ extra
private def oddParts : Finset ℕ := {1,223,607,3967,7933,8191,16381,19423}

private def rowTest (k m : ℕ) : Bool :=
  let p := 2 ^ k * m - 1
  if p < 2223 then true else if 30582 ≤ p then true else if p ∈ extra then true
  else decide (2 ∣ p ∨ 3 ∣ p ∨ 5 ∣ p ∨ 17 ∣ p)

private def partsList : List ℕ := [1,223,607,3967,7933,8191,16381,19423]

private theorem rows_valid :
    (List.range 15).all (fun k => partsList.all (rowTest k)) = true := by
  decide +kernel

private theorem finite_table :
    ∀ k : Fin 15, ∀ m ∈ oddParts,
      2223 ≤ 2^k.val*m-1 → 2^k.val*m-1 < 30582 →
      (2^k.val*m-1).Prime → 2^k.val*m-1 ∈ extra := by
  intro k m hm lower upper prime
  have member : m ∈ partsList := by
    simpa only [partsList, oddParts, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton] using hm
  have rows := List.all_eq_true.mp rows_valid k.val (List.mem_range.mpr k.isLt)
  have cell := List.all_eq_true.mp rows m member
  by_contra bad
  simp only [rowTest, if_neg (Nat.not_lt.mpr lower), if_neg (Nat.not_le.mpr upper),
    if_neg bad, decide_eq_true_eq] at cell
  have no (c : ℕ) (cp : c.Prime) (lt : c < 2 ^ k.val * m - 1) (dv : c ∣ 2 ^ k.val * m - 1) :
      False := lt.ne ((Nat.prime_dvd_prime_iff_eq cp prime).mp dv)
  rcases cell with h|h|h|h
  · exact no 2 (by decide) (by omega) h
  · exact no 3 (by decide) (by omega) h
  · exact no 5 (by decide) (by omega) h
  · exact no 17 (by decide) (by omega) h

set_option maxHeartbeats 1000000 in
/-- The global constraints used by the recursive sieve. -/
private theorem candidate_constraints {n : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates) :
    (∀ p, p.Prime → p ≠ 2 → p ≠ 3967 → p < 15292 → p ∣ n → p ∈ simple n) ∧
    (∀ p ∈ simple n, p ∉ seven →
       ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 19 ∣ p+1 ∧ ¬ 31 ∣ p+1) ∧
    (∀ p, p.Prime → p ≠ 2 → p ≠ 3967 → p%3 = 1 → p ∉ Erdos1052MixedCandidates.survivors →
       p ∣ n → p ∈ simple n) := by
  obtain ⟨perf,hs,_⟩ := candidate_data cand
  obtain ⟨hn,_hns,S,hS,hadm,hcap,_h4,h3,h5,h7,h19,hN,h16,h64,h31,
    hsmall,h607,h223,_h433,h991,_h1213,_h1783,_h3967,_ho,_h31e,_hexc,h31source,
    h3e,hx,hlo,hhi,hgap,_hnew⟩ := cand
  obtain ⟨card,_,z,w,wm,eq,_,_,_,_,_,zm,_⟩ := Erdos1052H2Finite.classified perf hS hadm hcap h3 h5 h7 h19 h31 h223 h607
    hN h16 h64 hsmall h991 hx hlo hhi hgap h31source
  have three : 3 ≤ S.card := card.ge
  have not_one : n.factorization 3967 ≠ 1 := fun e => by rw [e] at h3e; exact (by decide : ¬3≤1) h3e
  constructor
  · intro p pp p2 pR small pd
    exact simple_of_dvd perf.2.ne' hS pp p2 pd
      (fun h => small.not_ge ((hgap p h pR).2.1 three))
  · refine ⟨fun p ps h => saturated perf hs not_one h31source ps h, ?_⟩
    intro p pp p2 pR modp list pd
    refine simple_of_dvd perf.2.ne' hS pp p2 pd ?_
    rw [eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact pR h
    · exact list (h ▸ wm)
    · rw [h,zm] at modp
      exact (by decide : 2 ≠ 1) modp

/-- An odd prime divisor of a simple shift below the window is strictly
smaller than its parent and enters the candidate's support. -/
theorem child_support {n p t : ℕ} (perf : ByUnitaryProduct n) (ps : p ∈ simple n)
    (tp : t.Prime) (t2 : t ≠ 2) (dv : t ∣ p+1) : t ∣ n ∧ 2*t ≤ p+1 := by
  have pd := (mem_simple ps).1
  have pp := (Nat.mem_primeFactors.mp pd).1
  have po := pp.odd_of_ne_two (mem_simple ps).2.1
  have two : 2 ∣ p+1 := even_iff_two_dvd.mp po.add_one
  have co := Nat.coprime_two_left.mpr (tp.odd_of_ne_two t2)
  have twice := co.mul_dvd_of_dvd_of_dvd two dv
  have shift := Erdos1052SeedFactors.simple_shift_dvd perf ps
  exact ⟨co.symm.dvd_of_dvd_mul_left (dv.trans shift), Nat.le_of_dvd (by omega) twice⟩

private lemma halfBounds {t p : ℕ} (half : 2*t ≤ p+1) (lo : 2223 ≤ p) (hi : p < 30582) :
    t < 15292 ∧ t < p := by omega

private theorem eligibleChild {t : ℕ} (mem : t ∈ smallSimple) (n3 : t≠3) (n5 : t≠5)
    (n7 : t≠7) (n19 : t≠19) (n31 : t≠31) : t ∈ oddParts ∧ 223 ≤ t := by
  simp only [smallSimple,seven,extra,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with (h|h|h|h|h|h|h)|(h|h|h|h)
  all_goals subst t; first | contradiction | decide

private theorem sqImpossible {p m d : ℕ} (sq : d^2 ≤ m) (hmin : 223 ≤ d)
    (mp : m ≤ p+1) (bound : p < 30582) : False := by
  have big := Nat.pow_le_pow_left hmin 2
  omega

private theorem powerBound {k p : ℕ} (powle : 2^k ≤ p+1) (bound : p < 30582) : k < 15 := by
  by_contra! big
  have le := Nat.pow_le_pow_right (by decide : 0<2) big
  norm_num at le
  omega

/-- All simple odd support primes below 30582. The four extra entries
denote possible support primes; this theorem is only a necessary condition. -/
theorem simple_below {n : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates) :
    ∀ p, p ∈ simple n → p < 30582 → p ∈ smallSimple := by
  obtain ⟨perf,hs,_⟩ := candidate_data cand
  obtain ⟨small_prime, saturated',_⟩ := candidate_constraints cand
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro ps bound
    by_cases mandatory : p ∈ seven
    · exact Finset.mem_union_left _ mandatory
    have low := simple_lower perf hs ps mandatory
    obtain ⟨no3,no5,no7,no19,no31⟩ := saturated' p ps mandatory
    have pp := (Nat.mem_primeFactors.mp (mem_simple ps).1).1
    obtain ⟨k,m,mo,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
    change p+1=2^k*m at eq
    have md : m ∣ p+1 := ⟨2^k, by rw [eq, Nat.mul_comm]⟩
    have mp := Nat.le_of_dvd (Nat.succ_pos p) md
    have mpos : 0 < m := by
      obtain ⟨u,hu⟩ := mo
      rw [hu]
      exact Nat.succ_pos _
    have allowed (t : ℕ) (tp : t.Prime) (tm : t ∣ m) : t ∈ oddParts ∧ 223 ≤ t := by
      have t2 : t ≠ 2 := fun e => mo.not_two_dvd_nat (e ▸ tm)
      have td := tm.trans md
      obtain ⟨tn, half⟩ := child_support perf ps tp t2 td
      by_cases rt : t = 3967
      · subst t
        exact ⟨by decide, by decide⟩
      have hb := halfBounds half low bound
      have ts := small_prime t tp t2 rt hb.1 tn
      have mem := ih t hb.2 ts (hb.2.trans bound)
      have n3 : t ≠ 3 := fun e => no3 (e ▸ td)
      have n5 : t ≠ 5 := fun e => no5 (e ▸ td)
      have n7 : t ≠ 7 := fun e => no7 (e ▸ td)
      have n19 : t ≠ 19 := fun e => no19 (e ▸ td)
      have n31 : t ≠ 31 := fun e => no31 (e ▸ td)
      exact eligibleChild mem n3 n5 n7 n19 n31
    have hm : m ∈ oddParts := by
      by_cases m1 : m = 1
      · subst m
        decide
      by_cases prime : m.Prime
      · exact (allowed m prime dvd_rfl).1
      have sq := Nat.minFac_sq_le_self mpos prime
      have hmin := (allowed m.minFac (Nat.minFac_prime m1) (Nat.minFac_dvd m)).2
      exact (sqImpossible sq hmin mp bound).elim
    have d2 : 2^k ∣ p+1 := ⟨m,eq⟩
    have powle := Nat.le_of_dvd (Nat.succ_pos p) d2
    have small_k := powerBound powle bound
    have cut : 2^k*m-1=p := by rw [← eq, Nat.add_sub_cancel]
    have out := finite_table ⟨k,small_k⟩ m hm
    change 2223 ≤ 2^k*m-1 → 2^k*m-1 < 30582 → (2^k*m-1).Prime → 2^k*m-1 ∈ extra at out
    rw [cut] at out
    exact Finset.mem_union_right _ (out low bound pp)

/-- Full support below 15292 also admits the even prime and the distinguished
repeated prime 3967. -/
theorem prime_below {n p : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (pp : p.Prime) (pd : p ∣ n) (bound : p < 15292) :
    p ∈ ({2,3,5,7,19,31,223,607,3967,7933,8191} : Finset ℕ) := by
  by_cases p2 : p=2
  · subst p
    decide
  by_cases pR : p=3967
  · subst p
    decide
  have ps := (candidate_constraints cand).1 p pp p2 pR bound pd
  have h := simple_below cand p ps (by omega)
  simp only [smallSimple,seven,extra,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with (h|h|h|h|h|h|h)|(h|h|h|h)
  all_goals subst p; first | decide | omega

/-- If a simple cofactor prime s supplies another simple prime t, their
shared occurrence in A would force the row s itself to belong to the
selected path. Its occurrence as a cofactor forbids this. -/
theorem cofactor_excludes_child {n q r z b L c₀ d A J s t : ℕ} {cs : List ℕ}
    (cert : Erdos1052H2Path.ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (brep : 2 ≤ n.factorization b)
    (ss : s ∈ simple n) (ts : t ∈ simple n) (sA : s ∣ A) (child : t ∣ s+1) :
    ¬ t ∣ A := by
  classical
  obtain ⟨T, _, _, _, sim, _, _, _, avoid, rows⟩ := cert.supplier_rows cand qs bm brep
  intro tA
  obtain ⟨_,u,um,ud⟩ := rows t (Nat.prime_of_mem_primeFactors (mem_simple ts).1) tA
  have us : u ∈ n.primeFactors := by
    rcases Finset.mem_insert.mp um with e | h
    · exact e ▸ bm
    · exact (mem_simple (sim h)).1
  have sv : t ∣ 1+s^(n.factorization s) := by
    simpa only [(mem_simple ss).2.2,pow_one,Nat.add_comm 1 s] using child
  have same := Erdos1052SeedFactors.unique_owner (candidate_data cand).1 ts (mem_simple ss).1 us sv ud
  rw [← same] at um
  rcases Finset.mem_insert.mp um with e | h
  · have one := (mem_simple ss).2.2
    rw [e] at one
    omega
  · exact avoid s h sA

/-- The orientation s -> t means that t divides s+1. The cofactor support
omits one endpoint of each displayed edge. -/
theorem concrete_conflicts {n q r z b L c₀ d A J : ℕ} {cs : List ℕ}
    (cert : Erdos1052H2Path.ActualCoefficients n z q r b L cs c₀ d A J)
    (cand : n ∈ Erdos1052H2Audit.candidates) (qs : q ∈ simple n)
    (bm : b ∈ n.primeFactors) (brep : 2 ≤ n.factorization b) :
    (16381 ∣ A → ¬ 8191 ∣ A) ∧ (19423 ∣ A → ¬ 607 ∣ A) := by
  have p₁ : Nat.Prime 16381 := by norm_num1
  have p₂ : Nat.Prime 8191 := by norm_num1
  have p₃ : Nat.Prime 19423 := by norm_num1
  have w₁ : 16381 ∉ Erdos1052MixedCandidates.survivors := by decide +kernel
  have w₃ : 19423 ∉ Erdos1052MixedCandidates.survivors := by decide +kernel
  obtain ⟨T, _, _, _, _, _, _, _, _, rows⟩ := cert.supplier_rows cand qs bm brep
  have small := (candidate_constraints cand).1
  have other := (candidate_constraints cand).2.2
  constructor
  · intro sA hA
    have sD := (rows 16381 p₁ sA).1
    have tD := (rows 8191 p₂ hA).1
    have ss := other 16381 p₁ (by decide) (by decide) (by decide) w₁ sD
    have ts := small 8191 p₂ (by decide) (by decide) (by decide) tD
    exact cofactor_excludes_child cert cand qs bm brep ss ts sA (by decide) hA
  · intro sA hA
    have sD := (rows 19423 p₃ sA).1
    have ss := other 19423 p₃ (by decide) (by decide) (by decide) w₃ sD
    have ts := (candidate_data cand).2.1 (by decide : 607 ∈ seven)
    exact cofactor_excludes_child cert cand qs bm brep ss ts sA (by decide) hA

#print axioms concrete_conflicts
#print axioms cofactor_excludes_child
#print axioms simple_below
#print axioms prime_below

end Erdos1052H2Sieve
