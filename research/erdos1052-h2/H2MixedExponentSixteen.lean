import H2MixedExponentEight
import H2SixteenCertificates

/-! Excluding exact binary valuation three in the exponent of the classified
repeated prime. A split into two coprime factors equal to two modulo three
would require the same unique possible prime in both factors. -/

namespace Erdos1052H2Sieve
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest Erdos1052SeedFactors
open Erdos1052H2S3Cert

private theorem split_impossible {n w z l r : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ q, q ∈ ({3967,w,z} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (wm : w % 3 = 1) (lm : l%3 = 2) (rm : r%3 = 2)
    (cop : l.Coprime r) (two : ¬2 ∣ l*r) (five : ¬5 ∣ l*r)
    (div : l*r ∣ 2*n) : False := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  have unique (p : ℕ) (pp : p.Prime) (pd : p ∣ l*r) (pm : p%3 = 2) : p = z := by
    have p2 : p ≠ 2 := by rintro rfl; exact two pd
    have in_n := (pp.dvd_mul.mp (pd.trans div)).resolve_left
      (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
    exact Erdos1052H2PairModThree.only_seed perf hs rfl wm sevenIn pp in_n p2
      (by rintro rfl; exact five pd) pm
  obtain ⟨p, pp, pl, pm⟩ := Erdos1052H2PairModThree.witness_prime lm
  obtain ⟨q, qp, qr, qm⟩ := Erdos1052H2PairModThree.witness_prime rm
  have pz := unique p pp (pl.trans (dvd_mul_right l r)) pm
  have qz := unique q qp (qr.trans (dvd_mul_left r l)) qm
  have same : q = p := qz.trans pz.symm
  subst q
  exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pl qr)

private def acceptsS3 (row : ℕ × ℕ × List ℕ) : Bool :=
  let w := row.1
  let t := row.2.1
  if t = 0 then rejectsChain primes w w (w^8+1) row.2.2
  else
    let r := ((w^8+1)/2)/t
    decide (w%3 = 1 ∧ t%3 = 2 ∧ r%3 = 2 ∧ t.Coprime r ∧
      (¬2 ∣ t*r) ∧ (¬5 ∣ t*r) ∧ t*r ∣ w^8+1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem s3_coverage :
    rows.map Prod.fst = Erdos1052MixedCandidates.survivors := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem s3_all_checked : rows.all acceptsS3 = true := by decide +kernel

/-- Sixteen divides the exponent of the named repeated prime throughout
the classified mixed family, without assuming a prime binary shift. -/
theorem candidate_sixteen_dvd_w_exponent {n w z : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z%3 = 2) : 16 ∣ n.factorization w := by
  by_contra not_sixteen
  obtain ⟨k,hk⟩ := candidate_eight_dvd_w_exponent cand hs zm
  have ko : Odd k := Nat.odd_iff.mpr (by omega)
  have divisor : w^8+1 ∣ 1+w^n.factorization w := by
    rw [hk, pow_mul, Nat.add_comm 1]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (w^8) 1
  have ws := classified_named cand hs zm
  rw [←s3_coverage] at ws
  obtain ⟨⟨w',t,path⟩, mem, same⟩ := List.mem_map.mp ws
  change w' = w at same
  subst w'
  have checked := List.all_eq_true.mp s3_all_checked (w,t,path) mem
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨wp,_,sq⟩ := (hs w).mp (by simp)
  have inside := Nat.mem_primeFactors.mpr
    ⟨wp,(dvd_pow_self w (by decide : 2 ≠ 0)).trans sq,perf.2.ne'⟩
  by_cases tz : t = 0
  · subst t
    exact rejectsChain_sound cand hs zm primes (fun _ h => label_prime h)
      path w _ inside divisor (by simpa only [acceptsS3, if_pos rfl] using checked)
  · simp only [acceptsS3, if_neg tz, decide_eq_true_eq] at checked
    obtain ⟨wm,lm,rm,cop,two,five,part⟩ := checked
    have full := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) inside
    rw [perf.1] at full
    exact split_impossible cand hs wm lm rm cop two five (part.trans (divisor.trans full))

/-- Every odd prime in the shifted row of the named repeated prime is one
modulo thirty-two. -/
theorem candidate_w_row_progression_thirtytwo {n w z p : ℕ}
    (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ q, q ∈ ({3967,w,z} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (zm : z%3 = 2) (pp : p.Prime) (p2 : p ≠ 2)
    (row : p ∣ 1+w^n.factorization w) : 32 ∣ p-1 := by
  obtain ⟨k,hk⟩ := candidate_sixteen_dvd_w_exponent cand hs zm
  have ex : k * 2^4 = n.factorization w := by
    simpa only [Nat.reducePow,Nat.mul_comm] using hk.symm
  have shifted : p ∣ (w^k)^(2^4)+1 := by
    rw [←pow_mul,ex,Nat.add_comm]
    exact row
  exact Erdos1052H2SeedNondonor.dyadic_order pp p2 shifted

#print axioms candidate_sixteen_dvd_w_exponent
#print axioms candidate_w_row_progression_thirtytwo
end Erdos1052H2Sieve
