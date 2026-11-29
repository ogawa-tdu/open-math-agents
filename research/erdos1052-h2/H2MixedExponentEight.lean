import H2MixedExponentDescent
import H2ExponentCertificates

namespace Erdos1052H2Sieve
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest
open Erdos1052H2ExponentCert

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

private theorem coverage :
    witnesses.map (fun r => (r.1,r.2.1)) =
    Erdos1052MixedCandidates.survivors.flatMap (fun w => [(w,0),(w,1),(w,2)]) := by
  decide +kernel

private theorem all_checked :
    witnesses.all (fun r => rejectsChain primes r.1 r.1 (r.1^(2^r.2.1)+1) r.2.2) = true := by
  decide +kernel

private theorem exponent_split (f : ℕ) (not_eight : ¬8 ∣ f) : ∃ s < 3, ∃ k, Odd k ∧ f=2^s*k := by
  by_cases two : 2 ∣ f
  · by_cases four : 4 ∣ f
    · exact ⟨2,by decide,f/4,Nat.odd_iff.mpr (by omega),by norm_num; omega⟩
    · exact ⟨1,by decide,f/2,Nat.odd_iff.mpr (by omega),by norm_num; omega⟩
  · exact ⟨0,by decide,f,Nat.odd_iff.mpr (by omega),by simp⟩

/-- For every H2 candidate, the repeated odd prime w congruent to one modulo
three has exponent divisible by eight. -/
theorem candidate_eight_dvd_w_exponent {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) : 8 ∣ n.factorization w := by
  by_contra not_eight
  let f := n.factorization w
  change ¬8 ∣ f at not_eight
  obtain ⟨s,small,k,odd,eq⟩ := exponent_split f not_eight
  have ws := classified_named cand hs zm
  have atPosition : (w,s) ∈ witnesses.map (fun r => (r.1,r.2.1)) := by
    rw [coverage,List.mem_flatMap]
    refine ⟨w,ws,?_⟩
    interval_cases s <;> simp
  obtain ⟨⟨w',s',path⟩,present,pair⟩ := List.mem_map.mp atPosition
  change (w',s') = (w,s) at pair
  cases pair
  have reject := List.all_eq_true.mp all_checked _ present
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨wp,_,sq⟩ := (hs w).mp (by simp)
  have inside := Nat.mem_primeFactors.mpr
    ⟨wp,(dvd_pow_self w (by decide : 2≠0)).trans sq,perf.2.ne'⟩
  have divisor : w^(2^s)+1 ∣ 1+w^n.factorization w := by
    change w^(2^s)+1 ∣ 1+w^f
    rw [eq,pow_mul,Nat.add_comm 1]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (w^(2^s)) 1
  exact rejectsChain_sound cand hs zm primes (fun _ h => Erdos1052H2ExponentCert.label_prime h) path w _ inside divisor reject

/-- Every odd prime supplied by the w-row is one modulo sixteen. -/
theorem candidate_w_row_progression {n w z p : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ q, q ∈ ({3967,w,z} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (zm : z % 3 = 2) (pp : p.Prime) (p2 : p≠2) (row : p ∣ 1+w^n.factorization w) :
    16 ∣ p-1 := by
  obtain ⟨k,hk⟩ := candidate_eight_dvd_w_exponent cand hs zm
  have ex : k * 2^3 = n.factorization w := by
    simpa only [Nat.reducePow,Nat.mul_comm] using hk.symm
  have shifted : p ∣ (w^k)^(2^3)+1 := by
    rw [←pow_mul,ex,Nat.add_comm]
    exact row
  exact Erdos1052H2SeedNondonor.dyadic_order pp p2 shifted

#print axioms candidate_w_row_progression
#print axioms candidate_eight_dvd_w_exponent
end Erdos1052H2Sieve
