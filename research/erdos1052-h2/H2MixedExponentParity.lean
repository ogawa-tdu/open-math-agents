import H2CofactorSieve

/-! The odd exponent alternative at the classified repeated prime w is impossible. -/

namespace Erdos1052H2Sieve
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest
open Erdos1052SeedFactors

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

private def excludes (p : ℕ) : Prop :=
  p ≠ 2 ∧ (p = 5 ∨ p = 7 ∨ p = 19 ∨
    (p < 15292 ∧ p ∉ ({2,3,5,7,19,31,223,607,3967,7933,8191} : Finset ℕ)) ∨
    (p < 30582 ∧ p % 3 = 1 ∧ p ≠ 3967 ∧ p ∉ smallSimple))

private instance (p : ℕ) : Decidable (excludes p) := by unfold excludes; infer_instance

private def primeLabels : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 61, 67, 83, 103, 109, 443, 503, 691, 1999, 2207, 3049, 3079, 3469, 3709, 4373, 5153, 6353, 6803, 7013, 10321, 10831, 12421, 13681, 14821, 15391, 16651, 18121, 19141]

private theorem label_prime {p : ℕ} (mem : p ∈ primeLabels) : p.Prime := by
  simp only [primeLabels, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit <;> subst p <;> norm_num1

private theorem labels_verified : primeLabels.all (fun p => decide (excludes p)) = true := by
  decide +kernel

private theorem witness_table : Erdos1052MixedCandidates.survivors.all
    (fun w => decide (607 < w) && primeLabels.any (fun p => decide (p ∣ w+1))) = true := by
  decide +kernel

theorem classified_named {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) : w ∈ Erdos1052MixedCandidates.survivors := by
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨_,_,S,hS,hadm,hcap,_,h3,h5,h7,h19,hN,h16,h64,h31,hsmall,h607,h223,_,h991,_,_,
    _,_,_,_,h31source,_,hx,hlo,hhi,hgap,_⟩ := cand
  obtain ⟨_,_,_,ww,mem,eq,_,_,_,wwl,_,_,wwm,_⟩ := Erdos1052H2Finite.classified perf
    hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hlo hhi hgap h31source
  have inside : ww ∈ S := by rw [eq]; simp
  have hit := (hs ww).mpr ((hS ww).mp inside)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hit
  have eqw : ww = w := by
    rcases hit with first|second|third
    · exact False.elim ((by decide : ¬15292 ≤ 3967) (first ▸ wwl))
    · exact second
    · have impossible : 2=1 := zm.symm.trans (third ▸ wwm)
      exact False.elim ((by decide : 2≠1) impossible)
  exact eqw ▸ mem

/-- In every mixed H2 candidate, w has even exponent. The seed need not
equal the whole binary row, and no assumption on external supply is used. -/
theorem candidate_w_exponent_even {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) : Even (n.factorization w) := by
  by_contra not_even
  have odd := Nat.not_even_iff_odd.mp not_even
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  have ws := classified_named cand hs zm
  have checks := List.all_eq_true.mp witness_table w ws
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at checks
  obtain ⟨large,p,mem,pd⟩ := checks
  have checked := List.all_eq_true.mp labels_verified p mem
  have pp := label_prime mem
  obtain ⟨p2,cases⟩ := of_decide_eq_true checked
  obtain ⟨wp,_,wsq⟩ := (hs w).mp (by simp)
  have wm := Nat.mem_primeFactors.mpr
    ⟨wp,(dvd_pow_self w (by decide : 2 ≠ 0)).trans wsq,perf.2.ne'⟩
  have row : p ∣ 1+w^(n.factorization w) := by
    rw [Nat.add_comm]
    exact pd.trans (by simpa using odd.nat_add_dvd_pow_add_pow w 1)
  have full := Finset.dvd_prod_of_mem (fun q => 1+q^(n.factorization q)) wm
  rw [perf.1] at full
  have in_n := (pp.dvd_mul.mp (row.trans full)).resolve_left
    (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  have occupied (s : ℕ) (ps : p ∈ seven) (ss : s ∈ seven) (low : s ≤ 607) (ds : p ∣ 1+s) : False := by
    have signed : p ∣ 1+s^n.factorization s := by rwa [(mem_simple (sevenIn ss)).2.2,pow_one]
    have same := unique_owner perf (sevenIn ps) wm (mem_simple (sevenIn ss)).1 row signed
    omega
  rcases cases with rfl|rfl|rfl|⟨bound,miss⟩|⟨bound,pm,neqR,miss⟩
  · exact occupied 19 (by decide) (by decide) (by decide) (by decide)
  · exact occupied 223 (by decide) (by decide) (by decide) (by decide)
  · exact occupied 607 (by decide) (by decide) (by decide) (by decide)
  · exact miss (prime_below cand pp in_n bound)
  · have pw : p ≠ w := by
      intro same
      subst w
      have one : p ∣ 1 := by simpa using Nat.dvd_sub pd (dvd_refl p)
      exact pp.not_dvd_one one
    have outside : p ∉ ({3967,w,z} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have ps := simple_of_dvd perf.2.ne' hs pp p2 in_n outside
    exact miss (simple_below cand p ps bound)

#print axioms classified_named
#print axioms candidate_w_exponent_even
end Erdos1052H2Sieve
