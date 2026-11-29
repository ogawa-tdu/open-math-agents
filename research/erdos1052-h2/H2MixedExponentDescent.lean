import H2MixedExponentParity
import H2SeedNondonor

namespace Erdos1052H2Sieve
open Erdos1052H2Supply Erdos1052H2Supply.Support Erdos1052H2SeedForest Erdos1052SeedFactors

private theorem residue_one {q : ℕ} (lo : 15292≤q) (dv : 32 ∣ q-1) : q%32=1 := by omega

/-- The odd prime distinguished by its residue modulo three is confined to
one class modulo 32. This works even when the binary row is composite. -/
theorem candidate_named_seed {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) : 15292 ≤ z ∧ z % 32 = 1 := by
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨_,_,S,hS,hadm,hcap,_,h3,h5,h7,h19,hN,h16,h64,h31,hsmall,h607,h223,_,h991,_,_,
    _,_,_,_,h31source,_,hx,hlo,hhi,hgap,_⟩ := cand
  obtain ⟨_,_,zz,ww,_,eq,zp,_,zl,_,_,zzm,wwm,seed,_⟩ := Erdos1052H2Finite.classified perf
    hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hN h16 h64 hsmall h991 hx hlo hhi hgap h31source
  have inside := (hS z).mpr ((hs z).mp (by simp))
  rw [eq] at inside
  simp only [Finset.mem_insert,Finset.mem_singleton] at inside
  have same : z = zz := by
    rcases inside with e|e|e
    · exact False.elim ((by decide : 3967 % 3 ≠ 2) (e ▸ zm))
    · exact False.elim ((by decide : 1≠2) (wwm.symm.trans (e ▸ zm)))
    · exact e
  subst z
  obtain ⟨k,hk⟩ := h16
  have row : zz ∣ (2^k)^(2^4)+1 := by
    have ex : k * 2^4 = padicValNat 2 n := by
      simpa only [Nat.reducePow,Nat.mul_comm] using hk.symm
    rw [←pow_mul,ex]
    exact seed
  have z2 : zz≠2 := (lt_of_lt_of_le (by decide : 2<15292) zl).ne'
  have ord : 32 ∣ zz-1 := Erdos1052H2SeedNondonor.dyadic_order (h:=4) zp z2 row
  exact ⟨zl,residue_one zl ord⟩

private def stopDescent (p b : ℕ) : Prop :=
  (p < 30582 ∧ p ∉ smallSimple) ∨ (5 < p ∧ 3 ∣ 1+p) ∨
  (p=3 ∧ b≠5) ∨ (p=5 ∧ b≠19) ∨ (p=7 ∧ b≠223) ∨
  (p=19 ∧ b≠607) ∨ (p=31 ∧ b≠3967)

private instance (p b : ℕ) : Decidable (stopDescent p b) := by
  unfold stopDescent
  infer_instance

private def stepPrime (primes : List ℕ) (w R p : ℕ) : Prop :=
  p ∈ primes ∧ p≠2 ∧ p≠3967 ∧ p≠w ∧
  (p<15292 ∨ p%3≠2 ∨ p%32≠1) ∧ p ∣ R

private instance (primes : List ℕ) (w R p : ℕ) : Decidable (stepPrime primes w R p) := by
  unfold stepPrime
  infer_instance

/-- A certificate records one descending chain of simple factors, including
its final factor. The starting row may be any divisor of the actual shift. -/
def rejectsChain (primes : List ℕ) (w b R : ℕ) : List ℕ → Bool
  | [] => false
  | p::tail => decide (stepPrime primes w R p) &&
      (decide (stopDescent p b) || rejectsChain primes w p (p+1) tail)

private theorem stop_impossible {n p b : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (ps : p ∈ simple n) (bm : b ∈ n.primeFactors) (row : p ∣ 1+b^n.factorization b) :
    ¬stopDescent p b := by
  obtain ⟨perf,sevenIn,_⟩ := candidate_data cand
  have fixed (t u q : ℕ) (tm : t ∈ seven) (um : u ∈ seven) (qm : q ∈ n.primeFactors)
      (dq : t ∣ 1+q^n.factorization q) (du : t ∣ 1+u) : q=u := by
    have du' : t ∣ 1+u^n.factorization u := by rwa [(mem_simple (sevenIn um)).2.2,pow_one]
    exact unique_owner perf (sevenIn tm) qm (mem_simple (sevenIn um)).1 dq du'
  rintro (⟨small,miss⟩|⟨large,dv⟩|⟨rfl,diff⟩|⟨rfl,diff⟩|⟨rfl,diff⟩|⟨rfl,diff⟩|⟨rfl,diff⟩)
  · exact miss (simple_below cand p ps small)
  · have d : 3 ∣ 1+p^n.factorization p := by rwa [(mem_simple ps).2.2,pow_one]
    exact large.ne' (fixed 3 5 p (by decide) (by decide) (mem_simple ps).1 d (by decide))
  · exact diff (fixed 3 5 b (by decide) (by decide) bm row (by decide))
  · exact diff (fixed 5 19 b (by decide) (by decide) bm row (by decide))
  · exact diff (fixed 7 223 b (by decide) (by decide) bm row (by decide))
  · exact diff (fixed 19 607 b (by decide) (by decide) bm row (by decide))
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h31source,_⟩ := cand
    exact h31source b bm diff row

theorem rejectsChain_sound {n w z : ℕ} (cand : n ∈ Erdos1052H2Audit.candidates)
    (hs : ∀ p, p ∈ ({3967,w,z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (zm : z % 3 = 2) (primes : List ℕ) (cert : ∀ p ∈ primes, p.Prime)
    (path : List ℕ) (b R : ℕ) (bm : b ∈ n.primeFactors) (d : R ∣ 1+b^n.factorization b) :
    rejectsChain primes w b R path ≠ true := by
  obtain ⟨perf,_,_⟩ := candidate_data cand
  obtain ⟨zl,z32⟩ := candidate_named_seed cand hs zm
  induction path generalizing b R with
  | nil => exact (by decide : false ≠ true)
  | cons p tail ih =>
    intro ok
    simp only [rejectsChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
    obtain ⟨⟨inp,p2,pR,pw,notz,dvd⟩,rest⟩ := ok
    have pp := cert p inp
    have pres := dvd.trans d
    have full := Finset.dvd_prod_of_mem (fun q => 1+q^(n.factorization q)) bm
    rw [perf.1] at full
    have pd := (pp.dvd_mul.mp (pres.trans full)).resolve_left
      (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
    have pz : p≠z := by
      rintro rfl
      rcases notz with h|h|h
      · exact h.not_ge zl
      · exact h zm
      · exact h z32
    have outside : p ∉ ({3967,w,z}:Finset ℕ) := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro pR (And.intro pw pz)
    have ps := simple_of_dvd perf.2.ne' hs pp p2 pd outside
    rcases rest with stop|more
    · exact stop_impossible cand ps bm pres stop
    · have row : p+1 ∣ 1+p^n.factorization p := by rw [(mem_simple ps).2.2,pow_one,Nat.add_comm]
      exact ih p (p+1) (mem_simple ps).1 row more

end Erdos1052H2Sieve
